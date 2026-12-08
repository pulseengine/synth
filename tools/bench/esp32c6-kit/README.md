# ESP32-C6 bring-up kit: synth RV32 vs native on the `monitors` boot benchmark

Status: **never run on a board.** Everything below was built with clang/lld and executed only in
an emulator (unicorn RV32). No hardware number exists yet.

Board assumed: generic ESP32-C6 devkit, 4 MB flash, flashed and read over the chip's built-in
USB Serial/JTAG (GPIO12 = D-, GPIO13 = D+; TRM ch. 32), no external probe.

## What it does

A bare-metal direct-boot image (no ESP-IDF, no second-stage bootloader, no partition table):

1. disables the three watchdogs the ROM leaves armed for flash boot;
2. runs the wasm-embedded boot benchmark (configure, then 1000 x {`temp`, `tick`}, `door` every
   50th round: the same driver as the emulation harness and the ARM lead's);
3. reads the HP core's performance counter around every `temp` call;
4. prints one `RESULT` line per engine and a final `DONE`.

Code runs from flash through the 32 KB cache at `0x42000000`; linear memory, globals and the
stack are in HP SRAM. The CPU stays on the reset clock (TRM 8.2.4.1: XTAL, 40 MHz); the kit does
not switch to the 160 MHz PLL. Cycle counts are frequency-independent except for the cache-miss
penalty, which costs more cycles at 160 MHz than at 40 MHz.

## The counter (not `mcycle`)

The ESP32-C6 **HP core has no `mcycle` or `minstret`** (TRM v1.2, 1.5.1: those CSRs exist only
on the LP core). It has ONE custom counter:

| CSR | address | use |
|---|---|---|
| `mpcer` | 0x7E0 | event select (one bit per event; several bits = union) |
| `mpcmr` | 0x7E1 | bit 0 COUNT_EN, bit 1 COUNT_SAT |
| `mpccr` | 0x7E2 | the 32-bit count, writable |

So `cycles` and `insns` come from two passes of the same deterministic benchmark, one with the
CYCLE event and one with INST. The bit order assumed (bit 0 CYCLE, 1 INST, 2 LD_HAZARD,
3 JMP_HAZARD, 4 IDLE, 5 LOAD, 6 STORE, 7 JMP_UNCOND, 8 BRANCH, 9 BRANCH_TAKEN, 10 INST_COMP) was
read from the TRM register figure and is confirmed on the board by the `CALIB` lines: a loop of
1000 x {`addi`, `bnez`} must show about 2000 on the INST bit, 1000 on BRANCH, 999 on
BRANCH_TAKEN and 0 on LOAD/STORE.

## Output contract (for `cargo xtask silicon`)

```
INFO synth esp32c6 bench v3 engines=<synth,native|native> expect_checksum=635c447b
CALIBBIT bit=<0..10> assumed=<EVENT> count=<n>                    (11 lines, informational)
CALIB mpcer=cycle:0,inst:1,load:5,store:6,jmp:7,branch:8,taken:9 cycle=<n> inst=<n> load=<n> store=<n> jmp=<n> branch=<n> taken=<n> expect=inst:2000..2016,branch:1000,taken:999,load:0,store:0,jmp:0..8,cycle:>=inst match=<0|1>
OVERHEAD cycles=<n> insns=<n>
RESULT name=monitors-temp-synth-<bounds> cycles=<n> insns=<n> ok=<0|1> checksum=<8 hex>
RESULT name=monitors-temp-native cycles=<n> insns=<n> ok=<0|1> checksum=<8 hex>
EVENT name=<same names> event=<EVENT> total=<n> ok=<0|1>          (16 lines, not judged)
DONE
```

How the runner should judge it:

- **PASS**: both `RESULT` lines with `ok=1`, then `DONE`.
- **FAIL**: a `TRAP` line (synth's bounds check is `ebreak`; the handler prints
  `TRAP mcause=... mepc=... mtval=...` and hangs), no `DONE` within the timeout, or any `ok=0`.
- **`CALIB ... match=0`**: the assumed `mpcer` bit order does not hold on this silicon, so
  `cycles` and `insns` are not what their names say and must be REFUSED; `ok` and `checksum` do
  not depend on the counter and are still valid. `match=1` requires, for a loop of
  1000 x {`addi`, `bnez`}: INST in 2000..2016, BRANCH = 1000, BRANCH_TAKEN = 999, LOAD = 0,
  STORE = 0, JMP_UNCOND <= 8, CYCLE >= INST.
- **`OVERHEAD cycles=<n> insns=<n>`** (field names are stable): the cost of the measurement
  itself over the same 1000 calls (counter reset/read plus the trampoline around an empty
  callee). `cycles`, `insns` and `total` in the other lines are RAW sums over the 1000 measured
  `temp` calls; net per call is `(RESULT.cycles - OVERHEAD.cycles) / 1000`.
- Exactly one `RESULT` line per engine per boot; after `DONE` the core sits in `wfi` forever.
- `checksum` is FNV-1a (32-bit) over the little-endian bytes of all 2021 call results
  (1 configure + 1000 temp + 20 door + 1000 tick). The expected value `635c447b` was computed
  from the native reference's results, which are identical on Cortex-M4 and RV32 in emulation.
  `ok=1` only when it matched in BOTH passes (the CYCLE pass and the INST pass).

## Steps (one command each)

Tools: clang + ld.lld + llvm-objcopy with the RISC-V target (LLVM 17 or newer), a nightly Rust
with `rust-src` for the native reference, and

```sh
cargo install espflash@4.7.0 --locked
```

1. Compile the module with synth. The synth build must contain the RV32 reach fixes (branches
   `rv32-pagesize1`, `rv32-i64-load-narrow`, `rv32-i32-bitcount`, `rv32-i64-args`); main
   c840aef4 refuses this module on `-b riscv`. For the unchecked configuration use
   `--safety-bounds none` and the label `none` in step 3.
   ```sh
   synth compile monitors-mvp-d673be3b.wasm -b riscv --relocatable --all-exports --safety-bounds software -o mon-software.o
   ```
   The module is the wasm-embedded benchmark's fused MVP build, sha256
   `d673be3b8a876761ec5b1d65bec80dc53276e6cd12c8fba27f47c1192975c9dc`. No
   `--embedder-data-init` / `--embedder-global-init`: the RV32 object ships its data segments
   (`.wasm_data` records) and its globals (`.data`), and this harness applies them from the
   object (see `docs/embedder-abi-relocatable-riscv.md`).
2. Fetch the pinned sources and build the native reference (the same Rust source, opt-level
   "s" like the benchmark's own profile). See "Reproducing the native reference" below.
   ```sh
   ./fetch-sources.sh
   ./build-native.sh
   ```
3. Link the image (`build.sh` renames the four exports first: their wasm names contain `@`,
   which ld.lld reads as symbol versioning):
   ```sh
   ./build.sh mon-software.o software "$(./build-native.sh)"
   ```
4. Flash at offset 0 (the direct-boot image IS the whole flash layout; 4 MB flash, about 50 KB
   used):
   ```sh
   espflash write-bin --chip esp32c6 --port "$PORT" 0x0 bench-software.bin
   ```
5. Read the result (the monitor resets the chip, so the run starts from the top):
   ```sh
   espflash monitor --chip esp32c6 --port "$PORT" --non-interactive
   ```

### Reproducing the native reference

`monitors-core` (cpetig/wasm-embedded) path-depends on `third_party/wohl`, and wohl on
`../relay`; the benchmark's own setup script links those two checkouts in unpinned. A cargo git
dependency on wasm-embedded therefore cannot build (its path dependencies point outside the
repository), so this kit pins all three by commit and checks them:

- `sources.pin` holds the three commit ids and the Rust toolchain
  (wasm-embedded `81704beb2809ac5371eefe05c74c2582d85168d0`, wohl
  `03770de4a97a9de138da7acda02c4ee39c89e721`, relay
  `42942f6114bc3ecdaff5db1fccb270ffe787ab22`, `nightly-2026-11-25` with `rust-src`).
- `./fetch-sources.sh` checks them out under `sources/` (git-ignored) and creates the two
  `third_party` links.
- `./verify-sources.sh` fails unless each checkout is exactly its pinned commit with no modified
  tracked file. `./build-native.sh` runs it first, then
  `cargo +nightly-2026-11-25 build --locked --release --target riscv32imac-unknown-none-elf
  -Zbuild-std=core,alloc` against the committed `nativeref/Cargo.lock`, and prints the path of
  `libnativeref.a`.

Built that way, the emulated native-only image prints checksum `635c447b` and
`insns=6498817`. A different toolchain may legitimately move the instruction count (never the
checksum); a moved pin moves both and needs the README numbers re-measured.

### Native-only first run (no synth object needed)

For a first board run before a synth RV32 object exists, build the image with the native
reference alone. It links no synth object, and prints `CALIB`, `OVERHEAD`, one
`RESULT name=monitors-temp-native ...` line, the native `EVENT` lines and `DONE`; no synth line
appears, so nothing can read as `ok=0` for a missing engine. The `INFO` line says
`engines=native`. It settles the boot path, the console, the watchdogs and the `mpcer` bit
order, and gives the first hardware cycle count.

```sh
ENGINES=native ./build.sh "$(./build-native.sh)"
espflash write-bin --chip esp32c6 --port "$PORT" 0x0 bench-native.bin
espflash monitor --chip esp32c6 --port "$PORT" --non-interactive
```

`expected-native.emulation.txt` holds what an emulated run of that image printed (its `cycles`
is one cycle per instruction, a lower bound, not a prediction).

Alternative flasher: `pipx install esptool==5.7.0`, then
`esptool --chip esp32c6 --port "$PORT" write-flash 0x0 bench-software.bin`.
probe-rs (`probe-rs-tools` 0.32.0) is documented by Espressif as working over the built-in
USB-JTAG, but its `esp32c6` target file and a raw-image download command were not confirmed, so
it is not the documented route here.

Finding the port: the built-in USB Serial/JTAG enumerates as VID:PID `303a:1001` (Espressif's
OpenOCD udev rules). Match on that. The by-id name
`/dev/serial/by-id/usb-Espressif_USB_JTAG_serial_debug_unit_*-if00` is expected but
**unverified**.

To go back to normal ESP-IDF/esp-hal use, flash any regular image; nothing here is permanent
(no eFuse is touched).

## What emulation predicts the board prints

`expected-software.emulation.txt` and `expected-none.emulation.txt` hold the judged lines from an
emulated run (unicorn RV32) of this exact harness linked against synth objects built from the
four reach branches together. An emulator knows INST, LOAD, STORE, JMP_UNCOND, BRANCH and
BRANCH_TAKEN. It has NO timing model: its `cycles` is one cycle per instruction, a lower bound
and not a prediction; LD_HAZARD, JMP_HAZARD and INST_COMP print 0. The INST count on hardware may
differ by a few per call (whether the CSR write/read instructions themselves are counted);
`OVERHEAD` absorbs that.

```
CALIB mpcer=cycle:0,inst:1,load:5,store:6,jmp:7,branch:8,taken:9 cycle=2006 inst=2006 load=0 store=0 jmp=4 branch=1000 taken=999 expect=inst:2000..2016,branch:1000,taken:999,load:0,store:0,jmp:0..8,cycle:>=inst match=1
OVERHEAD cycles=20000 insns=20000
RESULT name=monitors-temp-synth-software cycles=17485401 insns=17485401 ok=1 checksum=635c447b
RESULT name=monitors-temp-native cycles=6498817 insns=6498817 ok=1 checksum=635c447b
DONE
```

and with `--safety-bounds none`:
`RESULT name=monitors-temp-synth-none cycles=13038254 insns=13038254 ok=1 checksum=635c447b`.

## Before the first flash: three things to know

- **`write-bin 0x0` replaces the second-stage bootloader.** A stock devkit has an ESP-IDF
  bootloader at flash offset 0; this image overwrites it. Nothing is permanent (no eFuse is
  touched): the ROM download mode over the built-in USB Serial/JTAG still answers, and flashing
  any regular ESP-IDF or esp-hal image restores normal use. If the chip does not enter download
  mode by itself, hold BOOT (GPIO9 low) while resetting.
- **A reboot loop means a watchdog is still armed.** If the monitor shows the `INFO` line again
  and again and never `DONE`, one of the watchdog addresses or keys in `wdt_off` is wrong for
  this silicon (the ROM arms MWDT0 and the RTC watchdog for flash boot). Treat it as FAIL and
  report the last line seen before each restart.
- **The cycle count is taken at the reset clock.** The kit does not start the PLL: the HP core
  runs from the 40 MHz crystal (TRM 8.2.4.1), not at 160 MHz. Counts are in CPU cycles, so the
  core's own work is frequency-independent, but every flash-cache miss costs more cycles at
  160 MHz than at 40 MHz. Report the numbers as "at 40 MHz XTAL".

## Verified vs unverified

| item | status | source |
|---|---|---|
| magic `0xaedb041d` twice at flash offset 0 | documented | C6 TRM 9.2.2 |
| ROM jumps to image offset 8, image mapped at `0x42000000` | **UNVERIFIED on the C6** | by analogy with Espressif's esp32c3-direct-boot-example; the C6 TRM does not state the entry address |
| console works after ROM boot with no further init (ROM `ets_printf` at `0x40000028`) | **UNVERIFIED** | address from ESP-IDF `esp32c6.rom.ld`; TRM 9.2.3 says ROM prints go to UART0 and USB Serial/JTAG |
| fallback console by USB Serial/JTAG registers (`CONSOLE=USBREG ./build.sh ...`) | documented registers, untested | TRM ch. 32 (EP1 at `0x6000F000`, EP1_CONF bit 0 WR_DONE, bit 1 DATA_FREE) |
| watchdog disable (TIMG0 `0x60008048/64`, LP WDT `0x600B1C00/18`, super WDT auto-feed bit 18, key `0x50D83AA1`) | documented, untested | TRM 15.2/15.3, ESP-IDF `timer_group_reg.h`, `lp_wdt_reg.h`, esp-hal |
| `mpcer` bit order | read from a TRM figure; self-checked by `CALIB` | TRM 1.5.1 |
| direct boot not disabled by eFuse `EFUSE_DIS_DIRECT_BOOT` on these boards | unknown | TRM 9.2.2 |
| `espflash write-bin <addr> <file>`, `monitor --non-interactive` | read from espflash source (main branch) | esp-rs/espflash `cli/mod.rs` |

If the board prints nothing: (1) try `CONSOLE=USBREG`; (2) check with `espflash board-info` that
the chip answers; (3) the direct-boot entry assumption is the next suspect.

## Files

- `start.S`: direct-boot header, entry, trap stub, `synth_call` trampoline (sets `s11` to the
  linear-memory base, synth's RV32 contract), counter CSR helpers, `calib`.
- `main.c`: watchdogs, console, wasm instantiation (globals from `.data`, memory zeroed, active
  data segments from the object's `.wasm_data` records), the benchmark, the output lines.
- `link.ld`: flash at `0x42000000` (4 MB), HP SRAM at `0x40800000` (first 384 KB; the top is
  left to the ROM).
- `build.sh`: rename exports, compile, link, objcopy to a raw `.bin`.
- `nativeref/`: the native reference crate and its `Cargo.lock`.
- `sources.pin`, `fetch-sources.sh`, `verify-sources.sh`, `build-native.sh`: the pinned
  sources of the native reference and its locked build.
- `expected-*.emulation.txt`: what an emulated run printed.

## Open items

- No board run has confirmed any of this. The two boot-path assumptions and the console are the
  first things a board run settles; see the table above.
- The synth object must come from a synth build with the four RV32 reach fixes; they are separate
  branches and not on main as of c840aef4.
