/* ESP32-C6 bring-up harness: runs the wasm-embedded "monitors" boot benchmark for
 *   - the synth RV32 object (linked in as-is), and
 *   - the native rustc riscv32imac build of the same source (libnativeref.a),
 * reading the HP core's performance counter (mpccr, CSR 0x7E2) around every `temp` call,
 * once per mpcer event, and prints totals over the 1000 measured calls.
 * No hardware number in this file is a measurement: the board prints them. */
#include <stdint.h>
#include <stddef.h>

/* ---- console ------------------------------------------------------------------------- */
#ifdef CONSOLE_USBREG
/* USB Serial/JTAG CDC-ACM by registers (TRM ch. 32): EP1 FIFO, EP1_CONF bit0 WR_DONE,
 * bit1 SERIAL_IN_EP_DATA_FREE. */
#define USJ_EP1      (*(volatile uint32_t *)0x6000F000u)
#define USJ_EP1_CONF (*(volatile uint32_t *)0x6000F004u)
static void putch(char c) {
    for (uint32_t spin = 0; spin < 200000u && !(USJ_EP1_CONF & 2u); spin++) { }
    if (!(USJ_EP1_CONF & 2u)) return;          /* no host listening: drop, never hang */
    USJ_EP1 = (uint8_t)c;
    if (c == '\n') USJ_EP1_CONF = 1u;          /* flush */
}
#else
/* ROM print routine (ESP-IDF esp32c6.rom.ld: ets_printf = 0x40000028); the ROM's default
 * print destination is UART0 and USB Serial/JTAG (TRM 9.2.3). */
typedef int (*rom_printf_t)(const char *, ...);
#define ROM_PRINTF ((rom_printf_t)0x40000028u)
static void putch(char c) { char b[2] = { c, 0 }; ROM_PRINTF("%s", b); }
#endif
static void puts_(const char *s) { while (*s) putch(*s++); }
static void putu(uint32_t v) { char b[11]; int i = 10; b[10] = 0; do { b[--i] = (char)('0' + v % 10u); v /= 10u; } while (v); puts_(b + i); }
static void putx(uint32_t v) { for (int i = 28; i >= 0; i -= 4) putch("0123456789abcdef"[(v >> i) & 15u]); }

/* ---- watchdogs (TRM 15.2.2.4: MWDT0 and RWDT are enabled during flash boot) ----------- */
#define REG(a) (*(volatile uint32_t *)(a))
#define WDT_KEY 0x50D83AA1u            /* TRM 15.2/15.3.2; ESP-IDF timer_group_reg.h TIMG_WDT_WKEY default */
#define SWD_KEY 0x50D83AA1u            /* TRM 15.3.2 RTC_WDT_SWD_WKEY; esp-hal uses the same on the C6 */
#define SWD_AUTO_FEED_EN (1u << 18)    /* ESP-IDF lp_wdt_reg.h LP_WDT_SWD_AUTO_FEED_EN */
/* CONFIG0 = 0 clears WDT_EN and FLASHBOOT_MOD_EN (what esp-hal's Rwdt::disable writes). */
static void wdt_off(void) {
    REG(0x60008064u) = WDT_KEY; REG(0x60008048u) = 0; REG(0x60008064u) = 0;   /* TIMG0 MWDT  */
    REG(0x600B1C18u) = WDT_KEY; REG(0x600B1C00u) = 0; REG(0x600B1C18u) = 0;   /* LP/RTC WDT  */
    REG(0x600B1C20u) = SWD_KEY; REG(0x600B1C1Cu) |= SWD_AUTO_FEED_EN; REG(0x600B1C20u) = 0; /* super WDT */
}

/* ---- startup helpers -------------------------------------------------------------------- */
extern uint32_t _data_start[], _data_end[], _data_load[], _bss_start[], _bss_end[];
extern uint8_t __wasm_data_records_start[], __wasm_data_records_end[];
void data_init(void) {
    for (uint32_t *s = _data_load, *d = _data_start; d < _data_end;) *d++ = *s++;
    for (uint32_t *d = _bss_start; d < _bss_end;) *d++ = 0;
}
void trap_report(uint32_t mcause, uint32_t mepc, uint32_t mtval) {
    puts_("TRAP mcause="); putx(mcause); puts_(" mepc="); putx(mepc); puts_(" mtval="); putx(mtval); puts_("\n");
}

/* ---- engines --------------------------------------------------------------------------- */
#define LINMEM_BYTES 27232u
uint8_t linmem[LINMEM_BYTES] __attribute__((aligned(16)));
extern uint32_t synth_call(uint32_t, uint32_t, uint32_t, void *fn);
extern void empty_fn(void);
extern void pc_select(uint32_t), pc_reset(void);
extern uint32_t pc_read(void);
extern void calib(uint32_t);
/* The synth exports, renamed by build.sh (llvm-objcopy --redefine-sym): the wasm export names
 * contain '@' ("wasm-embedded:monitors/monitors@0.1.0#temp"), which ld.lld reads as symbol
 * versioning and truncates, so all four would collide. */
#ifndef NATIVE_ONLY
extern uint32_t mon_configure(uint32_t, uint32_t, uint32_t), mon_temp(uint32_t, uint32_t);
extern uint32_t mon_door(uint32_t, uint32_t), mon_tick(uint32_t);
#define s_configure mon_configure
#define s_temp mon_temp
#define s_door mon_door
#define s_tick mon_tick
#define FIRST_ENGINE SYNTH
#else
/* ENGINES=native: no synth object is linked. The synth engine is never selected (FIRST_ENGINE),
 * so these aliases only keep the shared driver compiling; no synth line is printed. */
#define s_configure empty_fn
#define s_temp empty_fn
#define s_door empty_fn
#define s_tick empty_fn
#define FIRST_ENGINE NATIVE
#endif
extern void nat_reset(void);
extern uint32_t nat_configure(int32_t, int32_t, int32_t), nat_temp(int32_t, uint32_t), nat_door(uint32_t, uint32_t), nat_tick(uint32_t);

static void synth_reset(void) {
    /* wasm instantiation: globals back to their initializers (the object's .data), memory zeroed,
     * active data segments applied from the object's .wasm_data records ([off][len][bytes][pad to 4]). */
    for (uint32_t *s = _data_load, *d = _data_start; d < _data_end;) *d++ = *s++;
    for (uint32_t i = 0; i < LINMEM_BYTES; i++) linmem[i] = 0;
    for (uint8_t *p = __wasm_data_records_start; p + 8 <= __wasm_data_records_end;) {
        uint32_t off = p[0] | p[1] << 8 | p[2] << 16 | (uint32_t)p[3] << 24;
        uint32_t len = p[4] | p[5] << 8 | p[6] << 16 | (uint32_t)p[7] << 24;
        p += 8;
        for (uint32_t i = 0; i < len; i++) linmem[off + i] = p[i];
        p += (len + 3u) & ~3u;                 /* each record is padded to 4 bytes */
    }
}

enum { SYNTH = 0, NATIVE = 1, EMPTY = 2 };
#ifdef NATIVE_ONLY
#define ENGINES_LABEL "native"
#else
#define ENGINES_LABEL "synth,native"
#endif
static uint32_t hash;
static void mix(uint32_t r) { for (int i = 0; i < 4; i++) { hash ^= (r >> (8 * i)) & 0xffu; hash *= 16777619u; } }

/* The benchmark driver: identical to the emulation harness (run_rv.py) and the ARM lead's. */
static uint64_t bench(int eng, uint32_t event) {
    const uint32_t START = 21u * 3600u + 59u * 60u, base = 3000u;
    uint64_t total = 0;
    hash = 2166136261u;
    if (eng == SYNTH) synth_reset(); else nat_reset();
    pc_select(event);
    /* every engine is entered through the same trampoline, so engine=empty is the overhead of
     * the measurement itself (pc_reset return, trampoline, pc_read entry) for both */
    void *f_cfg = eng == SYNTH ? (void *)s_configure : eng == NATIVE ? (void *)nat_configure : (void *)empty_fn;
    void *f_temp = eng == SYNTH ? (void *)s_temp : eng == NATIVE ? (void *)nat_temp : (void *)empty_fn;
    void *f_door = eng == SYNTH ? (void *)s_door : (void *)nat_door;
    void *f_tick = eng == SYNTH ? (void *)s_tick : (void *)nat_tick;
    mix(synth_call(500, base + 300, 150, f_cfg));
    for (uint32_t i = 0; i < 1000u; i++) {
        uint32_t cc = base + ((i * 37u) % 900u) - 300u + (i % 97u == 0 ? 600u : 0u);
        uint32_t t = START + i * 5u, r;
        pc_reset(); r = synth_call(cc, t, 0, f_temp); total += pc_read();
        if (eng == EMPTY) continue;
        mix(r);
        if (i % 50u == 0) mix(synth_call((i / 50u) % 2u == 0, t, 0, f_door));
        mix(synth_call(t, 0, 0, f_tick));
    }
    return total;
}

static const char *const EVENT[11] = { "CYCLE", "INST", "LD_HAZARD", "JMP_HAZARD", "IDLE", "LOAD",
                                       "STORE", "JMP_UNCOND", "BRANCH", "BRANCH_TAKEN", "INST_COMP" };
static void kv(const char *k, uint32_t v) { putch(' '); puts_(k); putch('='); putu(v); }
int main(void) {
    wdt_off();
    puts_("\nINFO synth esp32c6 bench v3 engines=" ENGINES_LABEL " expect_checksum="); putx(EXPECT_HASH); puts_("\n");
    /* 1. Which mpcer bit counts what.  calib(1000) executes 2000 loop instructions, 1000
     * conditional branches (999 taken), no load and no store.  CALIBBIT prints every single-bit
     * count; the one CALIB line says whether the assumed bit order holds: INST in 2000..2016
     * (the loop plus the few call/return/CSR instructions around it), BRANCH = 1000,
     * BRANCH_TAKEN = 999, LOAD = 0, STORE = 0, JMP_UNCOND <= 8, CYCLE >= INST.
     * match=0 means cycles/insns below are NOT what their names say. */
    uint32_t cb[11];
    for (uint32_t b = 0; b < 11; b++) {
        pc_select(1u << b); pc_reset(); calib(1000); cb[b] = pc_read();
        puts_("CALIBBIT bit="); putu(b); puts_(" assumed="); puts_(EVENT[b]); kv("count", cb[b]); puts_("\n");
    }
    uint32_t match = cb[1] >= 2000u && cb[1] <= 2016u && cb[8] == 1000u && cb[9] == 999u
                  && cb[5] == 0u && cb[6] == 0u && cb[7] <= 8u && cb[0] >= cb[1];
    puts_("CALIB mpcer=cycle:0,inst:1,load:5,store:6,jmp:7,branch:8,taken:9");
    kv("cycle", cb[0]); kv("inst", cb[1]); kv("load", cb[5]); kv("store", cb[6]); kv("jmp", cb[7]);
    kv("branch", cb[8]); kv("taken", cb[9]);
    puts_(" expect=inst:2000..2016,branch:1000,taken:999,load:0,store:0,jmp:0..8,cycle:>=inst");
    kv("match", match); puts_("\n");
    /* 2. Measurement overhead (reset/read of the counter + trampoline around an empty callee),
     * totals over 1000 calls; subtract from the RESULT totals for per-call figures. */
    uint32_t oc = (uint32_t)bench(EMPTY, 1u << 0), oi = (uint32_t)bench(EMPTY, 1u << 1);
    puts_("OVERHEAD"); kv("cycles", oc); kv("insns", oi); puts_("\n");
    /* 3. One RESULT line per engine: totals over the 1000 measured `temp` calls of the boot
     * benchmark.  The HP core has ONE counter and no mcycle/minstret (TRM 1.5.1), so the
     * benchmark runs once with CYCLE selected and once with INST; ok=1 only if BOTH runs
     * returned the reference checksum over all 2021 call results. */
    for (int eng = FIRST_ENGINE; eng <= NATIVE; eng++) {
        uint32_t cyc = (uint32_t)bench(eng, 1u << 0); uint32_t h1 = hash;
        uint32_t ins = (uint32_t)bench(eng, 1u << 1); uint32_t h2 = hash;
        puts_(eng == SYNTH ? "RESULT name=monitors-temp-synth-" SYNTH_BOUNDS : "RESULT name=monitors-temp-native");
        kv("cycles", cyc); kv("insns", ins); kv("ok", h1 == EXPECT_HASH && h2 == EXPECT_HASH);
        puts_(" checksum="); putx(h1); puts_("\n");
    }
    /* 4. The other event classes, for the cycle-model fit (not judged). */
    for (int eng = FIRST_ENGINE; eng <= NATIVE; eng++)
        for (uint32_t b = 2; b < 11; b++) {
            if (b == 4) continue; /* IDLE */
            uint32_t tot = (uint32_t)bench(eng, 1u << b);
            puts_(eng == SYNTH ? "EVENT name=monitors-temp-synth-" SYNTH_BOUNDS : "EVENT name=monitors-temp-native");
            puts_(" event="); puts_(EVENT[b]); kv("total", tot); kv("ok", hash == EXPECT_HASH); puts_("\n");
        }
    puts_("DONE\n");
    for (;;) { __asm__ volatile("wfi"); }
}
