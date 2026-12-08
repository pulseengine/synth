/* ESP32-C6 direct-boot entry + trampolines.  TRM 9.2.2: the first two words of the image
 * written to flash offset 0 must be 0xaedb041d; the ROM then enables cache/MMU and jumps into
 * flash.  Entry at image offset 8 is BY ANALOGY with Espressif's esp32c3-direct-boot-example
 * ("jumps to Flash address + 8"); the C6 TRM does not state the entry address. */
    .section .entry, "ax"
    .option norvc
    .word 0xaedb041d
    .word 0xaedb041d
    .globl _start
_start:
    .option push
    .option norelax
    la   gp, __global_pointer$
    la   sp, _stack_top
    .option pop
    csrw mie, zero
    la   t0, _trap
    csrw mtvec, t0
    call data_init            /* .data from flash, .bss zero */
    call main
1:  j 1b

    .section .text.tramp, "ax"
    .option rvc
/* u32 synth_call(a0, a1, a2, fn): synth RV32 contract = s11 holds the linear-memory base. */
    .globl synth_call
synth_call:
    addi sp, sp, -16
    sw   ra, 12(sp)
    sw   s11, 8(sp)
    la   s11, linmem
    jalr a3
    lw   ra, 12(sp)
    lw   s11, 8(sp)
    addi sp, sp, 16
    ret
    .globl empty_fn
empty_fn:
    ret

/* ESP32-C6 HP-core performance counter (TRM 1.5.1, custom CSRs; the HP core has no mcycle):
 * mpcer 0x7E0 event select, mpcmr 0x7E1 mode (bit0 COUNT_EN, bit1 COUNT_SAT), mpccr 0x7E2 count */
    .globl pc_select
pc_select:                    /* a0 = event mask */
    csrw 0x7E0, a0
    li   t0, 1                /* count enabled, wrap instead of saturate */
    csrw 0x7E1, t0
    ret
    .globl pc_reset
pc_reset:
    csrw 0x7E2, zero
    ret
    .globl pc_read
pc_read:
    csrr a0, 0x7E2
    ret

/* calib(n): n iterations of {addi; bnez}: 2n instructions, n branches, n-1 taken, 0 loads.
 * Identifies which mpcer bit is which event on real hardware. */
    .globl calib
    .option norvc
calib:
1:  addi a0, a0, -1
    bnez a0, 1b
    ret

    .balign 4
_trap:
    csrr a0, mcause
    csrr a1, mepc
    csrr a2, mtval
    call trap_report
2:  j 2b
