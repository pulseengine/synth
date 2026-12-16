@ Boot shims for the `synth verify-embedder` R10-floor leg
@ (crates/synth-cli/src/verify_embedder.rs, tests/verify_embedder_r10_floor.rs).
@ Each symbol establishes R10, memory 0's size in bytes, a different way.
@
@   arm-none-eabi-as -o embedder_r10_floor_shims.o embedder_r10_floor_shims.s
@
@ embedder_r10_floor_shims.elf beside this file is that command's output
@ (GNU as 2.41; named .elf because the repository ignores *.o), and the two
@ .txt files are `arm-none-eabi-objdump -d` and
@ `llvm-objdump -d --triple=thumbv7em-none-eabi` of it.
	.syntax unified
	.cpu cortex-m4
	.thumb
	.text

	@ R10 = 65536, a modified immediate.
	.global boot_ok
	.thumb_func
boot_ok:
	movw	r11, #0
	movt	r11, #0x2001
	mov.w	r10, #65536
	ldr	r0, =0x20000000
	mov	r9, r0
	bl	run
	b	.
	.ltorg

	@ R10 = 0x8000 through a movw/movt pair: half a page.
	.global boot_small
	.thumb_func
boot_small:
	movw	r10, #0x8000
	movt	r10, #0
	ldr	r11, =0x20010000
	bl	run
	bx	lr
	.ltorg

	@ R10 = 200000 from a literal pool word, through r0.
	.global boot_lit
	.thumb_func
boot_lit:
	ldr	r0, =200000
	mov	r10, r0
	ldr	r0, =0x20010000
	mov	r11, r0
	bl	run
	bx	lr
	.ltorg

	@ R10 loaded from a RAM variable: not a link-time constant.
	.global boot_runtime
	.thumb_func
boot_runtime:
	ldr	r0, =mem_size_var
	ldr	r0, [r0]
	mov	r10, r0
	bx	lr
	.ltorg

	@ R10 = 65536 on one path and 16 on the other.
	.global boot_branchy
	.thumb_func
boot_branchy:
	movs	r0, #1
	lsls	r0, r0, #16
	cbz	r1, 1f
	movs	r0, #16
1:	mov	r10, r0
	bx	lr

	@ R10 = 65536, then lowered to 256 after the first call.
	.global boot_two
	.thumb_func
boot_two:
	mov.w	r10, #65536
	bl	run
	movw	r10, #256
	bl	run
	bx	lr

	@ The ARMv6-M way: R10 = 1 << 17 built in a low register.
	.global boot_shift
	.thumb_func
boot_shift:
	movs	r0, #1
	lsls	r0, r0, #17
	mov	r10, r0
	bx	lr

	.global run
	.thumb_func
run:
	bx	lr

	.data
mem_size_var:
	.word	65536
