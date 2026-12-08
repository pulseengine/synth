/* ESP32-C6, 4 MB flash, direct boot: the image is written at flash offset 0 and the ROM maps it
 * at 0x42000000 (external-memory window 0x4200_0000..0x42FF_FFFF, TRM Table 5.3-1) through the
 * 32 KB cache.  HP SRAM is 0x4080_0000..0x4087_FFFF; the top is left to the ROM (its stack and
 * data: SOC_ROM_STACK_START 0x4087e610 in ESP-IDF soc.h). */
MEMORY {
  FLASH (rx)  : ORIGIN = 0x42000000, LENGTH = 4M
  RAM   (rwx) : ORIGIN = 0x40800000, LENGTH = 384K
}
ENTRY(_start)
SECTIONS {
  .text : {
    KEEP(*(.entry))
    *(.text .text.*)
    *(.rodata .rodata.* .srodata .srodata.*)
    . = ALIGN(4);
    __wasm_data_records_start = .;
    KEEP(*(.wasm_data*))
    __wasm_data_records_end = .;
    . = ALIGN(4);
  } > FLASH
  .data : {
    _data_start = .;
    __global_pointer$ = . + 0x800;
    *(.sdata .sdata.* .data .data.*)
    . = ALIGN(4);
    _data_end = .;
  } > RAM AT> FLASH
  _data_load = LOADADDR(.data);
  .bss (NOLOAD) : {
    _bss_start = .;
    *(.sbss .sbss.* .bss .bss.* COMMON)
    . = ALIGN(4);
    _bss_end = .;
  } > RAM
  _stack_top = ORIGIN(RAM) + LENGTH(RAM);
  /DISCARD/ : { *(.eh_frame*) *(.riscv.attributes) *(.comment) }
}
