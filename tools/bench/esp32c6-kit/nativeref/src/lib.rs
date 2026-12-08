#![no_std]
use core::mem::MaybeUninit;
use core::ptr::addr_of_mut;
use monitors_core::{DOOR_MAX_OPEN_S, Monitors};
static mut M: MaybeUninit<Monitors> = MaybeUninit::uninit();
fn m() -> &'static mut Monitors { unsafe { (*addr_of_mut!(M)).assume_init_mut() } }
#[unsafe(no_mangle)] pub extern "C" fn nat_reset() { unsafe { (*addr_of_mut!(M)).write(Monitors::new()); } }
#[unsafe(no_mangle)] pub extern "C" fn nat_configure(f: i32, o: i32, r: i32) -> u32 { m().configure(f, o, r, DOOR_MAX_OPEN_S) }
#[unsafe(no_mangle)] pub extern "C" fn nat_temp(cc: i32, t: u32) -> u32 { m().temp_reading(cc, t) }
#[unsafe(no_mangle)] pub extern "C" fn nat_door(open: u32, t: u32) -> u32 { m().door_event(open != 0, t) }
#[unsafe(no_mangle)] pub extern "C" fn nat_tick(t: u32) -> u32 { m().tick(t) }
#[panic_handler] fn panic(_: &core::panic::PanicInfo) -> ! { loop {} }
