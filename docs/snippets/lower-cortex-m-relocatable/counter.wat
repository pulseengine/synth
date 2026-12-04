(module
  (memory (export "memory") 1)
  (data (i32.const 16) "\2a\00\00\00")
  (global $ticks (mut i32) (i32.const 100))
  (func (export "tick") (result i32)
    (global.set $ticks (i32.add (global.get $ticks) (i32.load (i32.const 16))))
    (global.get $ticks)))
