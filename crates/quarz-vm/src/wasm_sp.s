# The shadow stack pointer of a wasm module, for coro.rs's wasm back
# ends (Asyncify, and JSPI for `--js`): a task runs on an area of its own
# (#1679). In assembly rather than
# C or Rust: Rust's asm! is unstable on wasm32 (asm_experimental_arch),
# and a C function at -O0 has a frame of its own, whose epilogue would
# write __stack_pointer back after the set.
	.globaltype __stack_pointer, i32

	.text
	.globl quarz_sp_get
	.type quarz_sp_get,@function
quarz_sp_get:
	.functype quarz_sp_get () -> (i32)
	global.get __stack_pointer
	end_function

	.globl quarz_sp_set
	.type quarz_sp_set,@function
quarz_sp_set:
	.functype quarz_sp_set (i32) -> ()
	local.get 0
	global.set __stack_pointer
	end_function
