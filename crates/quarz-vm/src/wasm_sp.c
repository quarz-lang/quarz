/* The shadow stack pointer of a wasm module, for coro.rs's Asyncify back
 * end: a task runs on an area of its own. Rust's asm! is unstable on
 * wasm32 (asm_experimental_arch). Built for wasm targets only. */
#include <stdint.h>

__asm__(".globaltype __stack_pointer, i32");

uintptr_t quarz_sp_get(void) {
  uintptr_t sp;
  __asm__ volatile("global.get __stack_pointer\n local.set %0" : "=r"(sp));
  return sp;
}

void quarz_sp_set(uintptr_t sp) {
  __asm__ volatile("local.get %0\n global.set __stack_pointer" : : "r"(sp));
}
