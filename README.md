# emela-cabi

**Formally verified pure-Emela C ABI safety, checked AArch64/x86_64 assembler, cross-OS dynamic linker, and EGL/GPU bindings.**

`src/` は 100% 純 Emela（`@external` ゼロ・事前ダンプ hex ゼロ）で実装されており、`js` / `native` / `wasm` / `asm` の全 4 ターゲットで同一の結果・ビット同一の実行可能バイナリを生成します。

## Modules

| Module | Role |
|---|---|
| `Cabi.Target` | 5 targets (`MacOsArm64`, `MacOsX64`, `LinuxX64`, `LinuxAarch64`, `WindowsX64`), LP64 vs LLP64 (`c_long_size`), Win64 32B shadow space, red zones, `XMM6..15`, `x18`, Darwin sub-word stack packing |
| `Cabi.Digest` | Pure-Emela SHA-256 (FIPS 180-4) via `Std.Bytes` |
| `Cabi.Layout` | Overflow-safe `is_power_of_two`, `checked_add_nn`, `align_up`, `layout_struct`, `layout_union`, `field_offset`, AAPCS64 HFA, SysV eightbyte, Win64 power-of-two by-value classifiers |
| `Cabi.Callconv` | `plan_call` (hidden `sret` on `x8`/`rdi`/`rcx`, Win64 dual-slot FP varargs + stack `>= 32`, Darwin arm64 stack varargs + sub-word stack packing, SysV `al`) and 14 `check_*` ABI violation guards |
| `Cabi.Asm` | Checked AArch64 (`Gp(0..=30)` separated from `Sp`/`Xzr`, `a64_cmp32_reg`, checked `ADRP`, `LDR64`/`STR64`, 16B `SP`) and x86_64 (`x64_check_frame_align`, `x64_mov_al_imm8`, `movd`/`movq`, `call_iat`, SIB guards) 2-pass assembler |
| `Cabi.Linker` | Dynamic Mach-O 64 (arm64 + x64, `LC_DYLD_CHAINED_FIXUPS`, `LC_RPATH`, SHA-256 `LC_CODE_SIGNATURE`), ELF64 (`EM_X86_64` + `EM_AARCH64`, `PT_DYNAMIC`, `.rela.dyn`), PE32+ (multi-DLL IDT/ILT/IAT/Hint-Name/`.reloc`), plus round-trip invariant verifiers |
| `Cabi.Egl` | Vulkan/Metal/vector struct layouts, EGL attribute validators (`EGL_NONE`, odd list, `EGL_NONE_AS_VALUE`, 8B `EGLAttrib`), and 5 pure-Emela standalone GPU executable emitters |

## Guarded Failure Modes (35+)

- **Layout & Data Width**: non-power-of-two align, negative offset, 32-bit `align_up` wraparound overflow, empty struct/union, zero-length array, duplicate field, LP64 vs LLP64 `long` mismatch, Win64 non-power-of-two aggregate by-value passing, `float` vs `double` mismatch
- **Calling Conventions**: 16B stack misalignment, Win64 `< 32B` shadow space, Win64 unmirrored FP varargs, Darwin arm64 varargs in registers, Darwin vs Linux arm64 sub-word stack packing, SysV variadic `al` out of sync / `> 8`, missing hidden `sret`, callee-saved & `x18` clobber, non-leaf red-zone misuse, narrow-int promotion bugs, embedded-NUL C strings, unpinned async GPU buffers, `longjmp` across active release, unflushed stdio before raw fd write, signed 32-bit literal split into 64-bit immediate
- **Assembler Encoding**: AArch64 `SP` vs `XZR` confusion (encoding 31), unaligned `SUB/ADD SP`, unscaled `LDR64`/`STR64`, out-of-range `ADRP` signed 21-bit delta / `CMP` imm12, x86_64 frame alignment violation, bad SIB index/scale
- **Dynamic Linkers**: empty/NUL symbol or dylib names, missing `LC_RPATH` for `@rpath/`, out-of-range Mach-O ordinal, `LC_DYLD_CHAINED_FIXUPS` missing page-boundary reset (infinite dyld loop), overlapping segments (`<=` vs `<`), missing `LC_CODE_SIGNATURE` or bad `code_limit`, misaligned ELF `PT_LOAD` (`p_offset % p_align != p_vaddr % p_align`), truncated/unordered PE32+ sections or duplicate DLLs
- **EGL / Graphics**: missing `EGL_NONE` terminator, odd-length attribute list, `EGL_NONE` swallowed as a value, wrong `EGLAttrib` element width (must be 8 bytes)

## Verification

```sh
./check --mutations
```

- **Bridge Binding (`tools/bridge.py`)**: SHA-256 locks `src/{layout,callconv,asm,linker}.emel` to `verification/CabiProof/Extracted.lean` and enforces literal guard presence.
- **Lean 4.37.1 (`verification/`)**: `lake build` (17 jobs, zero warnings, zero `sorry`), `lake env leanchecker CabiProof`, and `Audit.lean` (**32 top-level theorems / 182 total audited declarations**, only standard axioms `propext`, `Quot.sound`, `Classical.choice`).
- **Differential Oracle**: `Cases.lean` (1,243 lines) matches `verification/runner` **0 diff** across `js`, `native`, `wasm`, and `asm`.
- **Unit & Adversarial Tests**: 19 `@test` functions across 6 files pass on `js`, `native`, `wasm`, and `asm` (per-module filter on prototype `asm` backend).
- **Cross-Target Binary Bit-Identity**: `examples/emit_gpu` produces bit-identical GPU binaries across `js == native == wasm == asm` for all 5 targets.
- **Mutation Testing**: 10 deliberate ABI/ISA/linker/EGL bugs injected into a temp copy; 10/10 killed.

## Live Real-Hardware GPU Results

All 5 executables emitted directly by pure-Emela `examples/emit_gpu` (`js == native == wasm == asm`):

| Target | Size | SHA-256 | Hardware / OS | Result |
|---|---:|---|---|---|
| `macos-arm64-cgl` | 34,400 B | `83c4e4192fc0fa5b…` | Apple M4 (macOS arm64) | `codesign` OK, `Apple M4`, `px=[51, 102, 204, 255]` |
| `macos-x64-cgl` | 13,744 B | `84114a97036546ad…` | Apple M4 via Rosetta 2 (macOS x86_64) | `codesign` OK, `Apple M4`, `px=[51, 102, 204, 255]` |
| `linux-x64-egl` | 8,520 B | `2cd86778df34a565…` | Intel Iris Xe GT2 (`fujitsu-runner`) | `Mesa Intel(R) Iris(R) Xe Graphics (TGL GT2)`, `px=[51, 102, 204, 255]` |
| `linux-x64-egl` | 8,520 B | `2cd86778df34a565…` | AMD Radeon RX Vega 6 (`nyanziba-thinkcenture`) | `AMD Radeon Graphics (radeonsi, renoir, ACO, DRM 3.64, 7.0.0-44-generic)`, `px=[51, 102, 204, 255]` |
| `linux-x64-hip` | 8,456 B | `2e0750f74c2402e3…` | AMD Radeon RX Vega 6 (`libamdhip64.so.5`) | `hip_ver=50731921 count=1 device=AMD Radeon Graphics`, 64/64 u32 memcpy exact (`i * 3 + 7`) |
| `windows-x64-cuda` | 4,096 B | `4dcc4ffb55cdff3c…` | NVIDIA GeForce RTX 4090 Laptop GPU (`desktop-windows-rtx4090`) | inline PTX 7.0 `mul3_add7`, 64/64 u32 exact (`(i + 10) * 3 + 7`) |

Additionally verified real AMD Vulkan RADV on `nyanziba-thinkcenture`: `AMD Radeon Graphics (RADV RENOIR)` (`vendor=0x1002 device=0x1636 type=1`).

## Examples

- `examples/emit_gpu`: pure-Emela CLI emitting all 5 GPU binaries in hex across `js` / `native` / `wasm` / `asm`.
- `examples/host_egl`: dual `@external(c, ...)` (C11 `dlopen` OpenGL.framework CGL) + `@external(js, ...)` (Node.js executing the emitted Mach-O arm64 binary).
