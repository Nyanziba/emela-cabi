#!/usr/bin/env python3
"""End-to-end verification harness for github.com/Nyanziba/emela-cabi.

Stages:
  1. bridge.py SHA-256 source-to-Lean binding & literal guard check
  2. Lean 4.37.1 proofs: lake build, leanchecker CabiProof, Audit.lean, Cases.lean
  3. emela fmt --check & emela check across root, examples/emit_gpu, examples/host_egl, verification/runner
  4. emela test across js, native, wasm, and asm (per-module filters)
  5. Differential oracle: 1,243 Lean Cases.lean lines == verification/runner on js, native, wasm, asm
  6. Cross-target GPU probe bit-identity: examples/emit_gpu js == native == wasm == asm (all 5 probes)
  7. (--mutations) 10 deliberate ABI/ISA/linker/EGL bugs injected into temp copy; every mutant must fail
"""

import argparse
import hashlib
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
VERIF = ROOT / "verification"
RUNNER = VERIF / "runner"
EMIT_GPU = ROOT / "examples" / "emit_gpu"
HOST_EGL = ROOT / "examples" / "host_egl"

TEST_MODULES = [
    "LayoutTest",
    "CallconvTest",
    "AsmTest",
    "LinkerTest",
    "EglTest",
    "AdversarialFailureModesTest",
    "LeanOracleTest",
]

GPU_PROBES = [
    "linux-x64-egl",
    "linux-x64-hip",
    "macos-arm64-cgl",
    "macos-x64-cgl",
    "windows-x64-cuda",
]

TARGETS = ["js", "native", "wasm", "asm"]

MUTATIONS = [
    (
        "align_up_overflow_guard_removed",
        "src/layout.emel",
        "if n > MAX_INT - pad_max { fail SizeOverflow(lhs: n, rhs: align) }",
        "if False { fail SizeOverflow(lhs: n, rhs: align) }",
    ),
    (
        "win64_by_value_allows_12_bytes",
        "src/layout.emel",
        "size == 1 || size == 2 || size == 4 || size == 8",
        "size == 1 || size == 2 || size == 4 || size == 8 || size == 12",
    ),
    (
        "win64_shadow_space_zeroed",
        "src/target.emel",
        "shadow_space: 32",
        "shadow_space: 0",
    ),
    (
        "darwin_arm64_vararg_in_reg_allowed",
        "src/callconv.emel",
        "if darwin_vararg_in_reg {",
        "if False {",
    ),
    (
        "sysv_vararg_al_unchecked",
        "src/callconv.emel",
        "if al_passed != expected_al || al_passed < 0 || al_passed > 8 {",
        "if False {",
    ),
    (
        "chained_fixup_page_reset_removed",
        "src/linker.emel",
        "if index + 1 >= total || (index + 1) % slots_per_page == 0 { 0 } else { 2 }",
        "if index + 1 >= total { 0 } else { 2 }",
    ),
    (
        "segments_disjoint_strict_lt",
        "src/linker.emel",
        "a_off + a_size <= b_off || b_off + b_size <= a_off",
        "a_off + a_size < b_off || b_off + b_size < a_off",
    ),
    (
        "a64_sp_collides_with_xzr",
        "src/asm.emel",
        "Int.bit_or(u32(0x9100, 0x03E0), rd)",
        "Int.bit_or(u32(0xAA1F, 0x03E0), rd)",
    ),
    (
        "egl_missing_none_guard_removed",
        "src/egl.emel",
        '[] -> fail EglError(\n      "EGL_MISSING_NONE",\n      "#{kind} attribute list must end with EGL_NONE (0x3038)",\n    )',
        "[] -> ()",
    ),
    (
        "check_rpath_satisfied_disabled",
        "src/linker.emel",
        "if needs && List.is_empty(rpaths) {",
        "if False {",
    ),
]


def find_emela() -> str:
    env = os.environ.get("EMELA")
    if env:
        return env
    found = shutil.which("emela")
    if found:
        return found
    for fallback in (
        "/Users/nyanziba/work/emela-target-asm/target/debug/emela",
        "/Users/nyanziba/work/emela-asm-m2/target/debug/emela",
    ):
        if pathlib.Path(fallback).exists():
            return fallback
    raise SystemExit("emela compiler not found (set EMELA env var or add emela to PATH)")


def run(cmd: list[str], cwd: pathlib.Path, capture: bool = False) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=cwd, text=True, capture_output=capture, check=True)


def stage_bridge() -> None:
    print("== Stage 1: bridge.py SHA-256 & guard check ==")
    run([sys.executable, str(ROOT / "tools" / "bridge.py")], cwd=ROOT)
    print("PASS bridge.py")


def stage_lean() -> str:
    print("== Stage 2: Lean 4 formal verification ==")
    run(["lake", "build"], cwd=VERIF)
    run(["lake", "env", "leanchecker", "CabiProof"], cwd=VERIF)
    audit = run(["lake", "env", "lean", "-DwarningAsError=true", "Audit.lean"], cwd=VERIF, capture=True)
    lines = [l for l in audit.stdout.splitlines() if l.strip()]
    print(f"PASS Lean Audit ({lines[-1] if lines else 'ok'})")
    cases = run(["lake", "env", "lean", "--run", "Cases.lean"], cwd=VERIF, capture=True).stdout
    count = len([l for l in cases.splitlines() if l])
    print(f"PASS Cases.lean ({count} cases)")
    return cases


def stage_fmt_and_check(emela: str) -> None:
    print("== Stage 3: emela fmt --check & emela check ==")
    for pkg in [ROOT, EMIT_GPU, HOST_EGL, RUNNER]:
        run([emela, "fmt", "--check"], cwd=pkg)
        run([emela, "check"], cwd=pkg)
        print(f"PASS fmt+check {pkg.relative_to(ROOT) if pkg != ROOT else '.'}")


def stage_tests(emela: str) -> None:
    print("== Stage 4: emela test across js, native, wasm, asm ==")
    for t in ["js", "native", "wasm"]:
        run([emela, "test", "--target", t], cwd=ROOT)
        print(f"PASS emela test --target {t}")
    # Run asm per module (combined test binary exceeds single B19 +/-1 MiB branch range in prototype asm backend).
    for mod in TEST_MODULES:
        run([emela, "test", "--target", "asm", ".", mod], cwd=ROOT)
    print(f"PASS emela test --target asm ({len(TEST_MODULES)}/{len(TEST_MODULES)} modules)")


def stage_differential(emela: str, lean_cases: str) -> None:
    print("== Stage 5: Differential oracle (Lean Cases.lean vs 4 targets) ==")
    expected = lean_cases.splitlines()
    for t in TARGETS:
        got = run([emela, "run", "--target", t], cwd=RUNNER, capture=True).stdout.splitlines()
        if got != expected:
            for i, (e, g) in enumerate(zip(expected, got), 1):
                if e != g:
                    raise SystemExit(f"DIFF on {t} line {i}: lean={e!r} emela={g!r}")
            raise SystemExit(f"LENGTH MISMATCH on {t}: lean={len(expected)} emela={len(got)}")
        print(f"PASS differential {t} ({len(got)}/{len(expected)}, 0 diff)")


def run_built_emit_gpu(emela: str, target: str, probe: str) -> bytes:
    if target == "js":
        cmd = ["node", str(EMIT_GPU / "target/emela/js/main.mjs"), probe]
    elif target == "native":
        cmd = [str(EMIT_GPU / "target/emela/native/main"), probe]
    elif target == "wasm":
        cmd = [
            "wasmtime",
            "run",
            "-S",
            "p3=y",
            "--dir",
            str(EMIT_GPU),
            str(EMIT_GPU / "target/emela/wasm/main.wasm"),
            probe,
        ]
    else:
        cmd = [str(EMIT_GPU / "target/emela/asm/main"), probe]
    res = subprocess.run(cmd, cwd=EMIT_GPU, text=True, capture_output=True, check=True)
    return bytes.fromhex(res.stdout.strip())


def stage_gpu_bit_identity(emela: str) -> None:
    print("== Stage 6: examples/emit_gpu cross-target bit-identity ==")
    for t in TARGETS:
        run([emela, "build", "--target", t], cwd=EMIT_GPU)
    for probe in GPU_PROBES:
        digests = {}
        for t in TARGETS:
            raw = run_built_emit_gpu(emela, t, probe)
            digests[t] = (hashlib.sha256(raw).hexdigest(), len(raw))
        uniq = set(digests.values())
        if len(uniq) != 1:
            raise SystemExit(f"BIT-IDENTITY MISMATCH for {probe}: {digests}")
        sha, sz = next(iter(uniq))
        print(f"PASS bit-identical {probe}: {sz} B sha256={sha[:16]}... (js==native==wasm==asm)")


def stage_mutations(emela: str) -> None:
    print(f"== Stage 7: Mutation testing ({len(MUTATIONS)} deliberate bugs) ==")
    caught = 0
    for name, rel_path, old, new in MUTATIONS:
        with tempfile.TemporaryDirectory(prefix="emela_cabi_mut_") as tmp:
            dst = pathlib.Path(tmp) / "repo"
            shutil.copytree(
                ROOT,
                dst,
                ignore=shutil.ignore_patterns("target", ".lake", ".git", "__pycache__"),
            )
            target_file = dst / rel_path
            src_text = target_file.read_text(encoding="utf-8")
            if old not in src_text:
                raise SystemExit(f"Mutation anchor not found for {name} in {rel_path}: {old!r}")
            target_file.write_text(src_text.replace(old, new, 1), encoding="utf-8")

            detectors = []
            # Check 1: bridge.py catches hash/guard tampering on bridged files.
            b = subprocess.run([sys.executable, str(dst / "tools" / "bridge.py")], cwd=dst, capture_output=True)
            if b.returncode != 0:
                detectors.append("bridge")

            # Check 2: emela test --target js catches behavioral regression.
            t = subprocess.run([emela, "test", "--target", "js"], cwd=dst, capture_output=True)
            if t.returncode != 0:
                detectors.append("test:js")

            if "test:js" not in detectors:
                raise SystemExit(
                    f"MUTANT SURVIVED BEHAVIORAL TESTS: {name} (detectors={detectors})"
                )
            caught += 1
            print(f"KILLED {name} via {', '.join(detectors)}")
    print(f"PASS mutations ({caught}/{len(MUTATIONS)} killed)")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutations", action="store_true", help="run 10-mutant mutation suite")
    args = parser.parse_args()
    emela = find_emela()
    stage_bridge()
    lean_cases = stage_lean()
    stage_fmt_and_check(emela)
    stage_tests(emela)
    stage_differential(emela, lean_cases)
    stage_gpu_bit_identity(emela)
    if args.mutations:
        stage_mutations(emela)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
