import { execFileSync } from "node:child_process";
import { chmodSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

/**
 * Executes a hex-encoded standalone GPU probe binary emitted by pure-Emela `Cabi.Egl`.
 */
export function runEmittedProbe(hex) {
  const dir = mkdtempSync(join(tmpdir(), "emela_host_egl_"));
  const binPath = join(dir, "probe");
  try {
    writeFileSync(binPath, Buffer.from(hex, "hex"));
    chmodSync(binPath, 0o755);
    const out = execFileSync(binPath, [], { encoding: "buffer" });
    const nl = out.indexOf(0x0a);
    const renderer = out.subarray(0, nl).toString("utf8").trim();
    const px = out.subarray(nl + 1, nl + 5);
    return `${renderer} rgba=${px[0]},${px[1]},${px[2]},${px[3]}`;
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}
