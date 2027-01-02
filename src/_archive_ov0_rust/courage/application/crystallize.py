"""Autopoietic crystallization: compost → trace → motifs → Lean → Rust → Tower.

Steps:
  1. Convert .compost/*.json → unified_oe_trace.jsonl (compost_to_trace)
  2. Run the Crystallizer (dry-run by default, --execute for real)
"""

import subprocess
import sys
from pathlib import Path

from courage.config import Paths


def run(root: Path, flags: list[str]) -> None:
    """Run the crystallization pipeline."""
    paths = Paths(root)
    kernel_dir = paths.kernel
    execute = "--execute" in flags

    # Find the Rust binaries
    compost_bin = None
    crystal_bin = None
    for td in paths.target_dirs:
        if (td / "compost_to_trace").exists():
            compost_bin = td / "compost_to_trace"
        if (td / "crystallize").exists():
            crystal_bin = td / "crystallize"

    if not compost_bin or not crystal_bin:
        print("  Building Rust crystallizer binaries...")
        build_result = subprocess.run(
            ["cargo", "build", "--bin", "compost_to_trace", "--bin", "crystallize"],
            cwd=str(kernel_dir / "omega_core"),
            capture_output=True, text=True)
        if build_result.returncode != 0:
            print(f"  Build failed:\n{build_result.stderr[:500]}")
            return
        for td in paths.target_dirs:
            if (td / "compost_to_trace").exists():
                compost_bin = td / "compost_to_trace"
            if (td / "crystallize").exists():
                crystal_bin = td / "crystallize"

    if not compost_bin or not crystal_bin:
        print("  Error: Could not find crystallizer binaries after build.")
        return

    # Step 1: Convert compost → trace JSONL
    compost_dir = kernel_dir / ".compost"
    trace_file = paths.trace_file

    print("═══ OMEGA ENGINE CRYSTALLIZER ═══\n")
    print("Step 1: Converting compost → trace JSONL...")
    result = subprocess.run(
        [str(compost_bin), "--compost-dir", str(compost_dir), "--output", str(trace_file)],
        cwd=str(kernel_dir), capture_output=True, text=True)
    print(f"  {result.stdout.strip()}")
    if result.returncode != 0:
        print(f"  Error: {result.stderr[:300]}")
        return

    # Step 2: Run crystallizer
    config_path = paths.omega_config_yaml
    mode = "FULL CYCLE" if execute else "DRY RUN"
    print(f"\nStep 2: Running crystallizer ({mode})...")

    cmd = [str(crystal_bin), "--config", str(config_path), "--project-root", str(kernel_dir)]
    if not execute:
        cmd.append("--dry-run")

    result = subprocess.run(cmd, cwd=str(kernel_dir), capture_output=True, text=True)
    print(result.stdout)
    if result.stderr:
        print(result.stderr[:500])

    if execute:
        print("\n  ⚡ Crystallization complete. Run `cargo check` to verify tower integrity.")
    else:
        print("  Run with --execute to actually forge new lambdas.")
