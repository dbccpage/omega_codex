"""CP4 replay using CP2's input-bound receipt, not the legacy envelope."""
import json
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from aleph_ir.distinctions import quotient_checker as checker
from aleph_ir.distinctions import quotient
from aleph_ir.distinctions.adapter import BUDGET, System


def fixture(flip_probe=False):
    states = ["a", "b", "c"]
    delta = {("a", "x"): "c", ("b", "x"): "c", ("c", "x"): "c",
             ("a", "y"): "a", ("b", "y"): "b", ("c", "y"): "c"}
    return System(states, ["x", "y"], delta, {"a": 0, "b": 0, "c": 1},
                  {"a": False, "b": flip_probe, "c": False}).spec()


def build_receipt(flip_probe=False):
    system = fixture(flip_probe)
    receipt = quotient.solve(system, BUDGET)
    checker.check_receipt(system, receipt)
    return receipt


def receipt_bytes(receipt):
    return checker.canon(receipt) + b"\n"


def verify_receipt(system, receipt):
    """Require independently supplied input; no self-authenticating claims."""
    try:
        checker.check_receipt(system, receipt)
    except checker.Reject as exc:
        return False, [str(exc)]
    return True, []


def inner(flip_probe):
    receipt = build_receipt(flip_probe)
    Path("receipt.json").write_bytes(receipt_bytes(receipt))
    return 0


def outer():
    """Clean-room replay: copy the aleph_ir package to a temp tree and run
    the inner receipt build there three times (once probe-flipped)."""
    pkg = Path(__file__).resolve().parents[1]
    env = dict(os.environ, PYTHONPATH=str(Path(__file__).resolve().parents[2]))
    with tempfile.TemporaryDirectory(prefix="cp4-clean-") as tmp:
        root = Path(tmp)
        shutil.copytree(pkg, root / "aleph_ir",
                        ignore=shutil.ignore_patterns("__pycache__"))
        env["PYTHONPATH"] = str(root)
        receipts = []
        for name, flip in (("first", False), ("second", False), ("flipped", True)):
            dest = root / name
            dest.mkdir()
            args = [sys.executable, "-m",
                    "aleph_ir.entrypoints.distinctions_replay", "--inner"]
            if flip:
                args.append("--flip-probe")
            subprocess.run(args, cwd=dest, check=True, env=env)
            receipts.append((dest / "receipt.json").read_bytes())
        if receipts[0] != receipts[1]:
            raise AssertionError("non-deterministic replay")
        original, flipped = (json.loads(receipts[i]) for i in (0, 2))
        if original["blocks"] != [["a", "b"], ["c"]] or flipped["blocks"] != [["a"], ["b"], ["c"]]:
            raise AssertionError("unexpected partition")
        ok, reasons = verify_receipt(fixture(), original)
        if not ok:
            raise AssertionError(reasons)
        ok, reasons = verify_receipt(fixture(True), original)
        if ok or not any("input_digest mismatch" in reason for reason in reasons):
            raise AssertionError("old receipt must reject on changed P")
        ok, reasons = verify_receipt(fixture(True), flipped)
        if not ok:
            raise AssertionError(reasons)
        print("CP2 receipt replay SHA-256:", hashlib.sha256(receipts[0]).hexdigest())
        print(json.dumps(original, sort_keys=True, indent=2))
        print("run: all checks passed; changed P rejected against external input")
    return 0


if __name__ == "__main__":
    from aleph_ir.infrastructure.memory_cap import run_capped

    if "--inner" in sys.argv:
        sys.exit(run_capped(lambda: inner("--flip-probe" in sys.argv)))
    sys.exit(run_capped(outer))
