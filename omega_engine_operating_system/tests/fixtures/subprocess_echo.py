"""Minimal isolated JSON executor used only by the OEWAS adapter tests."""

import base64
import json
import sys


def main() -> int:
    request = json.loads(sys.stdin.buffer.read().decode("utf-8"))
    payload = base64.b64decode(request["inputs"][0], validate=True)
    response = {
        "payload_b64": base64.b64encode(payload.upper()).decode("ascii"),
        "content_type": "application/octet-stream",
        "diagnostics": ["isolated-test-executor"],
    }
    sys.stdout.write(json.dumps(response, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
