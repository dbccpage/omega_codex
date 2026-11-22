"""End-to-end stream and budget tests through an offline HTTP response fixture."""

import contextlib
import io
import json
import unittest
from unittest.mock import patch

from . import providers
from . import test_runner as fixtures
from .packet import encode
from .runner import finish, make_request
from .state import begin, open_db, record
from .stream_journal import bound_sender


class WireTests(unittest.TestCase):
    setUp = fixtures.CampaignTests.setUp

    def test_stream_id_survives_eof_and_terminal_receipt_has_exact_stream(self):
        route = providers.ROUTES["fugu"]
        wire, contract = make_request(
            route, "05-A", {}, [], [], "propose", 200, "campaign"
        )
        self.assertTrue(json.loads(wire)["stream"])

        def frame(kind, obj):
            return (
                b"event: "
                + kind.encode()
                + b"\ndata: "
                + encode({"type": kind, "response": obj})
                + b"\n\n"
            )

        for terminal in (False, True):
            raw = frame("response.created", {"id": "resp_test"})
            if terminal:
                raw += frame("response.completed", fixtures.candidate(route))
            reply = io.BytesIO(raw)
            reply.status = 200
            reply.headers = {"Content-Type": "text/event-stream"}
            n = begin(self.db, "05-A", "propose", route, wire, contract, 12000, 50000)
            send = bound_sender(self.db, n, providers.transport)
            with patch("grade5_campaign.providers.build_opener") as opener:
                opener.return_value.open.return_value = reply
                if terminal:
                    finish(
                        self.db, n, *send(route, "fake", "POST", "/v1/responses", wire)
                    )
                else:
                    with self.assertRaises(OSError):
                        send(route, "fake", "POST", "/v1/responses", wire)
                    record(self.db, n, "AMBIGUOUS", reason="stream EOF")
            row = self.db.execute("SELECT * FROM attempts WHERE n=?", (n,)).fetchone()
            self.assertEqual(row["provider_id"], "resp_test")
            self.assertEqual(row["state"], "CANDIDATE" if terminal else "AMBIGUOUS")
            self.assertEqual(
                b"".join(
                    c[0]
                    for c in self.db.execute(
                        "select data from stream_chunks where attempt=? order by seq",
                        (n,),
                    )
                ),
                raw,
            )

    def test_cache_ttls_and_legacy_repricing(self):
        route = providers.ROUTES["astra"]
        usage = {
            "input_tokens": 3572,
            "output_tokens": 7000,
            "input_tokens_details": {
                "cached_tokens": 0,
                "cache_write_tokens": 3462,
                "cache_write_tokens_details": {
                    "ttl_30m_tokens": 3462,
                    "ttl_12h_tokens": 0,
                },
            },
        }
        self.assertEqual(providers.measured_micro_usd(route, usage), 315500)
        other = {
            "input_tokens": 100,
            "output_tokens": 0,
            "input_tokens_details": {
                "cached_tokens": 20,
                "cache_write_tokens": 70,
                "cache_write_tokens_details": {
                    "ttl_30m_tokens": 30,
                    "ttl_12h_tokens": 40,
                },
            },
        }
        self.assertEqual(providers.measured_micro_usd(route, other), 1188)
        self.assertEqual(
            providers.measured_micro_usd(providers.ROUTES["sol"], other), 297
        )
        wire, contract = make_request(
            route, "05-A", {}, [], [], "propose", 7000, "campaign"
        )
        n = begin(self.db, "05-A", "propose", route, wire, contract, 300000, 500000)
        record(self.db, n, "NEEDS_INSPECTION", encode({"usage": usage}), 200, 308576)
        with contextlib.closing(open_db(self.root / "test.sqlite", "sha")) as db:
            row = db.execute("select * from attempts where n=?", (n,)).fetchone()
            self.assertEqual(row["charge"], 315500)
            self.assertGreaterEqual(
                row["reserve"], providers.reserve_micro_usd(route, wire, 7000)
            )
