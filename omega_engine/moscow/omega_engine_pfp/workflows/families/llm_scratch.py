from __future__ import annotations

import json
from collections.abc import Sequence
from dataclasses import dataclass
from typing import Any

from .fidelity import sha256_hex
from .llm_common import _canonical_json_bytes, _require_exact_int

# ============================================================================
# SEAM 3: Host-Controlled Scratchpad (U12 Ledger + AM-4 Detector + Treg Breaker)
# ============================================================================


@dataclass(frozen=True)
class ScratchTurnRecordV1:
    """One turn in a Symbol Game coboundary-repair session (matching Rust ``TurnRecord``)."""

    turn: int
    host_state_digest: str
    canonical_move_digest: str
    move_kind: str  # 'ASSERT', 'CUT', 'VERIFY'
    target_variable: str | None = None
    outcome: str = 'IdempotentStationary'  # 'IdempotentStationary', 'AdmittedDescent', 'Refused'
    phi1_after: int = 0
    prompt_tokens_estimated: int = 0


@dataclass(frozen=True)
class AttractorReportV1:
    """Exact AM-4 stationary attractor report matching Rust ``scratch_board.rs``."""

    findings: tuple[dict[str, Any], ...]
    escalate: bool
    detected_attractor: str | None
    treg_suspended: bool = False
    authority_effect: str = 'None'


def detect_stationary_attractor_exact(
    history: Sequence[ScratchTurnRecordV1],
    initial_decided_variables: Sequence[str] = (),
    *,
    treg_firing_ceiling: int = 3,
) -> AttractorReportV1:
    """Detect AM-4 stationary attractors (`RepeatedCut` and `RepeatedSettledAssert`).

    Matches ``omega_symbol_game_runtime::scratch_board::detect_stationary_attractor``
    and adds the C006 ``TregSupervisor`` suspension rule when detector firings
    exceed ``treg_firing_ceiling``.
    """
    decided: set[str] = set(initial_decided_variables)
    stationary_cuts: dict[tuple[str, str], int] = {}
    settled_assert_window: dict[str, list[int]] = {}
    findings: list[dict[str, Any]] = []
    escalate = False
    detected: str | None = None

    for rec in history:
        is_stationary = rec.outcome.lower() == 'idempotentstationary'
        is_descent = rec.outcome.lower() == 'admitteddescent'
        if is_descent:
            settled_assert_window.clear()

        if rec.move_kind.upper() == 'ASSERT' and rec.target_variable is not None:
            var = rec.target_variable
            if var in decided:
                turns = settled_assert_window.setdefault(var, [])
                turns.append(rec.turn)
                findings.append(
                    {
                        'type': 'RepeatedSettledAssert',
                        'variable': var,
                        'count_in_window': len(turns),
                        'turns': list(turns),
                    }
                )
                if len(turns) >= 2 and not escalate:
                    escalate = True
                    detected = 'RepeatedSettledAssert'
            elif is_stationary or is_descent or rec.outcome.lower() == 'admitted':
                decided.add(var)

        if rec.move_kind.upper() == 'CUT':
            key = (rec.host_state_digest, rec.canonical_move_digest)
            if key in stationary_cuts:
                findings.append(
                    {
                        'type': 'RepeatedCut',
                        'canonical_move_digest': rec.canonical_move_digest,
                        'host_state_digest': rec.host_state_digest,
                        'prior_turn': stationary_cuts[key],
                        'current_turn': rec.turn,
                    }
                )
                if not escalate:
                    escalate = True
                    detected = 'RepeatedCut'
            elif is_stationary:
                stationary_cuts[key] = rec.turn

    treg_suspended = len(findings) > treg_firing_ceiling
    if treg_suspended:
        escalate = False
    return AttractorReportV1(
        findings=tuple(findings),
        escalate=escalate,
        detected_attractor=detected,
        treg_suspended=treg_suspended,
    )


class HostScratchSessionV1:
    """Multi-turn C006 coboundary-repair session controller over a directed graph.

    Tracks exact cycle residuals and $\\Phi_1 = \\sum_c |r_c|$, enforces strict
    Lyapunov descent on ``CUT`` proposals, projects a bounded ``HostScratchLedger``
    view (keeping only the last 2 turns so context tokens do not grow with turn
    history), and verifies final vertex potentials $\\phi(v) - \\phi(u) = c(u \\to v)$.
    """

    def __init__(
        self,
        *,
        board_id: str,
        edges: Sequence[tuple[str, str]],
        initial_claims: dict[str, int],
        fundamental_cycles: dict[str, Sequence[tuple[str, str, int]]],
        chords: Sequence[str],
        fuel: int,
    ) -> None:
        self.board_id = board_id
        self.edges = tuple(edges)
        self.edge_keys = tuple(f'{u}->{v}' for u, v in self.edges)
        if set(initial_claims) != set(self.edge_keys):
            raise ValueError('INITIAL_CLAIMS_MUST_MATCH_EDGES')
        self.claims: dict[str, int] = {k: _require_exact_int(v, k) for k, v in initial_claims.items()}
        self.fundamental_cycles = {cid: tuple(cyc) for cid, cyc in fundamental_cycles.items()}
        self.chords = tuple(chords)
        self.fuel = _require_exact_int(fuel, 'fuel')
        self.board_sha256 = sha256_hex(_canonical_json_bytes({'board_id': board_id, 'claims': self.claims}))
        self.asserted_edges: set[str] = set(self.edge_keys)
        self.history: list[ScratchTurnRecordV1] = []
        self.recent_turn_texts: list[str] = []
        self.cot_full_history_texts: list[str] = []

    def cycle_residuals(self, candidate_claims: dict[str, int] | None = None) -> dict[str, int]:
        active = self.claims if candidate_claims is None else candidate_claims
        out: dict[str, int] = {}
        for cid, signed_edges in sorted(self.fundamental_cycles.items()):
            total = 0
            for u, v, sign in signed_edges:
                total += sign * _require_exact_int(active[f'{u}->{v}'], f'{u}->{v}')
            out[cid] = total
        return out

    def compute_phi1(self, candidate_claims: dict[str, int] | None = None) -> int:
        return sum(abs(v) for v in self.cycle_residuals(candidate_claims).values())

    @property
    def closed_chords(self) -> tuple[str, ...]:
        res = self.cycle_residuals()
        return tuple(
            chord
            for (_cid, residual), chord in zip(sorted(res.items()), self.chords, strict=True)
            if residual == 0
        )

    @property
    def open_cycles(self) -> dict[str, dict[str, Any]]:
        res = self.cycle_residuals()
        out: dict[str, dict[str, Any]] = {}
        for (cid, residual), chord in zip(sorted(res.items()), self.chords, strict=True):
            if residual != 0:
                out[cid] = {'residual': residual, 'chord': chord}
        return out

    @property
    def state_sha256(self) -> str:
        """State digest excluding turn counters/history so identical stationary CUTs cannot evade AM-4."""
        return sha256_hex(
            _canonical_json_bytes(
                {
                    'schema': 'pfp.c006.host-state.v1',
                    'board_sha256': self.board_sha256,
                    'claims': dict(sorted(self.claims.items())),
                    'asserted_edges': sorted(self.asserted_edges),
                    'phi1': self.compute_phi1(),
                    'cycle_residuals': self.cycle_residuals(),
                    'closed_chords': list(self.closed_chords),
                }
            )
        )

    def render_ledger_prompt(self) -> str:
        """Compact O(|E| + b1) host-maintained ledger view (no target chord values leaked)."""
        attractor = detect_stationary_attractor_exact(self.history, sorted(self.asserted_edges))
        payload = {
            'schema': 'pfp.c006.host-ledger.v1',
            'state_sha256': self.state_sha256,
            'current_claims': dict(sorted(self.claims.items())),
            'phi1': self.compute_phi1(),
            'cycle_residuals': self.cycle_residuals(),
            'closed_chords': list(self.closed_chords),
            'open_cycle_chords': [info['chord'] for info in self.open_cycles.values()],
            'am4_escalate': attractor.escalate,
            'am4_detected': attractor.detected_attractor,
            'last_two_turns': self.recent_turn_texts[-2:],
        }
        return json.dumps(payload, sort_keys=True, separators=(',', ':'))

    def render_cot_prompt(self) -> str:
        """Uncompacted chain-of-thought history view that grows with every turn."""
        base = json.dumps(
            {
                'board_id': self.board_id,
                'current_claims': dict(sorted(self.claims.items())),
                'phi1': self.compute_phi1(),
                'cycle_residuals': self.cycle_residuals(),
            },
            sort_keys=True,
        )
        return base + '\n' + '\n'.join(self.cot_full_history_texts)

    def apply_cut(
        self, proposed_claims: dict[str, int], *, mode: str = 'ledger', rationale: str = ''
    ) -> dict[str, Any]:
        """Validate and apply a full-cochain CUT move under strict descent."""
        if len(self.history) >= self.fuel:
            return {'status': 'REFUSED', 'code': 'FUEL_EXHAUSTED', 'phi1': self.compute_phi1()}
        if set(proposed_claims) != set(self.edge_keys):
            raise ValueError('FULL_CUT_REQUIRED')
        clean_proposal = {k: _require_exact_int(v, k) for k, v in proposed_claims.items()}
        turn_no = len(self.history) + 1
        pre_state = self.state_sha256
        move_digest = sha256_hex(_canonical_json_bytes({'schema': 'pfp.c006.full-cut.v1', 'claims': clean_proposal}))
        current_phi1 = self.compute_phi1()
        next_phi1 = self.compute_phi1(clean_proposal)

        prompt_str = self.render_ledger_prompt() if mode == 'ledger' else self.render_cot_prompt()
        prompt_tokens = max(1, len(prompt_str) // 4)

        if next_phi1 < current_phi1:
            self.claims = clean_proposal
            outcome = 'AdmittedDescent'
        elif clean_proposal == self.claims or next_phi1 == current_phi1:
            outcome = 'IdempotentStationary'
        else:
            outcome = 'Refused'

        rec = ScratchTurnRecordV1(
            turn=turn_no,
            host_state_digest=pre_state,
            canonical_move_digest=move_digest,
            move_kind='CUT',
            outcome=outcome,
            phi1_after=self.compute_phi1(),
            prompt_tokens_estimated=prompt_tokens,
        )
        self.history.append(rec)
        summary_line = f'turn={turn_no} move={move_digest[:8]} outcome={outcome} phi1={self.compute_phi1()}'
        self.recent_turn_texts.append(summary_line)
        self.cot_full_history_texts.append(summary_line + (' ' + rationale if rationale else ''))
        attractor = detect_stationary_attractor_exact(self.history, sorted(self.asserted_edges))
        return {
            'turn': turn_no,
            'outcome': outcome,
            'phi1': self.compute_phi1(),
            'am4_escalate': attractor.escalate,
            'am4_detected': attractor.detected_attractor,
            'prompt_tokens_estimated': prompt_tokens,
        }

    def verify_zero_defect(self, potential: dict[str, int]) -> dict[str, Any]:
        r"""Verify terminal ``ACCEPTED_ZERO_DEFECT`` ($\Phi_1 = 0$ and $\phi(v) - \phi(u) = c(u \to v)$)."""
        phi1 = self.compute_phi1()
        if phi1 != 0:
            return {
                'status': 'UNKNOWN',
                'refusal': 'SURVIVOR_OBSTRUCTION',
                'phi1_final': phi1,
                'turns': len(self.history),
                'authority_effect': 'None',
            }
        mismatches: list[str] = []
        for u, v in self.edges:
            key = f'{u}->{v}'
            if u not in potential or v not in potential:
                mismatches.append(key)
                continue
            diff = _require_exact_int(potential[v], v) - _require_exact_int(potential[u], u)
            if diff != self.claims[key]:
                mismatches.append(key)
        if mismatches:
            return {
                'status': 'REFUSED',
                'refusal': 'POTENTIAL_COBOUNDARY_MISMATCH',
                'mismatched_edges': mismatches,
                'phi1_final': phi1,
                'turns': len(self.history),
                'authority_effect': 'None',
            }
        return {
            'status': 'SOLVED',
            'terminal': 'ACCEPTED_ZERO_DEFECT',
            'final_cochain': dict(sorted(self.claims.items())),
            'potential': dict(sorted(potential.items())),
            'phi1_final': 0,
            'turns': len(self.history),
            'authority_effect': 'None',
        }


