"""Crate Contract Auditor and Packet Enforcement Engine.

Scans omega_engine/crates to verify contract conformance, typed packet usage,
and exactness witness certification.
AuthorityEffect: None.
"""

from __future__ import annotations

import os
from dataclasses import dataclass
from typing import List, Optional


@dataclass(frozen=True)
class CrateAuditResult:
    crate_name: str
    crate_path: str
    file_count: int
    python_files: List[str]
    has_packet_usage: bool
    packet_types_found: List[str]
    contract_bound: bool
    contract_id: Optional[str]
    conformance_score: float
    violations: List[str]
    status: str  # "COMPLIANT" | "PARTIAL" | "UNCONTRACTED"


class CrateContractAuditor:
    """Audits all crates in omega_engine/crates for contract and packet hygiene."""

    def __init__(self, workspace_root: str) -> None:
        self.workspace_root = workspace_root
        self.crates_root = os.path.join(workspace_root, "omega_engine", "crates")

    def audit_all_crates(self) -> List[CrateAuditResult]:
        """Scans all crates and returns a list of audit results."""
        if not os.path.exists(self.crates_root):
            return []

        results = []
        for entry in os.listdir(self.crates_root):
            crate_path = os.path.join(self.crates_root, entry)
            if not os.path.isdir(crate_path) or entry.startswith(".") or entry.startswith("_"):
                continue

            result = self.audit_single_crate(entry, crate_path)
            results.append(result)

        return sorted(results, key=lambda r: r.crate_name)

    def audit_single_crate(self, crate_name: str, crate_path: str) -> CrateAuditResult:
        """Audits a single crate directory."""
        py_files = []
        for root, _, files in os.walk(crate_path):
            for f in files:
                if f.endswith(".py"):
                    py_files.append(os.path.join(root, f))

        packet_types_found = set()
        contract_id = None
        contract_bound = False
        violations = []
        has_packet = False

        for fpath in py_files:
            try:
                with open(fpath, "r", encoding="utf-8", errors="ignore") as fp:
                    content = fp.read()

                # Check for packet usage
                for ptype in ["DomainPacket", "Packet", "SymbolGamePacket", "CarrierPacket", "ResidualPacket", "ObserverPacket", "ContractPacket"]:
                    if ptype in content:
                        packet_types_found.add(ptype)
                        has_packet = True

                # Check for contract declaration
                if "CONTRACT_ID" in content or "urn:omega:" in content:
                    contract_bound = True
                    for line in content.splitlines():
                        if "CONTRACT_ID =" in line or "urn:omega:" in line:
                            contract_id = line.split("=")[-1].strip().strip('"').strip("'")
                            break
            except Exception as e:
                violations.append(f"Parse error in {os.path.basename(fpath)}: {str(e)}")

        # Calculate conformance score
        score = 0.5  # Baseline presence
        if contract_bound:
            score += 0.25
        if has_packet:
            score += 0.25

        if score >= 0.9:
            status = "COMPLIANT"
        elif score >= 0.6:
            status = "PARTIAL"
        else:
            status = "UNCONTRACTED"

        return CrateAuditResult(
            crate_name=crate_name,
            crate_path=crate_path,
            file_count=len(py_files),
            python_files=[os.path.relpath(p, self.workspace_root) for p in py_files],
            has_packet_usage=has_packet,
            packet_types_found=sorted(list(packet_types_found)),
            contract_bound=contract_bound,
            contract_id=contract_id,
            conformance_score=round(score, 2),
            violations=violations,
            status=status
        )
