"""Anomalon Governance, Woland Stress-Testing & Crate Contract Dashboard API.

AuthorityEffect: None.
"""

from __future__ import annotations

import os
from typing import Any, Dict, List, Optional

from fastapi import FastAPI, HTTPException
from fastapi.middleware.cors import CORSMiddleware
from fastapi.staticfiles import StaticFiles
from pydantic import BaseModel

from omega_engine_governance.frontend.api.council_catalog import (
    CouncilCatalogError,
    list_councils as read_council_catalog,
)
from omega_engine_governance.frontend.api.council_decisions import router as decision_router
from omega_engine_governance.frontend.api.governance_contracts_router import (
    router as contracts_router,
)
from omega_engine_governance.frontend.api.queued_halts import router as queued_halt_router
from omega_engine_governance.use_cases.contract_enforcement.crate_contract_auditor import (
    CrateContractAuditor,
)
from omega_engine_governance.use_cases.stress_testing.woland_scene_runner import (
    WolandSceneRunner,
)

app = FastAPI(
    title="Anomalon Omega Engine Governance & Stress-Testing Suite",
    version="1.0.0",
    description="Unified API for Council Deliberations, Woland Retinue Adversarial Arena, and Crate Contract Matrix"
)

app.add_middleware(
    CORSMiddleware,
    allow_origins=["*"],
    allow_credentials=True,
    allow_methods=["*"],
    allow_headers=["*"],
)

# Resolve workspace root dynamically
workspace_root = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", ".."))

scene_runner = WolandSceneRunner(workspace_root)
crate_auditor = CrateContractAuditor(workspace_root)


# Request Models
class EnactSceneRequest(BaseModel):
    scene_id: str
    target: Optional[str] = "omega_engine/crates/packet"
    perturbation: Optional[str] = "FLOAT_CONVERGENCE_FRAUD"


# Endpoints
@app.get("/api/councils")
def list_councils() -> List[Dict[str, Any]]:
    """Catalog of the canonical councils. Meetings run under OEGOV003 (``/api/councils/meetings``)."""
    try:
        return read_council_catalog()
    except CouncilCatalogError as e:
        raise HTTPException(status_code=503, detail={"code": e.code})

@app.get("/api/stress-arena/scenes")
def list_stress_scenes() -> List[Dict[str, Any]]:
    return scene_runner.get_available_scenes()

@app.post("/api/stress-arena/enact")
def enact_stress_scene(req: EnactSceneRequest) -> Dict[str, Any]:
    try:
        result = scene_runner.enact_scene(
            scene_id=req.scene_id,
            target=req.target or "omega_engine/crates/packet",
            perturbation_override=req.perturbation
        )
        return result.__dict__
    except (ValueError, RuntimeError, KeyError) as e:
        raise HTTPException(status_code=400, detail=str(e))

@app.get("/api/contracts/audit")
def audit_crates() -> List[Dict[str, Any]]:
    results = crate_auditor.audit_all_crates()
    return [r.__dict__ for r in results]


app.include_router(decision_router)
app.include_router(queued_halt_router)
app.include_router(contracts_router)

# Mount static Web UI files
web_ui_path = os.path.join(os.path.dirname(__file__), "..", "web_ui")
if os.path.exists(web_ui_path):
    app.mount("/", StaticFiles(directory=web_ui_path, html=True), name="web_ui")
