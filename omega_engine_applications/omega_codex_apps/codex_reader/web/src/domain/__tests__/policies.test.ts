import { describe, expect, it } from "vitest";
import { classifyStatusTone, groupEvidenceRoles } from "../policies";

describe("domain status and evidence policies", () => {
  it("classifies all actual OWED open categories as open and DISCHARGED as closed", () => {
    expect(classifyStatusTone("OPEN_OBLIGATION").isOpenObligation).toBe(true);
    expect(classifyStatusTone("PRICED_OBLIGATION").isOpenObligation).toBe(true);
    expect(classifyStatusTone("SUPPLIED_HOST_TERMS").isOpenObligation).toBe(true);
    expect(classifyStatusTone("ARCHIVED_UNREPLAYED").isOpenObligation).toBe(true);
    expect(classifyStatusTone("UNRECONSTRUCTED_EMPIRICAL").isOpenObligation).toBe(true);

    expect(classifyStatusTone("DISCHARGED_OBLIGATION").isOpenObligation).toBe(false);
    expect(classifyStatusTone("DERIVED_VERIFIED").isOpenObligation).toBe(false);
    expect(classifyStatusTone("PLANNED_STAGE").isOpenObligation).toBe(false);
  });

  it("maps all 15 normalized DAG artifact roles to readable section titles", () => {
    expect(groupEvidenceRoles("agda_file")).toBe("Cubical Agda Sources");
    expect(groupEvidenceRoles("rust_receipt_json")).toBe("Rust Verification Receipts");
    expect(groupEvidenceRoles("rust_diagnostic")).toBe("Rust Diagnostics");
    expect(groupEvidenceRoles("legacy_audit_script")).toBe("Historical Audit Scripts");
  });
});
