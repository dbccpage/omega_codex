import WitnessedDifference.HigherSimplicialCohomology

/-!
# Hollow-sphere L¹ dualities on `∂Δ⁴` and `∂Δ⁵`, and the two-cavity cancelling-flux obstruction

Source: PFP (proposal_fidelity_protocol_pfp) at revision
`8050c66900899771766f33e8f5fdd200b7dd9120`. Paths read:
* `education/004_oepfp/math/math_higher_cochains_and_bianchi_obstructions.md`, sections 3.1
  to 3.3 (primal `Φ_k`, dual over closed `k`-chains with box `|u_σ| ≤ ω_σ`, weak duality,
  zero-gap certificate) and 4.1 to 4.3 (dossiers `∂Δ³`, `∂Δ⁴` with `W = (1, -1, 1, -1, 1)` and
  `H = (1/5, -1/5, 1/5, -1/5, 1/5)`, `∂Δ⁵` with `P₄ = (1, -1, 1, -1, 1, -1)`);
* `workflows/wf18_dossier_replay_campaign/pilots/pilot_0000190/misc/source/`: `claim.md`
  (claim `CLM-DEMO9-SIMPLEX5-B4-1-001`), `input.yaml` (boundary matrices `d0`..`d3`, targets
  `flux_g`), `checker.py` (`verify_chain_law_nilpotence`, `check_exact_phi4_certificate`),
  `witness_valid.json`, `witness_near_miss.json`, `checker_output.json`, `claim_ledger.json`;
* `papers/pfp/011_recreated_demos_and_proposal_fidelity_evidence/docs/recreated_run/native_phi3_phi4_composition_scope.md`
  (Demo 7 hollow 4-simplex `Φ₃ = 1`, Demo 9 hollow 5-simplex `Φ₄ = 1`);
* `workflows/tasks/certified_challenges/c019_h2_obstruction_extension/`: `CHALLENGE.md`
  (section 3, mode Q dichotomy and `Φ₂` LP duality; section 6, poisoned targets with zero
  total flux), `judge_packet/cases/poison_cancelling_flux_01.json`,
  `judge_packet/checkers/h2_obstruction_checker.py` (`check_h2_certificate`),
  `participant_packet/examples/ex01.json`.
This module is a Lean 4.33 core-only reconstruction, not a copy; the legacy side checks
single certificates with exact Python fractions (and a Rust replay that is not in scope).

Main-branch dependency: `WitnessedDifference.HigherSimplicialCohomology` (imported). Its
`PentCochain2`, `PentCochain3`, `pent_d2`, `pent_d3`, `primPentachoron3`,
`pentachoron_d3_comp_d2_zero` and `pentachoron_3cocycle_exact_iff` are reused unchanged for
`∂Δ⁴`: `∂Δ⁴` has every 2- and 3-face of `Δ⁴`, so `pent_d2` is also the coboundary
`C²(∂Δ⁴) → C³(∂Δ⁴)`, and `pent_d3 G` is the pairing of `G` with the fundamental 3-cycle
`W = (1, -1, 1, -1, 1)` in the order `(t0123, t0124, t0134, t0234, t1234)`. Its `TetChain1`,
`TetChain2`, `tet_coboundary_d1`, `bianchiCharge`, `primHollowTet2`, `iabs`, `l1Norm2`,
`hollow_tet_exact_2cochain_iff_bianchi_zero`, `hollow_tet_l1_weak_duality` and
`hollow_tet_l1_strong_duality` are reused for each shell of the two-cavity carrier. The
module stops at the hollow tetrahedron for the L¹ statements; this module carries only the
residue one and two degrees up and on a pair of shells.

Layer: structural obstruction (a flux through a closed cavity cannot be removed by any
potential) together with formal distinction (finite cochain identities). Not an operational
specification and not a performed witnessing; no physical reading of flux or cavity.

Content.
1. `∂Δ⁴ ≅ S³`, degree 3. For every 3-cochain `H` and every 2-cochain `F`,
   `|pent_d3 H| ≤ ‖H - d₂ F‖₁` (`hollow_pent_l1_weak_duality`), with equality at
   `F = primPentachoron3 H` (`hollow_pent_l1_strong_duality`). Dual side: `pent_d2T` is the
   transpose of `pent_d2` (`pent_pair_d2_transpose`); every closed 3-chain is an integer
   multiple of `W` (`hollow_pent_closed_iff_multiple_W`); for every closed `u` with
   `|u_t| ≤ 1`, `⟨H, u⟩ ≤ ‖H - d₂ F‖₁` (`hollow_pent_lp_weak_duality`), and `±W` attains
   `|pent_d3 H|` (`hollow_pent_dual_attained`). `hollow_pent_phi3_duality` collects
   min = max = `|pent_d3 H|`. Fixture: the legacy `H = W/5` scaled by 5 is `W` itself, with
   `Φ₃ = 5`, `C* = 0` attaining, and `W` not exact (`hollow_pent_W_fixture`).
2. `∂Δ⁵ ≅ S⁴`, degree 4. Explicit carriers `S4Cochain2/3/4` (20, 15, 6 cells), coboundaries
   `s4_d2` and `s4_d3` (the 6 × 15 table of `s4_d3` equals the legacy `d3` row for row) and
   the transpose `s4_d3T`. Chain law `d₃ ∘ d₂ = 0` (`s4_d3_comp_d2_zero`);
   `d₃ᵀ v* = 0` for `v* = (-1, 1, -1, 1, -1, 1)` (`s4_d3T_vstar`); every closed 4-chain is an
   integer multiple of `v*` (`s4_closed_iff_multiple_vstar`); Stokes `⟨d₃ C, v*⟩ = 0`
   (`s4_flux_d3_zero`); exactness iff zero flux (`s4_exact_iff_flux_zero`); for every `G`
   and `C`, `|⟨G, v*⟩| ≤ ‖G - d₃ C‖₁` (`s4_l1_weak_duality`) with equality at the cone
   primitive `primS4 G` (`s4_l1_strong_duality`); LP weak duality over closed boxed 4-chains
   (`s4_lp_weak_duality`), dual attainment (`s4_dual_attained`), summary `s4_phi4_duality`.
   Fixtures: target `v*` (the legacy `G = v*/6` scaled by 6): `Φ₄ = 6 = 6 · 1`, `C* = 0`
   attains, not exact (`s4_vstar_fixture`); unit cell `e₀`: `Φ₄ = 1` (`s4_unit_cell_fixture`);
   legacy near misses: the gauge `C = 6 e_{0123}` gives primal value 16 (legacy `8/3` scaled
   by 6), so the gap is 10 (`s4_near_miss_suboptimal_gauge`); the all-ones 4-chain is not
   closed (`s4_near_miss_not_closed`); `2 v*` is closed but breaks the box and pairs to 12 with
   the target `v*`, above `Φ₄ = 6` (`s4_near_miss_box`).
3. Two hollow tetrahedra, disjoint (`TwoShell1`, `TwoShell2`, `twoD1`). `B` is exact iff both
   shell charges vanish (`two_cavity_exact_iff`); for every `B` and every potential `ω`,
   `|q₀| + |q₁| ≤ ‖B - d₁ ω‖₁` (`two_cavity_l1_weak_duality`) with equality at the per-shell
   rooted primitives (`two_cavity_l1_strong_duality`), so `Φ₂ = |q₀| + |q₁|`. The total flux
   `q₀ + q₁` vanishes on every exact `B` (`two_cavity_total_flux_of_exact`) and is only a lower
   bound (`two_cavity_total_flux_le_phi2`). Fixture `poison_cancelling_flux_01`: charges `+4`,
   `-4`, total flux 0, not exact, `Φ₂ = 8` attained by the zero potential
   (`poison_cancelling_flux_fixture`), so a total-flux test calls an obstructed target
   extendable (`total_flux_test_unsound`).
Countermodels for the hypotheses of the LP weak dualities: without closedness the all-ones
chain beats the minimum (`hollow_pent_lp_needs_closed`, `s4_near_miss_not_closed`); without the box
`2 W` and `2 v*` do (`hollow_pent_lp_needs_box`, `s4_near_miss_box`).

Minima. Each `Φ_k` here is a minimum with TASK: make the target cochain exact by subtracting
a coboundary (`H - d₂ F`, `G - d₃ C`, `B - d₁ ω`); COMPARISON CLASS: every integer cochain one
degree down (every `F : PentCochain2`, every `C : S4Cochain3`, every `ω : TwoShell1`);
COST MEASURE: the unit-weight `ℓ¹` norm of the residual on the top cells. The weak dualities
are the lower bounds over that whole class, the strong dualities give the attaining member.

Admissions: `S0_lean_core_host`; chosen carriers (`∂Δ⁴` reused from main, `∂Δ⁵` with the
lexicographic cell order and the alternating-sign coboundary of the legacy `input.yaml`, the
disjoint pair of hollow tetrahedra with the face order of the main module); unit weights;
integer data only (`Int`): every statement covers rational data only after clearing
denominators, and the legacy fixtures `W/5`, `v*/6` are carried scaled by 5 and 6; no
real-valued version is claimed; `DecidableEq` on the cochain structures for the decided
fixtures.

Differences from the legacy. The legacy states weak duality for any complex and checks one
zero-gap certificate per dossier; here the statements hold for every target cochain on the
three carriers, and on `∂Δ⁴` and `∂Δ⁵` the dual feasible set is described exactly (every
closed chain is a multiple of the fundamental cycle, over `Int`); on the two-shell carrier only
the primal side is stated. Weights are unit only; the legacy weighted
rational LP of c019 (`ω_f > 0` rational) and the general mode Q dichotomy for any 2-complex are
not carried (reference only). Ranks `(5, 10, 10, 5)`, Betti numbers `(1, 0, 0, 0, 1)`, Euler
characteristic and `d₁d₀ = 0`, `d₂d₁ = 0` on `∂Δ⁵` are not carried (the claim lists them; they
stay with the Python side); only `d₃d₂ = 0` and `d₃ᵀ v* = 0` are. The Rust `verify_phi4`
replay, the float-refusal near miss, and the declared Pontryagin/Chern carrier
(`C3 = 2, C4 = 1`, `Φ₄ = 2`) of the composition note are not carried: that carrier has no
matrices in the cited files and its characteristic-class reading is not checked there. The
legacy `checker_output.json` reports the `2 v*` near miss as `REFUSED_DUAL_WITNESS_NOT_CLOSED`
with defect `-1`; `s4_near_miss_box` states that `2 v*` is closed, so that recorded refusal
code does not match the matrices (the case is still refused, for the box).
-/

namespace WitnessedDifference.HollowSphereDualities

open WitnessedDifference.HigherSimplicialCohomology

/-! ## Absolute-value facts -/

theorem le_iabs (x : Int) : x ≤ iabs x := by
  unfold iabs; split <;> omega

theorem neg_le_iabs (x : Int) : -x ≤ iabs x := by
  unfold iabs; split <;> omega

theorem iabs_cases (x : Int) : iabs x = x ∨ iabs x = -x := by
  unfold iabs; split <;> omega

/-- A coefficient in the unit box times `r` is at most `|r|`. -/
theorem mul_le_iabs_of_box (r u : Int) (hu : iabs u ≤ 1) : r * u ≤ iabs r := by
  have h1 := le_iabs u
  have h2 := neg_le_iabs u
  have hr1 := le_iabs r
  have hr2 := neg_le_iabs r
  rcases (by omega : u = -1 ∨ u = 0 ∨ u = 1) with h | h | h <;> subst h
  · rw [Int.mul_neg, Int.mul_one]; exact hr2
  · rw [Int.mul_zero]; omega
  · rw [Int.mul_one]; exact hr1

/-! ## 1. `∂Δ⁴ ≅ S³`, degree 3 -/

def zeroPent2 : PentCochain2 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def subPent3 (a b : PentCochain3) : PentCochain3 :=
  ⟨a.t0123 - b.t0123, a.t0124 - b.t0124, a.t0134 - b.t0134, a.t0234 - b.t0234,
   a.t1234 - b.t1234⟩

def l1Pent3 (a : PentCochain3) : Int :=
  iabs a.t0123 + iabs a.t0124 + iabs a.t0134 + iabs a.t0234 + iabs a.t1234

def pairPent3 (a u : PentCochain3) : Int :=
  a.t0123 * u.t0123 + a.t0124 * u.t0124 + a.t0134 * u.t0134 + a.t0234 * u.t0234 +
    a.t1234 * u.t1234

def pairPent2 (a b : PentCochain2) : Int :=
  a.f012 * b.f012 + a.f013 * b.f013 + a.f014 * b.f014 + a.f023 * b.f023 + a.f024 * b.f024 +
    a.f034 * b.f034 + a.f123 * b.f123 + a.f124 * b.f124 + a.f134 * b.f134 + a.f234 * b.f234

/-- Unit box on a 3-chain of `∂Δ⁴`. -/
def boxPent3 (u : PentCochain3) : Prop :=
  iabs u.t0123 ≤ 1 ∧ iabs u.t0124 ≤ 1 ∧ iabs u.t0134 ≤ 1 ∧ iabs u.t0234 ≤ 1 ∧
    iabs u.t1234 ≤ 1

/-- Transpose `∂₃ = d₂ᵀ : C₃(∂Δ⁴) → C₂(∂Δ⁴)` of `pent_d2`. -/
def pent_d2T (u : PentCochain3) : PentCochain2 :=
  { f012 := -u.t0123 - u.t0124
    f013 := u.t0123 - u.t0134
    f014 := u.t0124 + u.t0134
    f023 := -u.t0123 - u.t0234
    f024 := -u.t0124 + u.t0234
    f034 := -u.t0134 - u.t0234
    f123 := u.t0123 - u.t1234
    f124 := u.t0124 + u.t1234
    f134 := u.t0134 - u.t1234
    f234 := u.t0234 + u.t1234 }

/-- `k` times the fundamental 3-cycle `W = (1, -1, 1, -1, 1)` of `∂Δ⁴`. -/
def wMul (k : Int) : PentCochain3 := ⟨k, -k, k, -k, k⟩

/-- The fundamental 3-cycle `W`. -/
def cycleW : PentCochain3 := wMul 1

theorem pent_pair_d2_transpose (F : PentCochain2) (u : PentCochain3) :
    pairPent3 (pent_d2 F) u = pairPent2 F (pent_d2T u) := by
  simp only [pairPent3, pairPent2, pent_d2, pent_d2T, Int.add_mul, Int.sub_mul, Int.mul_add,
    Int.mul_sub, Int.mul_neg]
  omega

/-- `pent_d3 H` is the pairing of `H` with `W`. -/
theorem pent_d3_eq_pair_W (H : PentCochain3) : pent_d3 H = pairPent3 H cycleW := by
  simp only [pent_d3, pairPent3, cycleW, wMul, Int.mul_one, Int.mul_neg]
  omega

/-- Closed 3-chains of `∂Δ⁴` are exactly the integer multiples of `W`. -/
theorem hollow_pent_closed_iff_multiple_W (u : PentCochain3) :
    pent_d2T u = zeroPent2 ↔ ∃ k : Int, u = wMul k := by
  constructor
  · intro h
    rcases u with ⟨a, b, c, d, e⟩
    simp only [pent_d2T, zeroPent2, PentCochain2.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    refine ⟨a, ?_⟩
    apply pent_cochain3_ext <;> dsimp [wMul] <;> omega
  · rintro ⟨k, rfl⟩
    simp only [pent_d2T, wMul, zeroPent2, PentCochain2.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega⟩

/-- Weak `L¹` duality on `C³(∂Δ⁴)`: for every 3-cochain `H` and every 2-cochain `F`,
`|pent_d3 H| ≤ ‖H - d₂ F‖₁`. -/
theorem hollow_pent_l1_weak_duality (H : PentCochain3) (F : PentCochain2) :
    iabs (pent_d3 H) ≤ l1Pent3 (subPent3 H (pent_d2 F)) := by
  have hs := pentachoron_d3_comp_d2_zero F
  simp only [l1Pent3, subPent3]
  have a1 := le_iabs (H.t0123 - (pent_d2 F).t0123)
  have a2 := le_iabs (H.t0124 - (pent_d2 F).t0124)
  have a3 := le_iabs (H.t0134 - (pent_d2 F).t0134)
  have a4 := le_iabs (H.t0234 - (pent_d2 F).t0234)
  have a5 := le_iabs (H.t1234 - (pent_d2 F).t1234)
  have b1 := neg_le_iabs (H.t0123 - (pent_d2 F).t0123)
  have b2 := neg_le_iabs (H.t0124 - (pent_d2 F).t0124)
  have b3 := neg_le_iabs (H.t0134 - (pent_d2 F).t0134)
  have b4 := neg_le_iabs (H.t0234 - (pent_d2 F).t0234)
  have b5 := neg_le_iabs (H.t1234 - (pent_d2 F).t1234)
  have c := iabs_cases (pent_d3 H)
  simp only [pent_d3] at hs c ⊢
  omega

/-- Strong `L¹` duality on `C³(∂Δ⁴)`: the cone primitive `primPentachoron3 H` leaves the
whole residual on `t1234`, with `‖H - d₂ (primPentachoron3 H)‖₁ = |pent_d3 H|`. -/
theorem hollow_pent_l1_strong_duality (H : PentCochain3) :
    l1Pent3 (subPent3 H (pent_d2 (primPentachoron3 H))) = iabs (pent_d3 H) := by
  have e : subPent3 H (pent_d2 (primPentachoron3 H)) = ⟨0, 0, 0, 0, pent_d3 H⟩ := by
    apply pent_cochain3_ext <;> simp only [subPent3, pent_d2, primPentachoron3, pent_d3] <;>
      omega
  rw [e]
  have h0 : iabs 0 = 0 := rfl
  simp only [l1Pent3, h0]
  omega

/-- LP weak duality on `∂Δ⁴`: every closed 3-chain `u` in the unit box pairs with `H` to at
most `‖H - d₂ F‖₁`, for every `F`. -/
theorem hollow_pent_lp_weak_duality (H : PentCochain3) (F : PentCochain2) (u : PentCochain3)
    (hclosed : pent_d2T u = zeroPent2) (hbox : boxPent3 u) :
    pairPent3 H u ≤ l1Pent3 (subPent3 H (pent_d2 F)) := by
  have key : pairPent3 H u =
      pairPent3 (subPent3 H (pent_d2 F)) u + pairPent3 (pent_d2 F) u := by
    simp only [pairPent3, subPent3, Int.sub_mul]
    omega
  rw [pent_pair_d2_transpose, hclosed] at key
  have z : pairPent2 F zeroPent2 = 0 := by
    simp only [pairPent2, zeroPent2, Int.mul_zero]; rfl
  rw [z, Int.add_zero] at key
  rw [key]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hbox
  simp only [pairPent3, l1Pent3]
  have := mul_le_iabs_of_box (subPent3 H (pent_d2 F)).t0123 u.t0123 h1
  have := mul_le_iabs_of_box (subPent3 H (pent_d2 F)).t0124 u.t0124 h2
  have := mul_le_iabs_of_box (subPent3 H (pent_d2 F)).t0134 u.t0134 h3
  have := mul_le_iabs_of_box (subPent3 H (pent_d2 F)).t0234 u.t0234 h4
  have := mul_le_iabs_of_box (subPent3 H (pent_d2 F)).t1234 u.t1234 h5
  omega

/-- The dual witness `sgn(pent_d3 H) · W`. -/
def dualPent (H : PentCochain3) : PentCochain3 :=
  if pent_d3 H < 0 then wMul (-1) else wMul 1

/-- Dual attainment on `∂Δ⁴`: `±W` is closed, lies in the unit box and pairs with `H` to
`|pent_d3 H|`. -/
theorem hollow_pent_dual_attained (H : PentCochain3) :
    pent_d2T (dualPent H) = zeroPent2 ∧ boxPent3 (dualPent H) ∧
      pairPent3 H (dualPent H) = iabs (pent_d3 H) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold dualPent; split
    · exact (hollow_pent_closed_iff_multiple_W _).2 ⟨-1, rfl⟩
    · exact (hollow_pent_closed_iff_multiple_W _).2 ⟨1, rfl⟩
  · unfold dualPent; split <;> (unfold boxPent3; decide)
  · unfold dualPent iabs; split
    · simp only [pairPent3, pent_d3, wMul, Int.mul_one, Int.mul_neg, Int.neg_neg]; omega
    · simp only [pairPent3, pent_d3, wMul, Int.mul_one, Int.mul_neg]; omega

/-- `Φ₃` on `∂Δ⁴`: min over 2-cochains of the residual norm equals max over closed boxed
3-chains of the pairing, and both equal `|pent_d3 H|`; the last conjunct states that the
witness `dualPent H` is closed, in the unit box, and attains the maximum. -/
theorem hollow_pent_phi3_duality (H : PentCochain3) :
    (∀ F : PentCochain2, iabs (pent_d3 H) ≤ l1Pent3 (subPent3 H (pent_d2 F))) ∧
    l1Pent3 (subPent3 H (pent_d2 (primPentachoron3 H))) = iabs (pent_d3 H) ∧
    (∀ u : PentCochain3, pent_d2T u = zeroPent2 → boxPent3 u →
      pairPent3 H u ≤ iabs (pent_d3 H)) ∧
    (pent_d2T (dualPent H) = zeroPent2 ∧ boxPent3 (dualPent H) ∧
      pairPent3 H (dualPent H) = iabs (pent_d3 H)) := by
  refine ⟨hollow_pent_l1_weak_duality H, hollow_pent_l1_strong_duality H, ?_,
    hollow_pent_dual_attained H⟩
  intro u hc hb
  have := hollow_pent_lp_weak_duality H (primPentachoron3 H) u hc hb
  rw [hollow_pent_l1_strong_duality] at this
  exact this

/-- Legacy dossier 4.2 scaled by 5: target `W`, `pent_d3 W = 5`, `Φ₃(W) = 5` attained by the
zero potential and by the dual `W`, and `W` is not exact. -/
theorem hollow_pent_W_fixture :
    pent_d3 cycleW = 5 ∧
    (∀ F : PentCochain2, 5 ≤ l1Pent3 (subPent3 cycleW (pent_d2 F))) ∧
    l1Pent3 (subPent3 cycleW (pent_d2 zeroPent2)) = 5 ∧
    pairPent3 cycleW cycleW = 5 ∧
    ¬ ∃ F : PentCochain2, pent_d2 F = cycleW := by
  refine ⟨by decide, fun F => hollow_pent_l1_weak_duality cycleW F, by decide, by decide, ?_⟩
  intro hex
  have h := (pentachoron_3cocycle_exact_iff cycleW).2.2 hex
  revert h; decide

/-- Closedness is needed in `hollow_pent_lp_weak_duality`: the all-ones 3-chain is in the
box, pairs to `5` with the all-ones target, whose `Φ₃` is `1`. -/
theorem hollow_pent_lp_needs_closed :
    pent_d2T ⟨1, 1, 1, 1, 1⟩ ≠ zeroPent2 ∧ boxPent3 ⟨1, 1, 1, 1, 1⟩ ∧
    pairPent3 ⟨1, 1, 1, 1, 1⟩ ⟨1, 1, 1, 1, 1⟩ = 5 ∧
    l1Pent3 (subPent3 ⟨1, 1, 1, 1, 1⟩ (pent_d2 (primPentachoron3 ⟨1, 1, 1, 1, 1⟩))) = 1 := by
  unfold boxPent3; decide

/-- The box is needed in `hollow_pent_lp_weak_duality`: `2 W` is closed and pairs to `10`
with `W`, whose `Φ₃` is `5`. -/
theorem hollow_pent_lp_needs_box :
    pent_d2T (wMul 2) = zeroPent2 ∧ pairPent3 cycleW (wMul 2) = 10 ∧
    l1Pent3 (subPent3 cycleW (pent_d2 zeroPent2)) = 5 := by
  decide

/-! ## 2. `∂Δ⁵ ≅ S⁴`, degree 4 -/

/-- 2-cochain on the 20 triangles of `∂Δ⁵`, lexicographic order `012, 013, …, 345`. -/
structure S4Cochain2 where
  f012 : Int
  f013 : Int
  f014 : Int
  f015 : Int
  f023 : Int
  f024 : Int
  f025 : Int
  f034 : Int
  f035 : Int
  f045 : Int
  f123 : Int
  f124 : Int
  f125 : Int
  f134 : Int
  f135 : Int
  f145 : Int
  f234 : Int
  f235 : Int
  f245 : Int
  f345 : Int
  deriving DecidableEq, Repr

/-- 3-cochain on the 15 tetrahedra of `∂Δ⁵`, lexicographic order `0123, 0124, …, 2345`. -/
structure S4Cochain3 where
  t0123 : Int
  t0124 : Int
  t0125 : Int
  t0134 : Int
  t0135 : Int
  t0145 : Int
  t0234 : Int
  t0235 : Int
  t0245 : Int
  t0345 : Int
  t1234 : Int
  t1235 : Int
  t1245 : Int
  t1345 : Int
  t2345 : Int
  deriving DecidableEq, Repr

/-- 4-cochain on the 6 pentachora of `∂Δ⁵`, order `01234, 01235, 01245, 01345, 02345, 12345`. -/
structure S4Cochain4 where
  p01234 : Int
  p01235 : Int
  p01245 : Int
  p01345 : Int
  p02345 : Int
  p12345 : Int
  deriving DecidableEq, Repr

/-- Coboundary `d₂ : C²(∂Δ⁵) → C³(∂Δ⁵)`, `(d₂ c)(σ) = Σᵢ (-1)ⁱ c(σ minus its i-th vertex)`. -/
def s4_d2 (c : S4Cochain2) : S4Cochain3 :=
  { t0123 := c.f123 - c.f023 + c.f013 - c.f012
    t0124 := c.f124 - c.f024 + c.f014 - c.f012
    t0125 := c.f125 - c.f025 + c.f015 - c.f012
    t0134 := c.f134 - c.f034 + c.f014 - c.f013
    t0135 := c.f135 - c.f035 + c.f015 - c.f013
    t0145 := c.f145 - c.f045 + c.f015 - c.f014
    t0234 := c.f234 - c.f034 + c.f024 - c.f023
    t0235 := c.f235 - c.f035 + c.f025 - c.f023
    t0245 := c.f245 - c.f045 + c.f025 - c.f024
    t0345 := c.f345 - c.f045 + c.f035 - c.f034
    t1234 := c.f234 - c.f134 + c.f124 - c.f123
    t1235 := c.f235 - c.f135 + c.f125 - c.f123
    t1245 := c.f245 - c.f145 + c.f125 - c.f124
    t1345 := c.f345 - c.f145 + c.f135 - c.f134
    t2345 := c.f345 - c.f245 + c.f235 - c.f234 }

/-- Coboundary `d₃ : C³(∂Δ⁵) → C⁴(∂Δ⁵)`; its 6 × 15 table equals the legacy `d3` row for row. -/
def s4_d3 (c : S4Cochain3) : S4Cochain4 :=
  { p01234 := c.t1234 - c.t0234 + c.t0134 - c.t0124 + c.t0123
    p01235 := c.t1235 - c.t0235 + c.t0135 - c.t0125 + c.t0123
    p01245 := c.t1245 - c.t0245 + c.t0145 - c.t0125 + c.t0124
    p01345 := c.t1345 - c.t0345 + c.t0145 - c.t0135 + c.t0134
    p02345 := c.t2345 - c.t0345 + c.t0245 - c.t0235 + c.t0234
    p12345 := c.t2345 - c.t1345 + c.t1245 - c.t1235 + c.t1234 }

/-- Transpose `∂₄ = d₃ᵀ : C₄(∂Δ⁵) → C₃(∂Δ⁵)` (boundary of a 4-chain). -/
def s4_d3T (c : S4Cochain4) : S4Cochain3 :=
  { t0123 := c.p01234 + c.p01235
    t0124 := -c.p01234 + c.p01245
    t0125 := -c.p01235 - c.p01245
    t0134 := c.p01234 + c.p01345
    t0135 := c.p01235 - c.p01345
    t0145 := c.p01245 + c.p01345
    t0234 := -c.p01234 + c.p02345
    t0235 := -c.p01235 - c.p02345
    t0245 := -c.p01245 + c.p02345
    t0345 := -c.p01345 - c.p02345
    t1234 := c.p01234 + c.p12345
    t1235 := c.p01235 - c.p12345
    t1245 := c.p01245 + c.p12345
    t1345 := c.p01345 - c.p12345
    t2345 := c.p02345 + c.p12345 }


def zeroS4_3 : S4Cochain3 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def zeroS4_4 : S4Cochain4 := ⟨0, 0, 0, 0, 0, 0⟩

theorem s4_cochain4_ext {a b : S4Cochain4}
    (h0 : a.p01234 = b.p01234) (h1 : a.p01235 = b.p01235) (h2 : a.p01245 = b.p01245)
    (h3 : a.p01345 = b.p01345) (h4 : a.p02345 = b.p02345) (h5 : a.p12345 = b.p12345) :
    a = b := by
  cases a; cases b
  simp only [S4Cochain4.mk.injEq]
  exact ⟨h0, h1, h2, h3, h4, h5⟩

def subS4 (a b : S4Cochain4) : S4Cochain4 :=
  ⟨a.p01234 - b.p01234, a.p01235 - b.p01235, a.p01245 - b.p01245, a.p01345 - b.p01345,
   a.p02345 - b.p02345, a.p12345 - b.p12345⟩

def l1S4 (a : S4Cochain4) : Int :=
  iabs a.p01234 + iabs a.p01235 + iabs a.p01245 + iabs a.p01345 + iabs a.p02345 +
    iabs a.p12345

def pairS4 (a u : S4Cochain4) : Int :=
  a.p01234 * u.p01234 + a.p01235 * u.p01235 + a.p01245 * u.p01245 + a.p01345 * u.p01345 +
    a.p02345 * u.p02345 + a.p12345 * u.p12345

def pairS4_3 (a b : S4Cochain3) : Int :=
  a.t0123 * b.t0123 + a.t0124 * b.t0124 + a.t0125 * b.t0125 + a.t0134 * b.t0134 +
    a.t0135 * b.t0135 + a.t0145 * b.t0145 + a.t0234 * b.t0234 + a.t0235 * b.t0235 +
    a.t0245 * b.t0245 + a.t0345 * b.t0345 + a.t1234 * b.t1234 + a.t1235 * b.t1235 +
    a.t1245 * b.t1245 + a.t1345 * b.t1345 + a.t2345 * b.t2345

/-- Unit box on a 4-chain of `∂Δ⁵`. -/
def boxS4 (u : S4Cochain4) : Prop :=
  iabs u.p01234 ≤ 1 ∧ iabs u.p01235 ≤ 1 ∧ iabs u.p01245 ≤ 1 ∧ iabs u.p01345 ≤ 1 ∧
    iabs u.p02345 ≤ 1 ∧ iabs u.p12345 ≤ 1

/-- `k` times the fundamental 4-cycle `v* = (-1, 1, -1, 1, -1, 1)` of `∂Δ⁵`. -/
def vMul (k : Int) : S4Cochain4 := ⟨-k, k, -k, k, -k, k⟩

/-- The legacy fundamental 4-cycle `v*`. -/
def vstar : S4Cochain4 := vMul 1

/-- Flux of a 4-cochain through the cavity: `⟨G, v*⟩` written out. -/
def s4Flux (G : S4Cochain4) : Int :=
  -G.p01234 + G.p01235 - G.p01245 + G.p01345 - G.p02345 + G.p12345

/-- Cone primitive from vertex `0`: the 3-cochain that puts `G` of each pentachoron through
`0` on its face opposite `0`, and `0` on every tetrahedron through `0`. -/
def primS4 (G : S4Cochain4) : S4Cochain3 :=
  { t0123 := 0, t0124 := 0, t0125 := 0, t0134 := 0, t0135 := 0, t0145 := 0, t0234 := 0,
    t0235 := 0, t0245 := 0, t0345 := 0,
    t1234 := G.p01234, t1235 := G.p01235, t1245 := G.p01245, t1345 := G.p01345,
    t2345 := G.p02345 }

theorem s4Flux_eq_pair_vstar (G : S4Cochain4) : s4Flux G = pairS4 G vstar := by
  simp only [s4Flux, pairS4, vstar, vMul, Int.mul_one, Int.mul_neg]
  omega

/-- Degree-4 chain law on `∂Δ⁵`: `d₃ ∘ d₂ = 0` for every 2-cochain. -/
theorem s4_d3_comp_d2_zero (F : S4Cochain2) : s4_d3 (s4_d2 F) = zeroS4_4 := by
  apply s4_cochain4_ext <;> simp only [s4_d3, s4_d2, zeroS4_4] <;> omega

/-- `d₃ᵀ v* = 0`: the legacy `v*` is a closed 4-chain. -/
theorem s4_d3T_vstar : s4_d3T vstar = zeroS4_3 := by decide

/-- Closed 4-chains of `∂Δ⁵` are exactly the integer multiples of `v*`. -/
theorem s4_closed_iff_multiple_vstar (u : S4Cochain4) :
    s4_d3T u = zeroS4_3 ↔ ∃ k : Int, u = vMul k := by
  constructor
  · intro h
    rcases u with ⟨a, b, c, d, e, f⟩
    simp only [s4_d3T, zeroS4_3, S4Cochain3.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
    refine ⟨f, ?_⟩
    apply s4_cochain4_ext <;> dsimp [vMul] <;> omega
  · rintro ⟨k, rfl⟩
    simp only [s4_d3T, vMul, zeroS4_3, S4Cochain3.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem s4_pair_d3_transpose (C : S4Cochain3) (u : S4Cochain4) :
    pairS4 (s4_d3 C) u = pairS4_3 C (s4_d3T u) := by
  simp only [pairS4, pairS4_3, s4_d3, s4_d3T, Int.add_mul, Int.sub_mul, Int.mul_add,
    Int.mul_sub, Int.mul_neg]
  omega

/-- Stokes on `∂Δ⁵`: every exact 4-cochain has zero flux through the cavity. -/
theorem s4_flux_d3_zero (C : S4Cochain3) : s4Flux (s4_d3 C) = 0 := by
  simp only [s4Flux, s4_d3]
  omega

/-- The cone primitive matches `G` on the five pentachora through `0` and leaves the flux
on `p12345`. -/
theorem s4_prim_residual (G : S4Cochain4) :
    subS4 G (s4_d3 (primS4 G)) = ⟨0, 0, 0, 0, 0, s4Flux G⟩ := by
  apply s4_cochain4_ext <;> simp only [subS4, s4_d3, primS4, s4Flux] <;> omega

/-- `H⁴(∂Δ⁵; ℤ)` read through the flux: `G` is exact iff `⟨G, v*⟩ = 0`, and then
`primS4 G` is a primitive. -/
theorem s4_exact_iff_flux_zero (G : S4Cochain4) :
    (s4Flux G = 0 ↔ s4_d3 (primS4 G) = G) ∧ (s4Flux G = 0 ↔ ∃ C : S4Cochain3, s4_d3 C = G) := by
  have r := s4_prim_residual G
  have hprim : s4Flux G = 0 ↔ s4_d3 (primS4 G) = G := by
    constructor
    · intro h0
      apply s4_cochain4_ext
      all_goals
        have := congrArg S4Cochain4.p01234 r
        have := congrArg S4Cochain4.p01235 r
        have := congrArg S4Cochain4.p01245 r
        have := congrArg S4Cochain4.p01345 r
        have := congrArg S4Cochain4.p02345 r
        have := congrArg S4Cochain4.p12345 r
        simp only [subS4] at *
        omega
    · intro heq
      rw [← heq]
      exact s4_flux_d3_zero _
  refine ⟨hprim, ⟨fun h0 => ⟨primS4 G, hprim.mp h0⟩, ?_⟩⟩
  rintro ⟨C, rfl⟩
  exact s4_flux_d3_zero C

/-- Weak `L¹` duality on `C⁴(∂Δ⁵)`: for every 4-cochain `G` and every 3-cochain `C`,
`|⟨G, v*⟩| ≤ ‖G - d₃ C‖₁`. -/
theorem s4_l1_weak_duality (G : S4Cochain4) (C : S4Cochain3) :
    iabs (s4Flux G) ≤ l1S4 (subS4 G (s4_d3 C)) := by
  have hs := s4_flux_d3_zero C
  simp only [l1S4, subS4]
  have a1 := le_iabs (G.p01234 - (s4_d3 C).p01234)
  have a2 := le_iabs (G.p01235 - (s4_d3 C).p01235)
  have a3 := le_iabs (G.p01245 - (s4_d3 C).p01245)
  have a4 := le_iabs (G.p01345 - (s4_d3 C).p01345)
  have a5 := le_iabs (G.p02345 - (s4_d3 C).p02345)
  have a6 := le_iabs (G.p12345 - (s4_d3 C).p12345)
  have b1 := neg_le_iabs (G.p01234 - (s4_d3 C).p01234)
  have b2 := neg_le_iabs (G.p01235 - (s4_d3 C).p01235)
  have b3 := neg_le_iabs (G.p01245 - (s4_d3 C).p01245)
  have b4 := neg_le_iabs (G.p01345 - (s4_d3 C).p01345)
  have b5 := neg_le_iabs (G.p02345 - (s4_d3 C).p02345)
  have b6 := neg_le_iabs (G.p12345 - (s4_d3 C).p12345)
  have c := iabs_cases (s4Flux G)
  simp only [s4Flux] at hs c ⊢
  omega

/-- Strong `L¹` duality on `C⁴(∂Δ⁵)`: `‖G - d₃ (primS4 G)‖₁ = |⟨G, v*⟩|`. -/
theorem s4_l1_strong_duality (G : S4Cochain4) :
    l1S4 (subS4 G (s4_d3 (primS4 G))) = iabs (s4Flux G) := by
  rw [s4_prim_residual]
  have h0 : iabs 0 = 0 := rfl
  simp only [l1S4, h0]
  omega

/-- LP weak duality on `∂Δ⁵`: every closed 4-chain in the unit box pairs with `G` to at
most `‖G - d₃ C‖₁`, for every `C`. -/
theorem s4_lp_weak_duality (G : S4Cochain4) (C : S4Cochain3) (u : S4Cochain4)
    (hclosed : s4_d3T u = zeroS4_3) (hbox : boxS4 u) :
    pairS4 G u ≤ l1S4 (subS4 G (s4_d3 C)) := by
  have key : pairS4 G u = pairS4 (subS4 G (s4_d3 C)) u + pairS4 (s4_d3 C) u := by
    simp only [pairS4, subS4, Int.sub_mul]
    omega
  rw [s4_pair_d3_transpose, hclosed] at key
  have z : pairS4_3 C zeroS4_3 = 0 := by
    simp only [pairS4_3, zeroS4_3, Int.mul_zero]; rfl
  rw [z, Int.add_zero] at key
  rw [key]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hbox
  simp only [pairS4, l1S4]
  have := mul_le_iabs_of_box (subS4 G (s4_d3 C)).p01234 u.p01234 h1
  have := mul_le_iabs_of_box (subS4 G (s4_d3 C)).p01235 u.p01235 h2
  have := mul_le_iabs_of_box (subS4 G (s4_d3 C)).p01245 u.p01245 h3
  have := mul_le_iabs_of_box (subS4 G (s4_d3 C)).p01345 u.p01345 h4
  have := mul_le_iabs_of_box (subS4 G (s4_d3 C)).p02345 u.p02345 h5
  have := mul_le_iabs_of_box (subS4 G (s4_d3 C)).p12345 u.p12345 h6
  omega

/-- The dual witness `sgn⟨G, v*⟩ · v*`. -/
def dualS4 (G : S4Cochain4) : S4Cochain4 :=
  if s4Flux G < 0 then vMul (-1) else vMul 1

/-- Dual attainment on `∂Δ⁵`: `±v*` is closed, in the unit box, and pairs with `G` to
`|⟨G, v*⟩|`. -/
theorem s4_dual_attained (G : S4Cochain4) :
    s4_d3T (dualS4 G) = zeroS4_3 ∧ boxS4 (dualS4 G) ∧ pairS4 G (dualS4 G) = iabs (s4Flux G) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold dualS4; split
    · exact (s4_closed_iff_multiple_vstar _).2 ⟨-1, rfl⟩
    · exact (s4_closed_iff_multiple_vstar _).2 ⟨1, rfl⟩
  · unfold dualS4; split <;> (unfold boxS4; decide)
  · unfold dualS4 iabs; split
    · simp only [pairS4, s4Flux, vMul, Int.mul_one, Int.mul_neg, Int.neg_neg]; omega
    · simp only [pairS4, s4Flux, vMul, Int.mul_one, Int.mul_neg]; omega

/-- `Φ₄` on `∂Δ⁵`: min over 3-cochains of the residual norm equals max over closed boxed
4-chains of the pairing, and both equal `|⟨G, v*⟩|`; the last conjunct states that the
witness `dualS4 G` is closed, in the unit box, and attains the maximum. -/
theorem s4_phi4_duality (G : S4Cochain4) :
    (∀ C : S4Cochain3, iabs (s4Flux G) ≤ l1S4 (subS4 G (s4_d3 C))) ∧
    l1S4 (subS4 G (s4_d3 (primS4 G))) = iabs (s4Flux G) ∧
    (∀ u : S4Cochain4, s4_d3T u = zeroS4_3 → boxS4 u → pairS4 G u ≤ iabs (s4Flux G)) ∧
    (s4_d3T (dualS4 G) = zeroS4_3 ∧ boxS4 (dualS4 G) ∧
      pairS4 G (dualS4 G) = iabs (s4Flux G)) := by
  refine ⟨s4_l1_weak_duality G, s4_l1_strong_duality G, ?_, s4_dual_attained G⟩
  intro u hc hb
  have := s4_lp_weak_duality G (primS4 G) u hc hb
  rw [s4_l1_strong_duality] at this
  exact this

/-- Legacy dossier `CLM-DEMO9-SIMPLEX5-B4-1-001` scaled by 6 (target `v*` for `G = v*/6`):
for every 3-cochain `C`, `‖v* - d₃ C‖₁ ≥ 6`, equality at `C* = 0`, the dual `v*` pairs to
`6`, and `v*` is not exact. -/
theorem s4_vstar_fixture :
    (∀ C : S4Cochain3, 6 ≤ l1S4 (subS4 vstar (s4_d3 C))) ∧
    l1S4 (subS4 vstar (s4_d3 zeroS4_3)) = 6 ∧
    pairS4 vstar vstar = 6 ∧
    ¬ ∃ C : S4Cochain3, s4_d3 C = vstar := by
  refine ⟨fun C => s4_l1_weak_duality vstar C, by decide, by decide, ?_⟩
  intro hex
  have h := (s4_exact_iff_flux_zero vstar).2.2 hex
  revert h; decide

/-- Unit cell: the indicator of `01234` has `Φ₄ = 1`, attained by the zero potential. -/
theorem s4_unit_cell_fixture :
    (∀ C : S4Cochain3, 1 ≤ l1S4 (subS4 ⟨1, 0, 0, 0, 0, 0⟩ (s4_d3 C))) ∧
    l1S4 (subS4 ⟨1, 0, 0, 0, 0, 0⟩ (s4_d3 zeroS4_3)) = 1 := by
  refine ⟨fun C => s4_l1_weak_duality ⟨1, 0, 0, 0, 0, 0⟩ C, by decide⟩

/-- Legacy near miss `near_miss_suboptimal_gauge` scaled by 6: the gauge `6 e_{0123}` leaves
primal value `16` against `Φ₄ = 6`. -/
theorem s4_near_miss_suboptimal_gauge :
    l1S4 (subS4 vstar (s4_d3 ⟨6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)) = 16 := by
  decide

/-- Legacy near miss `near_miss_non_closed_cycle`: the all-ones 4-chain is not closed;
closedness is needed in `s4_lp_weak_duality`, since it pairs to `6` with the all-ones target,
whose `Φ₄` is `0`. -/
theorem s4_near_miss_not_closed :
    s4_d3T ⟨1, 1, 1, 1, 1, 1⟩ ≠ zeroS4_3 ∧ boxS4 ⟨1, 1, 1, 1, 1, 1⟩ ∧
    pairS4 ⟨1, 1, 1, 1, 1, 1⟩ ⟨1, 1, 1, 1, 1, 1⟩ = 6 ∧
    l1S4 (subS4 ⟨1, 1, 1, 1, 1, 1⟩ (s4_d3 (primS4 ⟨1, 1, 1, 1, 1, 1⟩))) = 0 := by
  unfold boxS4; decide

/-- Legacy near miss `near_miss_dual_norm_violation`: `2 v*` is closed, leaves the box, and
pairs to `12` with `v*`, above `Φ₄(v*) = 6`; so the box is needed in `s4_lp_weak_duality`. -/
theorem s4_near_miss_box :
    s4_d3T (vMul 2) = zeroS4_3 ∧ ¬ boxS4 (vMul 2) ∧ pairS4 vstar (vMul 2) = 12 := by
  unfold boxS4; decide

/-! ## 3. Two disjoint hollow tetrahedra -/

/-- 1-cochain on two disjoint hollow tetrahedra (12 edges). -/
structure TwoShell1 where
  a0 : TetChain1
  a1 : TetChain1
  deriving DecidableEq, Repr

/-- 2-cochain on two disjoint hollow tetrahedra (8 faces). -/
structure TwoShell2 where
  s0 : TetChain2
  s1 : TetChain2
  deriving DecidableEq, Repr

def twoD1 (ω : TwoShell1) : TwoShell2 := ⟨tet_coboundary_d1 ω.a0, tet_coboundary_d1 ω.a1⟩

def subTwo (a b : TwoShell2) : TwoShell2 := ⟨subTet2 a.s0 b.s0, subTet2 a.s1 b.s1⟩

def l1Two (a : TwoShell2) : Int := l1Norm2 a.s0 + l1Norm2 a.s1

/-- Total flux through the outer pair of shells: the sum of the two shell charges. -/
def totalFlux (B : TwoShell2) : Int := bianchiCharge B.s0 + bianchiCharge B.s1

/-- Per-shell rooted primitive. -/
def primTwo (B : TwoShell2) : TwoShell1 := ⟨primHollowTet2 B.s0, primHollowTet2 B.s1⟩

/-- `B` is exact on the two shells iff each shell charge vanishes. -/
theorem two_cavity_exact_iff (B : TwoShell2) :
    (∃ ω : TwoShell1, twoD1 ω = B) ↔ bianchiCharge B.s0 = 0 ∧ bianchiCharge B.s1 = 0 := by
  constructor
  · rintro ⟨ω, rfl⟩
    exact ⟨(hollow_tet_exact_2cochain_iff_bianchi_zero _).2.2 ⟨ω.a0, rfl⟩,
      (hollow_tet_exact_2cochain_iff_bianchi_zero _).2.2 ⟨ω.a1, rfl⟩⟩
  · rintro ⟨h0, h1⟩
    refine ⟨primTwo B, ?_⟩
    rcases B with ⟨b0, b1⟩
    simp only [twoD1, primTwo, TwoShell2.mk.injEq]
    exact ⟨(hollow_tet_exact_2cochain_iff_bianchi_zero b0).1.1 h0,
      (hollow_tet_exact_2cochain_iff_bianchi_zero b1).1.1 h1⟩

/-- Weak `L¹` duality on two shells: `|q₀| + |q₁| ≤ ‖B - d₁ ω‖₁` for every `B` and `ω`. -/
theorem two_cavity_l1_weak_duality (B : TwoShell2) (ω : TwoShell1) :
    iabs (bianchiCharge B.s0) + iabs (bianchiCharge B.s1) ≤ l1Two (subTwo B (twoD1 ω)) := by
  have h0 := hollow_tet_l1_weak_duality B.s0 ω.a0
  have h1 := hollow_tet_l1_weak_duality B.s1 ω.a1
  simp only [l1Two, subTwo, twoD1]
  omega

/-- Strong `L¹` duality on two shells: the per-shell primitives attain `|q₀| + |q₁|`. -/
theorem two_cavity_l1_strong_duality (B : TwoShell2) :
    l1Two (subTwo B (twoD1 (primTwo B))) =
      iabs (bianchiCharge B.s0) + iabs (bianchiCharge B.s1) := by
  simp only [l1Two, subTwo, twoD1, primTwo]
  rw [hollow_tet_l1_strong_duality, hollow_tet_l1_strong_duality]

/-- Every exact target has zero total flux. -/
theorem two_cavity_total_flux_of_exact (ω : TwoShell1) : totalFlux (twoD1 ω) = 0 := by
  have h := (two_cavity_exact_iff (twoD1 ω)).1 ⟨ω, rfl⟩
  simp only [totalFlux]
  omega

/-- The total flux only bounds `Φ₂` from below. -/
theorem two_cavity_total_flux_le_phi2 (B : TwoShell2) :
    iabs (totalFlux B) ≤ iabs (bianchiCharge B.s0) + iabs (bianchiCharge B.s1) := by
  have a := le_iabs (bianchiCharge B.s0)
  have b := neg_le_iabs (bianchiCharge B.s0)
  have c := le_iabs (bianchiCharge B.s1)
  have d := neg_le_iabs (bianchiCharge B.s1)
  have e := iabs_cases (totalFlux B)
  simp only [totalFlux] at e ⊢
  omega

/-- Legacy target `poison_cancelling_flux_01`. -/
def poisonB : TwoShell2 := ⟨⟨1, -1, 1, -1⟩, ⟨-1, 1, -1, 1⟩⟩

def zeroTwo1 : TwoShell1 := ⟨zeroTet1, zeroTet1⟩

/-- `poison_cancelling_flux_01`: shell charges `+4` and `-4`, total flux `0`, not exact, and
`Φ₂ = 8` attained by the zero potential. -/
theorem poison_cancelling_flux_fixture :
    bianchiCharge poisonB.s0 = 4 ∧ bianchiCharge poisonB.s1 = -4 ∧ totalFlux poisonB = 0 ∧
    (¬ ∃ ω : TwoShell1, twoD1 ω = poisonB) ∧
    (∀ ω : TwoShell1, 8 ≤ l1Two (subTwo poisonB (twoD1 ω))) ∧
    l1Two (subTwo poisonB (twoD1 zeroTwo1)) = 8 := by
  refine ⟨by decide, by decide, by decide, ?_, fun ω => two_cavity_l1_weak_duality poisonB ω,
    by decide⟩
  intro hex
  have h := (two_cavity_exact_iff poisonB).1 hex
  revert h; decide

/-- A total-flux test is unsound on two cavities: some target has zero total flux and is
not exact. -/
theorem total_flux_test_unsound :
    ∃ B : TwoShell2, totalFlux B = 0 ∧ ¬ ∃ ω : TwoShell1, twoD1 ω = B :=
  ⟨poisonB, poison_cancelling_flux_fixture.2.2.1, poison_cancelling_flux_fixture.2.2.2.1⟩

end WitnessedDifference.HollowSphereDualities
