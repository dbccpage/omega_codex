import BookedPhase.ProjEquiv

/-!
# Item 1: normalised maps, equal up to a global phase

Core Lean only. Intended axioms: at most `propext` and `Quot.sound`.

`run C` is the circuit with unnormalised Hadamards, so the normalised map is
`U_C = run C / (√2)^{h(C)}`, with `h(C) = hCount C`. The normalised maps of `C1` and `C2` agree up
to a scalar `z` of modulus one exactly when there are nonzero Gaussian integers `a, b` with

  a · run C1 = b · run C2      and      |a|² · 2^{h1} = |b|² · 2^{h2},

taking `z = (b / a) · (√2)^{h2 − h1}`. The second equation is `|z| = 1`. This integer encoding is
used as the semantics: no field containing √2 is needed, and nothing about `run` is assumed beyond
its definition.

`projEquivU` adds one exact integer check, `‖C2‖² · 2^{h1} = ‖C1‖² · 2^{h2}`, to the Round-20
procedure. `projEquivU_correct` proves it decides equality of the normalised maps up to a
unit-modulus scalar, for non-zero maps.
-/

namespace BookedPhase.Normalised
open BookedPhase.Kernel BookedPhase.AQEval BookedPhase.Clifford BookedPhase.AffineBook BookedPhase.Equiv BookedPhase.CircEquiv BookedPhase.Choi BookedPhase.ProjEquiv

def projEquivU (q : Nat) (C1 C2 : List Gate) : Bool :=
  projEquiv q C1 C2 &&
    ((choiEval q C2 C2).1 * 2 ^ hCount C1 == (choiEval q C1 C1).1 * 2 ^ hCount C2)

theorem nrm_scale {α : Type} (L : List α) (f g : α → GI) (a b : GI)
    (h : ∀ z, z ∈ L → gmul a (f z) = gmul b (g z)) :
    gn a * nrm L f = gn b * nrm L g := by
  unfold nrm
  rw [← isum_smul, ← isum_smul]
  apply isum_congr; intro z hz
  rw [← gn_mul, ← gn_mul, h z hz]

/-- NORMALISED EQUIVALENCE UP TO A GLOBAL PHASE, certified. -/
theorem projEquivU_correct (q : Nat) (C1 C2 : List Gate) (h1 : C1.all (gateOK q) = true)
    (h2 : C2.all (gateOK q) = true) :
    projEquivU q C1 C2 = true ↔
      (∃ x y, x ∈ allVecs q ∧ y ∈ allVecs q ∧ run C1 (basisState x) y ≠ gzero) ∧
      ∃ a b : GI, a ≠ gzero ∧ b ≠ gzero ∧
        (∀ x y, x ∈ allVecs q → y ∈ allVecs q →
          gmul a (run C1 (basisState x) y) = gmul b (run C2 (basisState x) y)) ∧
        gn a * 2 ^ hCount C1 = gn b * 2 ^ hCount C2 := by
  have hpe := projEquiv_correct q C1 C2 h1 h2
  unfold projEquivU
  rw [Bool.and_eq_true, hpe, beq_iff_eq, ← nrm_choi q C1 h1, ← nrm_choi q C2 h2]
  -- abbreviations
  have toPairs : ∀ a b : GI, (∀ x y, x ∈ allVecs q → y ∈ allVecs q →
      gmul a (run C1 (basisState x) y) = gmul b (run C2 (basisState x) y)) →
      ∀ p, p ∈ pairs q → gmul a (entry C1 p) = gmul b (entry C2 p) :=
    fun a b h p hp => h p.1 p.2 ((mem_pairs q p).mp hp).1 ((mem_pairs q p).mp hp).2
  generalize hN1 : nrm (pairs q) (entry C1) = N1
  generalize hN2 : nrm (pairs q) (entry C2) = N2
  generalize hcount1 : (2 : Int) ^ hCount C1 = P1
  generalize hcount2 : (2 : Int) ^ hCount C2 = P2
  have hP1 : 0 < P1 := by rw [← hcount1]; exact Int.pow_pos (by decide)
  have hP2 : 0 < P2 := by rw [← hcount2]; exact Int.pow_pos (by decide)
  constructor
  · rintro ⟨⟨hnz, a, b, ha, hb, h⟩, hN⟩
    -- a ‖f‖² relation, then rescale (a, b) by (b̄ … ) is not needed: use the CS witnesses directly
    have e1 := nrm_scale (pairs q) (entry C1) (entry C2) a b (toPairs a b h)
    rw [hN1, hN2] at e1
    have hN1pos : 0 < N1 := by
      rw [← hN1]; exact (nrm_pos_iff _ _).mpr (by
        obtain ⟨x, y, hx, hy, hne⟩ := hnz
        exact ⟨(x, y), (mem_pairs q _).mpr ⟨hx, hy⟩, hne⟩)
    -- |a|² N1 = |b|² N2 and N2 P1 = N1 P2 give |a|² P1 = |b|² P2
    refine ⟨hnz, a, b, ha, hb, h, ?_⟩
    have ga := gn_pos a ha
    have gb := gn_pos b hb
    generalize gn a = A at *
    generalize gn b = B at *
    -- A N1 = B N2 ;  N2 P1 = N1 P2   ⇒   N1 (A P1) = N1 (B P2)
    have : N1 * (A * P1) = N1 * (B * P2) := by
      have k1 : N1 * (A * P1) = (A * N1) * P1 := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      have k2 : N1 * (B * P2) = B * (N1 * P2) := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      rw [k1, k2, e1, ← hN]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    exact Int.eq_of_mul_eq_mul_left (by omega) this
  · rintro ⟨hnz, a, b, ha, hb, h, hab⟩
    refine ⟨⟨hnz, a, b, ha, hb, h⟩, ?_⟩
    have e1 := nrm_scale (pairs q) (entry C1) (entry C2) a b (toPairs a b h)
    rw [hN1, hN2] at e1
    have gb := gn_pos b hb
    generalize gn a = A at *
    generalize gn b = B at *
    -- B (N2 P1) = (A N1) P1 = N1 (A P1) = N1 (B P2) = B (N1 P2)
    have : B * (N2 * P1) = B * (N1 * P2) := by
      have k1 : B * (N2 * P1) = (B * N2) * P1 := by
        simp only [Int.mul_assoc]
      rw [k1, ← e1]
      have k2 : A * N1 * P1 = N1 * (A * P1) := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      rw [k2, hab]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    exact Int.eq_of_mul_eq_mul_left (by omega) this

/-! ## Fixtures: phase-equal, scale-equal, and scale-different -/

/-- `HH = I` as normalised maps. -/
theorem hh_id_U : projEquivU 1 [.H 0, .H 0] [] = true := by decide
/-- `(SH)^3 = e^{iπ/4} I` as normalised maps. -/
theorem sh3_id_U : projEquivU 1 [.H 0, .S 0, .H 0, .S 0, .H 0, .S 0] [] = true := by decide
/-- `S ≠ I`. -/
theorem s_vs_id_U : projEquivU 1 [.S 0] [] = false := by decide

end BookedPhase.Normalised
