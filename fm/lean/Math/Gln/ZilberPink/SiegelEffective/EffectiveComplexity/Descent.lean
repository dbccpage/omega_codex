import Gln.ZilberPink.SiegelEffective.EffectiveStatements.ComplexityDescent
import Gln.ZilberPink.SiegelEffective.EffectiveStatements.ComplexityEstimate
import Gln.ZilberPink.SiegelEffective.EffectiveSizes.SiegelQuadraticForm
import Gln.ZilberPink.SiegelEffective.EffectiveSizes.IntegralMatrices
import Gln.ZilberPink.MumfordTateComplexity.Descent.AdmissibleAlgebras

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.MumfordTateComplexityBound.T
open Matrix Complex Filter Topology Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]


theorem effective_entry_bound_of_trace_sq_le {c : ℝ} (hc : 0 < c) {R₀ : ℕ} (hR : SiegelEffective.Big R₀) (hκ : Fintype.card κ ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ C : ℝ, C ≤ SiegelEffective.E 5 R₀ ∧ ∀ (Q : Matrix κ κ ℝ) χ
    (A : Matrix κ κ ℤ) (ε ν : ℝ), ComparableToWeights c Q χ → 0 < ν → (intMatrixToReal A)ᵀ * Q = ε • (Q * intMatrixToReal A) →
    ε * (intMatrixToReal A * intMatrixToReal A).trace ≤ ν → ∀ i j, |(A i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, b1, H⟩ := integral_matrix_bound_weighted_form κ c hc R₀ hR hκ hcR
  obtain ⟨_, -, -, H'⟩ := inverse_bound_of_comparable_diagonal κ c hc R₀ hR hκ hcR
  refine ⟨C, b1, fun Q χ A ε ν w hν h1 h2 => ?_⟩
  have u := (isUnit_iff_isUnit_det _).1 (H' Q χ w).1.isUnit
  refine H Q χ ν {A} w hν (fun B hB => ?_) A rfl ?_
  · rwa [hB, h1, trace_mul_comm, smul_mul_assoc, mul_smul_comm, mul_assoc,
      nonsing_inv_mul_cancel_left _ _ u, trace_smul]
  · rw [mul_assoc, h1, mul_smul_comm, nonsing_inv_mul_cancel_left _ _ u]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, rfl, rfl⟩)

theorem effective_pair_entry_bound_of_trace_le (s3 : S3) {c : ℝ} (hc : 0 < c) {R₀ : ℕ} (hR : SiegelEffective.Big R₀) (hκ : Fintype.card (κ ⊕ κ) ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ C : ℝ, C ≤ SiegelEffective.E 5 R₀ ∧ ∀ (Q Q' : Matrix κ κ ℝ) χ χ'
    (B B' : Matrix κ κ ℤ) (ν : ℝ), ComparableToWeights c Q χ → ComparableToWeights c Q' χ' → 0 < ν → Q * intMatrixToReal B' = (Q' * intMatrixToReal B)ᵀ →
    2 * (intMatrixToReal B' * intMatrixToReal B).trace ≤ ν → ∀ i j, |(B i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, b1, H⟩ := effective_entry_bound_of_trace_sq_le (κ := κ ⊕ κ) hc hR hκ hcR
  refine ⟨C, b1, fun Q Q' χ χ' B B' ν w w' hν h1 h2 i j => ?_⟩
  have e : intMatrixToReal (fromBlocks 0 B' B 0) = fromBlocks 0 (intMatrixToReal B') (intMatrixToReal B) 0 := by
    simp [intMatrixToReal, fromBlocks_map]
  have h3 := congrArg transpose h1
  rw [transpose_transpose, transpose_mul, w.1.eq] at h3
  rw [transpose_mul, w'.1.eq] at h1
  refine H _ _ (fromBlocks 0 B' B 0) 1 ν ((s3 κ κ c Q χ hc w).2 Q' χ' w').2 hν
    (by simp [e, fromBlocks_transpose, fromBlocks_multiply, h1, h3]) ?_ (.inr i) (.inl j)
  rw [e, fromBlocks_multiply, show ∀ a b c d : Matrix κ κ ℝ, (fromBlocks a b c d).trace =
    a.trace + d.trace from fun _ _ _ _ => Fintype.sum_sum_type _]
  simpa [trace_mul_comm (intMatrixToReal B), two_mul] using h2

end

theorem exists_weight_effective (s3 : S3) {c : ℝ} (hc : 0 < c) {R₀ : ℕ} (hR : SiegelEffective.Big R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ c' : ℝ, c'⁻¹ ≤ SiegelEffective.E 4 R₀ ∧ 0 < c' ∧ ∀ τ : Pt g,
    Reduced c τ → ∃ χ, ComparableToWeights c' (qf τ ⊗ₖ (qf τ)⁻¹) χ := by
  obtain ⟨a, b1, ha, H⟩ := siegel_quadratic_form_comparable_of_reduced g c hc R₀ hR hκ hcR
  obtain ⟨b, b2, hb, H'⟩ := inverse_bound_of_comparable_diagonal (SymplecticIndex g) a ha _ (hR.E 2) (SiegelEffective.up (SiegelEffective.io1 hR hκ)) b1
  rw [SiegelEffective.E_E] at b2
  have := lt_min ha hb
  exact ⟨_, SiegelEffective.le_E_succ_of_realScaleLe (k := 3) hR (by have := SiegelEffective.inv_min_le (SiegelEffective.upR (k := 3) b1) (SiegelEffective.upR b2); repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num),
    pow_pos this 2, fun τ h => ⟨_, ((s3 _ _ _ _ _ this ((s3 _ Unit _ _ _ ha (H τ h).1).1 _ this
    (min_le_left _ _))).2 _ _ ((s3 _ Unit _ _ _ hb (H' _ _ (H τ h).1).2).1 _ this (min_le_right _ _))).1⟩⟩

theorem effectiveReducedPairBound_of_lemmas (h1 : L1) (h2 : L2) (h5 : L5) (s3 : S3) : EffectiveReducedPairBound := fun g c hc R₀ hR hκ hcR => by
  obtain ⟨c', b1, hc', w⟩ := exists_weight_effective (g := g) s3 hc hR hκ hcR
  obtain ⟨C, b2, H⟩ := effective_pair_entry_bound_of_trace_le (κ := SymplecticIndex g × SymplecticIndex g) s3 hc' (hR.E 4) (SiegelEffective.up (SiegelEffective.io3 hR hκ)) b1
  rw [SiegelEffective.E_E] at b2
  refine ⟨C * (2 * (Fintype.card (SymplecticIndex g × SymplecticIndex g) + 1)), SiegelEffective.mul_le_E_succ_of_realScaleLe (k := 11) hR (SiegelEffective.upR b2) (by positivity) (by have := SiegelEffective.up (k := 11) (SiegelEffective.io2 hR hκ); repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num),
    fun 𝔫 𝔷 τ τ' γ D v r hn hz hc hw r' p a b i j => ?_⟩
  clear b1 b2 hcR hκ hR
  obtain ⟨χ, w1⟩ := w τ r
  obtain ⟨χ', w2⟩ := w _ r'
  obtain ⟨q0, -, -, -, -, q⟩ := h5 g 𝔷 τ hz
  obtain ⟨q1, q2, q3, -⟩ : (∀ Y, app (intMatrixToReal v) Y ∈ rs 𝔷) ∧ (∀ Y ∈ rs 𝔷, app (intMatrixToReal v) Y = (D : ℝ) • Y) ∧
    (∀ Y Z, (app (intMatrixToReal v) Y * Z).trace = (Y * app (intMatrixToReal v) Z).trace) ∧ _ := q D v p
  have D0 : (0 : ℝ) < D := Nat.cast_pos.2 p.1
  have kr : ∀ P Q : Mat g ℤ, intMatrixToReal (P ⊗ₖ Qᵀ) = intMatrixToReal P ⊗ₖ (intMatrixToReal Q)ᵀ := fun P Q =>
    Matrix.ext fun _ _ => Int.cast_mul _ _
  have i1 := inv_mulR γ
  have := H _ _ χ χ' (γ.1 ⊗ₖ γ⁻¹.1ᵀ * v) (v * γ⁻¹.1 ⊗ₖ γ.1ᵀ)
    (2 * (Fintype.card (SymplecticIndex g × SymplecticIndex g) + 1) * D ^ 2) w1 w2 (by positivity) (tensor_eq_transpose_of_trace_eq fun Y Z => ?_) ?_
    (i, j) (a, b)
  · rwa [← app_single (γ.1 ⊗ₖ γ⁻¹.1ᵀ * v), app_mul, app_kron, transpose_transpose, ← mul_assoc C] at this
  · simp only [intMatrixToReal_mul, kr, app_mul, app_kron, transpose_transpose]
    rw [adj h1 r.1 (isSp_of_mem_realSpan₂ hz.2.1 (q1 _)), adj h1 r'.1 (isSymplecticLie_conj₂ γ (isSp_of_mem_realSpan₂ hz.2.1 (q1 _))), cx_act_eq_conj h2 γ hw.1]
    have k : ∀ W ∈ rs 𝔷, (cx τ' - cx τ) * W = W * (cx τ' - cx τ) := fun W hW => commute_of_mem_rs (fun B hB =>
      (commute_of_mem_rs (fun A hA => by rw [← toR_mul, ← toR_mul, hc A hA B hB]) hw.2).symm) hW
    have k1 : ∀ W ∈ rs 𝔷, cx τ' * W * cx τ' = cx τ * W * cx τ := fun W hW => by
      have j := ((h1 g).1 τ r.1).1
      have j' := ((h1 g).1 τ' hw.1).1
      refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
      simp only [two_smul]
      linear_combination (norm := noncomm_ring) (j' - j) * W + W * (j' - j) - cx τ' * k W hW +
        k W hW * cx τ' - k _ (commutator_mem_realSpan hz hW)
    have k2 : ∀ Y Z, D * (cx τ * app (intMatrixToReal v) Y * cx τ * Z).trace =
        (cx τ * app (intMatrixToReal v) Y * (cx τ * app (intMatrixToReal v) Z)).trace := fun Y Z => by
      rw [← mul_assoc, ← q3, q2 _ (q0 _ (q1 Y)), smul_mul_assoc, trace_smul, smul_eq_mul]
    refine mul_left_cancel₀ D0.ne' ?_
    rw [k2, trace_mul_comm, ← k2, ← k1 _ (q1 Y), ← mul_assoc _ _ (intMatrixToReal γ.1), trace_mul_comm]
    simp only [← mul_assoc, show ∀ x, x * intMatrixToReal γ⁻¹.1 * intMatrixToReal γ.1 = x from fun x => by
      rw [mul_assoc, i1, mul_one]]
  · have e : intMatrixToReal v * intMatrixToReal v = (D : ℝ) • intMatrixToReal v := Matrix.ext fun p q => by
      rw [← app_single (intMatrixToReal v * intMatrixToReal v), app_mul, q2 _ (q1 _), Matrix.smul_apply, app_single, Matrix.smul_apply]
    have := idem (P := (D : ℝ)⁻¹ • intMatrixToReal v) (by
      rw [smul_mul_assoc, mul_smul_comm, e, inv_smul_smul₀ D0.ne'])
    rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ D0] at this
    rw [intMatrixToReal_mul, intMatrixToReal_mul, kr, kr, mul_assoc (intMatrixToReal v), ← mul_assoc _ _ (intMatrixToReal v), ← mul_kronecker_mul,
      ← transpose_mul, i1, transpose_one, one_kronecker_one, one_mul, e, trace_smul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left this D0.le]

theorem exists_centraliser_denominator_bound (h1 : L1) (h3 : L3) (h4 : L4) (d1 : D1b) (z2 : MumfordTateComplexity.Z2n) (g6 : G6n) {c : ℝ} (hc : 0 < c)
    {R₀ : ℕ} (hR : SiegelEffective.Big R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ a : ℕ, a ≤ SiegelEffective.E 14 R₀ ∧ ∀ (𝔫 : Lie g) τ (X : ℕ) (x : ℝ), X + 2 ≤ x → Reduced c τ → Nor 𝔫 τ → Den (st 𝔫) X →
    ∃ (𝔷 : Lie g) (D : ℕ), Nor 𝔷 τ ∧ (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) ∧
      (∀ Y, IsSymplecticLie Y → (∀ A ∈ 𝔫, Y * toR A = toR A * Y) → Y ∈ rs 𝔷) ∧ Den (st 𝔷) D ∧ D ≤ x ^ a := by
  obtain ⟨κ, β1, H⟩ := g6 g c hc R₀ hR hκ hcR
  obtain ⟨b, β2, Z⟩ := z2 (SymplecticIndex g) _ (hR.E 1) (SiegelEffective.io1 hR hκ)
  rw [SiegelEffective.E_E] at β2
  obtain ⟨-, ⟨𝔰, s1, s2⟩, -, s3, -⟩ := h4 g
  refine ⟨(((κ + 2) * b + 2) * b + 2) * κ, SiegelEffective.step (k := 13) hR (by have := SiegelEffective.up (k := 13) β2; repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num),
    fun 𝔫 τ X x hx r n d => ?_⟩
  clear β1 β2 hcR hκ hR
  obtain ⟨𝔷, z1, z3⟩ := s3 (st 𝔫)
  have n' : Nor (𝔰 ⊓ 𝔷) τ := ⟨r.1, fun A hA => (s1 A).1 hA.1, fun A hA => (realSpan_inf₃ h4 _ _).ge
    ⟨((h3 g).2.2 𝔰).2.2.1 _ ((s2 _).2 ((h1 g).1 τ r.1).2.1) _ (toR_mem_rs₃ hA.1), (z3 _).2 fun B hB => by
      have k := (z3 _).1 (toR_mem_rs₃ hA.2)
      linear_combination (norm := noncomm_ring) cx τ * k B hB - k B hB * cx τ -
        commute_of_mem_rs k (n.2.2 B hB)⟩⟩
  obtain ⟨-, a1, a2⟩ := Z ((X + 2) ^ κ) (by positivity)
  obtain ⟨D, b1, b2⟩ := (H _ τ n').2 _ (by positivity) ((Z (((X + 2) ^ κ + 2) ^ b)
    (by positivity)).2.2 𝔰.toSubmodule 𝔷.toSubmodule (by
      convert a1 _ (d1 g).1 using 1
      refine Set.ext fun A => (s1 A).trans ?_
      change _ ↔ Aᵀ * toQ _ + toQ _ * A = 0
      rw [← zero_sub, toQ_sub, toQ_J, show toQ (0 : Mat g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
        zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, IsSymplecticLie]) (by
      convert (a2 𝔫.toSubmodule ⊥ ((H 𝔫 τ n).1 X r d) fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
      exact Set.ext fun A => (z1 A).trans (forall₂_congr fun B _ => sub_eq_zero.symm))).2.1
  have x2 : 2 ≤ x := le_trans (le_add_of_nonneg_left X.cast_nonneg) hx
  exact ⟨_, D, n', fun A hA B hB => ((z1 B).1 hB.2 A hA).symm, fun Y y1 y2 => (realSpan_inf₃ h4 _ _).ge
    ⟨(s2 Y).2 y1, (z3 Y).2 y2⟩, b1, b2.trans (up x2 (by positivity) (up x2 (by positivity)
      (up x2 (by positivity) (pow_le_pow_left₀ (by positivity) hx κ) b) b) κ)⟩

theorem t3n (h1 : L1) (h2 : L2) (h3 : L3) (h4 : L4) (h5 : L5) (h9 : L9) (h10 : TightHullExists) (h12 : LieTransportOfStructure)
    (ls : SiegelEffective.EffectiveProjectorSizeBound) (d1 : D1b) (z2 : MumfordTateComplexity.Z2n) (g6 : G6n) (ta : EffectiveReducedPairBound) (tb : T3b) : T3n :=
    fun g c hc R₀ hR hκ hcR => by
  obtain ⟨a, β0, Ha⟩ := exists_centraliser_denominator_bound (g := g) h1 h3 h4 d1 z2 g6 hc hR hκ hcR
  obtain ⟨C1, β1, H1⟩ := ta g c hc R₀ hR hκ hcR
  obtain ⟨C2, β2, H2⟩ : ∃ C : ℝ, C ≤ SiegelEffective.E 12 R₀ ∧ SiegelEffective.LemSat g c C := ⟨_, le_rfl, ls g c R₀ hR hκ hc hcR⟩
  obtain ⟨c', β3, hc', w⟩ := siegel_quadratic_form_comparable_of_reduced g c hc R₀ hR hκ hcR
  obtain ⟨C3, β4, H3⟩ := integral_matrix_bound_weighted_form (SymplecticIndex g) c' hc' _ (hR.E 2) (SiegelEffective.up (SiegelEffective.io1 hR hκ)) β3
  rw [SiegelEffective.E_E] at β4
  obtain ⟨k, β5, hk⟩ : ∃ k : ℕ, k ≤ SiegelEffective.E 12 R₀ ∧ max (max C1 C2) (max C3 1) < 2 ^ k := ⟨_, le_rfl,
    SiegelEffective.lt_two (max_le (max_le β1 β2) (max_le (SiegelEffective.upR β4) (inv_one.symm.trans_le (hR.E 12).inv_one)))⟩
  simp only [max_lt_iff] at hk
  let ι := Option ((SymplecticIndex g × SymplecticIndex g) × SymplecticIndex g × SymplecticIndex g ⊕ (SymplecticIndex g × SymplecticIndex g) × SymplecticIndex g × SymplecticIndex g ⊕ SymplecticIndex g × SymplecticIndex g)
  refine ⟨(k + (a + 1) * 2 + 2) * Fintype.card ι, SiegelEffective.step (k := 14) hR (by
    simp only [ι, Fintype.card_option, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; have := SiegelEffective.up (k := 14) β5; have := SiegelEffective.up0 14 hκ; repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num), fun τ X Y r => ?_⟩
  clear β0 β1 β2 β3 β4 β5 hcR hκ hR
  obtain ⟨S, S1, S2⟩ := count ((X + Y + 2) ^ (k + (a + 1) * 2)) (fun (d : ι → ℤ) (p : Pt g) =>
    ∃ 𝔩, Nor 𝔩 p ∧ IsProj 𝔩 X (of fun i j => d (some (.inr (.inl (i, j))))) ∧
      Pin 𝔩 (of fun i j => d (some (.inr (.inr (i, j))))) p ∧ (d none : ℝ) ≠ 0 ∧
      (d none : ℝ) • cx p - app (intMatrixToReal (of fun i j => d (some (.inl (i, j))))) (cx τ) ∈ rs 𝔩) (by
    rintro d p q ⟨𝔩, p1, p2, p3, p4, p5⟩ ⟨𝔩', q1, q2, q3, -, q5⟩
    obtain rfl := le_antisymm (proj_le h3 h5 p1 q1 p2 q2) (proj_le h3 h5 q1 p1 q2 p2)
    refine tb g 𝔩 _ q p q1 ⟨p1.1, ((rs 𝔩).smul_mem_iff p4).1 ?_⟩ q3 p3
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem p5 q5)
  refine ⟨S, S1.trans ?_, fun 𝔫 t τ' γ h d hw p hY r' => ?_⟩
  · rw [pow_mul _ (_ + 2), pow_add _ _ 2]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.one_le_pow (k + (a + 1) * 2) (X + Y + 2) (by omega)
    have := Nat.mul_le_mul_left ((X + Y + 2) ^ (k + (a + 1) * 2))
      (Nat.pow_le_pow_left (Nat.le_add_left 2 (X + Y)) 2)
    omega
  have X0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have Y0 : (0 : ℝ) ≤ Y := Y.cast_nonneg
  obtain ⟨𝔷, D, z1, z3, z4, z5, z6⟩ := Ha 𝔫 τ X (X + Y + 2) (by linarith) r h.1 d
  obtain ⟨v, pv⟩ := ((h5 g 𝔷 τ z1).2.2.2.1 D).1 z5
  obtain ⟨a1, -, a2⟩ := h12 g _ ((h2 g).2.1 γ).1
  obtain ⟨𝔩, cj⟩ := a1 𝔫
  obtain ⟨-, a3, a4⟩ := a2 _ _ cj
  have n' := (a4 τ' hw.1).1 ((h9 g 𝔫 τ h.1).2.1 τ' hw).1
  rw [← (h2 g).1] at n'
  obtain ⟨v', b1, b2⟩ := H2 𝔩 _ X r' n' (a3 γ rfl X d)
  have p' := pin_conj_act h2 cj hw.1 p
  refine S2 (fun o => o.elim D (Sum.elim (fun i => (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v) i.1 i.2)
    (Sum.elim (fun i => v' i.1 i.2) fun i => (γ.1 * t * γ⁻¹.1) i.1 i.2))) _ ?_
    ⟨𝔩, n', ⟨d.1, b2⟩, p', by simpa using z5.1.ne', ?_⟩
  · have x1 : (1 : ℝ) ≤ X + Y + 2 := by linarith
    have e1 := le_self_pow₀ x1 a.succ_ne_zero
    have e2 := z6.trans (pow_le_pow_right₀ x1 a.le_succ)
    have e3 := le_self_pow₀ (x1.trans e1) two_ne_zero
    have fin : ∀ {s C y : ℝ}, s ≤ C * y → C < 2 ^ k → 0 ≤ y → y ≤ ((X + Y + 2) ^ (a + 1)) ^ 2 →
        s ≤ ((X + Y + 2) ^ (k + (a + 1) * 2) : ℕ) := fun h0 h1 h2 h3 => h0.trans (by
      push_cast
      rw [pow_add _ k, pow_mul]
      exact mul_le_mul (h1.le.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) h3 h2
        (by positivity))
    rintro (_ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩)
    · exact fin (by simp) hk.2.2 D.cast_nonneg (e2.trans e3)
    · refine fin ?_ hk.1.1 (sq_nonneg _) (pow_le_pow_left₀ D.cast_nonneg e2 2)
      have := H1 𝔫 𝔷 τ τ' γ D v r h.1 z1 z3 hw r' pv j.1 j.2 i.1 i.2
      rwa [← transpose_transpose γ⁻¹.1, ← app_kron, ← app_mul, app_single] at this
    · exact fin (b1 i j) hk.1.2 (sq_nonneg _) (pow_le_pow_left₀ X0 (le_trans (by linarith) e1) 2)
    · have u := (isUnit_iff_isUnit_det _).1 ((h1 g).1 _ r'.1).2.2.1.isUnit
      have s : _ = _ := isSp_of_mem_realSpan₂ n'.2.1 (toR_mem_rs₃ p'.1)
      have s' := p'.2 _ p'.1 rfl
      rw [toR_toQ_eq_intMatrixToReal] at s s'
      have e : (intMatrixToReal (γ.1 * t * γ⁻¹.1))ᵀ * qf (act γ.1 τ') =
          -(qf (act γ.1 τ') * intMatrixToReal (γ.1 * t * γ⁻¹.1)) := by
        rw [qf]
        linear_combination (norm := noncomm_ring) -(s * cx (act γ.1 τ')) - J (Fin g) ℝ * s'
      refine fin (H3 _ _ (Y + 1) {γ.1 * t * γ⁻¹.1} (w _ r').1 (by linarith) (fun B hB => ?_) _ rfl ?_ i j)
        hk.2.1 (by linarith) (le_trans (by linarith) (e1.trans e3))
      · rw [hB, e, trace_mul_comm, neg_mul, mul_neg, mul_assoc (qf _), nonsing_inv_mul_cancel_left _ _ u,
          ← intMatrixToReal_mul, trace_neg, ← toR_toQ_eq_intMatrixToReal, trace_toR₂, toQ_trace, ← mul_assoc, trace_mul_comm]
        simp only [← mul_assoc, inv_mul, one_mul, show ∀ x, x * γ⁻¹.1 * γ.1 = x from fun x => by
          rw [mul_assoc, inv_mul, mul_one]]
        exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl)
      · rw [mul_assoc _ _ (qf _), e, mul_neg, nonsing_inv_mul_cancel_left _ _ u]
        exact neg_mem (Submodule.subset_span ⟨_, rfl, rfl⟩)
  · change ((D : ℤ) : ℝ) • _ - app (intMatrixToReal (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v)) _ ∈ _
    rw [intMatrixToReal_mul, app_mul, show intMatrixToReal (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ) = kroneckerMap (· * ·) (intMatrixToReal γ.1)
      (intMatrixToReal γ⁻¹.1)ᵀ from Matrix.ext fun _ _ => Int.cast_mul _ _, app_kron, transpose_transpose,
      cx_act_eq_conj h2 γ hw.1, ← smul_mul_assoc, ← mul_smul_comm, ← sub_mul, ← mul_sub, Int.cast_natCast]
    refine conj_mem_realSpan cj ?_
    simpa only [smul_sub, sub_add_sub_cancel] using add_mem (Submodule.smul_mem _ (D : ℝ) hw.2)
      (off h1 h5 h10 h z1 z3 z4 pv)

theorem exists_complexity_le_of_reduced_point (h4 : L4) (h9 : L9) (h11 : SpecialDomainsAdmissible) (z2 : MumfordTateComplexity.Z2n) (g6 : G6n) {c : ℝ} (hc : 0 < c)
    {R₀ : ℕ} (hR : SiegelEffective.Big R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ κ : ℕ, κ ≤ SiegelEffective.E 14 R₀ ∧ ∀ (𝔫 : Lie g) τ τ₁ X N₁, Reduced c τ₁ → Nor 𝔫 τ → 𝔫 ≤ mt τ → τ₁ ∈ ws 𝔫 τ → Den (st 𝔫) X →
      HasDerivedComplexity τ₁ N₁ → ∃ N, HasDerivedComplexity τ N ∧ N ≤ (X + N₁ + 2) ^ κ := by
  obtain ⟨κ, β1, H⟩ := g6 g c hc R₀ hR hκ hcR
  obtain ⟨b, β2, Z⟩ := z2 (SymplecticIndex g) _ (hR.E 1) (SiegelEffective.io1 hR hκ)
  rw [SiegelEffective.E_E] at β2
  refine ⟨(((κ + 2) * b + κ + 2) * b + κ + 2) * κ, SiegelEffective.step (k := 13) hR (by have := SiegelEffective.up (k := 13) β2; repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num),
    fun 𝔫 τ τ₁ X N₁ r n hm hw d ⟨𝔨, ⟨a1, a2⟩, d'⟩ => ?_⟩
  clear β1 β2 hcR hκ hR
  have n1 := ((h9 g 𝔫 τ n).2.1 τ₁ hw).1
  have key : ∀ x ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule,
      ∀ y ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule, ∃ a ∈ 𝔫, ∃ b ∈ 𝔨 ⊓ 𝔫.normalizer,
        ∃ b' ∈ 𝔨 ⊓ 𝔫.normalizer, x * y - y * x = a + (b * b' - b' * b) := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    refine ⟨_, sub_mem (add_mem (𝔫.lie_mem ha ha') ((𝔫.mem_normalizer_iff b).1 hb.2 a' ha'))
      ((𝔫.mem_normalizer_iff b').1 hb'.2 a ha), b, hb, b', hb', ?_⟩
    simp only [Ring.lie_def]
    noncomm_ring
  let 𝔥 : Lie g := { 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule with
    lie_mem' := fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
      exact Submodule.mem_sup.2 ⟨a, ha, _, (𝔨 ⊓ 𝔫.normalizer).lie_mem hb hb', e.symm⟩ }
  have ad : Adm 𝔥 τ := ⟨n.1, fun x hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    have s1 : _ = _ := n.2.1 a ha
    have s2 : _ = _ := a1.2.1 b hb.1
    rw [IsSymplecticLie, transpose_add]
    linear_combination (norm := noncomm_ring) s1 + s2, sub_sub_cancel (cx τ₁) (cx τ) ▸ sub_mem
      (realSpan_mono₄ (𝔩' := 𝔥) (fun _ h => Submodule.mem_sup_right h) ((realSpan_inf₃ h4 _ _).ge
        ⟨a1.2.2, ((h4 g).2.2.1 𝔫 _).2 n1.2.2⟩))
      (realSpan_mono₄ (𝔩' := 𝔥) (fun _ h => Submodule.mem_sup_left h) hw.2)⟩
  have X0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have N0 : (0 : ℝ) ≤ N₁ := N₁.cast_nonneg
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = X + N₁ + 2 := ⟨_, rfl⟩
  have x2 : 2 ≤ x := by linarith
  have x1 := one_le_two.trans x2
  have xp := fun a => pow_nonneg (zero_le_one.trans x1) a
  have mo : ∀ {U : Set (Mat g ℚ)} {y : ℝ} {e a a' : ℕ}, MumfordTateComplexity.Small U ((y + 2) ^ e) → 0 ≤ y →
      (y + 2) ^ e ≤ x ^ a → a ≤ a' → MumfordTateComplexity.Small U (x ^ a') := fun h h0 h1 h2 =>
    (Z _ (by positivity)).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  have s1 := fun a => mo (a' := a + κ) ((H 𝔫 τ₁ n1).1 X r d) X0
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ a)
  have s2 := mo ((H 𝔨 τ₁ ((h11 g τ₁).2.1 𝔨 a1).1).1 N₁ r d') N0
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ ((κ + 2) * b))
  have s3 := mo ((Z _ (xp _)).2.2 𝔫.toSubmodule 𝔫.toSubmodule (s1 0) (s1 0)).2.2 (xp _)
    (up x2 (xp _) (by rw [zero_add]) b) (Nat.le_add_right _ κ)
  have s4 := mo ((Z _ (xp _)).2.2 𝔨.toSubmodule 𝔫.normalizer.toSubmodule s2 (by
    convert s3 using 1
    exact Set.ext fun A => 𝔫.mem_normalizer_iff A)).2.1 (xp _) (up x2 (xp _) le_rfl b)
      (Nat.le_add_right _ κ)
  obtain ⟨N, b1, b2⟩ := (H 𝔥 τ ((h11 g τ).2.1 𝔥 ad).1).2 _ (xp _)
    ((Z _ (xp _)).2.2 𝔫.toSubmodule (𝔨 ⊓ 𝔫.normalizer).toSubmodule (s1 _) s4).1
  refine ⟨N, ⟨𝔥, ⟨ad, fun x hx y hy => ?_⟩, b1⟩, ?_⟩
  · obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
    exact e ▸ add_mem (hm ha) (((h4 g).2.2.2.2 τ₁ hw.1).2 _ (sub_add_cancel (cx τ₁) (cx τ) ▸ add_mem
      (realSpan_mono₄ hm hw.2) ((h4 g).2.2.2.2 τ n.1).1.2.2) (a2 b hb.1 b' hb'.1))
  · exact_mod_cast hx ▸ b2.trans (up x2 (xp _) le_rfl κ)

theorem t6x (h2 : L2) (h4 : L4) (h9 : L9) (h11 : SpecialDomainsAdmissible) (h12 : LieTransportOfStructure) (z2 : MumfordTateComplexity.Z2n) (g4 : G4)
    (g6 : G6n) {c : ℝ} (hc : 0 < c) (R : ∀ τ ∈ siegel g, ∃ γ : Sp g, Reduced c (act γ.1 τ))
    {R₀ : ℕ} (hR : SiegelEffective.Big R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) : ∃ κ : ℕ, κ ≤ SiegelEffective.E 14 R₀ ∧
    ∀ (𝔫 : Lie g) τ τ₁ X N₁, Nor 𝔫 τ → 𝔫 ≤ mt τ → τ₁ ∈ ws 𝔫 τ → Den (st 𝔫) X →
      HasDerivedComplexity τ₁ N₁ → ∃ N, HasDerivedComplexity τ N ∧ N ≤ (X + N₁ + 2) ^ κ := by
  obtain ⟨κ, β, H⟩ := exists_complexity_le_of_reduced_point (g := g) h4 h9 h11 z2 g6 hc hR hκ hcR
  refine ⟨κ, β, fun 𝔫 τ τ₁ X N₁ n hm hw d x => ?_⟩
  obtain ⟨γ, r⟩ := R τ₁ hw.1
  have s := ((h2 g).2.1 γ).1
  obtain ⟨a1, a0, a2⟩ := h12 g _ s
  obtain ⟨𝔩, cj⟩ := a1 𝔫
  obtain ⟨-, a3, a4⟩ := a2 _ _ cj
  obtain ⟨a5, -, -, a6, -⟩ := a4 τ n.1
  have u : IsUnit (toQ γ.1).det := SymplecticGroup.symplectic_det s
  obtain ⟨N, b1, b2⟩ := H 𝔩 _ _ X N₁ r (a5 n) (fun A hA => by
    have e : toQ γ.1 * ((toQ γ.1)⁻¹ * (A * toQ γ.1)) * (toQ γ.1)⁻¹ = A := by
      rw [mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv_cancel_right _ _ u]
    exact e ▸ ((a0 τ n.1).1 _).1 (hm ((cj _).2 (e.symm ▸ hA)))) (a6.subset ⟨τ₁, hw, ((h2 g).1 _ _).symm⟩)
    (a3 γ rfl X d) ((g4 g γ τ₁).1 N₁ x)
  have := (g4 g γ⁻¹ _).1 N b1
  rw [(h2 g).1, ← (((h2 g).2.2.2 _ s).2 τ n.1).2.2 _ ((h2 g).2.1 γ⁻¹).1, ← toQ_mul, inv_mul, toQ_one,
    ((h2 g).2.2.1 τ).1] at this
  exact ⟨N, this, b2⟩

theorem g8n (h4 : L4) (h11 : SpecialDomainsAdmissible) (d1 : D1b) (z2 : MumfordTateComplexity.Z2n) (g6 : G6n) (g7 : G7) : G8n :=
    fun g c hc R₀ hR hκ hcR => by
  obtain ⟨κ, β1, H⟩ := g6 g c hc R₀ hR hκ hcR
  obtain ⟨b, β2, Z⟩ := z2 (SymplecticIndex g) _ (hR.E 1) (SiegelEffective.io1 hR hκ)
  rw [SiegelEffective.E_E] at β2
  obtain ⟨-, ⟨𝔰, s1, -⟩, -, s3, s4⟩ := h4 g
  refine ⟨(((b + 1 + 2) * b + b + 2) * b + κ + 2) * κ, SiegelEffective.step (k := 13) hR (by have := SiegelEffective.up (k := 13) β2; repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num),
    fun 𝔩 τ N X r h d hX sm => ?_⟩
  clear β1 β2 hcR hκ hR
  obtain ⟨𝔢, e1, -⟩ := s3 (st (mt τ))
  obtain ⟨𝔷, z1, -⟩ := s3 (st 𝔢)
  obtain ⟨m1, -⟩ := s4 τ r.1
  have e2 : ∀ A, A ∈ 𝔢 ↔ cx τ * toR A = toR A * cx τ := fun A => (e1 A).trans
    ⟨fun h => (commute_of_mem_rs (fun B hB => by rw [← toR_mul, h B hB, toR_mul]) m1.2.2).symm,
      fun h B hB => (mt_commute_of_cx_commute h4 r.1 h hB).symm⟩
  have key : ∀ x ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule,
      ∀ y ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule, x * y - y * x ∈ 𝔩 := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    rw [show (a + b) * (a' + b') - (a' + b') * (a + b) = a * a' - a' * a by
      linear_combination (norm := noncomm_ring) (e1 b).1 hb.2.1 a' (h.2.1 ha') -
        (e1 b').1 hb'.2.1 a (h.2.1 ha) + (z1 b).1 hb.2.2 b' hb'.2.1]
    exact 𝔩.lie_mem ha ha'
  let 𝔥 : Lie g := { 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule with
    lie_mem' := fun {x y} hx hy => Submodule.mem_sup_left (key x hx y hy) }
  have ad : Adm 𝔥 τ := ⟨r.1, fun x hx => (s1 x).1 (sup_le (a := 𝔩.toSubmodule)
    (b := (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule) (c := 𝔰.toSubmodule) (fun A hA => (s1 A).2 (h.1.1.2.1 A hA)) (fun A hA => hA.1) hx), realSpan_mono₄ (𝔩' := 𝔥) (fun A hA => by
      obtain ⟨B, b1, b2⟩ := (g7 g τ r.1).2.2.2.1 𝔩 h A hA
      have := sub_mem hA (h.2.1 b1)
      exact Submodule.mem_sup.2 ⟨B, b1, A - B, ⟨(s1 _).2 (m1.2.1 _ this), (e2 _).2 b2, (z1 _).2
        fun C hC => ((e1 C).1 hC _ this).symm⟩, add_sub_cancel _ _⟩) m1.2.2⟩
  have X0 := N.cast_nonneg.trans hX
  have x2 : 2 ≤ X + 2 := by linarith
  have x1 := one_le_two.trans x2
  have xp := fun a => pow_nonneg (zero_le_one.trans x1) a
  have mo : ∀ {U : Set (Mat g ℚ)} {y : ℝ} {a a' : ℕ}, MumfordTateComplexity.Small U y → 0 ≤ y →
      y ≤ (X + 2) ^ a → a ≤ a' → MumfordTateComplexity.Small U ((X + 2) ^ a') := fun h h0 h1 h2 =>
    (Z _ h0).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  replace sm : MumfordTateComplexity.Small (st 𝔢) X := by
    convert sm using 1
    refine Set.ext fun A => (e2 A).trans ?_
    change _ ↔ -cx τ * toR A = toR A * -cx τ
    rw [neg_mul, mul_neg, neg_inj]
  have t1 : MumfordTateComplexity.Small (st 𝔷) ((X + 2) ^ b) := by
    convert ((Z X X0).2.2 𝔢.toSubmodule ⊥ sm fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
    exact Set.ext fun A => (z1 A).trans (forall₂_congr fun B _ => sub_eq_zero.symm)
  have t2 : MumfordTateComplexity.Small (st 𝔰) ((X + 2) ^ b) := by
    convert (Z X X0).2.1 _ (d1 g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * toQ _ + toQ _ * A = 0
    rw [← zero_sub, toQ_sub, toQ_J, show toQ (0 : Mat g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, IsSymplecticLie]
  have t3 := mo ((Z _ (xp _)).2.2 𝔢.toSubmodule 𝔷.toSubmodule (mo (a := 1) sm X0 (by linarith)
    (Nat.le_add_left 1 b)) (mo t1 (xp _) le_rfl b.le_succ)).2.1 (by positivity) (up x2 (xp _) le_rfl b)
    (Nat.le_add_right _ b)
  have t4 := mo ((Z _ (xp _)).2.2 𝔰.toSubmodule (𝔢 ⊓ 𝔷).toSubmodule (mo t2 (xp _) le_rfl
    (Nat.le_add_left b _)) t3).2.1 (by positivity) (up x2 (xp _) le_rfl b) (Nat.le_add_right _ κ)
  obtain ⟨N', b1, b2⟩ := (H 𝔥 τ ((h11 g τ).2.1 𝔥 ad).1).2 _ (xp _) ((Z _ (xp _)).2.2 𝔩.toSubmodule
    (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule (mo ((H 𝔩 τ h.1.1).1 N r d) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ _)) t4).1
  exact ⟨N', ⟨𝔥, ⟨ad, fun x hx y hy => h.2.1 (key x hx y hy)⟩, b1⟩, b2.trans (up x2 (xp _) le_rfl κ)⟩

theorem t4n (h2 : L2) (d1 : D1b) (f1 : MumfordTateComplexity.F1) : T4n := fun g M c 𝒯 b hM R₀ hR β1 β2 => by
  classical
  have M8 : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (LevelCharacteristic g M → LevelCharacteristic g M)) ×ˢ
    Fintype.piFinset fun _ : LevelCharacteristic g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  have β3 : F.card ≤ (M ^ (2 * g)) ^ M ^ (2 * g) * (8 * M ^ 2) ^ M ^ (2 * g) := by
    simp only [F, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_piFinset, Finset.prod_const,
      Fintype.card_fin, Fintype.card_sum, ← two_mul]
    gcongr
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  refine ⟨F.card, β3.trans (SiegelEffective.step0 hR (by repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num)), fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, a4⟩ := f1 k (LevelCharacteristic g M × LevelCharacteristic g M) (fun p => ratio M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * thetaNull₂ M w.2 (w.1.1 p.2) / (w.1.2 p.1 * thetaNull₂ M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, κ0, v⟩ := m.val
      obtain ⟨π, ζ, z1, -, z2⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := z2 τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff M8.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 x2 using fun c : LevelCharacteristic g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (thetaNull₂ M τ c) = κ / s * (ξ c / ζ (f c) * thetaNull₂ M (act γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using z1 (f c)
        rw [x2] at this
        rw [s2, show σ (thetaNull₂ M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), act γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset M8 _).2 (by rw [div_pow, x1, z1, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [ratio, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero κ0 s0)]
  exact ⟨k₁, ⟨m.src, a1, a2 hζ, fun c₀ c => a4 (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩

end SiegelZilberPink.MumfordTateComplexityBound.T
