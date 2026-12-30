import Gln.Results.Clauses.EllipticCurves.ComplexMultiplication.SemisimplicitySteps

set_option autoImplicit false

noncomputable section

open Matrix Map UpperHalfPlane ModularForm Modular WeierstrassCurve Real
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Elliptic

open FontaineMazurTheory.Elliptic

theorem level_sep {N : ℕ} [NeZero N] {τ : ℍ} {M M' : MatMod N} (hτ : E₄ τ * E₆ τ ≠ 0) (h0 : ∀ a, M *ᵥ a = 0 ↔ M' *ᵥ a = 0)
    (h : ∀ a, fricke N (M *ᵥ a) τ = fricke N (M' *ᵥ a) τ) : M = M' ∨ M = -M' := by
  refine eq_or_eq_neg_of_separates h0 (r := fun a b => fricke N a τ = fricke N b τ) (fun a ha b hb hab => ?_) h
  refine (torsionValue_eq_iff (τ := τ) ha hb).1 ?_
  simp only [fricke] at hab
  exact mul_left_cancel₀ hτ ((div_left_inj' (discriminant_ne_zero τ)).1 hab)

theorem level_sep_all {N : ℕ} [NeZero N] {τ : ℍ} {M M' : MatMod N} (hτ : E₄ τ * E₆ τ ≠ 0)
    (h : ∀ f ∈ arithmeticModularFunctions N, f M τ = f M' τ) : M = M' ∨ M = -M' := by
  refine level_sep hτ (fun a => ?_) fun a => ?_
  · have := h _ (arithmeticModularFunctions.indicator_mem (fun Y => Y *ᵥ a = 0) fun g Y hg => mul_mulVec_eq_zero_iff a g Y hg)
    by_cases h1 : M *ᵥ a = 0 <;> by_cases h2 : M' *ᵥ a = 0
    · exact iff_of_true h1 h2
    · simp only [if_pos h1, if_neg h2, one_ne_zero] at this
    · simp only [if_neg h1, if_pos h2, zero_ne_one] at this
    · exact iff_of_false h1 h2
  · have := h _ (arithmeticModularFunctions.fricke_mem a)
    simp only [Pi.smul_apply, smul_eq_mul] at this
    have hN : ((6 * N : ℂ) ^ 2) ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 (NeZero.ne N)))
    exact mul_left_cancel₀ hN this

theorem level_mult {τ : ℍ} {A : MatInt} (hA : IsIsogeny A τ τ) : ∃ u : ℂ, ∀ v, latticePoint τ (A *ᵥ v) = u * latticePoint τ v := by
  refine ⟨A.adjugate 1 0 * (τ : ℂ) + A.adjugate 1 1, fun v => ?_⟩
  have := hA.adjugate.denom_mul_latticePoint v
  rw [adjugate_adjugate_fin_two] at this
  exact this.symm

theorem level_comm {τ : ℍ} {A B : MatInt} (hA : IsIsogeny A τ τ) (hB : IsIsogeny B τ τ) : A * B = B * A := by
  obtain ⟨u, hu⟩ := level_mult hA
  obtain ⟨w, hw⟩ := level_mult hB
  refine Matrix.toLin'.injective (LinearMap.ext fun v => latticePoint_injective τ ?_)
  simp only [toLin'_apply, ← mulVec_mulVec]
  rw [hu, hw, hw, hu]
  ring

theorem level_disc {τ : ℍ} {A : MatInt} (hA : IsIsogeny A τ τ) (hn : ∀ n : ℤ, A 1 0 * (τ : ℂ) + A 1 1 ≠ n) :
    A.trace ^ 2 ≠ 4 * A.det := by
  intro h
  have h1 := coe_moebiusAct hA.1 τ
  rw [hA.2, eq_div_iff (denom_ne_zero_of_det_pos hA.1 τ)] at h1
  rw [trace_fin_two, det_fin_two] at h
  have h2 : ((A 0 0 : ℂ) + A 1 1) ^ 2 = 4 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by exact_mod_cast h
  have h3 : (2 * (A 1 0 : ℂ) * τ + A 1 1 - A 0 0) ^ 2 = 0 := by linear_combination 4 * (A 1 0 : ℂ) * h1 + h2
  have h4 := congrArg Complex.im (pow_eq_zero_iff two_ne_zero |>.1 h3)
  have h5 : A 1 0 = 0 := by simpa [τ.im_pos.ne'] using h4
  exact hn (A 1 1) (by simp [h5])

theorem level_fricke {N : ℕ} {τ : ℍ} (V : WeierstrassCurve ℂ) {d : ℂ} (hd : d ≠ 0) (h₄ : d ^ 4 * V.c₄ = E₄ τ) (h₆ : d ^ 6 * V.c₆ = E₆ τ)
    (a : Fin 2 → ZMod N) : fricke N a τ = V.c₄ * V.c₆ / V.Δ * (torsionValue N a τ / d ^ 2 - V.b₂ / 12 + V.b₂ / 12) := by
  have hΔ : discriminant τ = d ^ 12 * V.Δ := by
    rw [discriminant_eq_E₄_cube_sub_E₆_sq, ← h₄, ← h₆]
    linear_combination -d ^ 12 / 1728 * V.c_relation
  have h0 : V.Δ ≠ 0 := fun h => discriminant_ne_zero τ (by rw [hΔ, h, mul_zero])
  simp only [fricke]
  rw [hΔ, ← h₄, ← h₆, sub_add_cancel]
  field_simp

theorem level_normalises {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (W : WeierstrassCurve K) [W.IsElliptic] {τ : ℍ}
    (hj : jInvariant τ = algebraMap K ℂ W.j) {d : ℂ} (hd : d ≠ 0) (h₄ : d ^ 4 * (W.baseChange ℂ).c₄ = E₄ τ)
    (h₆ : d ^ 6 * (W.baseChange ℂ).c₆ = E₆ τ) (hτ : E₄ τ * E₆ τ ≠ 0) {X : MatInt} (hX : IsIsogeny X τ τ) (N : ℕ) [NeZero N] :
    Normalises W X N := by
  have : (W.baseChange ℂ).IsElliptic := inferInstanceAs (W.map (algebraMap K ℂ)).IsElliptic
  have : Countable K := Algebra.EssFiniteType.countable ℚ K
  have : Countable (AlgebraicClosure K) := Set.countable_univ_iff.1
    ((Algebraic.countable K (AlgebraicClosure K)).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  let f : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  obtain ⟨e₀, he₀, hx₀⟩ := exists_isTorsionBasis (W.baseChange ℂ) τ hd h₄ h₆ N
  obtain ⟨e, he, hee⟩ := IsTorsionBasis.exists_map_eq (W := W) f he₀
  have hx : ∀ a ≠ 0, ∃ x y h, e a = .some x y h ∧ f x = torsionValue N a τ / d ^ 2 - (W.baseChange ℂ).b₂ / 12 := by
    intro a ha
    obtain ⟨y, hy, h⟩ := hx₀ a ha
    have h' := (hee a).trans h
    rcases hP : e a with _ | ⟨x', y', h''⟩
    · rw [hP] at h'
      cases h'
    · rw [hP, Affine.Point.map_some] at h'
      exact ⟨x', y', h'', rfl, (Affine.Point.some.inj h').1⟩
  refine ⟨e, he, fun g M hM => ?_⟩
  obtain ⟨σ, hσ⟩ := Complex.exists_ringEquiv_apply_eq (f : AlgebraicClosure K →+* ℂ)
    ((f : AlgebraicClosure K →+* ℂ).comp (g : AlgebraicClosure K →+* AlgebraicClosure K))
  have hσ' : ∀ x, σ (f x) = f (g x) := hσ
  have hK : ∀ k : K, σ (algebraMap K ℂ k) = algebraMap K ℂ k := fun k => by
    have := hσ' (algebraMap K _ k)
    rwa [AlgEquiv.commutes, AlgHom.commutes] at this
  have hjj : σ (jInvariant τ) = jInvariant τ := by rw [hj, hK]
  obtain ⟨M₀, hM₀⟩ := exists_isGaloisMatrix hjj N
  have inj : ∀ (A : MatMod N), IsUnit A → ∀ a, A *ᵥ a = 0 ↔ a = 0 := fun A hA a => by
    simpa using mul_mulVec_eq_zero_iff a A 1 hA
  have hu₀ : IsUnit M₀ := (isUnit_iff_isUnit_det _).2 hM₀.isUnit_det
  have hc : σ ((W.baseChange ℂ).c₄ * (W.baseChange ℂ).c₆ / (W.baseChange ℂ).Δ) =
      (W.baseChange ℂ).c₄ * (W.baseChange ℂ).c₆ / (W.baseChange ℂ).Δ := by
    simp only [baseChange, map_c₄, map_c₆, map_Δ, map_div₀, _root_.map_mul, hK]
  have hb : σ ((W.baseChange ℂ).b₂ / 12) = (W.baseChange ℂ).b₂ / 12 := by
    simp only [baseChange, map_b₂, map_div₀, map_ofNat, hK]
  have h1 : M.val = M₀ ∨ M.val = -M₀ := by
    refine level_sep hτ (fun a => (inj _ M.isUnit a).trans (inj _ hu₀ a).symm) fun a => ?_
    by_cases ha : a = 0
    · simp [ha]
    obtain ⟨x, y, h, hP, hfx⟩ := hx a ha
    obtain ⟨x', y', h', hP', hfx'⟩ := hx (M.val *ᵥ a) (mt (inj _ M.isUnit a).1 ha)
    have h2 := hM a
    rw [hP, hP'] at h2
    have h3 : g x = x' := (Affine.Point.some.inj h2).1
    rw [← hM₀.fricke_eq, level_fricke _ hd h₄ h₆, level_fricke _ hd h₄ h₆ a, ← hfx, ← hfx', _root_.map_mul, _root_.map_add, hc, hb, hσ', h3]
  obtain ⟨X', hX', -, hf⟩ := hM₀.exists_isIsogeny_map_apply_reduce_eq hX hjj
  have h2 := level_sep_all hτ fun F hF => (hM₀.map_apply hF (Modular.reduce N X)).symm.trans (hf F hF)
  have h3 : Commute (Modular.reduce N X') (Modular.reduce N X) := by
    rw [Commute, SemiconjBy, ← reduce_mul, ← reduce_mul, level_comm hX' hX]
  have h4 : M.val * Modular.reduce N X = Modular.reduce N X' * M.val ∨ M.val * Modular.reduce N X = -Modular.reduce N X' * M.val := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact .inl (by rw [h1, h2])
    · exact .inr (by rw [h1, h2, neg_mul])
    · exact .inl (by rw [h1, neg_mul, h2, mul_neg])
    · exact .inr (by rw [h1, neg_mul, h2, mul_neg, neg_mul])
  rcases h4 with h4 | h4
  · rw [h4, Units.mul_inv_cancel_right]
    exact h3
  · rw [h4, Units.mul_inv_cancel_right]
    exact h3.neg_left

theorem st_level : St_level := by
  intro K _ _ W _ e α ⟨hα, L, hg₂, hg₃, hL⟩ hc₄ hc₆ ℓ _
  let _ : Algebra K ℂ := e.toAlgebra
  obtain ⟨τ, hj⟩ := jInvariant_surjective (W.map e).j
  obtain ⟨d, hd, h₄, h₆⟩ := exists_E₄_E₆_eq hj
  obtain ⟨L', hL', hmem⟩ := exists_isPeriodPair (W.map e) τ hd h₄ h₆
  have hLL : L.lattice = L'.lattice := IsPeriodPair.lattice_eq (W := W.map e) ⟨hg₂, hg₃⟩ hL'
  obtain ⟨X, hX, hXα⟩ := exists_isIsogeny_of_mul_mem (τ := τ) (τ' := τ) (u := α) (by simpa using hα 0) fun z hz => by
    have := hL _ (hLL ▸ (hmem z).2 hz)
    rw [hLL, mul_left_comm] at this
    exact (hmem _).1 this
  have hτ : E₄ τ * E₆ τ ≠ 0 := by
    rw [← h₄, ← h₆, map_c₄, map_c₆]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hd) ((_root_.map_ne_zero e).2 hc₄))
      (mul_ne_zero (pow_ne_zero _ hd) ((_root_.map_ne_zero e).2 hc₆))
  exact ⟨X, level_disc hX (hXα ▸ hα), fun n => level_normalises W (hj.trans (map_j W e)) hd h₄ h₆ hτ hX _⟩

end MainClauses.ArithmeticGeometry.Elliptic
