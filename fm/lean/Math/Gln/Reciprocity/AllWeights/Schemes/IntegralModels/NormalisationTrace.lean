import Gln.Reciprocity.AllWeights.RigidGeometry.Normalisation.ProductDecomposition

noncomputable section

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

variable {R₀ R : Type} [CommRing R₀] [CommRing R] [Algebra R₀ R] [Module.Finite R₀ R]

namespace TraceAux

theorem eq_zero_of_natCast_pow_mul_eq_zero₂ {A : Type} [CommRing A] (tf : ∀ x : A, (p : A) * x = 0 → x = 0) (k : ℕ) (x : A) (h : (p : A) ^ k * x = 0) : x = 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih => exact ih (tf _ (by rw [← mul_assoc, ← pow_succ', h]))

theorem exists_uniform (D : R →ₗ[R₀] R) (h : ∀ x, ∃ b : ℕ, (p : R) ^ b * D x = 0) : ∃ b : ℕ, ∀ x, (p : R) ^ b * D x = 0 := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R₀) (M := R)
  choose b hb using h
  refine ⟨s.sup b, fun x => ?_⟩
  have hx : x ∈ Submodule.span R₀ (s : Set R) := hs ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' (Finset.le_sup (f := b) hx)
    rw [hc, pow_add, mul_assoc, hb, mul_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, mul_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, mul_smul_comm, hx, smul_zero]

theorem via_inj {A : Type} [CommRing A] (c : Closed p A) (y : R₀ →+* A) : Function.Injective (algebraMap A (Via p y)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨⟨_, k, rfl⟩, h⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (p : A)) (Via p y) a).1 ha
  exact eq_zero_of_natCast_pow_mul_eq_zero₂ c.tf k a h

def ext {A : Type} [CommRing A] (y : R₀ →+* A) (φ : R →ₗ[R₀] R₀) : Gen p R y →ₗ[Via p y] Via p y :=
  (TensorProduct.AlgebraTensorModule.rid R₀ (Via p y) (Via p y)).toLinearMap ∘ₗ φ.baseChange (Via p y)

omit [Fact p.Prime] [Module.Finite R₀ R] in
theorem ext_r {A : Type} [CommRing A] (y : R₀ →+* A) (φ : R →ₗ[R₀] R₀) (x : R) :
    ext y φ (Gen.r p R y x) = algebraMap A (Via p y) (y (φ x)) := by
  change TensorProduct.AlgebraTensorModule.rid R₀ (Via p y) (Via p y) (φ.baseChange (Via p y) (1 ⊗ₜ[R₀] x)) = _
  rw [LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_one]
  rfl

theorem exists_form {A : Type} [CommRing A] (c : Closed p A) (y : R₀ →+* A) (φ : R →ₗ[R₀] R₀) (k : ℕ)
    (hk : ∀ x : Hull p R y, (p : A) ^ k • x ∈ Submodule.span A (Set.range (Hull.r p R y))) :
    ∃ t : Hull p R y →ₗ[A] A, ∀ x, t (Hull.r p R y x) = (p : A) ^ k * y (φ x) := by
  let Φ : Hull p R y →ₗ[A] Via p y := (ext y φ).restrictScalars A ∘ₗ (Hull.val p R y).toLinearMap
  have hΦ : ∀ x, Φ (Hull.r p R y x) = algebraMap A (Via p y) (y (φ x)) := fun x => ext_r y φ x
  have hs : Submodule.span A (Set.range (Hull.r p R y)) ≤ (LinearMap.range (Algebra.linearMap A (Via p y))).comap Φ := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (hΦ x).symm⟩
  have ex : ∀ x, ∃ a : A, algebraMap A (Via p y) a = Φ ((p : A) ^ k • x) := fun x => hs (hk x)
  choose t ht using ex
  refine ⟨⟨⟨t, fun x z => via_inj c y ?_⟩, fun a x => via_inj c y ?_⟩, fun x => via_inj c y ?_⟩
  · rw [map_add, ht, ht, ht, smul_add, map_add]
  · change algebraMap A (Via p y) (t (a • x)) = algebraMap A (Via p y) (a * t x)
    rw [map_mul, ht, ht, smul_comm, Φ.map_smul a, Algebra.smul_def]
  · change algebraMap A (Via p y) (t _) = _
    rw [ht, map_smul, hΦ, map_mul, Algebra.smul_def]

theorem exists_trace (h : FiniteEtale p R₀ R) : ∃ k : ℕ, ∀ φ : R →ₗ[R₀] R₀, ∃ t : Trace p R₀ R,
    ∀ (A : Type) [CommRing A] (c : Closed p A) (y : R₀ →+* A) (x : R), t.t c y (Hull.r p R y x) = (p : A) ^ k * y (φ x) := by
  obtain ⟨k, hk⟩ := Hull.exists_bound h
  refine ⟨k, fun φ => ?_⟩
  choose t ht using fun (A : Type) [CommRing A] (c : Closed p A) (y : R₀ →+* A) => exists_form c y φ k (hk A c y)
  refine ⟨⟨fun {A} _ c y => t A c y, fun {A A'} _ _ c c' y y' g b hg hb x => ?_⟩, fun A _ c y x => ht A c y x⟩
  have sm : ∀ (a : A) z, b (a • z) = g a • b z := fun a z => by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hb.1]
  have key : ∀ z ∈ Submodule.span A (Set.range (Hull.r p R y)), t A' c' y' (b z) = g (t A c y z) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨z, rfl⟩ := hz
      rw [hb.2, ht, ht, ← hg, map_mul, map_pow, map_natCast, RingHom.comp_apply]
    | zero => simp
    | add z w _ _ hz hw => rw [map_add, map_add, map_add, map_add, hz, hw]
    | smul a z _ hz => rw [sm, map_smul, map_smul, hz, smul_eq_mul, smul_eq_mul, map_mul]
  have e := key _ (hk A c y x)
  rw [sm, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_mul, map_pow, map_natCast] at e
  exact sub_eq_zero.1 (eq_zero_of_natCast_pow_mul_eq_zero₂ c'.tf k _ (by rw [mul_sub, e, sub_self]))

end TraceAux

open TraceAux

theorem FiniteEtale.exists_dual (h : FiniteEtale p R₀ R) : ∃ (e m : ℕ) (ρ : Fin m → R) (φ : Fin m → R →ₗ[R₀] R₀),
    ∀ x, ∑ j, φ j x • ρ j = (p : R) ^ e * x := by
  have := h.noeth
  have := h.et
  have := Module.finitePresentation_of_finite R₀ R
  let L := Localization.Away (p : R)
  obtain ⟨m, f, g, e⟩ := Module.Flat.exists_factorization_of_finitePresentation
    (IsScalarTower.toAlgHom R₀ R L).toLinearMap
  obtain ⟨⟨_, a, rfl⟩, ha⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers (p : R))
    fun j => g (Finsupp.single j 1)
  choose ρ hρ using ha
  let φ : Fin m → R →ₗ[R₀] R₀ := fun j => Finsupp.lapply j ∘ₗ f
  let D : R →ₗ[R₀] R := ∑ j, (φ j).smulRight (ρ j) - LinearMap.mulLeft R₀ ((p : R) ^ a)
  have hD : ∀ x, D x = ∑ j, φ j x • ρ j - (p : R) ^ a * x := fun x => by simp [D]
  obtain ⟨b, hb⟩ := exists_uniform (p := p) D fun x => by
    have e1 : algebraMap R L x = g (f x) := LinearMap.congr_fun e x
    have e2 : f x = ∑ j, φ j x • Finsupp.single j (1 : R₀) := by
      ext i
      simp [φ, Finsupp.single_apply]
    have e3 : algebraMap R L (D x) = 0 := by
      rw [hD, map_sub, map_mul, e1, e2, map_sum, map_sum, Finset.mul_sum, sub_eq_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [g.map_smul, mul_smul_comm, ← Algebra.smul_def ((p : R) ^ a)]
      exact ((IsScalarTower.toAlgHom R₀ R L).toLinearMap.map_smul _ _).trans (congrArg _ (hρ j))
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (p : R)) L _).1 e3
    exact ⟨k, hk⟩
  refine ⟨b + a, m, fun j => (p : R) ^ b * ρ j, φ, fun x => ?_⟩
  have := hb x
  rw [hD, mul_sub, sub_eq_zero, Finset.mul_sum] at this
  rw [pow_add, mul_assoc, ← this]
  exact Finset.sum_congr rfl fun j _ => (mul_smul_comm _ _ _).symm

theorem FiniteEtale.exists_traces (h : FiniteEtale p R₀ R) : ∃ (e m : ℕ) (ρ : Fin m → R) (t : Fin m → Trace p R₀ R),
    ∀ (A : Type) [CommRing A] (c : Closed p A) (y : R₀ →+* A) (x : Hull p R y),
      ∑ j, (t j).t c y x • Hull.r p R y (ρ j) = (p : A) ^ e • x := by
  obtain ⟨e, m, ρ, φ, hφ⟩ := h.exists_dual
  obtain ⟨k, hk⟩ := exists_trace h
  choose t ht using hk
  refine ⟨k + e, m, ρ, fun j => t (φ j), fun A _ c y x => ?_⟩
  have key : ∀ z ∈ Submodule.span A (Set.range (Hull.r p R y)),
      ∑ j, (t (φ j)).t c y z • Hull.r p R y (ρ j) = (p : A) ^ (k + e) • z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨z, rfl⟩ := hz
      have e1 := congrArg (Hull.r p R y) (hφ z)
      rw [map_sum, map_mul, map_pow, map_natCast] at e1
      rw [pow_add, mul_smul, Algebra.smul_def ((p : A) ^ e), map_pow, map_natCast, ← e1, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ht, mul_smul, Algebra.smul_def (φ j z), map_mul, Hull.r_alg, Algebra.smul_def (y _)]
    | zero => simp
    | add z w _ _ hz hw => simp only [map_add, add_smul, Finset.sum_add_distrib, hz, hw, smul_add]
    | smul a z _ hz =>
      rw [smul_comm, ← hz, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_smul]
  obtain ⟨n, hn⟩ := Hull.exists_pow_mem y x
  have e1 := key _ hn
  refine sub_eq_zero.1 (eq_zero_of_natCast_pow_mul_eq_zero₂ (Hull.tf y) n _ ?_)
  rw [← map_natCast (algebraMap A (Hull p R y)), ← map_pow, ← Algebra.smul_def, smul_sub, smul_comm, ← e1, Finset.smul_sum,
    sub_eq_zero]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_smul]

theorem FiniteEtale.exists_trace_one (h : FiniteEtale p R₀ R) (s : Splits (algebraMap R₀ R)) : ∃ (e : ℕ) (t : Trace p R₀ R),
    ∀ (A : Type) [CommRing A] (c : Closed p A) (y : R₀ →+* A), t.t c y 1 = (p : A) ^ e := by
  obtain ⟨π, h1, hπ⟩ := s
  obtain ⟨k, hk⟩ := exists_trace h
  obtain ⟨t, ht⟩ := hk ⟨π, fun a x => (congrArg π (Algebra.smul_def a x)).trans (hπ a x)⟩
  refine ⟨k, t, fun A _ c y => ?_⟩
  have e := ht A c y 1
  rw [map_one] at e
  rw [e]
  change _ * y (π 1) = _
  rw [h1, map_one, mul_one]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
