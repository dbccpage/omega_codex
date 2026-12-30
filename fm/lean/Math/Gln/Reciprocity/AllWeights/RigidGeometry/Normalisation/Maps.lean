import Gln.Reciprocity.AllWeights.RigidGeometry.Normalisation.Defs

noncomputable section

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

variable {R₀ A A' : Type} [CommRing R₀] [CommRing A] [CommRing A'] {R : Type} [CommRing R] [Algebra R₀ R]

namespace HullMap

open TensorProduct

theorem etale_tensor {B : Type} [CommRing B] [Algebra R₀ B] (n : ℕ) (u : IsUnit (n : B))
    [Algebra.Etale R₀ (Localization.Away (n : R))] : Algebra.Etale B (B ⊗[R₀] R) := by
  have hu : IsUnit ((Algebra.TensorProduct.includeRight : R →ₐ[R₀] B ⊗[R₀] R) (n : R)) := by
    have := u.map (algebraMap B (B ⊗[R₀] R))
    rwa [map_natCast, ← map_natCast (Algebra.TensorProduct.includeRight : R →ₐ[R₀] B ⊗[R₀] R)] at this
  let g₀ : Localization.Away (n : R) →ₐ[R₀] B ⊗[R₀] R := IsLocalization.Away.liftAlgHom (n : R) hu
  have hg₀ : ∀ x : R, g₀ (algebraMap R _ x) = 1 ⊗ₜ x := fun x => IsLocalization.Away.lift_eq (n : R) hu x
  let g : B ⊗[R₀] Localization.Away (n : R) →ₐ[B] B ⊗[R₀] R :=
    Algebra.TensorProduct.lift (Algebra.ofId B _) g₀ fun _ _ => .all _ _
  let f : B ⊗[R₀] R →ₐ[B] B ⊗[R₀] Localization.Away (n : R) :=
    Algebra.TensorProduct.map (AlgHom.id B B) (IsScalarTower.toAlgHom R₀ R _)
  have hg : ∀ x, g (1 ⊗ₜ x) = g₀ x := fun x =>
    (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by rw [map_one, one_mul])
  have hf : ∀ x, f (1 ⊗ₜ x) = 1 ⊗ₜ algebraMap R _ x := fun x => by simp [f]
  refine Algebra.Etale.of_equiv (AlgEquiv.ofAlgHom g f ?_ ?_)
  · refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun x => ?_)
    change g (f (1 ⊗ₜ x)) = 1 ⊗ₜ x
    rw [hf, hg, hg₀]
  · refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.coe_ringHom_injective ?_)
    refine IsLocalization.ringHom_ext (Submonoid.powers (n : R)) (RingHom.ext fun x => ?_)
    change f (g (1 ⊗ₜ algebraMap R _ x)) = 1 ⊗ₜ algebraMap R _ x
    rw [hg, hg₀, hf]

theorem unit_via (y : R₀ →+* A) : IsUnit (p : Via p y) := by
  have := IsLocalization.Away.algebraMap_isUnit (S := Via p y) (p : A)
  rwa [map_natCast] at this

theorem unit_gen (y : R₀ →+* A) : IsUnit (p : Gen p R y) := by
  have := (unit_via (p := p) y).map (algebraMap (Via p y) (Gen p R y))
  rwa [map_natCast] at this

theorem val_injective (y : R₀ →+* A) : Function.Injective (Hull.val p R y) := Subtype.val_injective

theorem isIntegral_val (y : R₀ →+* A) (x : Hull p R y) : IsIntegral A (Hull.val p R y x) := x.2

theorem eq_zero_of_pow (tf : ∀ x : A, (p : A) * x = 0 → x = 0) (k : ℕ) (x : A) (h : (p : A) ^ k * x = 0) : x = 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih => exact ih (tf _ (by rw [← mul_assoc, ← pow_succ']; exact h))

theorem gen_pow_mem (y : R₀ →+* A) (x : Gen p R y) :
    ∃ k : ℕ, (p : A) ^ k • x ∈ Submodule.span A (Set.range (Gen.r p R y)) := by
  have key : ∀ (v : Via p y) (r : R), ∃ k : ℕ,
      (p : A) ^ k • (algebraMap (Via p y) (Gen p R y) v * Gen.r p R y r) ∈ Submodule.span A (Set.range (Gen.r p R y)) := by
    intro v r
    obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj (p : A) v
    refine ⟨k, ?_⟩
    have : (p : A) ^ k • (algebraMap (Via p y) (Gen p R y) v * Gen.r p R y r) = a • Gen.r p R y r := by
      rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply A (Via p y) (Gen p R y),
        IsScalarTower.algebraMap_apply A (Via p y) (Gen p R y) a, ← ha, map_pow, map_mul]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  refine TensorProduct.induction_on (motive := fun x : Via p y ⊗[R₀] R =>
    ∃ k : ℕ, (p : A) ^ k • (show Gen p R y from x) ∈ Submodule.span A (Set.range (Gen.r p R y))) x ?_ ?_ ?_
  · exact ⟨0, Submodule.smul_mem _ _ (Submodule.zero_mem _)⟩
  · intro v r
    have : (show Gen p R y from v ⊗ₜ r) = algebraMap (Via p y) (Gen p R y) v * Gen.r p R y r := by
      have e := (Algebra.TensorProduct.tmul_mul_tmul (R := R₀) v 1 (1 : R) r).symm
      rw [mul_one, one_mul] at e
      exact e
    rw [this]
    exact key v r
  · have add : ∀ (s t : Gen p R y) (k l : ℕ), (p : A) ^ k • s ∈ Submodule.span A (Set.range (Gen.r p R y)) →
        (p : A) ^ l • t ∈ Submodule.span A (Set.range (Gen.r p R y)) →
        (p : A) ^ (k + l) • (s + t) ∈ Submodule.span A (Set.range (Gen.r p R y)) := by
      intro s t k l hs ht
      rw [smul_add]
      refine Submodule.add_mem _ ?_ ?_
      · rw [add_comm, pow_add, mul_smul]; exact Submodule.smul_mem _ _ hs
      · rw [pow_add, mul_smul]; exact Submodule.smul_mem _ _ ht
    rintro s t ⟨k, hk⟩ ⟨l, hl⟩
    exact ⟨k + l, add s t k l hk hl⟩

end HullMap

theorem Hull.tf (y : R₀ →+* A) (x : Hull p R y) (h : (p : Hull p R y) * x = 0) : x = 0 := by
  have := congrArg (Hull.val p R y) h
  rw [map_mul, map_natCast, map_zero, (HullMap.unit_gen y).mul_right_eq_zero] at this
  exact HullMap.val_injective y (by rw [this, map_zero])

theorem Gen.exists_lift {y : R₀ →+* A} (g : A →+* A') (z : R →+* A') (u : IsUnit (p : A')) (h : z.comp (algebraMap R₀ R) = g.comp y) :
    ∃ b : Gen p R y →+* A', (∀ a, b (algebraMap A _ a) = g a) ∧ ∀ x, b (Gen.r p R y x) = z x := by
  letI : Algebra R₀ A' := (g.comp y).toAlgebra
  have hu : IsUnit (g (p : A)) := by rwa [map_natCast]
  let f₀ : Via p y →+* A' := IsLocalization.Away.lift (p : A) hu
  have hf₀ : ∀ a, f₀ (algebraMap A _ a) = g a := IsLocalization.Away.lift_eq (p : A) hu
  let f : Via p y →ₐ[R₀] A' := { f₀ with commutes' := fun a => hf₀ (y a) }
  let z' : R →ₐ[R₀] A' := { z with commutes' := fun a => DFunLike.congr_fun h a }
  refine ⟨(Algebra.TensorProduct.productMap f z').toRingHom, fun a => ?_, fun x => ?_⟩
  · exact (Algebra.TensorProduct.productMap_left_apply f z' (algebraMap A (Via p y) a)).trans (hf₀ a)
  · exact Algebra.TensorProduct.productMap_right_apply f z' x

theorem Gen.finite_etale (h : FiniteEtale p R₀ R) (y : R₀ →+* A) :
    Module.Finite (Via p y) (Gen p R y) ∧ Algebra.Etale (Via p y) (Gen p R y) := by
  haveI := h.fin
  haveI := h.et
  exact ⟨Module.Finite.base_change R₀ (Via p y) R, HullMap.etale_tensor p (HullMap.unit_via y)⟩

variable [Module.Finite R₀ R]

theorem Hull.r_alg (y : R₀ →+* A) (a : R₀) : Hull.r p R y (algebraMap R₀ R a) = algebraMap A _ (y a) := Subtype.ext (Gen.r_alg R y a)

theorem Hull.exists_pow_mem (y : R₀ →+* A) (x : Hull p R y) :
    ∃ k : ℕ, (p : A) ^ k • x ∈ Submodule.span A (Set.range (Hull.r p R y)) := by
  obtain ⟨k, hk⟩ := HullMap.gen_pow_mem y (Hull.val p R y x)
  have e : Submodule.span A (Set.range (Gen.r p R y))
      = (Submodule.span A (Set.range (Hull.r p R y))).map (Hull.val p R y).toLinearMap := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [e] at hk
  obtain ⟨w, hw, hx⟩ := hk
  refine ⟨k, ?_⟩
  rwa [← HullMap.val_injective y (a₁ := w) (a₂ := (p : A) ^ k • x) (by rw [map_smul]; exact hx)]

theorem Hull.ext {y : R₀ →+* A} (tf : ∀ x : A', (p : A') * x = 0 → x = 0) {b b' : Hull p R y →+* A'}
    (l : ∀ a, b (algebraMap A _ a) = b' (algebraMap A _ a)) (r : ∀ x, b (Hull.r p R y x) = b' (Hull.r p R y x)) : b = b' := by
  have span : ∀ w ∈ Submodule.span A (Set.range (Hull.r p R y)), b w = b' w := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem _ h => obtain ⟨x, rfl⟩ := h; exact r x
    | zero => rw [map_zero, map_zero]
    | add _ _ _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | smul a _ _ h => rw [Algebra.smul_def, map_mul, map_mul, l, h]
  refine RingHom.ext fun x => ?_
  obtain ⟨k, hk⟩ := Hull.exists_pow_mem y x
  have := span _ hk
  simp only [Algebra.smul_def, map_mul, map_pow, map_natCast] at this
  exact sub_eq_zero.1 (HullMap.eq_zero_of_pow tf k _ (by rw [mul_sub, this, sub_self]))

theorem Hull.exists_lift {y : R₀ →+* A} (c : Closed p A') (g : A →+* A') (z : R →+* A') (h : z.comp (algebraMap R₀ R) = g.comp y) :
    ∃ b : Hull p R y →+* A', (∀ a, b (algebraMap A _ a) = g a) ∧ ∀ x, b (Hull.r p R y x) = z x := by
  let i := algebraMap A' (Localization.Away (p : A'))
  haveI := c.ic
  have inj : Function.Injective i := IsIntegralClosure.algebraMap_injective A' A' (Localization.Away (p : A'))
  have u : IsUnit (p : Localization.Away (p : A')) := by
    have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : A')) (p : A')
    rwa [map_natCast] at this
  obtain ⟨b, hl, hr⟩ := Gen.exists_lift (p := p) (y := y) (i.comp g) (i.comp z) u (by rw [RingHom.comp_assoc, h]; rfl)
  have ex : ∀ x : Hull p R y, ∃ a, i a = b (Hull.val p R y x) := fun x =>
    IsIntegrallyClosedIn.algebraMap_eq_of_integral
      ((HullMap.isIntegral_val y x).map_of_comp_eq g b (RingHom.ext fun a => (hl a).symm))
  choose s hs using ex
  refine ⟨⟨⟨⟨s, inj ?_⟩, fun x x' => inj ?_⟩, inj ?_, fun x x' => inj ?_⟩, fun a => inj ?_, fun x => inj ?_⟩
  · rw [hs, map_one, map_one, map_one]
  · simp only [hs, map_mul]
  · simp only [hs, map_zero]
  · simp only [hs, map_add]
  · exact (hs _).trans (hl a)
  · exact (hs _).trans (hr x)

theorem Hull.exists_map {y : R₀ →+* A} {y' : R₀ →+* A'} (g : A →+* A') (h : g.comp y = y') :
    ∃ b : Hull p R y →+* Hull p R y', Hull.IsMap p R g b := by
  obtain ⟨b, hl, hr⟩ := Gen.exists_lift (p := p) (y := y) ((algebraMap A' (Gen p R y')).comp g) (Gen.r p R y')
    (HullMap.unit_gen y') (RingHom.ext fun a => (Gen.r_alg R y' a).trans (by rw [← h]; rfl))
  refine ⟨(b.comp (Hull.val p R y).toRingHom).codRestrict (integralClosure A' (Gen p R y')) fun x =>
    (HullMap.isIntegral_val y x).map_of_comp_eq g b (RingHom.ext fun a => (hl a).symm), fun a => ?_, fun x => ?_⟩
  · exact Subtype.ext (hl a)
  · exact Subtype.ext (hr x)

variable (p R) in
def Hull.map {y : R₀ →+* A} {y' : R₀ →+* A'} (g : A →+* A') (h : g.comp y = y') : Hull p R y →+* Hull p R y' :=
  (Hull.exists_map g h).choose

theorem Hull.isMap {y : R₀ →+* A} {y' : R₀ →+* A'} (g : A →+* A') (h : g.comp y = y') : Hull.IsMap p R g (Hull.map p R g h) :=
  (Hull.exists_map g h).choose_spec

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
