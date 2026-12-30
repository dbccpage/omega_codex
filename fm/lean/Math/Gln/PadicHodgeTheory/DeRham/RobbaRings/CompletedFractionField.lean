import Mathlib

noncomputable section

namespace DeRhamLocal.GaussAux

open Filter Topology NNReal

theorem exists_completion {A : Type} [CommRing A] [IsDomain A] (g : A → ℝ) (nonneg : ∀ a, 0 ≤ g a)
    (zero : g 0 = 0) (one : g 1 = 1) (pos : ∀ a, a ≠ 0 → 0 < g a) (mul : ∀ a b, g (a * b) = g a * g b)
    (add : ∀ a b, g (a + b) ≤ max (g a) (g b)) :
    ∃ (B : Type) (_ : NormedField B) (_ : CompleteSpace B) (_ : IsUltrametricDist B) (j : A →+* B),
      (∀ a, ‖j a‖ = g a) ∧ Dense {b | ∃ x y, b = j x / j y} := by
  let v : Valuation A ℝ≥0 :=
    { toFun a := ⟨g a, nonneg a⟩
      map_zero' := NNReal.eq zero
      map_one' := NNReal.eq one
      map_mul' a b := NNReal.eq (mul a b)
      map_add_le_max' a b := le_max_iff.2 (le_max_iff.1 (add a b)) }
  have hS : nonZeroDivisors A ≤ v.supp.primeCompl := fun a ha e =>
    (pos a (nonZeroDivisors.ne_zero ha)).ne' (congrArg NNReal.toReal ((Valuation.mem_supp_iff v a).1 e))
  let w := v.extendToLocalization hS (FractionRing A)
  have wadd : ∀ x y, (w (x + y) : ℝ) ≤ max (w x : ℝ) (w y) := fun x y => by
    rw [← NNReal.coe_max, NNReal.coe_le_coe]
    exact w.map_add x y
  let u : AbsoluteValue (FractionRing A) ℝ :=
    { toFun x := w x
      map_mul' x y := by simp
      nonneg' x := NNReal.coe_nonneg _
      eq_zero' x := by simp
      add_le' x y := (wadd x y).trans (max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) }
  let i : FractionRing A →+* u.Completion :=
    UniformSpace.Completion.coeRingHom.comp (WithAbs.equiv u).symm.toRingHom
  have hi : ∀ x, ‖i x‖ = w x := fun x => UniformSpace.Completion.norm_coe _
  have hd : DenseRange i :=
    UniformSpace.Completion.denseRange_coe.comp (WithAbs.equiv u).symm.surjective.denseRange
      (UniformSpace.Completion.continuous_coe _)
  refine ⟨u.Completion, inferInstance, inferInstance, ?_, i.comp (algebraMap A _), fun a => ?_, ?_⟩
  · refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
    refine hd.induction_on₂ (p := fun x y => ‖x + y‖ ≤ max ‖x‖ ‖y‖)
      (isClosed_le (by fun_prop) (by fun_prop)) (fun a b => ?_) x y
    rw [← map_add, hi, hi, hi]
    exact wadd a b
  · rw [RingHom.comp_apply, hi, Valuation.extendToLocalization_apply_map_apply]
    rfl
  · refine Dense.mono ?_ hd
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    exact ⟨x, y, map_div₀ i _ _⟩

theorem exists_normedAlgebra {p : ℕ} [Fact p.Prime] {B : Type} [NormedField B] (f : ℤ_[p] →+* B)
    (le : ∀ c, ‖f c‖ ≤ 1) (hp : ‖(p : B)‖ = (p : ℝ)⁻¹) :
    ∃ _ : NormedAlgebra ℚ_[p] B, ∀ c : ℤ_[p], f c = algebraMap ℚ_[p] B c := by
  have unit : ∀ u : ℤ_[p]ˣ, ‖f u‖ = 1 := fun u => by
    refine (le _).antisymm ?_
    have : ‖f u‖ * ‖f ↑u⁻¹‖ = 1 := by rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
    rw [← this]
    exact mul_le_of_le_one_right (norm_nonneg _) (le _)
  have iso : ∀ c, ‖f c‖ = ‖c‖ := fun c => by
    by_cases h : c = 0
    · simp [h]
    · rw [PadicInt.unitCoeff_spec h, map_mul, map_pow, map_natCast, norm_mul, norm_mul, norm_pow, norm_pow,
        unit, hp, PadicInt.norm_units, PadicInt.norm_p]
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun c h => by
    rw [← norm_eq_zero, ← iso, h, norm_zero]
  let F : ℚ_[p] →+* B := IsFractionRing.lift inj
  have hF : ∀ c : ℤ_[p], F c = f c := fun c => IsFractionRing.lift_algebraMap inj c
  have isoF : ∀ c, ‖F c‖ = ‖c‖ := fun c => by
    obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := ℤ_[p]) c
    change ‖F ((x : ℚ_[p]) / (y : ℚ_[p]))‖ = ‖(x : ℚ_[p]) / (y : ℚ_[p])‖
    rw [map_div₀, norm_div, norm_div, hF, hF, iso, iso]
    rfl
  let _ := F.toAlgebra
  refine ⟨⟨fun c b => ?_⟩, fun c => (hF c).symm⟩
  rw [Algebra.smul_def, norm_mul]
  exact le_of_eq (congrArg (· * ‖b‖) (isoF c))

theorem inv_mem_of_near {B : Type} [NormedField B] {S : Subring B} (closed : IsClosed (S : Set B)) {y u : B}
    (hy : y ∈ S) (hu : u⁻¹ ∈ S) (h : ‖y - u‖ < ‖u‖) : y⁻¹ ∈ S := by
  have u0 : 0 < ‖u‖ := (norm_nonneg _).trans_lt h
  have u0' : u ≠ 0 := norm_pos_iff.1 u0
  have ht : ‖1 - y * u⁻¹‖ < 1 := by
    rw [show 1 - y * u⁻¹ = (u - y) / u by field_simp, norm_div, div_lt_one u0, norm_sub_rev]
    exact h
  have hm := closed.mem_of_tendsto (hasSum_geometric_of_norm_lt_one ht).tendsto_sum_nat
    (Eventually.of_forall fun n => S.sum_mem fun i _ => S.pow_mem (S.sub_mem S.one_mem (S.mul_mem hy hu)) i)
  have := S.mul_mem hm hu
  rwa [sub_sub_cancel, mul_inv, inv_inv, mul_inv_cancel_right₀ u0'] at this

def awaySubring {A B : Type} [CommRing A] [Field B] (j : A →+* B) (π : A) (h : j π ≠ 0) : Subring B where
  carrier := {b | ∃ (a : A) (k : ℕ), b = j a / j π ^ k}
  mul_mem' := by
    rintro _ _ ⟨a, k, rfl⟩ ⟨b, l, rfl⟩
    exact ⟨a * b, k + l, by rw [map_mul, pow_add, div_mul_div_comm]⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, k, rfl⟩ ⟨b, l, rfl⟩
    refine ⟨a * π ^ l + π ^ k * b, k + l, ?_⟩
    rw [div_add_div _ _ (pow_ne_zero _ h) (pow_ne_zero _ h), pow_add]
    simp
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, k, rfl⟩
    exact ⟨-a, k, by rw [map_neg, neg_div]⟩

theorem dense_away {A B : Type} [CommRing A] [NormedField B] (j : A →+* B) (π : A) (h : j π ≠ 0)
    (dense : Dense {b | ∃ x y, b = j x / j y})
    (dom : ∀ y, y ≠ 0 → ∃ u k, u ∣ π ^ k ∧ ‖j (y - u)‖ < ‖j u‖) (b : B) (η : ℝ) (pos : 0 < η) :
    ∃ (a : A) (k : ℕ), ‖b - j a / j π ^ k‖ ≤ η := by
  let S := awaySubring j π h
  have hj : ∀ a, j a ∈ S.topologicalClosure := fun a => S.le_topologicalClosure ⟨a, 0, by simp⟩
  have sub : {b | ∃ x y, b = j x / j y} ⊆ (S.topologicalClosure : Set B) := by
    rintro _ ⟨x, y, rfl⟩
    rw [div_eq_mul_inv]
    refine mul_mem (hj x) ?_
    by_cases hy : y = 0
    · simp [hy]
    obtain ⟨u, k, ⟨z, hz⟩, hu⟩ := dom y hy
    rw [map_sub] at hu
    refine inv_mem_of_near S.isClosed_topologicalClosure (hj y) (S.le_topologicalClosure ⟨z, k, ?_⟩) hu
    have u0 : j u ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hu)
    rw [eq_div_iff (pow_ne_zero _ h), ← map_pow, hz, map_mul, inv_mul_cancel_left₀ u0]
  have hb : b ∈ closure (S : Set B) := closure_minimal sub S.isClosed_topologicalClosure (dense b)
  obtain ⟨_, ⟨a, k, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hb η pos
  exact ⟨a, k, by rw [← dist_eq_norm]; exact hd.le⟩

end DeRhamLocal.GaussAux
