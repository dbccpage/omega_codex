import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.TangentCone.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

namespace SteinbergRankThree.Zassenhaus

open Filter Topology NormedSpace
open scoped commutatorElement

variable {G A : Type*} [Group G] [NormedRing A]

theorem exists_commuting [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* A} (e : IsInducing ρ) {V} (v : V ∈ 𝓝 (1 : G)) :
    ∃ U ∈ 𝓝 (1 : G), ∀ K : Set G, Kᶜ ∈ 𝓝 1 → (K ∩ U).Nonempty → ∃ x ∈ K ∩ V, ∀ g ∈ U, ⁅g, x⁆ ∉ K := by
  have b : (𝓝 (1 : G)).HasBasis (0 < ·) fun ε : ℝ => {x | ‖ρ x - 1‖ < ε} := by
    simpa [e.nhds_eq_comap, Metric.ball, dist_eq_norm] using (Metric.nhds_basis_ball (x := (1 : A))).comap ρ
  have c := e.continuous
  have t := Continuous.tendsto' (f := fun p : G × G => ‖ρ p.1 - 1‖ * ‖ρ (p.2 * p.1)⁻¹‖) (by fun_prop) (1, 1) 0 (by simp)
  rw [nhds_prod_eq] at t
  obtain ⟨ε, p, h⟩ := b.prod_self.eventually_iff.1 ((t.eventually_le_const (u := 1 / 4) (by simp)).and (Eventually.prod_inr v _))
  refine ⟨_, b.mem_of_mem p, fun K d n => ?_⟩
  by_contra! no
  have k (i : ℕ) : ∃ x ∈ K, ‖ρ x - 1‖ < ε * (1 / 2) ^ i := by
    induction i with
    | zero => rw [pow_zero, mul_one]; exact n
    | succ i ih =>
      obtain ⟨x, m, l⟩ := ih
      have s : ‖ρ x - 1‖ < ε := l.trans_le (mul_le_of_le_one_right p.le (pow_le_one₀ (by simp) (by norm_num)))
      obtain ⟨g, u, m⟩ := no x ⟨m, (@h (x, x) ⟨s, s⟩).2⟩
      have q : ρ ⁅g, x⁆ - 1 = ((ρ g - 1) * (ρ x - 1) - (ρ x - 1) * (ρ g - 1)) * ρ (x * g)⁻¹ := by
        rw [show (ρ g - 1) * (ρ x - 1) - (ρ x - 1) * (ρ g - 1) = ρ g * ρ x - ρ x * ρ g by noncomm_ring, sub_mul]
        simp only [← map_mul, mul_inv_cancel, map_one]; simp [commutatorElement_def, mul_assoc]
      have r := norm_mul_le_of_le (norm_sub_le_of_le (norm_mul_le (ρ g - 1) (ρ x - 1)) (norm_mul_le (ρ x - 1) (ρ g - 1))) (le_refl ‖ρ (x * g)⁻¹‖)
      have := mul_le_mul_of_nonneg_left (@h (g, x) ⟨u, s⟩).1 (norm_nonneg (ρ x - 1))
      exact ⟨_, m, by rw [q, pow_succ]; linarith⟩
  obtain ⟨δ, q, d⟩ := b.mem_iff.1 d
  obtain ⟨i, l⟩ := exists_pow_lt_of_lt_one (div_pos q p) one_half_lt_one
  obtain ⟨x, m, s⟩ := k i
  exact d (s.trans ((lt_div_iff₀' p).1 l)) m

theorem exists_spanning [TopologicalSpace G] [IsTopologicalGroup G] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : G → V} (c : Continuous f) {O : Set G} (o : IsOpen O) : ∃ s : Finset G, ↑s ⊆ O ∧ ∃ W ∈ 𝓝 (1 : G), ∀ S : Set G,
    (∀ g ∈ s, ∃ h ∈ S, g⁻¹ * h ∈ W) → ∀ P : Submodule ℝ V, (∀ h ∈ S, h ∈ O → f h ∈ P) → ∀ g ∈ O, f g ∈ P := by
  classical
  obtain ⟨b, m, -, i⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (f '' O)
  choose a m e using m
  have t := Continuous.tendsto' (continuous_const_mul a) 1 a (mul_one a)
  have p := (Continuous.tendsto' (f := fun (h : _ → G) i => f (h i)) (by fun_prop) a b (funext e)).eventually i.eventually
  have q := eventually_all.2 fun i => ((continuous_apply i).tendsto a).eventually_mem (o.mem_nhds (m i))
  rw [nhds_pi] at t
  obtain ⟨I, W, w, sub⟩ := mem_pi'.1 (t.eventually (p.and q))
  refine ⟨Finset.univ.image a, by simpa [Set.range_subset_iff] using m, ⋂ i, W i, iInter_mem.2 w, fun S near P k g mg => ?_⟩
  choose h mem w using fun i => near (a i) (by simp)
  have := @sub (a⁻¹ * h) fun i _ => Set.mem_iInter.1 (w i) i
  rw [Set.mem_ofPred_eq, mul_inv_cancel_left] at this
  have eq := Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (R := ℝ) (Set.range_subset_iff.2 fun i => Set.mem_image_of_mem f (this.2 i)))
    (by rw [finrank_span_eq_card this.1, Fintype.card_fin])
  exact (eq ▸ Submodule.span_le.2 (Set.range_subset_iff.2 fun i => k _ (mem i) (this.2 i))) (Submodule.subset_span (Set.mem_image_of_mem f mg))

variable [NormedAlgebra ℝ A] (ρ : G →* A) (H : Subgroup G) {X : A}

def tangent : Submodule ℝ A where
  carrier := {X | ∃ c : ℝ → H, c 0 = 1 ∧ HasDerivAt (fun t => ρ (c t)) X 0}
  zero_mem' := ⟨fun _ => 1, rfl, hasDerivAt_const ..⟩
  add_mem' := fun ⟨a, p, u⟩ ⟨b, q, v⟩ => ⟨a * b, by simp [p, q], by simpa [p, q] using u.fun_mul v⟩
  smul_mem' r _ := fun ⟨a, p, u⟩ => ⟨fun t => a (t * r), by simp [p], u.scomp_of_eq 0 (hasDerivAt_mul_const r) (by simp)⟩

variable {ρ H}

theorem conj_mem_tangent {g} (m : g ∈ H) : X ∈ tangent ρ H → ρ g * X * ρ g⁻¹ ∈ tangent ρ H := fun ⟨a, p, u⟩ =>
  ⟨fun t => ⟨g, m⟩ * a t * ⟨g, m⟩⁻¹, by simp [p], by simpa using (u.const_mul (ρ g)).mul_const (ρ g⁻¹)⟩

theorem mem_cone : X ∈ tangent ρ H → X ∈ tangentConeAt ℝ (ρ '' H) 1 := fun ⟨a, p, u⟩ =>
  tangentConeAt_mono (s := Set.range fun t => ρ (a t)) (Set.range_subset_iff.2 fun t => Set.mem_image_of_mem ρ (a t).2) <| by
    simpa [p] using (u.hasFDerivAt.hasFDerivWithinAt (s := .univ)).mapsTo_tangent_cone (show 1 ∈ _ by simp [tangentConeAt_univ])

variable [FiniteDimensional ℝ A]

theorem exp_mem (cl : IsClosed (ρ '' H)) (h : X ∈ tangentConeAt ℝ (ρ '' H) 1) (t : ℝ) : exp (t • X) ∈ ρ '' H := by
  have := FiniteDimensional.complete ℝ A
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  obtain ⟨α, l, _, c, d, z, m, lim⟩ := exists_fun_of_mem_tangentConeAt h
  have D : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ A : A →L[ℝ] A) 0 := hasStrictFDerivAt_exp_zero
  obtain ⟨L, a, b, e⟩ : ∃ L : A → A, L (exp 0) = 0 ∧ HasFDerivAt L (.id ℝ A) (exp 0) ∧ ∀ᶠ y in 𝓝 (exp 0), exp (L y) = y :=
    ⟨_, D.localInverse_apply_image, D.to_localInverse.hasFDerivAt, D.eventually_right_inverse⟩
  rw [exp_zero] at a b e
  have one : Tendsto (1 + d ·) l (𝓝 1) := by simpa using z.const_add 1
  have u := ((b.hasFDerivWithinAt (s := ρ '' H)).lim z m lim).const_smul t
  have v : Tendsto (fun n => Int.fract (t * c n) • L (1 + d n)) l (𝓝 0) :=
    IsBoundedUnder.smul_tendsto_zero (isBoundedUnder_of ⟨1, fun n => by simpa [Int.abs_fract] using (Int.fract_lt_one _).le⟩)
      (a ▸ b.continuousAt.tendsto.comp one)
  have w : Tendsto (fun n => ⌊t * c n⌋ • L (1 + d n)) l (𝓝 (t • X)) := by simpa [a, smul_smul, ← sub_smul, Int.cast_smul_eq_zsmul] using u.sub v
  refine cl.mem_of_tendsto w.exp ?_
  filter_upwards [m, one.eventually e] with n ⟨g, m, p⟩ q
  have k (i : ℕ) : ρ (g ^ i) = exp (i • L (1 + d n)) := by rw [exp_nsmul, q, map_pow, p]
  obtain ⟨i, r | r⟩ := Int.eq_nat_or_neg ⌊t * c n⌋ <;> rw [r]
  · exact ⟨_, pow_mem m i, by rw [k, natCast_zsmul]⟩
  · refine ⟨_, inv_mem (pow_mem m i), left_inv_eq_right_inv (a := ρ (g ^ i)) (by rw [← map_mul, inv_mul_cancel, map_one]) ?_⟩
    rw [k, neg_smul, natCast_zsmul, ← exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel, exp_zero]

theorem exists_curve (cl : IsClosed (ρ '' H)) (h : X ∈ tangentConeAt ℝ (ρ '' H) 1) :
    ∃ c : ℝ → H, (∀ t, ρ (c t) = exp (t • X)) ∧ HasDerivAt (fun t => ρ (c t)) X 0 := by
  have := FiniteDimensional.complete ℝ A
  choose c m e using exp_mem cl h
  exact ⟨fun t => ⟨c t, m t⟩, e, by simpa [e] using hasDerivAt_exp_smul_const X (0 : ℝ)⟩

theorem exists_dense [TopologicalSpace G] [IsTopologicalGroup G] (c : Continuous ρ) (gen : ∀ H : Subgroup G, (∀ᶠ g in 𝓝 1, g ∈ H) → ∀ g, g ∈ H)
    {O : Set G} (o : O ∈ 𝓝 1) : ∃ s : Finset G, ↑s ⊆ O ∧ ∃ W ∈ 𝓝 (1 : G), ∀ S : Set G, (∀ g ∈ s, ∃ h ∈ S, g⁻¹ * h ∈ W) →
    (∀ P : Submodule ℝ A, (∀ g ∈ S, ∀ X ∈ P, ρ g * X * ρ g⁻¹ ∈ P) → ∀ g, ∀ X ∈ P, ρ g * X * ρ g⁻¹ ∈ P) ∧
    ∀ X, (∀ g ∈ S, g ∈ O → Commute (ρ g) X) → ∀ g, Commute (ρ g) X := by
  obtain ⟨s, sub, W, w, k⟩ := exists_spanning (f := fun g => (ContinuousLinearMap.mulLeftRight ℝ A (ρ g) (ρ g⁻¹), ρ g)) (by fun_prop) (isOpen_interior (s := O))
  have all (M : Submonoid G) (h : interior O ⊆ M) (g) : g ∈ M :=
    have n := mem_of_superset (interior_mem_nhds.2 o) h
    (gen (M.units.comap (toUnits : G ≃* Gˣ)) (inter_mem n (inv_mem_nhds_one _ n)) g).1
  refine ⟨s, sub.trans interior_subset, W, w, fun S near => ⟨fun P h => ?_, fun X h g => ?_⟩⟩
  · exact all ⟨⟨{g | ∀ X ∈ P, ρ g * X * ρ g⁻¹ ∈ P}, fun a b X m => by simpa [mul_assoc] using a _ (b X m)⟩, by simp⟩
      (k S near ((P.compatibleMaps P).comap (ContinuousLinearMap.coeLM ℝ ∘ₗ .fst ..)) fun g m _ => h g m)
  · let Z := Subalgebra.centralizer ℝ {X}
    exact (all (Z.toSubmonoid.comap ρ) (k S near (Z.toSubmodule.comap (.snd ..)) fun g m i _ e => e ▸ (h g m (interior_subset i)).symm) g X rfl).symm

variable [TopologicalSpace G] (e : IsClosedEmbedding ρ) (cl : IsClosed (H : Set G))
include e cl

theorem exists_tangent (h : ∃ᶠ x in 𝓝 1, x ≠ 1 ∧ x ∈ H) : ∃ X ∈ tangent ρ H, X ≠ 0 := by
  have a : AccPt 1 (𝓟 (ρ '' H)) := accPt_iff_frequently.2 <| (e.continuous.tendsto' 1 1 ρ.map_one).frequently <|
    h.mono fun x p => ⟨(map_ne_one_iff ρ e.injective).2 p.1, x, p.2, rfl⟩
  obtain ⟨X, m, n⟩ := tangentConeAt_nonempty_of_properSpace (𝕜 := ℝ) a
  obtain ⟨c, p, d⟩ := exists_curve (e.isClosedMap _ cl) m
  exact ⟨X, ⟨c, Subtype.ext (e.injective (by simp [p])), d⟩, n⟩

theorem tangent_le_normalCore (h : ∀ g, ∀ X ∈ tangent ρ H, ρ g * X * ρ g⁻¹ ∈ tangent ρ H) : tangent ρ H ≤ tangent ρ H.normalCore := fun X m => by
  have := FiniteDimensional.complete ℝ A
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  obtain ⟨c, p, d⟩ := exists_curve (e.isClosedMap _ cl) (mem_cone m)
  refine ⟨fun t => ⟨c t, fun g => e.injective.mem_set_image.1 ?_⟩, Subtype.ext (e.injective (by simp [p])), d⟩
  convert exp_mem (e.isClosedMap _ cl) (mem_cone (h g X m)) t using 1
  rw [map_mul, map_mul, p, ← smul_mul_assoc, ← mul_smul_comm]
  exact (exp_units_conj (ρ.toHomUnits g) _).symm

end SteinbergRankThree.Zassenhaus
