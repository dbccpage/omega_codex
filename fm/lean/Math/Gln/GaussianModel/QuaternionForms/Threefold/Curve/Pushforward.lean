import Gln.GaussianModel.QuaternionForms.Threefold.Curve.ChainRule

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff Quaternion RightActions
namespace Grad
variable {X Z E F : Type} [MeasurableSpace X] [MeasurableSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {P : X → Z} {μ : Measure X} {ν : Measure Z} {M : X → E} {N : Z → E} {S : Set Z} {r : ℝ}
set_option linter.unusedSectionVars false

structure Pushes (P : X → Z) (μ : Measure X) (ν : Measure Z) (S : Set Z) (M : X → E) (N : Z → E) : Prop where
  measurable : Measurable P
  set : MeasurableSet S
  left : IntegrableOn M (P ⁻¹' S) μ
  right : IntegrableOn N S ν
  eq {T} : MeasurableSet T → T ⊆ S → ∫ x in P ⁻¹' T, M x ∂μ = ∫ z in T, N z ∂ν

theorem Pushes.of_generate {C} (g : MeasurableSpace.generateFrom C = ‹MeasurableSpace Z›) (c : IsPiSystem C) (u : univ ∈ C) (p : Measurable P)
    (s : MeasurableSet S) (i : IntegrableOn M (P ⁻¹' S) μ) (j : IntegrableOn N S ν) (e : ∀ T ∈ C, ∫ x in P ⁻¹' (T ∩ S), M x ∂μ = ∫ z in T ∩ S, N z ∂ν) :
    Pushes P μ ν S M N := by
  have R {T} (m : MeasurableSet T) : ∫ x in P ⁻¹' T, M x ∂μ.restrict (P ⁻¹' S) = ∫ z in T, N z ∂ν.restrict S ↔
      ∫ x in P ⁻¹' (T ∩ S), M x ∂μ = ∫ z in T ∩ S, N z ∂ν := by rw [Measure.restrict_restrict m, Measure.restrict_restrict (p m), preimage_inter]
  refine ⟨p, s, i, j, fun {T} m l => inter_eq_left.2 l ▸ (R m).1 ?_⟩
  clear l
  induction T, m using MeasurableSpace.induction_on_inter g.symm c with
  | empty => simp
  | basic T m => exact (R (g.le _ (.basic _ m))).2 (e T m)
  | compl T m h => simpa [setIntegral_compl m j, setIntegral_compl (p m) i, h] using e _ u
  | iUnion T d m h =>
    rw [preimage_iUnion, integral_iUnion m d (Integrable.restrict j), integral_iUnion (fun n => p (m n)) (d.mono fun _ _ => .preimage P)
      (Integrable.restrict i), tsum_congr h]

namespace Pushes
variable (p : Pushes P μ ν S M N)
include p

theorem mono {T} (m : MeasurableSet T) (s : T ⊆ S) : Pushes P μ ν T M N :=
  ⟨p.1, m, p.left.mono_set (preimage_mono s), p.right.mono_set s, fun m t => p.eq m (t.trans s)⟩

theorem apply {c : Z → E →L[ℝ] F} (m : StronglyMeasurable c) (b : ∀ z ∈ S, ‖c z‖ ≤ r) : Pushes P μ ν S (fun x => c (P x) (M x)) fun z => c z (N z) := by
  have B {X : Type} [MeasurableSpace X] {μ : Measure X} {P M} (p : Measurable P) (i : Integrable M μ) {c : Z → E →L[ℝ] F} (m : StronglyMeasurable c) {r}
      (b : ∀ᵐ x ∂μ, ‖c (P x)‖ ≤ r) : Integrable (fun x => c (P x) (M x)) μ :=
    (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).integrable_of_bilin_of_bdd_left r (m.comp_measurable p).aestronglyMeasurable b i
  have I {X : Type} [MeasurableSpace X] {μ : Measure X} {P M} (p : Measurable P) (i : Integrable M μ) (c : SimpleFunc Z (E →L[ℝ] F)) :
      Integrable (fun x => c (P x) (M x)) μ := c.exists_forall_norm_le.elim fun r b => B p i c.stronglyMeasurable (.of_forall fun _ => b _)
  have L {X : Type} [MeasurableSpace X] {μ : Measure X} {P M} (p : Measurable P) (i : Integrable M μ) (s : ∀ᵐ x ∂μ, P x ∈ S) :
      Tendsto (fun n => ∫ x, m.approxBounded |r| n (P x) (M x) ∂μ) atTop (𝓝 (∫ x, c (P x) (M x) ∂μ)) :=
    tendsto_integral_of_dominated_convergence _ (fun _ => (I p i _).1) (i.norm.const_mul |r|)
      (fun n => .of_forall fun x => ContinuousLinearMap.le_of_opNorm_le _ (m.norm_approxBounded_le (abs_nonneg r) n _) _) <| s.mono fun x s =>
        (m.tendsto_approxBounded_of_norm_le ((b _ s).trans (le_abs_self r))).eval_const _
  refine ⟨p.1, p.2, B p.1 p.left m (ae_restrict_of_forall_mem (p.1 p.2) fun _ => b _), B measurable_id p.right m (ae_restrict_of_forall_mem p.2 b),
    fun {T} t s => ?_⟩
  have q := p.mono t s
  refine tendsto_nhds_unique (L p.1 q.left (ae_restrict_of_forall_mem (p.1 t) fun _ m => s m))
    ((L measurable_id' q.right (ae_restrict_of_forall_mem t s)).congr fun n => ?_)
  induction m.approxBounded |r| n using SimpleFunc.induction with
  | @const a V v =>
    have e {X : Type} (P : X → Z) (M : X → E) (x) : V.indicator (Function.const Z a) (P x) (M x) = (P ⁻¹' V).indicator (fun x => a (M x)) x := by
      by_cases h : P x ∈ V <;> simp [h]
    have q := q.mono (t.inter v) inter_subset_left
    simp only [SimpleFunc.coe_piecewise, SimpleFunc.coe_const, Function.const_zero, piecewise_eq_indicator, e P M, e (fun z => z) N, preimage_id']
    rw [setIntegral_indicator v, setIntegral_indicator (p.1 v), ← preimage_inter, a.integral_comp_comm q.left, a.integral_comp_comm q.right,
      q.eq q.2 subset_rfl]
  | @add f g _ a b =>
    exact (integral_add (I measurable_id q.right f) (I measurable_id q.right g)).trans <| congr($a + $b).trans (integral_add (I p.1 q.left f) (I p.1 q.left g)).symm

theorem clm (T : E →L[ℝ] F) : Pushes P μ ν S (fun x => T (M x)) fun z => T (N z) := p.apply stronglyMeasurable_const fun _ _ => le_rfl

end Pushes

theorem Pushes.sum {ι : Type} [Fintype ι] {M : ι → X → E} {N : ι → Z → E} (m : Measurable P) (s : MeasurableSet S) (p : ∀ i, Pushes P μ ν S (M i) (N i)) :
    Pushes P μ ν S (∑ i, M i ·) (∑ i, N i ·) :=
  ⟨m, s, integrable_finsetSum _ fun i _ => (p i).left, integrable_finsetSum _ fun i _ => (p i).right, fun t s => by
    rw [integral_finsetSum _ fun i _ => ((p i).mono t s).left, integral_finsetSum _ fun i _ => ((p i).mono t s).right]
    simp only [(p _).eq t s]⟩

theorem Pushes.lintegral {M : X → ℝ} {N : Z → ℝ} {u : Z → ℝ≥0∞} (p : Pushes P μ ν S M N) (n : 0 ≤ M) (m : Measurable u) :
    ∫⁻ x in P ⁻¹' S, u (P x) * .ofReal (M x) ∂μ = ∫⁻ z in S, u z * .ofReal (N z) ∂ν := by
  have e {T} (t : MeasurableSet T) : ∫ x in P ⁻¹' T, M x ∂μ.restrict (P ⁻¹' S) = ∫ z in T, N z ∂ν.restrict S := by
    rw [Measure.restrict_restrict t, Measure.restrict_restrict (p.1 t), ← preimage_inter, p.eq (t.inter p.2) inter_subset_right]
  have k := ae_nonneg_of_forall_setIntegral_nonneg p.right fun T t _ => (integral_nonneg n).trans_eq (e t)
  have : ((μ.restrict (P ⁻¹' S)).withDensity fun x => .ofReal (M x)).map P = (ν.restrict S).withDensity fun z => .ofReal (N z) := by
    ext T t
    rw [Measure.map_apply p.1 t, withDensity_apply _ t, withDensity_apply _ (p.1 t),
      ← ofReal_integral_eq_lintegral_ofReal (Integrable.restrict p.left) (.of_forall n),
      ← ofReal_integral_eq_lintegral_ofReal (Integrable.restrict p.right) (ae_restrict_of_ae k), e t]
  have := congr(∫⁻ z, u z ∂$this)
  rw [lintegral_map m p.1, lintegral_withDensity_eq_lintegral_mul₀ p.right.aemeasurable.ennreal_ofReal m.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀ p.left.aemeasurable.ennreal_ofReal (m.fun_comp p.1).aemeasurable] at this
  simpa only [Pi.mul_apply, mul_comm] using this

theorem energy {ι σ : Type} [Fintype ι] [Countable σ] {S : σ → Set Z} {v : ι → X → Vec} {N : ι → ι → Z → ℍ} {c : ι → Z → ℍ} {u : Z → ℝ≥0∞}
    (q : Measurable P) (s : ∀ n, MeasurableSet (S n)) (m : ∀ i, StronglyMeasurable (c i)) (n : Measurable u)
    (a : ∀ᵐ x ∂μ, u (P x) ≠ 0 → ∃ n, P x ∈ S n) (b : ∀ᵐ z ∂ν, u z ≠ 0 → ∃ n, z ∈ S n)
    (p : ∀ n i j, Pushes P μ ν (S n) (fun x => herm (v i x) (v j x)) (N i j)) :
    ∫⁻ x, u (P x) * ‖∑ i, v i x <• c i (P x)‖ₑ ^ 2 ∂μ = ∫⁻ z, u z * .ofReal (∑ i, ∑ j, star (c i z) * N i j z * c j z).re ∂ν := by
  let L (i j z) := ContinuousLinearMap.mulLeftRight ℝ ℍ (star (c i z)) (c j z)
  have l (i j) : StronglyMeasurable (L i j) := (ContinuousLinearMap.mulLeftRight ℝ ℍ).continuous₂.comp_stronglyMeasurable
    (f := fun z => (star (c i z), c j z)) ((continuous_star.comp_stronglyMeasurable (m i)).prodMk (m j))
  let T (n : σ × ℕ) := S n.1 ∩ ⋂ i, ⋂ j, {z | ‖L i j z‖ ≤ n.2}
  have t (n) : MeasurableSet (T n) := (s _).inter (.iInter fun i => .iInter fun j => measurableSet_le (l i j).norm.measurable measurable_const)
  have cover {z} : (∃ n, z ∈ S n) → z ∈ ⋃ n, T n := fun ⟨n, m⟩ =>
    (eventually_all.2 fun i => eventually_all.2 fun j => tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖L i j z‖).exists.elim fun k h =>
      mem_iUnion.2 ⟨(n, k), m, mem_iInter₂.2 h⟩
  have e := (Measure.restrict_iUnion_congr (s := T) (μ := (μ.withDensity fun x => u (P x) * ‖∑ i, v i x <• c i (P x)‖ₑ ^ 2).map P)
    (ν := ν.withDensity fun z => u z * .ofReal (∑ i, ∑ j, star (c i z) * N i j z * c j z).re)).2 fun k => (Measure.restrict_congr_meas (t k)).2 fun V h w => by
    have e (x) : (∑ i, ∑ j, star (c i (P x)) * herm (v i x) (v j x) * c j (P x)).re = ‖∑ i, v i x <• c i (P x)‖ ^ 2 := by
      simp only [← op_smul_herm, ← herm_op_smul, ← herm_sum, ← sum_herm, re_herm, real_inner_self_eq_norm_sq]
    have := (Pushes.sum q w fun i => .sum q w fun j => ((p k.1 i j).mono w fun _ m => (h m).1).apply (l i j) fun _ m => mem_iInter₂.1 (h m).2 i j).clm reL
    simp only [L, ContinuousLinearMap.mulLeftRight_apply, reL_apply, e] at this
    rw [Measure.map_apply q w, withDensity_apply _ w, withDensity_apply _ (q w), ← this.lintegral (fun _ => sq_nonneg _) n]
    simp
  have w := MeasurableSet.iUnion t
  have := (Measure.restrict_congr_meas w).1 e _ subset_rfl w
  rw [Measure.map_apply q w, withDensity_apply _ w, withDensity_apply _ (q w), ← lintegral_indicator w, ← lintegral_indicator (q w)] at this
  refine (lintegral_congr_ae (a.mono fun x h => ?_)).symm.trans (this.trans (lintegral_congr_ae (b.mono fun z h => ?_))) <;>
    exact indicator_apply_eq_self.2 fun n => mul_eq_zero_of_left (by_contra fun z => n (cover (h z))) _

end Grad

set_option linter.unusedSectionVars false
open Grad

variable {X X' X'' κ κ' : Type} [Fintype κ] [Fintype κ'] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [SigmaCompactSpace X]
  {H : Set (X → ℝ≥0∞)} [Boxed H] {U K : Set X} [TopologicalSpace X'] [MeasurableSpace X'] [BorelSpace X'] [T2Space X'] [SigmaCompactSpace X']
  {H' : Set (X' → ℝ≥0∞)} [Boxed H'] {U' : Set X'} [TopologicalSpace X''] [MeasurableSpace X''] [BorelSpace X''] [T2Space X''] [SigmaCompactSpace X'']
  {H'' : Set (X'' → ℝ≥0∞)} [Boxed H''] {U'' : Set X''} {Y : Cut H U} {Y' : Cut H' U'} {W : Cut H'' U''} {φ ψ f g w : X → ℝ} {r : ℝ}

theorem Grad.exists_compacts₂ (G : Y.Gradient) (G' : Y'.Gradient) {π : X' → X} (c : Continuous π) {S} (o : IsRegion H S) :
    ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ S) ∧ (∀ᵐ x ∂G.μ, x ∈ S → ∃ n, x ∈ K n) ∧ ∀ᵐ y ∂G'.μ, π y ∈ S → ∃ n, π y ∈ K n := by
  obtain ⟨K, k, a⟩ := exists_compacts G.μ o.isOpen.measurableSet
  obtain ⟨L, l, b⟩ := exists_compacts G'.μ (o.isOpen.preimage c).measurableSet
  exact ⟨fun n => K n ∪ π '' L n, fun n => (k n).1.union ((l n).1.image c), fun n => union_subset (k n).2 (image_subset_iff.2 (l n).2),
    a.mono fun _ h m => (h m).imp fun _ => .inl, b.mono fun y h m => (h m).imp fun _ m => .inr ⟨y, m, rfl⟩⟩

theorem Grad.d_eq_of_Ω (G : Y.Gradient) (k : IsCompact K) (s : K ⊆ U) (a : SmoothOn H f K) (b : SmoothOn H g K)
    (e : (Y.Ω (K.indicator 1) f f).re + (Y.Ω (K.indicator 1) g g).re = 2 * (Y.Ω (K.indicator 1) f g).re) : ∀ᵐ x ∂G.μ.restrict K, G.d f x = G.d g x := by
  have d := ((((dens_Ω G k s a a).add (dens_Ω G k s b b)).clm reL).add ((dens_Ω G k s a b).clm ((-2 : ℝ) • reL))).congr
    (q := fun x => ‖G.d f x - G.d g x‖ ^ 2) <| .of_forall fun x => by simp [norm_sub_sq_real]; ring
  simpa [EventuallyEq, sub_eq_zero] using (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) d.integrable).1
    ((d.indicator k.measurableSet subset_rfl).symm.trans (by simp [e]))

theorem Grad.Pushes.test {Z : Type} [MeasurableSpace Z] {P : X → Z} {μ ν S L N} {M : X → ℍ} {u : Z → ℝ} (p : Pushes P μ ν S M N) (d : Dens μ (P ⁻¹' S) L M)
    (m : Measurable u) (b : ∀ z, |u z| ≤ r) (z : Function.support u ⊆ S) : L (fun x => u (P x)) = ∫ z, u z • N z ∂ν := by
  have s : tsupport (fun x => u (P x)) ⊆ P ⁻¹' S := closure_minimal (fun _ m => z m) d.compact.isClosed
  have := (p.apply ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℍ)).continuous.comp_stronglyMeasurable m.stronglyMeasurable)
    fun z _ => (ContinuousLinearMap.opNorm_lsmul_apply_le _).trans (b z)).eq p.2 subset_rfl
  rw [Function.support_subset_iff'] at z
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x n => by simp [z _ n],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x n => by simp [z _ n]] at this
  exact (d.eq ⟨m.comp p.1, ⟨r, fun _ => b _⟩, d.compact.of_isClosed_subset isClosed_closure s⟩ s).trans this

namespace Cut
variable {π : X' → X} {θ : ℍ ≃ₐ[ℝ] ℍ} (e : Y'.Enlarges Y π θ) (G : Y.Gradient) (G' : Y'.Gradient) {u : X → ℝ≥0∞}

theorem _root_.QuaternionForms.Walls.Grad.re_map (θ : ℍ ≃ₐ[ℝ] ℍ) (c : ℍ) : (θ c).re = c.re := by
  have k (r : ℝ) : θ r = r := θ.commutes r
  have h : θ c.im ^ 2 = (-Quaternion.normSq c.im : ℝ) := by rw [← map_pow, Quaternion.im_sq, map_neg, k, Quaternion.coe_neg]
  have n := Quaternion.normSq_nonneg (a := c.im)
  nth_rw 1 [← c.re_add_im, map_add, k, Quaternion.re_add, Quaternion.re_coe, add_eq_left]
  generalize θ c.im = q, Quaternion.normSq c.im = r at h n
  simp [Quaternion.ext_iff, sq] at h
  by_contra z
  have : q.imI = 0 ∧ q.imJ = 0 ∧ q.imK = 0 := by grind
  simp only [this] at h
  nlinarith [mul_self_pos.2 z, h.1]

include e

theorem Enlarges.energy {f : κ → X → ℝ} {c : κ → X → ℍ} (m : ∀ a, StronglyMeasurable (c a)) (n : Measurable u)
    (s : ∀ x, u x ≠ 0 → x ∈ U ∧ ∀ a, SmoothAt H (f a) x) :
    ∫⁻ y, u (π y) * ‖∑ a, G'.d (f a ∘ π) y <• θ (c a (π y))‖ₑ ^ 2 ∂G'.μ = ∫⁻ x, u x * ‖∑ a, G.d (f a) x <• c a x‖ₑ ^ 2 ∂G.μ := by
  obtain ⟨K, k, l, a, b⟩ := exists_compacts₂ G G' e.pulls.1 (isRegion_family Y f)
  let T : ℍ →L[ℝ] ℍ := θ.toLinearMap.toContinuousLinearMap
  have q := e.pulls.1.measurable
  rw [Grad.energy (c := fun a x => θ (c a x)) (N := fun a b x => θ (herm (G.d (f a) x) (G.d (f b) x))) q (fun n => (k n).measurableSet)
    (fun a => T.continuous.comp_stronglyMeasurable (m a)) n (b.mono fun _ h n => h (s _ n)) (a.mono fun _ h n => h (s _ n)) fun n i j => ?_]
  · have h (c) : star (θ c) = θ (star c) := by simpa only [Quaternion.star_eq_two_re_sub, re_map, map_sub, sub_left_inj] using! (θ.commutes _).symm
    simp only [h, ← map_mul, ← map_sum, re_map, ← op_smul_herm, ← herm_op_smul, ← herm_sum, ← sum_herm]
    simp
  have d := (dens_Ω G (k n) (fun _ m => (l n m).1) (fun _ m => (l n m).2 i) fun _ m => (l n m).2 j).clm T
  have d' := dens_Ω G' (e.proper.isCompact_preimage (k n)) (fun _ m => e.subset (l n m).1) (fun _ m => e.pulls.smoothAt ((l n m).2 i))
    fun _ m => e.pulls.smoothAt ((l n m).2 j)
  refine ⟨q, (k n).measurableSet, d'.integrable, d.integrable, fun t s => (d'.indicator (q t) (preimage_mono s)).symm.trans (.trans ?_ (d.indicator t s))⟩
  have w := (tsupport_indicator (φ := 1) (k n).isClosed s).trans (l n)
  exact e.Ω_eq ⟨isTest_indicator t s (k n), fun _ m => (w m).1⟩ (fun _ m => (w m).2 i) fun _ m => (w m).2 j

theorem Enlarges.ae_iff {f : κ → X → ℝ} {c : κ → X → ℍ} {S} (m : ∀ a, StronglyMeasurable (c a)) (n : MeasurableSet S)
    (s : ∀ x ∈ S, x ∈ U ∧ ∀ a, SmoothAt H (f a) x) :
    (∀ᵐ y ∂G'.μ, π y ∈ S → ∑ a, G'.d (f a ∘ π) y <• θ (c a (π y)) = 0) ↔ ∀ᵐ x ∂G.μ, x ∈ S → ∑ a, G.d (f a) x <• c a x = 0 := by
  have i := (measurable_one (α := ℝ≥0∞)).indicator n
  have q := e.pulls.1.measurable
  have M {X : Type} [MeasurableSpace X] {v : κ → X → Vec} {c : κ → X → ℍ} (n : ∀ a, Measurable (v a)) (m : ∀ a, StronglyMeasurable (c a)) :
      Measurable fun x => ‖∑ a, v a x <• c a x‖ₑ ^ 2 := (Finset.measurable_sum _ fun a _ =>
    ((MulOpposite.continuous_op.comp_stronglyMeasurable (m a)).smul (n a).stronglyMeasurable).measurable).enorm.pow_const 2
  have := congr($(e.energy G G' m i fun x n => s x (mem_of_indicator_ne_zero n)) = 0)
  rw [lintegral_eq_zero_iff (i.fun_mul (M (by fun_prop) m)), lintegral_eq_zero_iff ((i.fun_comp q).fun_mul (M (by fun_prop) fun a => by
    exact θ.toLinearMap.continuous_of_finiteDimensional.comp_stronglyMeasurable ((m a).comp_measurable q)))] at this
  simpa [EventuallyEq, imp_iff_not_or] using this

end Cut
end QuaternionForms.Walls
