import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Scalars.LeadingTerm
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Scalars.Cutoff
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Scalars.Generation

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Cuts Terms Function
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {Q Q' : Terms σ Hs G} {t u v w : ℝ} {Y : Set G}
  {L : Label K (Fin 2 → Hs) (Fin 2 → Γ) (Fin 2 → G)} {s : L.Fun}

def canonical₂ (v w : ℝ) : Cocycle σ (Fin 2 → Hs) (Fin 2 → Γ) := .pi fun a => canonical (![v, w] a)

theorem absorbs_graphKer (ψ) : L.Absorbs (L.graphKer 0 1 ψ) :=
  .iInf fun _ => .iInf fun t => .iInf fun _ => .iInf fun m => .iInf fun _ => ((isGraph_smul (by simp) ⊥ _).isReduction t).absorbs m

theorem IsEdge.act_mem_graphKer {ψ} (h : IsEdge ψ) (e : L.only .univ s = s) (m : s ∈ L.graphKer 0 1 ψ) (j γ) : L.act j γ s ∈ L.graphKer 0 1 ψ := by
  obtain ⟨c, l⟩ := Cuts.exists_le_graphWeight e m (by simp) h
  have w := (isMetric_stair (σ := σ) (H := Fin 2 → G) (P := Fin 2 → Hs) c).toIsWeight
  exact (Label.le_act l (w.mul (h.isWeight_graphWeight 0 1)) (by simp [Cocycle.translate, mul_assoc])).mem_graphKer (w.translate j γ) (by simp) h

theorem only_mul_mem_graphKer {Z} {V : Set Gt} {f : σ → Fn ⊥ (Fin 2 → Hs)} (m : MeasurableSet Z) (k : IsMult fun i => (f i).1)
    (h : ∀ δ, ∀ g ∈ Z, shift (g 0) (g 1) δ ∈ V → ∀ᶠ i in σ.𝒰, f i ∈ (isGraph_smul (zero_ne_one' (Fin 2)) ⊥ (unitMat δ)).ideal ^ expo t i) (s) :
    L.only Z (L.mul (fun i => (f i).1) s) ∈ L.graphKer 0 1 (V.indicator fun _ => t) := mem_graphKer.2 fun δ u Z' m' l => by
  obtain p | p := le_or_gt u 0
  · simp [graphJets, along_of_nonpos p]
  have o := isOper_graph (σ := σ) (0 : Fin 2) 1 (unitMat δ) u
  rw [graphJets, Module.End.mul_apply, along, ← only_app Z o, only_only m' m]
  obtain e | ⟨g, a, b⟩ := (Z' ∩ Z).eq_empty_or_nonempty
  · simp [e]
  have v := Set.mem_of_indicator_ne_zero (p.trans_le (l g a)).ne'
  rw [← Module.End.mul_apply (L.app _), Jets.mul, ← L.app_comp o k.isOper, L.app_congr (o.comp k.isOper) .zero]
  · exact (congrArg _ (LinearMap.congr_fun L.app_zero s)).trans (map_zero _)
  filter_upwards [h δ g b v, scaledExponent_mono ((l g a).trans_eq (Set.indicator_of_mem v _))] with i h l f' c
  exact congrArg Subtype.val ((IsGraph.tay_eq_zero _).2 (Ideal.mul_mem_right ⟨f', mem_Fn.2 c⟩ _ (Ideal.pow_le_pow_right l h)))

namespace Cutoff

variable (c : Cutoff σ Y)

abbrev peak (u : ℝ) : Terms σ Hs G := single (f := fun i z => (decayingWeightFunction z ^ 3) ^ expo (u / 6) i) c.measurable (by ordinary) fun _ => by is_fn

theorem falls_peak (p : 0 < u) : (c.peak u).Falls (canonical u) c.Z fun i z => canon z ^ expo u i := by
  refine ⟨c.bounded, fun _ => le_rfl, (isMetric_metric u).toIsWeight, keeps_metric u, u / 6, by positivity, fun _ R => ?_⟩
  filter_upwards [eventually_exponent_nat_mul 6 (u / 6)] with i e z _
  rw [Nat.cast_ofNat, mul_div_cancel₀ _ (by simp)] at e
  rw [e, pow_mul, ← mul_pow, nnnorm_pow]; gcongr
  rw [le_inv_mul_iff₀' (height_pos z), ← div_le_one (by simp)]
  simpa [div_pow, div_mul_eq_mul_div, ← pow_mul] using decayingWeightFunction_pow_mul_height z

include c in
theorem exists_scalar (p : 0 < u) : ∃ Q : Terms σ Hs G, Q.HasWidth u ∧ Q.Leads c.Z c.pt :=
  have h := c.falls_peak p
  ⟨h.series, ⟨p.le, h.decays.in_series, h.series_le⟩, h.leads (leads_single le_rfl (by simp +contextual [SizeLe, nnnorm_spike])
    (by simp [nnnorm_spike c.pt_mem])) (by simp +contextual [canon_of_mem_region]) c.apart⟩

theorem nnnorm_le (R) : ∀ᶠ i in σ.𝒰, ∀ z ∈ region _ R, ‖c.g i z‖₊ ≤ (((ℓ : ℝ≥0) ^ R) ^ 3 * ((ℓ : ℝ≥0) ^ R) ^ 3) ^ c.cost := by
  filter_upwards [c.le R] with i h z m
  refine (le_mul_of_one_le_right' (one_le_pow₀ (one_le_height z))).trans ((h z m).trans ?_)
  grw [canon_le, canon_le, height_apply_le, height_apply_le, mem_region_iff_height.1 m]

abbrev chi (t : ℝ) : Terms σ (Fin 2 → Hs) (Fin 2 → G) :=
  single (f := fun i z => c.g i z ^ expo t i) (.univ_pi fun _ => c.measurable) ⟨⟨⊥, .of_forall fun i => (c.isFn i).pow _⟩, fun R =>
    ((IsCount.expo t).pow_le_size _).imp fun _ h => (h.and (c.nnnorm_le R)).mono fun _ h z m =>
      (nnnorm_pow ..).trans_le ((pow_le_pow_left' (h.2 z m) _).trans h.1)⟩ fun i => (c.isFn i).pow _

abbrev expand (t : ℝ) (Q : Terms σ Hs G) : Terms σ (Fin 2 → Hs) (Fin 2 → G) :=
  haveI k := isFn_apply (𝕜 := ⊥) (A := fun _ : Fin 2 => Hs) 1
  (c.chi t).mul ((Q.eval 0).map (isOper_taylorAlong (a := 0) (.expo t) k) fun _ => isLinear_taylorAlong (a := 0) k _)

theorem expand_apply (n) (f : Hs → Cl) (z : Fin 2 → Hs) :
    taylorAlong n 0 (fun z : Fin 2 → Hs => z 1) (fun z => f (z 0)) z = taylorPoly n (z 1) f (z 0) := rfl

theorem falls_expand (p : 0 < t) (h : Q.HasWidth w) : (c.expand t Q).Falls (canonical₂ (c.cost * t) (c.cost * t + w)) (.pi .univ fun _ => c.Z)
    fun i z => ∏ a, canon (z a) ^ expo (![c.cost * t, c.cost * t + w] a) i := by
  refine ⟨closure_pi_set .univ (fun _ : Fin 2 => c.Z) ▸ isCompact_univ_pi fun _ => c.bounded, fun _ => Set.inter_subset_left,
    IsWeight.pi fun _ => (isMetric_metric _).toIsWeight, Cocycle.Keeps.pi fun _ => keeps_metric _, t, p, fun a R => ?_⟩
  filter_upwards [c.le R, h.le a.2 R, scaledExponent_add (by positivity : 0 ≤ c.cost * t) h.1, eventually_exponent_nat_mul c.cost t] with i l b e e' z m
  have k := taylorPoly_le_of_spread (Q.isFn a.2 i) (B := canon (z 1) ^ expo w i) (fun y s => canon_congr s ▸
    b y (by rw [mem_region_iff_height, ← height_congr s, ← mem_region_iff_height]; exact mem_region_pi.1 m 1))
      (height_apply_le z 1) (height_apply_le z 0) (expo t i)
  grw [expand_apply, nnnorm_mul, nnnorm_pow, k, (le_div_iff₀ (by simp)).2 (l z m), mul_left_comm, ← mul_pow]
  rw [show (canon (z 0) * canon (z 1)) ^ c.cost / height z ^ 3 * height z ^ 2 = (height z)⁻¹ * (canon (z 0) * canon (z 1)) ^ c.cost by field_simp]
  simp only [Fin.prod_univ_two, Matrix.cons_val, e, e']; apply le_of_eq; ring

theorem sizeLe_expand {a} (h : SizeLe (Q.f a) 0 u) : SizeLe ((c.expand t Q).f ((), a)) 0 u := by
  filter_upwards [c.nnnorm_le 0, h] with i l b z m
  have r (a) : height (z a) ≤ 1 := (mem_region_iff_height.1 (mem_region_pi.1 m a))
  have k := taylorPoly_le_of_spread (Q.isFn a i) (fun y s => b y (mem_region_iff_height.2 (height_congr s ▸ r 1))) (r 1) (r 0) (expo t i)
  grw [expand_apply, nnnorm_mul, nnnorm_pow, k, l z m]; simp

variable (p : 0 < t) (h : Q.HasWidth w) (k : Q'.HasWidth w)

def moved : Terms σ (Fin 2 → Hs) (Fin 2 → G) := (c.falls_expand p h).series

theorem moved_in : (c.moved p h).In (canonical₂ (c.cost * t) (c.cost * t + w)) := (c.falls_expand p h).decays.in_series

theorem moved_leads (l : Q.Leads c.Z c.pt) : (c.moved p h).Leads (.pi .univ fun _ => c.Z) fun _ => c.pt := by
  obtain ⟨a, l, b, e, δ, q, k⟩ := l
  refine (c.falls_expand p h).leads ⟨((), a), fun g m => ⟨m, l (m 0 trivial)⟩, c.sizeLe_expand b, ?_, δ, q, fun b n ⟨g, x, y⟩ =>
    c.sizeLe_expand (k b.2 (fun e => n (Prod.ext rfl e)) ⟨g 0, x.2, y 0 trivial⟩)⟩ (by simp +contextual [canon_of_mem_region])
      fun γ g a b z x y => funext fun n => c.apart _ _ (a n trivial) (b n trivial) _ (mem_region_pi.1 x n) (mem_region_pi.1 y n)
  filter_upwards [e, scaledExponent_pos p] with i e p
  obtain ⟨_, o⟩ := exists_isFn_taylorPoly (expo t i) c.pt (Q.f a i)
  have := congrFun (taylorPoly_taylorPoly 1 (expo t i) c.pt (Q.f a i)) c.pt
  rw [inf_eq_left.2 p, taylorPoly_one_eq o, taylorPoly_one_eq (Q.isFn a i)] at this
  rw [expand_apply]; simp [this, e, c.nnnorm_pt]

theorem expand_sub_mem (t Q s) :
    (c.expand t Q).op L.toCuts s - (c.chi t).op L.toCuts ((Q.eval 0).op L.toCuts s) ∈ L.graphKer 0 1 (c.V.indicator fun _ => t) := by
  rw [← op_mul, ← (((c.expand t Q).hasSum _ s).sub (((c.chi t).mul (Q.eval 0)).hasSum _ s)).tsum_eq]
  refine tsum_mem (absorbs_graphKer _).isClosed fun a => ?_
  have m := (c.expand t Q).isMult a; have m' := ((c.chi t).mul (Q.eval 0)).isMult a
  have R : IsGraph ⊥ 0 fun z : Fin 2 → Hs => z 1 := ⟨isFn_apply 1, fun _ _ => rfl⟩
  let f (i) : Fn ⊥ _ := ⟨_, mem_Fn.2 ((Q.eval (0 : Fin 2)).isFn a.2 i)⟩
  let g (i) : Fn ⊥ _ := ⟨_, mem_Fn.2 (c.isFn i)⟩
  rw [← map_sub, ← LinearMap.sub_apply, ← Jets.mul_sub' m m']
  refine only_mul_mem_graphKer (f := fun i => g i ^ expo t i * R.tay (expo t i) (f i) - g i ^ expo t i * f i)
    ((c.expand t Q).measurable a) (m.sub m') (fun δ x z v => ?_) s
  obtain rfl | n := eq_or_ne δ 1
  · refine .of_forall fun i => ?_
    rw [← mul_sub, ← neg_sub]
    refine Ideal.mul_mem_left _ _ (neg_mem (Ideal.pow_right_mono (Ideal.span_le.2 ?_) _ (R.sub_tay_mem _ _)))
    exact Set.range_subset_iff.2 fun _ => IsGraph.mem_ideal _ (by simp [IsGraph.eqn])
  · filter_upwards [c.eq_zero (z.1 0 trivial) (z.1 1 trivial) v n] with i e
    rw [← mul_sub]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (IsGraph.mem_ideal _ fun _ => e _ rfl) _)

theorem moved_sub_mem {j} (m : s ∈ L.sections j) (l : (Set.univ.pi fun _ => Y) ⊆ L.window) :
    (c.moved p h).op L.toCuts ((Q'.eval 0).op L.toCuts s) -
    (Q.eval 0).op L.toCuts ((c.moved p k).op L.toCuts s) ∈ L.graphKer 0 1 (c.V.indicator fun _ => t) := by
  have a {Q Q' : Terms σ Hs G} (h : Q.HasWidth w) (k : Q'.HasWidth w) := (c.falls_expand p h).decays.hasSum
    (fun _ g m => l fun a t => c.subset (m.1 a t)) (.refl _) ((k.mem.eval 0).op_mem (.refl _) m)
  rw [← Module.End.mul_apply ((Q.eval 0).op _), Terms.commute, Module.End.mul_apply, moved, moved, ← ((a h k).sub (a k h)).tsum_eq]
  refine tsum_mem (absorbs_graphKer _).isClosed fun γ => ?_
  rw [← map_sub]
  refine IsEdge.act_mem_graphKer ⟨.const p.le c.isOpen.measurableSet c.compact, c.sparse.mono le_rfl Set.support_indicator_subset⟩ ?_ ?_ _ _
  · exact (map_sub ..).trans (congrArg₂ _ ((c.expand t Q).isScalar.only_univ _) ((c.expand t Q').isScalar.only_univ _))
  have := sub_mem (c.expand_sub_mem t Q ((Q'.eval 0).op L.toCuts s)) (c.expand_sub_mem t Q' ((Q.eval 0).op L.toCuts s))
  rwa [← Module.End.mul_apply ((Q.eval 0).op _), Terms.commute, Module.End.mul_apply, sub_sub_sub_cancel_right] at this

end Cutoff

end SteinbergRankThree.Lam
