import Gln.GaussianModel.SteinbergRankThree.Lamination.Ideals.RealExponentWeights
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Frame
import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.BrianconSkoda
import Gln.GaussianModel.SteinbergRankThree.Surface.Frames.Kernels

noncomputable section

namespace SteinbergRankThree.Lam.Ideals

open GaussianFoundations Maass RankTwoForms Half Function Filter Topology Finset
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι κ : Type} [Fintype ι] [DecidableEq ι] {T : DisjointFramings K ι}
  {h : ι → Gt} {a b : ι} {ψ : Profile 𝔾} {x y : (ι → G) → (ι → Hs) → ℝ≥0} {t w ε : ℝ} {n : ℕ}

variable (T) in
def sec (x : (ι → G) → (ι → Hs) → ℝ≥0) : K.Sub Unit := T.source.sub (T.ideal fun i g z => x g z ^ σ.N i)

variable (T) in
abbrev frame (h : ι → Gt) (a : ι) : Frame K 𝔾 Point := (T a).frame.translate (h a)

theorem ideal_mono {ρ τ : σ → (ι → G) → (ι → Hs) → ℝ≥0} (l : ∀ᶠ i in σ.𝒰, ∀ g z, ρ i g z ≤ τ i g z) :
    T.source.sub (T.ideal ρ) ≤ T.source.sub (T.ideal τ) :=
  T.source.sub_mono (Forests.T_mono (l.mono fun _ l g z => mul_le_mul_right (l g z) _))

theorem sec_mono (l : ∀ g z, x g z ≤ y g z) : sec T x ≤ sec T y := ideal_mono (.of_forall fun _ g z => pow_le_pow_left' (l g z) _)

theorem keeps_metric : T.cocycle.Keeps T.metric := .pi fun _ => Lam.keeps_metric _

theorem sec_one : sec T 1 = T.source.space := by
  simp only [sec, DisjointFramings.ideal, Pi.one_apply, one_pow, mul_one]
  rw [Label.T_eq_sections (ρ := T.metric) (.pi fun _ => isMetric_metric _) keeps_metric, T.source.sub_sections]

omit [Datum] in
theorem rpow_pow_le {r : ℝ≥0} {N : ℕ} (o : r ≤ 1) (l : n ≤ t * N) : (r ^ t) ^ N ≤ r ^ n := by
  rw [← NNReal.rpow_mul_natCast, ← NNReal.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge' r.2 o n.cast_nonneg l

omit [Datum] in
theorem le_rpow_pow {r : ℝ≥0} {N : ℕ} (o : r ≤ 1) (p : 0 ≤ t) (l : t * N ≤ n) : r ^ n ≤ (r ^ t) ^ N := by
  rw [← NNReal.rpow_mul_natCast, ← NNReal.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge' r.2 o (by positivity) l

variable [Fintype κ] [Nonempty κ]

theorem skoda {y : κ → (ι → G) → (ι → Hs) → ℝ≥0} (c : ∀ k, IsNefAfterTwistsCost σ n (y k)) (o : 0 ≤ t) (l : t < w) (wide : ∀ a, n * w < (T a).w)
    (le : ∀ g z, ∃ k, x g z ≤ y k g z ^ w) {X} (H : ∀ s : κ → ℝ, 0 ≤ s → ∑ k, s k = t → sec T (fun g z => ∏ k, y k g z ^ s k) ≤ X) : sec T x ≤ X := by
  obtain ⟨v, l, lv⟩ := exists_between l; obtain ⟨u, lt, lu⟩ := exists_between l
  have pu := o.trans_lt lt; have pv := o.trans_lt l
  have wide (a) : n * v < (T a).w := (wide a).trans_le' (by gcongr)
  have := Forests.skoda (L := T.label) (p := .pi fun _ => polarisation) (fun k => (c k).isNef) (fun k => (c k).smul)
    (.pi fun a => isWide_metric (sub_pos.2 (wide a))) (fun k => (c k).le) (keeps_metric (T := T)) ?_ pu.le lu
  swap
  · filter_upwards [eventually_exponent_nat_mul n v, eventually_all.2 fun a => eventually_exponent_eq_add_sub (by positivity) (wide a).le] with i e f g z
    simp only [DisjointFramings.metric, piWeight, metric, f, e, pow_add, prod_mul_distrib, prod_pow, pow_mul]; exact mul_comm ..
  refine (ideal_mono ?_).trans ((T.source.sub_mono this).trans ?_)
  · filter_upwards [eventually_exponent_lt_mul (pv.trans lv) lv] with i e g z
    obtain ⟨k, le⟩ := le g z
    grw [le, rpow_pow_le ((c k).le g z) e.le, ← le_sup (f := (y · g z)) (mem_univ k)]
  rw [iSup_subtype', T.source.sub_iSup fun _ => by exact inf_le_left]
  refine iSup_le fun ⟨s, p, e⟩ => ?_
  have q (k) : 0 ≤ t / u * s k := mul_nonneg (by positivity) (p k)
  refine (ideal_mono ?_).trans (H (t / u * s ·) q (by rw [← mul_sum, e]; field))
  have m (k) : ∀ᶠ i : σ in σ.𝒰, t / u * s k * σ.N i ≤ expo (s k) i := by
    obtain e | p := (show 0 ≤ s k from p k).eq_or_lt
    · simp [← e]
    · exact (eventually_mul_lt_exponent (mul_lt_of_lt_one_left p ((div_lt_one pu).2 lt))).mono fun _ => le_of_lt
  exact (eventually_all.2 m).mono fun i e g z => (prod_le_prod fun k _ => le_rpow_pow ((c k).le g z) (q k) (e k)).trans (prod_pow ..).le

theorem sec_le {y : κ → (ι → G) → (ι → Hs) → ℝ≥0} {t : κ → ℝ} (c : ∀ k, IsNefAfterTwistsCost σ n (y k)) (o : ∀ k, 0 ≤ t k) (l : ∑ k, t k < w)
    (wide : ∀ a, n * w < (T a).w) (le : ∀ g z, ∃ k, x g z ≤ y k g z ^ w) {X} (H : ∀ k, sec T (fun g z => y k g z ^ t k) ≤ X) : sec T x ≤ X := by
  refine skoda c (sum_nonneg fun k _ => o k) l wide le fun s p e => ?_
  obtain ⟨k, -, l⟩ := exists_le_of_sum_le univ_nonempty e.ge
  refine (sec_mono fun g z => ?_).trans (H k)
  refine (prod_le_prod_of_subset_of_le_one (subset_univ {k}) fun k _ _ => NNReal.rpow_le_one ((c k).le g z) (p k)).trans ?_
  rw [prod_singleton]; exact Real.rpow_le_rpow_of_exponent_ge' (y k g z).2 ((c k).le g z) (o k) l

def back {G : HaarGroup} (ψ : Profile G) (h : ι → G) (a b : ι) : Profile G := (h b • ψ).about (h a)⁻¹

omit [Datum] [Fintype ι] [DecidableEq ι] in
@[simp] theorem back_apply {G : HaarGroup} (ψ : Profile G) (h : ι → G) (u) : back ψ h a b u = ψ ((h b)⁻¹ * u * h a) := by simp [back, mul_assoc]

omit [Datum] [Fintype ι] [DecidableEq ι] in
theorem peak_back {G : HaarGroup} (ψ : Profile G) (h : ι → G) : (back ψ h a b).peak = ψ.peak := by simp [back]

theorem D_frame : (frame T h a).D (frame T h b) ψ = (T a).frame.D (T b).frame (back ψ h a b) := Frame.D_translate ..

section

variable (s : Sparse graphSpread (support ψ))
include s

theorem sparse_back : Sparse graphSpread (support (back ψ h a b)) := (s.translate (h b)⁻¹ (h a)).mono le_rfl fun u m => (back_apply ψ h u).symm.trans_ne m

theorem exists_graphWeight (h : ι → Gt) (a b ε g z) : ∃ (r : ℝ≥0) (u : Gt), r ≤ 1 ∧
    (∀ i : σ, graphWeight a b (inside ε (back ψ h a b)) i g z = r ^ expo (inside ε (back ψ h a b) u) i) ∧
      ∀ t, near h a b (ψ.lower t) g z = r ^ (back ψ h a b).lower t u := by
  obtain ⟨δ, k⟩ := exists_single s h a b g z
  refine ⟨_, _, gap_le_one _ _, fun i => finprod_eq_single _ δ fun d n => ?_, fun t => (near_eq k (by simp) (by simp +contextual)).trans
    (congrArg (fun s => _ ^ max (s - max t 0) 0) (back_apply ψ h _).symm)⟩
  obtain k | k := k d n
  · rw [notMem_support.1 (mt (support_inside ε (back ψ h a b) ·) (by rwa [mem_support, back_apply]))]; simp
  · simp [k]

theorem le_graphWeight (p : 0 < ε) (h : ι → Gt) (a b) :
    ∀ᶠ i : σ in σ.𝒰, ∀ g z, near h a b ψ g z ^ σ.N i ≤ graphWeight a b (inside ε (back ψ h a b)) i g z := by
  have k := isSimple_inside p (back ψ h a b)
  filter_upwards [k.finite.eventually_all.2 (Set.forall_mem_range (p := fun t => ∀ᶠ i : σ in σ.𝒰, expo t i < (t + ε) * σ.N i) |>.2
    fun u => eventually_exponent_lt_mul (by linarith [k.nonneg u]) (lt_add_of_pos_right _ p))] with i m g z
  obtain ⟨r, u, o, e, f⟩ := exists_graphWeight (σ := σ) s h a b ε g z
  specialize f 0; rw [Divisor.lower_zero_eq, Divisor.lower_zero_eq] at f
  rw [e, f]; refine rpow_pow_le o ?_
  obtain l | l := le_max_iff.1 (inside_le_lower p (back ψ h a b) u)
  · grw [m _ ⟨u, rfl⟩, l]; simp [p.le]
  · rw [exponent_eq_zero_of_nonpos l, Nat.cast_zero]; exact mul_nonneg (by simp) (by simp)

theorem graphWeight_le (p : 0 < ε) (h : ι → Gt) (a b) :
    ∀ᶠ i : σ in σ.𝒰, ∀ g z, graphWeight a b (inside ε (back ψ h a b)) i g z ≤ near h a b (ψ.lower (3 * ε)) g z ^ σ.N i := by
  filter_upwards [(isSimple_inside p (back ψ h a b)).finite.eventually_all.2 fun t _ => eventually_mul_lt_exponent (sub_lt_self t p)] with i m g z
  obtain ⟨r, u, o, e, f⟩ := exists_graphWeight (σ := σ) s h a b ε g z
  rw [e, f]; refine le_rpow_pow o (by simp) ?_
  have := lower_le_inside p (back ψ h a b) u
  rw [Divisor.lower_apply] at this ⊢
  rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg _)]; refine max_le ((m _ ⟨u, rfl⟩).le.trans' ?_) (by simp)
  gcongr ?_ * _; grind

end

variable (T ψ) in
structure Fits : Prop where
  sparse : Sparse graphSpread (support ψ)
  wide : ∀ a, graphCostWidth * ψ.peak < (T a).w

variable (f : Fits T ψ)
include f

theorem Fits.le (u) : graphCostWidth * back ψ h a b u ≤ (T a).w ⊓ (T b).w := by grw [back_apply, ψ.le_peak]; exact le_inf (f.wide a).le (f.wide b).le

theorem Fits.inside_le (p : 0 < ε) (u) : graphCostWidth * inside ε (back ψ h a b) u ≤ (T a).w ⊓ (T b).w := by grw [Lam.inside_le p, f.le]

theorem sec_le_D (d : a ≠ b) (l : ∀ g z, x g z ≤ near h a b ψ g z) : sec T x ≤ (frame T h a).D (frame T h b) ψ := by
  rw [D_frame]
  refine (sec_mono l).trans ((ge_of_tendsto (T.tendsto_inside d _ (sparse_back f.sparse) f.le) ?_).trans inf_le_right)
  filter_upwards [self_mem_nhdsWithin] with ε p using ideal_mono (le_graphWeight f.sparse p h a b)

theorem D_le_sec (d : a ≠ b) (p : 0 < ε) : T.source.space ⊓ (frame T h a).D (frame T h b) ψ ≤ sec T (near h a b (ψ.lower (3 * ε))) := by
  refine le_trans ?_ (ideal_mono (graphWeight_le f.sparse p h a b))
  rw [D_frame, T.sub_ideal_graphWeight d (isEdge_inside p (sparse_back f.sparse)) (f.inside_le p)]
  exact (T.D_le_sub_graphKer d _ p).trans (T.source.sub_mono (Cuts.graphKer_anti (inside_le_lower p _)))

end SteinbergRankThree.Lam.Ideals
