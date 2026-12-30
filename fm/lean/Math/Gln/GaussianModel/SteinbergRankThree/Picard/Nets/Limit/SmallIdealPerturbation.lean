import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Factors.EdgeIdealBounds
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Exactness.Defs
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Degrees
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.CoxRing
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.GroundFieldEmbeddings
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.RescaledLimits
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Limit.ThinLayers
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Relations.LocalWeightRelations

noncomputable section

namespace SteinbergRankThree

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam Filter Topology Set Function
open scoped NNReal

theorem Surface.eventually_excess_diagonal_smul_le {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] (S : Surface Ω G P) (ψ : Profile G) :
    ∀ δ > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ c > 0, ∀ T ∈ S.frames, ∀ U ∈ S.frames, Disjoint T.sites U.sites → c ≤ T.width → c ≤ U.width →
      exc (T.space ⊓ U.space) (T.D U ((ε * c) • ψ)) ≤ δ * (rk T.space * rk U.space) := by
  refine Generation.profile_induction (p := fun ψ => ∀ δ > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ c > 0, ∀ T ∈ S.frames, ∀ U ∈ S.frames, Disjoint T.sites U.sites → c ≤ T.width →
    c ≤ U.width → exc (T.space ⊓ U.space) (T.D U ((ε * c) • ψ)) ≤ δ * (rk T.space * rk U.space)) (U := ⊥) ((nhdsSet_singleton (x := (1 : G))).le S.nhd_mem)
    (fun _ _ a b δ p => ?_) (fun g φ _ s _ δ p => ?_) Level.bot_fixes
  · filter_upwards [a _ (half_pos p), b _ (half_pos p)] with ε a b c q T m U n d l k
    grw [Divisor.scale_sup, Frame.D_sup d, excess_inf_le₂, a c q T m U n d l k, b c q T m U n d l k, ← add_mul, add_halves]
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds ((Continuous.tendsto' (f := fun ε : ℝ => S.bound * (ε * φ.peak)) (by fun_prop) 0 0
    (by simp)).eventually_le_const one_pos), nhdsWithin_le_nhds ((Continuous.tendsto' (f := fun ε : ℝ => 9 * ε ^ 2 * φ.area) (by fun_prop) 0 0
    (by simp)).eventually_le_const p)] with ε (e : 0 < ε) (a : _ ≤ _) (b : _ ≤ _) c q T m U n d l k
  have o := (mul_pos e q).le; have := T.unit_pos; have := U.unit_pos; have := T.width_pos; have := U.width_pos; have := φ.area_nonneg
  have w : S.bound * ((ε * c) • φ).peak ≤ c := by rw [Divisor.peak_smul, max_eq_left o]; nlinarith
  have t : tsupport ⇑((ε * c) • φ) ⊆ S.nhd := tsupport_mul_subset_right.trans s
  have : T.width + U.width + S.bound * ((ε * c) • φ).peak ≤ 3 * T.width * U.width / c := by rw [le_div_iff₀ q]; nlinarith
  have z := mul_nonneg S.bound_pos.le ((ε * c) • φ).peak_nonneg
  rw [Divisor.scale_translate, ← Frame.D_translate_right]
  refine (S.excess_diagonal_le₅ ⟨m, t, w.trans l⟩ ⟨S.translate_mem n g, t, w.trans k⟩ d).trans ?_
  grw [Frame.translate_width, Frame.translate_unit, Divisor.area_smul, max_eq_left o, this, T.rk_space, U.rk_space, ← b]
  exact le_of_eq (by field_simp; ring)

namespace Picard

variable [Datum] {ι κ : Type} [Fintype ι] [Fintype κ] {μ ξ : admissible ι}

def canonicalLineProduct (k : ι → ℕ) : admissible ι := ∑ a, k a • ⟨_, canon_mem a⟩

theorem coe_canons (k : ι → ℕ) : (canonicalLineProduct k).1 = ∑ a, k a • Line.canon a := by simp [canonicalLineProduct]

@[simp] theorem degree_canons (k : ι → ℕ) : degree (canonicalLineProduct k) = k := (has_degree _).unique (congrArg _ (coe_canons k))

theorem sum_canon : ∑ a, (⟨_, canon_mem a⟩ : admissible ι) = canonicalLineProduct 1 := by simp [canonicalLineProduct]

theorem below_canons (μ : admissible ι) : μ.1.Below (canonicalLineProduct (degree μ)).1 := by
  have e : μ.1.factor = (canonicalLineProduct (degree μ)).1.factor := coe_canons (degree μ) ▸ has_degree μ
  obtain ⟨Z, R, c, h⟩ := Bundles.exists_bounded (ι → Hs) (ι → Γ) (ι → G)
  exact ⟨e, ((Relations.steps μ.1).le (Relations.steps (canonicalLineProduct (degree μ)).1) (fun _ _ => by simp [coe_canons]) c.closure R).exists.imp fun C l g z =>
    let ⟨γ, a, b⟩ := h g z; (one_mul _).ge.trans (Relations.le_of_smul e ((one_mul _).trans_le (l _ a _ b)))⟩

def reduced : AddChar (admissible ι) ((ι → G) → (ι → Hs) → ℝ≥0) where
  toFun μ g z := μ.1.ω g z / ∏ a, canon (z a) ^ degree μ a
  map_zero_eq_one' := by ext : 2; simp
  map_add_eq_mul' _ _ := by ext : 2; simp [pow_add, Finset.prod_mul_distrib, div_mul_div_comm]

theorem ω_eq_reduced (μ : admissible ι) (g z) : μ.1.ω g z = (∏ a, canon (z a) ^ degree μ a) * reduced μ g z :=
  (mul_div_cancel₀ _ (Finset.prod_pos fun _ _ => by simp).ne').symm

@[simp] theorem reduced_canonicalLineProduct (k : ι → ℕ) : reduced (canonicalLineProduct k) = 1 := funext₂ fun _ _ =>
  (div_eq_one_iff_eq (Finset.prod_pos fun _ _ => by simp).ne').2 (by simp [coe_canons])

variable (ι) in
def gaps : Submonoid ((ι → G) → (ι → Hs) → ℝ≥0) := .closure (range fun e : Edge ι => e.gap)

theorem reduced_mem {μ} (m : μ ∈ AddSubmonoid.closure (range Line.basic)) : reduced ⟨μ, μ, m, .rfl⟩ ∈ gaps ι := by
  classical
  have one (a : ι) : reduced ⟨_, canon_mem a⟩ = 1 := by simpa only [canonicalLineProduct, Pi.single_apply, ite_smul, one_smul, zero_smul, Fintype.sum_ite_eq'] using reduced_canonicalLineProduct (Pi.single a 1)
  induction m using AddSubmonoid.closure_induction with
  | zero => exact reduced.map_zero_eq_one.symm.subst (motive := (· ∈ gaps ι)) (one_mem _)
  | add _ _ _ _ a b => exact (reduced.map_add_eq_mul ..).symm.subst (motive := (· ∈ gaps ι)) (mul_mem a b)
  | mem _ m =>
    obtain ⟨a | e, rfl⟩ := m
    · exact (one a).symm.subst (motive := (· ∈ gaps ι)) (one_mem _)
    have : reduced ⟨_, twist_mem e⟩ = 1 := by
      change reduced (graphCostWidth • (⟨_, canon_mem e.a⟩ + ⟨_, canon_mem e.b⟩)) = 1; simp only [AddChar.map_nsmul_eq_pow, AddChar.map_add_eq_mul, one]; simp
    refine Submonoid.subset_closure ⟨e, funext₂ fun g z => eq_div_of_mul_eq (Finset.prod_pos fun _ _ => by simp).ne' ?_⟩
    have k := ω_eq_reduced ⟨_, twist_mem e⟩ g z
    simp only [this] at k; simp [Line.basic, k, mul_comm]

variable [DecidableEq ι] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {I J : (ι → G) → (ι → Hs) → ℝ≥0} (T : DisjointFramings K ι) {x y t u : ℝ}

variable (σ) in
theorem cost_exists_ideal_order_bound (m : I ∈ gaps ι) : ∃ n, Ideals.IsNefAfterTwistsCost σ n I := Submonoid.closure_induction (by
  rintro _ ⟨e, rfl⟩; exact ⟨_, graphGap_le_one _ _ _, graphGap_smul _ _ _, e.isNef⟩) ⟨0, .one⟩ (fun _ _ _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩) m

def thick (I : (ι → G) → (ι → Hs) → ℝ≥0) (t : ℝ) : K.Sub Unit := T.source.sub (T.ideal fun i g z => I g z ^ expo t i)

theorem thick_pow (I t) (n : ℕ) : thick T (I ^ n) t = thick T I (n * t) := by
  apply le_antisymm <;> exact Ideals.ideal_mono ((eventually_exponent_nat_mul n t).mono fun _ e _ _ => by simp [e, pow_mul])

theorem thick_anti (h : ∀ g z, I g z ≤ 1) (l : t ≤ u) : thick T I u ≤ thick T I t :=
  Ideals.ideal_mono ((scaledExponent_mono l).mono fun _ l _ _ => pow_le_pow_right_of_le_one' (h ..) l)

theorem T_eq_ideal {W : ι → ℝ} (p : 0 ≤ W) (q : 0 ≤ u) (e : ∀ a, (T a).w = W a + degree μ a * u) :
    T.label.T T.cocycle (spare W * μ.1.weight u) = T.ideal fun i g z => reduced μ g z ^ expo u i := by
  suffices k : ∀ᶠ i : σ in σ.𝒰, ∀ g z, spare W i g z * μ.1.weight u i g z = T.metric i g z * reduced μ g z ^ expo u i from
    (Forests.T_mono (k.mono fun _ k g z => (k g z).le)).antisymm (Forests.T_mono (k.mono fun _ k g z => (k g z).ge))
  filter_upwards [eventually_all.2 fun a => scaledExponent_add (p a) (mul_nonneg (degree μ a).cast_nonneg q), eventually_all.2 fun a => eventually_exponent_nat_mul (degree μ a) u] with i a b g z
  simp only [Line.weight, ω_eq_reduced, DisjointFramings.metric, piWeight, metric, e, a, b, pow_add, pow_mul, Finset.prod_mul_distrib, Finset.prod_pow, mul_pow, mul_assoc]

theorem thick_inf_le {m n} (i : Ideals.IsNefAfterTwistsCost σ m I) (j : Ideals.IsNefAfterTwistsCost σ n J) {a b : ℕ} {p : ℝ} (o : 0 ≤ t) (q : p ∈ Ioo 0 1) (l : a * t < x * p)
    (k : b * t < y * (1 - p)) (w : ∀ c, (m * a + n * b) * t < (T c).w) : thick T I x ⊓ thick T J y ≤ thick T (I ^ a * J ^ b) t := by
  have near {c d : ℝ} (l : c * t < d) := (tendsto_id.const_mul c).eventually_lt_const l
  obtain ⟨u, lt, l, k, w⟩ := ((near l).and ((near k).and (eventually_all.2 fun c => near (w c)))).exists_gt
  have pow {m I} (i : Ideals.IsNefAfterTwistsCost (ι := ι) σ m I) (a : ℕ) : Ideals.IsNefAfterTwistsCost σ (m * a) (I ^ a) := by
    induction a with | zero => exact .one | succ _ h => exact h.mul i
  have u0 := o.trans lt.le
  have weight {m I} (i : Ideals.IsNefAfterTwistsCost (ι := ι) σ m I) (x) : IsWeight fun (i : σ) g z => I g z ^ expo x i := by
    simpa [Finset.prod_eq_zero_iff, (canon_pos _).ne'] using
      (i.isNef.1.div ((m • ∑ a : ι, Line.canon a).isMetric_ω fun _ _ => by simp [Finset.prod_pos])).power (.expo x)
  have le {a : ℕ} {x p : ℝ} (q : 0 < p) (l : a * u < x * p) : ∀ᶠ i : σ in σ.𝒰, (a * expo u i : ℕ) ≤ expo x i * p := by
    filter_upwards [((tendsto_exponent_div u0).const_mul _).eventually_lt ((tendsto_exponent_div (pos_of_mul_pos_left (l.trans_le' (by positivity)) q.le).le).mul_const _) l] with i l
    contrapose! l; push_cast at l; grw [← mul_div_assoc, div_mul_eq_mul_div, l]
  rw [thick, thick, ← T.source.sub_inf]
  refine T.source.sub_mono (le_trans (le_inf (inf_le_left.trans inf_le_left) (le_iInf (Bool.rec inf_le_right inf_le_left)))
    (T.iInf_ideal_le (ρ := fun c i g z => cond c I J g z ^ expo (cond c x y) i) (Bool.rec (weight j _) (weight i _))
      ((pow i a).mul (pow j b)) o lt (fun c => by simpa using (w c).le) ?_))
  filter_upwards [le q.1 l, le (sub_pos.2 q.2) k] with c l k g z
  refine (exists_prod_pow_le id (x := (cond · I J g z)) (p := (cond · p (1 - p))) (m := (cond · a b * expo u c)) (n := fun d => expo (cond d x y) c)
    (Bool.rec (j.le g z) (i.le g z)) (Bool.rec (sub_pos.2 q.2).le q.1.le) (by simp) (Bool.rec k l)).imp fun d h => ?_
  rw [Fintype.prod_eq_single (⟨d, rfl⟩ : {j // id j = d}) fun x n => (n (Subtype.ext x.2)).elim] at h
  simpa [mul_pow, pow_mul] using! h

variable (K) in
theorem exists_enlargedScale (h : ∀ g z, reduced μ g z ≤ 1) {δ : ℝ} (p : 0 < δ) : ∃ x > 1, ∀ (T : DisjointFramings K ι) (k : ι → ℕ), ∀ c > 0,
    (∀ a, (T a).w = k a * c ∧ 3 * (degree μ a + 2) ≤ k a) → exc (thick T (reduced μ) c) (thick T (reduced μ) (x * c)) ≤ δ * rk T.source.space := by
  have wide : (canonicalLineProduct 2).1.Wide (piPolar ι) := by simpa [polar_eq, coe_canons, Finset.smul_sum] using Line.wide_polar (H := ι → G) (p := piPolar ι)
  let A := μ + canonicalLineProduct 2; let B := canonicalLineProduct (degree μ) + canonicalLineProduct 2
  obtain ⟨C, c0, D, l⟩ := Label.exists_layer K (A := A.1) (B := B.1) (wide.add_left _) (wide.add_left _) ((below_canons μ).add .rfl).factor fun g z =>
    mul_le_mul_left (by grw [ω_eq_reduced, h]; simp [coe_canons]) _
  obtain ⟨n, n0, d⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (D : ℝ)).eventually_le_const p)).exists
  have m0 := Nat.mul_pos c0 n0
  refine ⟨1 + 1 / (C * n : ℕ), lt_add_of_pos_right _ (by positivity), fun T k c q w => ?_⟩
  replace l := l T.label (c / (C * n : ℕ)) (by positivity) n n0
  generalize C * n = m at *
  let ν := canonicalLineProduct (fun a => m * k a - (2 * m + 1) * (degree μ a + 2)) + m • (A + B)
  have e {X : admissible ι} (e : degree X = degree μ + 2) : T.label.line (c / m) (ν + X).1 = T.ideal fun i g z => reduced (ν + X) g z ^ expo (c / m) i := by
    have (a : ι) : (T a).w = degree (ν + X) a * (c / m) := by
      have : (2 * m + 1) * (degree μ a + 2) ≤ m * k a := by nlinarith [(w a).2]
      simp [ν, A, B, e, this, (w a).1]; field_simp; ring
    rw [← T_eq_ideal T le_rfl (by positivity) (by simpa), Label.line, Label.T, Label.T, DisjointFramings.cocycle]
    exact congrArg₂ _ (Label.sections_congr (by simp only [this]; exact Degrees.same (ν + X) _)) (by simp [Pi.mul_def, piWeight, metric])
  have fin := T.source.dim_ne_top
  replace l := ENNReal.toReal_mono (by finiteness) ((l _ ν.1 rfl).trans (mul_le_mul_right (dim_mono ((e (X := B) (by simp [B])).trans_le inf_le_left)) _))
  have : exc (thick T (reduced (ν + B)) (c / m)) (thick T (reduced (ν + A)) (c / m)) ≤ D / n * rk T.source.space := by
    rw [thick, thick, T.source.excess_sub_eq_realModuleDim, inf_of_le_right (b := T.ideal _) inf_le_left, ← e (X := B) (by simp [B]), ← e (X := A) (by simp [A]),
      T.source.rk_space, div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using! l
  simp only [ν, A, B, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, reduced_canonicalLineProduct, one_mul, mul_one, ← pow_succ, thick_pow] at this
  have z := rk_nonneg T.source.space
  grw [← d]; convert this using 3 <;> push_cast <;> field_simp

theorem exists_thinner {S : Surface K 𝔾 Point} (lam : S.frames = frames K) (m : I ∈ gaps ι) : ∀ δ > 0, ∃ ε > 0, ∀ T : DisjointFramings K ι, ∀ c > 0,
    (∀ a, c ≤ (T a).w) → exc T.source.space (thick T I (ε * c)) ≤ δ * rk T.source.space := by
  have small (c : ℝ) {d : ℝ} (p : 0 < d) : ∀ᶠ ε in 𝓝[>] 0, c * ε < d := nhdsWithin_le_nhds ((tendsto_id.const_mul c).eventually_lt_const (by simpa))
  induction m using Submonoid.closure_induction with intro δ p
  | one => exact ⟨1, one_pos, fun T _ _ _ => by
      rw [show thick T 1 _ = T.source.space by simpa [thick, Ideals.sec] using Ideals.sec_one (T := T), excess_self₃]; exact mul_nonneg p.le (rk_nonneg _)⟩
  | mul I J i j a b =>
    obtain ⟨⟨x, x0, a⟩, y, y0, b⟩ := And.intro (a _ (half_pos p)) (b _ (half_pos p))
    obtain ⟨⟨m, i⟩, n, j⟩ := And.intro (cost_exists_ideal_order_bound σ i) (cost_exists_ideal_order_bound σ j)
    obtain ⟨ε, (e : 0 < ε), _, _, _⟩ := (eventually_mem_nhdsWithin.and ((small 2 x0).and ((small 2 y0).and (small (m + n) one_pos)))).exists
    refine ⟨ε, e, fun T c q w => ?_⟩
    have := thick_inf_le T i j (a := 1) (b := 1) (p := 1 / 2) (x := x * c) (y := y * c) (mul_pos e q).le (by norm_num) (by push_cast; nlinarith)
      (by push_cast; nlinarith) fun a => by push_cast; nlinarith [w a]
    rw [pow_one, pow_one] at this
    grw [← this, excess_inf_le₂, a T c q w, b T c q w, ← add_mul, add_halves]
  | mem _ m =>
    obtain ⟨e, rfl⟩ := m
    obtain ⟨ψ, two⟩ := Divisor.exists_le_on (G := 𝔾) e.bounded (2 / rate)
    obtain ⟨ε, (o : 0 < ε), l, h⟩ := (eventually_mem_nhdsWithin.and ((small graphCostWidth one_pos).and (S.eventually_excess_diagonal_smul_le ψ δ p))).exists
    refine ⟨ε, o, fun T c q w => ?_⟩
    have r := rate_pos; have t := mul_pos o q
    have edge : IsEdge (e.U.indicator fun _ => ε * c) := ⟨.const t.le e.measurable e.bounded, e.sparse.mono le_rfl support_indicator_subset⟩
    have : T.source.space ⊓ e.D T ((ε * (rate * c)) • ψ) ≤ thick T e.gap (ε * c) := by
      refine (T.D_le_sub_graphKer e.ne _ t).trans ((T.source.sub_mono (Cuts.graphKer_anti (indicator_le' (fun u m => ?_) fun _ _ => Divisor.nonneg ..))).trans
        ((T.sub_ideal_graphWeight e.ne edge fun u => ?_).ge.trans (Ideals.ideal_mono (.of_forall fun i g z => ?_))))
      · grw [Divisor.lower_apply, ← le_max_left, Divisor.smul_apply, max_eq_left (by positivity), max_eq_left t.le, ← two u (subset_closure m)]
        field_simp; norm_num
      · grw [← w, ← w, min_self, indicator_le_self' (fun _ _ => t.le) u]; nlinarith
      by_cases one : e.gap g z = 1
      · simpa [one] using graphWeight_le_one ..
      obtain ⟨γ, m, n⟩ := exists_ne_one_of_finprod_mem_ne_one one
      grw [edge.graphWeight_le (δ := γ), indicator_of_mem (s := e.U) m, e.gap_eq m n]
    let F := Finset.univ \ {e.a, e.b}; let Q := F.inf fun a => (T a).frame.space
    have eq : T.source.space = (T e.a).frame.space ⊓ (T e.b).frame.space ⊓ Q := (Label.Source.space_pi ..).trans <| by
      rw [← Finset.inf_univ_eq_iInf, ← Finset.union_sdiff_of_subset (Finset.subset_univ {e.a, e.b}), Finset.inf_union, Finset.inf_insert, Finset.inf_singleton]; rfl
    have off : On ((T e.a).frame.sites ∪ (T e.b).frame.sites)ᶜ Q := Class.finsetInf _ fun a m =>
      On.compl (T a).frame.on_space (disjoint_union_left.2 ⟨T.disjoint (by grind), T.disjoint (by grind)⟩)
    have key {X} (x : On ((T e.a).frame.sites ∪ (T e.b).frame.sites) X) : exc T.source.space X = exc ((T e.a).frame.space ⊓ (T e.b).frame.space) X * rk Q := by
      have y := (T e.a).frame.on_D (T e.b).frame 0
      rw [Frame.D_zero] at y
      rw [eq]
      simpa [excess_eq_rank_sub_rank_inf₂, inf_inf_inf_comm, ← inf_inf_distrib_right, inf_right_comm _ X] using excess_inf_pow₃ (On.indep y off disjoint_compl_right) (On.indep x off disjoint_compl_right)
    grw [← this, excess_inf_le₂, excess_self₃, zero_add, ← excess_bot₂, key (Frame.on_D ..), key (Class.bot _), excess_bot₂,
      (On.indep (T e.a).frame.on_space (T e.b).frame.on_space (T.disjoint e.ne)).rk_inf, ← mul_assoc δ]
    exact mul_le_mul_of_nonneg_right (h _ (mul_pos r q) _ (lam.ge (T _).frame_mem) _ (lam.ge (T _).frame_mem) (T.disjoint e.ne)
      (mul_le_mul_of_nonneg_left (w _) r.le) (mul_le_mul_of_nonneg_left (w _) r.le)) (rk_nonneg _)

theorem eventually_excess_thick_le {S : Surface K 𝔾 Point} (lam : S.frames = frames K) (h : reduced μ ∈ gaps ι) : ∀ᶠ r : ℕ in atTop, ∀ J ∈ gaps ι, ∀ δ > 0,
    ∀ᶠ N : ℕ in atTop, ∀ T : DisjointFramings K ι, ∀ c > 0, (∀ a, (T a).w = (r + degree μ a : ℕ) * c) →
      exc (thick T (reduced μ) c) (thick T (reduced μ ^ N * J ^ r) (c / N)) ≤ δ * rk T.source.space := by
  obtain ⟨m, i⟩ := cost_exists_ideal_order_bound σ h
  filter_upwards [eventually_gt_atTop m, eventually_all.2 fun a => eventually_ge_atTop (3 * (degree μ a + 2))] with r lt wide J g δ p
  obtain ⟨n, j⟩ := cost_exists_ideal_order_bound σ g
  obtain ⟨⟨x, x1, enlargedScale⟩, ε, e0, thinner⟩ := And.intro (exists_enlargedScale K i.le (half_pos p)) (exists_thinner lam g _ (half_pos p))
  obtain ⟨θ, t0, t1⟩ := exists_between (inv_lt_one_of_one_lt₀ x1)
  have small (c : ℝ) {d : ℝ} (p : 0 < d) := (tendsto_const_div_atTop_nhds_zero_nat c).eventually_lt_const p
  filter_upwards [eventually_gt_atTop 0, small r (mul_pos e0 (sub_pos.2 t1)), small (n * r) one_pos] with N n0 a b T c c0 w
  have le : (m + 1 : ℝ) ≤ r := mod_cast lt
  have x0 := one_pos.trans x1
  have := thick_inf_le T i j (x := x * c) (y := ε * c) (a := N) (b := r) (t := c / N) (by positivity) ⟨(inv_pos.2 x0).trans t0, t1⟩
    (by field_simp at t0 ⊢; linarith) (by field_simp at a ⊢; linarith) fun a => by
      rw [w]; push_cast; grw [← (degree μ a).cast_nonneg]; field_simp at b ⊢; nlinarith [N.cast_nonneg (α := ℝ)]
  grw [← this, excess_inf_le₂, enlargedScale T _ c c0 fun a => ⟨w a, (wide a).trans le_self_add⟩, show thick T (reduced μ) c ≤ _ from T.source.sub_le _,
    thinner T c c0 fun a => w a ▸ le_mul_of_one_le_left c0.le (mod_cast by omega), ← add_mul, add_halves]

end Picard
end SteinbergRankThree
