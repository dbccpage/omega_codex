import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Graphs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.ContinuousProfiles
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ideals.Sections

noncomputable section

namespace SteinbergRankThree.Picard

open GaussianFoundations Maass RankTwoForms Half Lam Function Filter Topology Finset
open scoped NNReal

theorem exists_prod_pow_le {J κ : Type} [Fintype J] [Fintype κ] [DecidableEq κ] (col : J → κ) {x : J → ℝ≥0} {p : κ → ℝ} {m n : J → ℕ}
    (one : ∀ j, x j ≤ 1) (o : ∀ k, 0 ≤ p k) (e : ∑ k, p k = 1) (l : ∀ j, m j ≤ n j * p (col j)) : ∃ k, ∏ j : {j // col j = k}, x j ^ n j ≤ ∏ j, x j ^ m j := by
  obtain ⟨k, -, h⟩ := exists_min_image univ (fun k => ∏ j : {j // col j = k}, x j ^ n j) (nonempty_of_sum_ne_zero (e.trans_ne one_ne_zero))
  have this (y : ℝ≥0) : y = ∏ k, y ^ p k := NNReal.eq (by simp [← Real.rpow_sum_of_nonneg y.coe_nonneg fun k _ => o k, e])
  refine ⟨k, (this _).trans_le ((prod_le_prod fun k a => ?_).trans (Fintype.prod_fiberwise col _).le)⟩
  grw [NNReal.rpow_le_rpow (h k a) (o k), ← NNReal.finsetProd_rpow]
  refine prod_le_prod fun ⟨j, e⟩ _ => ?_
  rw [← NNReal.rpow_natCast_mul, ← NNReal.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge' (x j).2 (one j) (Nat.cast_nonneg _) (e ▸ l j)

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι J J' κ : Type} [Fintype J] [Fintype J'] [Fintype κ]

namespace Edge

variable (e : Edge ι) {g : ι → G} {z : ι → Hs}

protected abbrev gap := graphGap e.a e.b e.U

theorem gap_eq {δ} (m : shift (g e.a) (g e.b) δ ∈ e.U) (n : gap (unitMat δ • z e.a) (z e.b) ≠ 1) : e.gap g z = gap (unitMat δ • z e.a) (z e.b) :=
  (finprod_mem_inter_mulSupport ..).symm.trans ((finprod_mem_congr ((e.sparse.subsingleton ..).eq_singleton_of_mem ⟨m, n⟩) fun _ _ => rfl).trans finprod_mem_singleton)

theorem gap_le {δ} (m : shift (g e.a) (g e.b) δ ∈ e.U) : e.gap g z ≤ gap (unitMat δ • z e.a) (z e.b) :=
  (eq_or_ne ..).elim (fun h => (graphGap_le_one ..).trans h.ge) fun n => (e.gap_eq m n).le

def weight (e : J → Edge ι) (t : J → ℝ) (i : σ) (g : ι → G) (z : ι → Hs) : ℝ≥0 := ∏ j, (e j).gap g z ^ expo (t j) i

protected abbrev D (T : DisjointFramings K ι) (α : Profile 𝔾) : K.Sub Unit := (T e.a).frame.D (T e.b).frame α

variable [Fintype ι]

theorem isWeight_weight (e : J → Edge ι) (t) : IsWeight (weight (σ := σ) e t) :=
  .prod fun j _ => (isWeight_graphGap _ _ (e j).measurable (e j).bounded).power (.expo _)

variable [DecidableEq ι] (T : DisjointFramings K ι)

theorem isNef : IsNef fun (_ : σ) g z => (∏ a, canon (z a)) ^ graphCostWidth * e.gap g z := by
  convert (Ideals.isNef_prod_canon {e.a, e.b}ᶜ graphCostWidth).mul (isNef_graphGap (σ := σ) e.a e.b e.measurable e.bounded e.sparse) using 4
  rw [← prod_compl_mul_prod {e.a, e.b}, prod_pair e.ne, mul_pow, mul_assoc]

theorem ideal_le_D {ρ} (w : IsWeight ρ) {t} (l : ∀ᶠ i in σ.𝒰, ∀ g z, ρ i g z ≤ e.gap g z ^ expo t i) {α : Profile 𝔾}
    (h : ∀ u, 0 < α u → u ∈ e.U ∧ α u ≤ t) : T.source.sub (T.ideal ρ) ≤ e.D T α := by
  refine (T.source.sub_mono fun s a => Cuts.mem_graphKer.2 fun δ u Z m k => ?_).trans ((T.sub_graphKer_le_D e.ne α).trans inf_le_right)
  have v : IsWeight T.metric := .pi fun _ => (isMetric_metric _).1
  obtain ⟨-, c, a⟩ := (Label.mem_T (v.mul w)).1 a
  refine (Cuts.only_app Z (isOper_graph ..) s).trans
    (Cuts.Vanishes.along_eq_zero ⟨_, (IsMetric.size c).1.mul v, a.only m fun _ => ?_⟩ (isGraph_smul e.ne ⊥ _))
  filter_upwards [l, eventually_imp_distrib_left.2 (scaledExponent_mono (s := u) (t := t))] with i l x g o z _
  grw [l, mul_assoc]; gcongr _ * (_ * ?_)
  obtain p | p := le_or_gt u 0
  · rw [exponent_eq_zero_of_nonpos p, pow_zero]; exact pow_le_one' (graphGap_le_one ..) _
  obtain ⟨a, b⟩ := h _ (p.trans_le (k g o.1))
  exact (pow_le_pow_left' (e.gap_le a) _).trans (pow_le_pow_right_of_le_one' (gap_le_one ..) (x ((k g o.1).trans b)))

variable (e : J → Edge ι) {α : J → Profile 𝔾} {s t : J → ℝ}

theorem ideal_weight_le (j) {α : Profile 𝔾} : (∀ u, 0 < α u → u ∈ (e j).U ∧ α u ≤ t j) → T.source.sub (T.ideal (weight e t)) ≤ (e j).D T α :=
  (e j).ideal_le_D T (isWeight_weight e t) (.of_forall fun _ _ _ =>
    (prod_le_prod_of_subset_of_le_one (subset_univ {j}) fun _ _ _ => pow_le_one' (graphGap_le_one ..) _).trans (by simp))

structure IsFan : Prop where
  injective : Injective fun j => (e j).b
  ne (j k) : (e j).b ≠ (e k).a

variable (α s) in
structure Above : Prop where
  sparse (j) : Sparse graphSpread (support (α j))
  le (j) : ∀ u ∈ (e j).U, s j ≤ α j u
  wide (a) : graphCostWidth * ∑ j, (α j).peak < (T a).w

variable {T e}

theorem Above.le_ideal_of_isFan (h : Above T e α s) (f : IsFan e) (l : ∀ j, t j < s j) :
    T.source.space ⊓ ⨅ j, (e j).D T (α j) ≤ T.source.sub (T.ideal (weight e t)) := by
  classical
  obtain _ | ⟨⟨j⟩⟩ := isEmpty_or_nonempty J
  · exact inf_le_left.trans (Ideals.sec_one.ge.trans (Ideals.ideal_mono (by simp [weight])))
  have : Nonempty ι := ⟨(e j).a⟩
  obtain ⟨z⟩ := Leaf.nonempty (P := Hs)
  obtain ⟨ε, p, l⟩ := (eventually_all.2 fun j => eventually_lt_nhds (half_pos (sub_pos.2 (l j)))).exists_gt
  let b j := (e j).b
  have inj : Injective b := f.injective
  have all {q : ι → Prop} (x : ∀ j, q (b j)) (y : ∀ v, (¬∃ j, b j = v) → q v) (v) : q v := by grind
  let F : Forest ι := ⟨extend b (.inl <| Edge.a <| e ·) fun _ => .inr (1, z), extend b 1 0, fun {u v} => by
    induction v using all with
    | x j => simp only [inj.extend_apply]; rintro ⟨⟩; simp [b, f.ne]
    | y v n => simp [extend_apply' _ _ _ n]⟩
  let ψ := extend b α 0
  have fit : F.Fits T fun (_ : Unit) v => ψ v := by
    refine ⟨fun v => (ψ v).peak, fun v => ⟨F.cost_forest_order_bound_of_sparse (ψ v).continuous.measurable (ψ v).hasCompactSupport ?_ (ψ v).peak_nonneg (ψ v).le_peak
      (fun _ _ => le_rfl) v, (h.wide v).trans_le' ?_⟩⟩
    · induction v using all with
      | x j => simpa only [ψ, inj.extend_apply] using h.sparse j
      | y v n => simp [ψ, extend_apply' _ _ _ n, Sparse]
    rw [Fintype.sum_of_injective b inj _ (fun v => (ψ v).peak) (fun v n => by simp [ψ, extend_apply' _ _ _ n]) (by simp [ψ, inj.extend_apply]),
      Forest.load, ← add_sum_erase _ _ (mem_univ v)]
    gcongr; exacts [fun v _ _ => (ψ v).peak_nonneg, fun u m => by simpa using ne_of_apply_ne _ (F.depth_lt (by simpa using m)).ne']
  obtain ⟨ρ, w, k⟩ := (fit.lower ε).exists_within (fun _ => (Divisor.continuous _).measurable) p
  refine le_trans (le_iInf (all (fun j => ?_) fun v n => ?_))
    ((F.iInf_edge_le T p ψ).trans ((T.source.sub_sections_inf _).ge.trans ((T.source.sub_mono k).trans (Ideals.ideal_mono ?_))))
  · simp only [Forest.edge, F, ψ, inj.extend_apply]; exact inf_le_inf_left _ (iInf_le _ j)
  · simp only [Forest.edge, F, ψ, extend_apply' _ _ _ n, Sum.elim_inr, Pi.zero_apply, Frame.K_zero]
    exact inf_le_left.trans (le_inf le_rfl (T.space_eq.le.trans (iInf_le _ v)))
  filter_upwards [eventually_all.2 fun S : Set J => w.2 (extend b (S.indicator t) 0)] with i w g z
  choose! δ m n using fun j (n : (e j).gap g z ≠ 1) => exists_ne_one_of_finprod_mem_ne_one n
  refine (w {j | (e j).gap g z ≠ 1} g z (extend b δ 1) (all (fun j => ?_) fun v n => by simp [extend_apply' _ _ _ n])).trans
    (Fintype.prod_of_injective b inj _ _ (fun v n => by simp [extend_apply' _ _ _ n]) fun j => ?_).ge <;>
    simp only [Forest.addr, Forest.dist, Forest.base, F, ψ, inj.extend_apply, Sum.elim_inl] <;> by_cases o : (e j).gap g z = 1
  · simp [o]
  · rw [Set.indicator_of_mem (by exact o)]
    exact fun _ => le_sub_iff_add_le.2 (le_max_of_le_left (by have := h.le j _ (m j o); rw [max_eq_left p.le]; linarith [l j]))
  · simp [o]
  · rw [Set.indicator_of_mem (by exact o), (e j).gap_eq (m j o) (n j o)]

theorem _root_.SteinbergRankThree.Lam.DisjointFramings.iInf_ideal_le (T : DisjointFramings K ι) {ρ : κ → _} (w : ∀ k, IsWeight (ρ k)) {n r} (c : Ideals.IsNefAfterTwistsCost σ n r) {t u : ℝ} (o : 0 ≤ t)
    (l : t < u) (wide : ∀ a, n * u ≤ (T a).w) (le : ∀ᶠ i in σ.𝒰, ∀ g z, ∃ k, ρ k i g z ≤ r g z ^ expo u i) :
    T.label.sections T.cocycle ⊓ ⨅ k, T.ideal (ρ k) ≤ T.ideal fun i g z => r g z ^ expo t i := by
  rintro s ⟨m, h⟩
  have μ : IsMetric T.metric := .pi fun _ => isMetric_metric _
  have this {ρ} (w : IsWeight ρ) (h : s ∈ T.ideal ρ) : ∀ᶠ C : ℤ in atTop, T.label.Le s fun i g z => size C i * T.metric i g z * ρ i g z :=
    let ⟨_, t, h⟩ := (Label.mem_T (μ.1.mul w)).1 h
    (tendsto_intCast_atTop_atTop.eventually_ge_atTop t).mono fun _ l => h.trans fun i g z => by dsimp only; grw [mul_assoc, l]
  obtain ⟨C, a, b⟩ := ((this (.const 1) (by simpa [DisjointFramings.ideal, Label.T_eq_sections μ Ideals.keeps_metric])).and
    (eventually_all.2 fun k => this (w k) ((Submodule.mem_iInf _).1 h k))).exists
  refine ⟨m, Cuts.mem_span_le.2 ⟨C, ?_⟩⟩
  simp only [← mul_assoc]
  refine Forests.le_of_approx c.isNef (Ideals.isNef_prod_canon _ n) c.le ((IsNef.size C).mul (.pi fun a => isNef_metric ((T a).w - n * u))) ?_ o l fun η p => ?_
  · filter_upwards [eventually_exponent_nat_mul n u, eventually_all.2 fun a => eventually_exponent_eq_add_sub (mul_nonneg n.cast_nonneg (o.trans l.le)) (wide a)] with i e f g z
    simp only [DisjointFramings.metric, piWeight, metric, f, e, pow_add, prod_mul_distrib, prod_pow, pow_mul]; ring
  have M := (IsMetric.size C).mul μ
  have this (S : Finset κ) : ∃ ν, IsMetric ν ∧ (∀ k ∈ S, ∀ i g z, ν i g z ≤ ρ k i g z ⊔ η ^ expo u i) ∧
      T.label.Le s fun i g z => size C i * T.metric i g z * ν i g z := by
    induction S using cons_induction with
    | empty => exact ⟨_, .const one_pos, by simp, a⟩
    | cons k S _ ih =>
      obtain ⟨ν, m, l, a⟩ := ih
      have n := ((IsMetric.const p).power (.expo u)).sup_left (w k)
      exact ⟨_, n.inf m, (forall_mem_cons ..).2 ⟨fun _ _ _ => inf_le_left, fun k o i g z => inf_le_of_right_le (l k o i g z)⟩,
        (Cuts.Le.inf ((b k).trans fun _ _ _ => mul_le_mul_right le_sup_left _) a (M.mul n).1 (M.mul m)).trans fun _ _ _ => (mul_min ..).ge⟩
  obtain ⟨ν, -, l, a⟩ := this univ
  refine a.mono fun _ => le.mono fun i h g _ z _ => ?_
  obtain ⟨k, h⟩ := h g z
  grw [l k (mem_univ k), h, (pow_left_mono _).map_max]

theorem Above.le_ideal (h : Above T e α s) (col : J → κ) (f : ∀ k, IsFan fun j : {j // col j = k} => e j) {p : κ → ℝ} (o : ∀ k, 0 ≤ p k) (one : ∑ k, p k = 1)
    (pos : ∀ j, 0 ≤ t j) (l : ∀ j, t j < s j * p (col j)) (wide : ∀ a, graphCostWidth * ∑ j, t j < (T a).w) :
    T.source.space ⊓ ⨅ j, (e j).D T (α j) ≤ T.source.sub (T.ideal (weight e t)) := by
  classical
  have this (j) : Tendsto (fun u : ℝ => ⌈t j / u⌉₊ * (u * (1 + u))) (𝓝[>] 0) (𝓝 (t j)) := by
    convert ((tendsto_nat_ceil_mul_div_atTop (pos j)).comp tendsto_inv_nhdsGT_zero).mul ((tendsto_id.const_add 1).mono_left nhdsWithin_le_nhds) using 2
      <;> simp [div_eq_mul_inv, mul_assoc]
  choose x b l using fun j => ((tendsto_id.mul_const _).eventually_const_lt (l j)).exists_lt
  obtain ⟨u, (q : 0 < u), l, wide⟩ := (eventually_mem_nhdsWithin.and ((eventually_all.2 fun j => (this j).eventually_lt_const (l j)).and
    (eventually_all.2 fun a => ((tendsto_finsetSum _ fun j _ => this j).const_mul _).eventually_le_const (wide a)))).exists
  have lt : u < u * (1 + u) := by nlinarith
  generalize u * (1 + u) = v at *
  have c : Ideals.IsNefAfterTwistsCost σ (graphCostWidth * ∑ j, ⌈t j / u⌉₊) fun g z => ∏ j, (e j).gap g z ^ ⌈t j / u⌉₊ :=
    ⟨fun _ _ => prod_le_one fun _ _ => pow_le_one' (graphGap_le_one ..) _, by simp, by
      simpa only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, pow_mul] using IsNef.prod (s := univ) fun j _ => (e j).isNef.pow ⌈t j / u⌉₊⟩
  refine le_trans ?_ ((T.source.sub_mono (T.iInf_ideal_le (fun k => isWeight_weight (J := {j // col j = k}) (e ·) (x ·)) c q.le lt
    (by simpa [mul_assoc, sum_mul] using wide) ?_)).trans (Ideals.ideal_mono ?_))
  · rw [T.source.sub_sections_inf, ← inf_univ_eq_iInf (α := κ)]
    refine inf_induction (p := (_ ≤ T.source.sub ·)) (by simp) (fun _ a _ b => (le_inf a b).trans (T.source.sub_inf ..).ge) fun k _ => ?_
    refine (inf_le_inf_left _ (le_iInf_comp _ Subtype.val)).trans (le_ideal_of_isFan ⟨(h.sparse ·), (h.le ·), fun a => (h.wide a).trans_le' ?_⟩ (f k) (b ·))
    rw [← Fintype.sum_fiberwise col]; gcongr _ * ?_
    exact single_le_sum (f := fun k => ∑ j : {j // col j = k}, (α j).peak) (fun _ _ => sum_nonneg fun _ _ => Divisor.peak_nonneg _) (mem_univ k)
  · have this (j) : ∀ᶠ i : σ in σ.𝒰, (⌈t j / u⌉₊ * expo v i : ℕ) ≤ expo (x j) i * p (col j) := by
      have v := q.trans lt
      filter_upwards [((tendsto_exponent_div v.le).const_mul _).eventually_lt ((tendsto_exponent_div (pos_of_mul_pos_left ((l j).trans_le' (by positivity)) (o _)).le).mul_const _)
        (l j)] with i l
      contrapose! l; push_cast at l; grw [← mul_div_assoc, div_mul_eq_mul_div, id, l]
    filter_upwards [eventually_all.2 this] with i l g z
    simpa only [pow_mul, prod_pow, weight] using exists_prod_pow_le col (fun j => graphGap_le_one (e j).a (e j).b (e j).U g z) o one l
  filter_upwards [eventually_all.2 fun j => scaledExponent_mono ((div_le_iff₀ q).1 (Nat.le_ceil (t j / u))), eventually_all.2 fun j => eventually_exponent_nat_mul ⌈t j / u⌉₊ u] with i a b g z
  simp only [← prod_pow, ← pow_mul, ← b]
  exact prod_le_prod fun j _ => pow_le_pow_right_of_le_one' (graphGap_le_one ..) (a j)

theorem Above.le_ideal_mul {e' : J' → Edge ι} {α' s' t'} (h : Above T (Sum.elim e e') (Sum.elim α α') (Sum.elim s s')) (f : IsFan e) {x : ℝ} (o : 0 ≤ x)
    (one : Fintype.card J' * x ≤ 1) (l : ∀ j, t j ∈ Set.Ico 0 (s j * (1 - Fintype.card J' * x))) (l' : ∀ j, t' j ∈ Set.Ico 0 (s' j * x))
    (wide : ∀ a, graphCostWidth * (∑ j, t j + ∑ j, t' j) < (T a).w) :
    T.source.space ⊓ ((⨅ j, (e j).D T (α j)) ⊓ ⨅ j, (e' j).D T (α' j)) ≤ T.source.sub (T.ideal (weight e t * weight e' t')) := by
  refine le_trans (by simp [iInf_sum]) ((h.le_ideal (t := Sum.elim t t') Sum.getRight? (fun k => ⟨?_, ?_⟩) (p := (·.elim (1 - Fintype.card J' * x) fun _ => x))
    (Option.rec (sub_nonneg.2 one) fun _ => o) (by simp) (Sum.rec (l · |>.1) (l' · |>.1)) (Sum.rec (l · |>.2) (l' · |>.2)) (by simpa)).trans
      (Ideals.ideal_mono (by simp [weight]))) <;> rintro ⟨j | j, rfl⟩ ⟨k | k, ⟨⟩⟩
  exacts [fun e => by cases f.injective e; rfl, fun _ => rfl, f.ne j k, (e' j).ne.symm]

end Edge

end SteinbergRankThree.Picard
