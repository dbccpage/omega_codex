import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Properties.Defs
import Gln.GaussianModel.RankTwo.Lift.Basic.ProportionsAndDeficits
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HullAtDepth

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField
open Set hiding diagonal

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {N : Amb K P} {X Y I J : K.Mod Unit} {S : Set Site} {a b c k m s t θ M ε : ℝ}

namespace Amb
variable (v : N.Valid) (w : Weight P)
include v

theorem Valid.share_inf_sub (R) (t : 0 ≤ θ) : N.share w θ (N.source ⊓ sub R) ≤ θ * (w.share N.kernel R / N.rank) := by
  rw [share_eq, ← mul_div_assoc, Weight.share, ← w.const_mul]
  refine div_le_div_of_nonneg_right (w.mono (fun z => ?_) (bdd_val θ inf_le_left)) v.rank_pos.le
  refine (len_le_of_sub_le t (le_sup_of_le_left ((twist θ).mono inf_le_left)) le_sup_right (by within [v.integral])).trans ?_
  gcongr
  exact span_le_iff.2 inf_le_right

theorem Valid.exists_off (c : S.Countable) (d : Disjoint S N.sites) (l : X ≤ N.source) (i : N.source ≲ X) : ∃ Y ≤ N.source, N.source ≲ Y ∧
    Lies Sᶜ Y ∧ len N.source Y = len N.source X ∧ ∀ w θ, N.share w θ Y = N.share w θ X := by
  obtain ⟨T, cT, e, x⟩ := exists_lies_union N.sites X
  obtain ⟨g, h, o⟩ := exists_spare Unit v.countable cT c e
  have n := Lies.fixed v.lies (h.fix ())
  have := Lies.copy x (h.fix ()); have := o ()
  refine ⟨move (g ()) X, n ▸ (move _).mono l, n ▸ i.move _, by sites, by rw [← len_move (g ()) _ X, n], fun w θ => ?_⟩
  rw [Amb.share, Amb.share, ← w.lenShare_move (g ()) _ X]
  simp only [move_vanish, n, On.fixed (v.kernel_on _) (h.fix ())]

end Amb

namespace Kit.Data

structure Fits (𝒦 : Kit.Data K P) (N : Amb K P) (a b M ε : ℝ) : Prop extends 𝒦.Canonical (4 * M ^ 2) where
  counts : N.Counts 𝒦.w 𝒦.γ 𝒦.sideFibres (𝒦.unit N.gen) a b M ε
  valid : N.Valid
  unit_pos : 0 < 𝒦.unit N.gen
  one_le : 1 ≤ M
  fst : a ∈ Icc 0 M
  snd : b ∈ Icc 0 M
  nonneg : 0 ≤ ε

variable {𝒦 : Kit.Data K P}

theorem length_split (𝒦 : Kit.Data K P) (l : X ≤ N.source) (w : N.source ≲ J) :
    𝒦.length N N.source J = 𝒦.length N N.source (X ⊔ J) + 𝒦.length N X J := by
  simp only [length, ← add_div, ← len_eq_of_le_left l J w]

theorem source_within_zero (𝒦 : Kit.Data K P) (N θ) : N.source ≲ 𝒦.zero N θ := ⟨θ, le_sup_left⟩

namespace Fits
variable (h : 𝒦.Fits N a b M ε)
include h

theorem scale_pos : 0 < 𝒦.unit N.gen * N.rank := mul_pos h.unit_pos h.valid.rank_pos

theorem price_four_mul_sq_mul_unit_pos : 0 < 4 * M ^ 2 * 𝒦.unit N.gen := by have := h.one_le; have := h.unit_pos; positivity

theorem errors : 0 ≤ ε ∧ ε ≤ M * ε ∧ M * ε ≤ M ^ 2 * ε ∧ M ^ 2 * ε ≤ M ^ 3 * ε := by
  have o := h.one_le; have e := h.nonneg
  refine ⟨e, by nlinarith, ?_, ?_⟩ <;> gcongr ?_ * _ <;> nlinarith

theorem length_nonneg (X J) : 0 ≤ 𝒦.length N X J := div_nonneg (len_nonneg ..) h.scale_pos.le

theorem length_mono (l : X ≤ Y) (j : J ≤ I) (w : Y ≲ J) : 𝒦.length N X I ≤ 𝒦.length N Y J :=
  div_le_div_of_nonneg_right (len_mono l j w) h.scale_pos.le

theorem depth (p : k ∈ Icc 0 (min a b)) : k ∈ Icc 0 M := ⟨p.1, (le_min_iff.1 p.2).1.trans h.fst.2⟩

theorem prices (p : k ∈ Icc 0 (min a b)) : (a - k) * (b - k) ∈ Icc 0 (M ^ 2) ∧ (a + b) * k ∈ Icc 0 (2 * M ^ 2) := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _⟩ := And.intro h.fst (And.intro h.snd (And.intro (le_min_iff.1 p.2) p.1))
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

theorem lower (c : ℝ) (p : k ∈ Icc 0 (min a b)) (q : θ ∈ Icc 0 M) (l : X ≤ N.source) (w : N.source ≲ X) (x : N.share 𝒦.w θ X ≤ s + c * (M * ε))
    (y : N.share 𝒦.γ k X ≤ t + c * (M * ε)) (c0 : 0 ≤ c := by norm_num) :
    diagonal a b k + (a - k) * (b - k) * (θ - s) ≤ 𝒦.length N N.source X + (a + b) * k * t + (3 * c + 1) * (M ^ 3 * ε) := by
  have ⟨i, j⟩ := h.prices p
  have ⟨_, _, _, _⟩ := h.errors
  have e : 0 ≤ c * (M * ε) := mul_nonneg c0 (by linarith)
  have : _ ≤ 𝒦.length N N.source X + _ + _ := h.counts.lower (h.depth p) p.2 q l w
  linarith [mul_le_mul_of_nonneg_left x i.1, mul_le_mul_of_nonneg_left y j.1, mul_le_mul_of_nonneg_right i.2 e, mul_le_mul_of_nonneg_right j.2 e]

theorem lower_points (c : ℝ) (q : θ ∈ Icc 0 M) (l : X ≤ N.source) (w : N.source ≲ X) (x : N.share 𝒦.w θ X ≤ s + c * (M * ε))
    (c0 : 0 ≤ c := by norm_num) : a * b * (θ - s) ≤ 𝒦.length N N.source X + (3 * c + 1) * (M ^ 3 * ε) := by
  simpa [Lift.diagonal] using h.lower c ⟨le_rfl, le_min h.fst.1 h.snd.1⟩ q l w x (sub_add_cancel _ _).ge c0

theorem lower_gauss (c : ℝ) (p : k ∈ Icc 0 (min a b)) (l : X ≤ N.source) (w : N.source ≲ X) (y : N.share 𝒦.γ k X ≤ t + c * (M * ε))
    (c0 : 0 ≤ c := by norm_num) : diagonal a b k ≤ 𝒦.length N N.source X + (a + b) * k * t + (3 * c + 1) * (M ^ 3 * ε) := by
  have o := h.one_le; have e := h.nonneg
  simpa using h.lower (s := 0) c p ⟨le_rfl, by linarith⟩ l w (by rw [Amb.share_eq_zero _ (by simpa)]; positivity) y c0

theorem rel_on : On N.sites (𝒦.rel N) := by
  have v := h.valid; have := HasLim.of_on v.countable v.kernel_on
  rw [h.rel_eq]; exact Weight.on_minimiser _ _ (by sites [v.lies]) v.kernel_on h.price_four_mul_sq_mul_unit_pos.le

theorem dim_source (t : 0 ≤ θ) : 𝒦.dim N θ N.source = θ * (exc (span N.source) (𝒦.rel N) / (𝒦.unit N.gen * N.rank)) := by
  rw [← mul_div_assoc, ← len_target _ _ t (by within [h.valid.integral]), dim, length, zero, inf_comm,
    ← sup_inf_assoc_of_le _ (twist_le _ t), len_inf_of_le le_rfl]

theorem rel_le : exc (span N.source) (𝒦.rel N) / (𝒦.unit N.gen * N.rank) ≤ a * b + 5 * (M ^ 2 * ε) ∧
    𝒦.w.share N.kernel (𝒦.rel N) / N.rank ≤ 2 * ε ∧ 𝒦.γ.share N.kernel (𝒦.rel N) / N.rank ≤ 2 * ε := by
  have v := h.valid; have r := v.rank_pos; have u := h.unit_pos; have o := h.one_le
  have ⟨_, _, _, _⟩ := h.errors
  obtain ⟨R, x, y⟩ := h.counts.generic
  have m := ((𝒦.w + 𝒦.γ).isMinimiser _ (span N.source) N.kernel h.price_four_mul_sq_mul_unit_pos.le).eq.trans_le
    (Weight.hull_le _ _ (span N.source) N.kernel R)
  have e (R) : (𝒦.w + 𝒦.γ).share N.kernel R = 𝒦.w.share N.kernel R + 𝒦.γ.share N.kernel R := rfl
  rw [← h.rel_eq, e, e] at m
  have n (w : Weight P) : 0 ≤ w.share N.kernel (𝒦.rel N) / N.rank := div_nonneg (w.share_nonneg ..) r.le
  have l := h.counts.lower (k := 0) ⟨le_rfl, by linarith⟩ (le_min h.fst.1 h.snd.1) ⟨zero_le_one, o⟩ (zero_le zero_le_one) (𝒦.source_within_zero N 1)
  have d : N.colen (𝒦.unit N.gen) (𝒦.zero N 1) = _ := h.dim_source zero_le_one
  have z : N.share 𝒦.w 1 (𝒦.zero N 1) ≤ _ := le_of_eq_of_le (by rw [zero, sup_comm, Amb.share_sup_twist]) (v.share_inf_sub 𝒦.w (𝒦.rel N) zero_le_one)
  have p := (h.prices ⟨le_rfl, le_min h.fst.1 h.snd.1⟩).1
  simp only [d, Lift.diagonal, sub_zero, one_mul] at l z p
  have key : exc (span N.source) (𝒦.rel N) / (𝒦.unit N.gen * N.rank) +
      4 * M ^ 2 * (𝒦.w.share N.kernel (𝒦.rel N) / N.rank + 𝒦.γ.share N.kernel (𝒦.rel N) / N.rank) ≤ a * b + ε + 4 * M ^ 2 * ε := by
    field_simp; linarith [mul_le_mul_of_nonneg_left y h.price_four_mul_sq_mul_unit_pos.le]
  have q : 0 < M ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left z p.1; have := mul_le_mul_of_nonneg_right p.2 (n 𝒦.w)
  have := mul_nonneg q.le (n 𝒦.w); have := mul_nonneg q.le (n 𝒦.γ)
  refine ⟨?_, le_of_mul_le_mul_left ?_ q, le_of_mul_le_mul_left ?_ q⟩ <;> linarith

theorem share_rel (q : θ ∈ Icc 0 M) : N.share 𝒦.w θ (N.source ⊓ sub (𝒦.rel N)) ≤ 2 * (M * ε) ∧ N.share 𝒦.γ θ (N.source ⊓ sub (𝒦.rel N)) ≤ 2 * (M * ε) := by
  have ⟨_, x, y⟩ := h.rel_le
  constructor <;> refine (h.valid.share_inf_sub _ _ q.1).trans ?_ <;> nlinarith [h.nonneg, q.1, q.2]

theorem share_zero (q : θ ∈ Icc 0 M) : N.share 𝒦.w θ (𝒦.zero N θ) ≤ 2 * (M * ε) ∧ N.share 𝒦.γ θ (𝒦.zero N θ) ≤ 2 * (M * ε) := by
  simpa only [zero, sup_comm (twist θ N.source), Amb.share_sup_twist] using h.share_rel q

theorem dim_le (q : θ ∈ Icc 0 M) : 𝒦.dim N θ N.source ≤ θ * (a * b) + 5 * (M ^ 3 * ε) := by
  have ⟨_, _, _, _⟩ := h.errors
  rw [h.dim_source q.1]
  linarith [mul_le_mul_of_nonneg_left h.rel_le.1 q.1, mul_le_mul_of_nonneg_right q.2 (by linarith : 0 ≤ M ^ 2 * ε)]

theorem le_dim (q : θ ∈ Icc 0 M) : θ * (a * b) ≤ 𝒦.dim N θ N.source + 7 * (M ^ 3 * ε) := by
  have := h.lower_points (s := 0) 2 q (zero_le q.1) (𝒦.source_within_zero N θ) (by linarith [(h.share_zero q).1])
  rw [dim]; linarith

theorem balanced (q : θ ∈ Icc 0 M) (l : X ≤ N.source) : 𝒦.dim N θ X ≤ a * b * N.share 𝒦.w θ X + 12 * (M ^ 3 * ε) := by
  have z : 𝒦.zero N θ ≤ _ := zero_le q.1
  have w := 𝒦.source_within_zero N θ
  have := h.lower_points (s := N.share 𝒦.w θ X) 2 q (sup_le l z) (w.trans_le le_sup_right)
    (by linarith [(h.share_zero q).1, N.share_sup_le 𝒦.w θ _ _ h.valid l z])
  have d := h.dim_le q
  rw [dim] at d ⊢; linarith [𝒦.length_split l w]

theorem isJet (θ) : 𝒦.γ.IsLenMinimiser (4 * M ^ 2 * 𝒦.unit N.gen) N.source (vanish N.source N.kernel fun _ => θ) (𝒦.jet N θ) :=
  h.jet_eq N θ ▸ 𝒦.γ.isLenMinimiser _ _ _ (by within_all) h.price_four_mul_sq_mul_unit_pos.le

theorem jet_lies (θ) : Lies N.sites (𝒦.jet N θ) := h.jet_eq N θ ▸ 𝒦.γ.lies_lenMinimiser _ h.valid.countable h.valid.lies
  (fun z => Lies.vanish h.valid.lies (h.valid.kernel_on z)) (by within_all) h.price_four_mul_sq_mul_unit_pos.le

theorem jet_mem (t : 0 ≤ θ) : 𝒦.jet N θ ∈ Icc (twist θ N.source) N.source := ⟨(h.isJet θ).twist_le t h.price_four_mul_sq_mul_unit_pos.le, (h.isJet θ).le⟩

omit h in
def _root_.RankTwoForms.Lift.Kit.Data.gaussHull (𝒦 : Kit.Data K P) (N : Amb K P) (μ θ : ℝ) : ℝ :=
  𝒦.γ.lenHull (μ * 𝒦.unit N.gen) N.source (vanish N.source N.kernel fun _ => θ) / (𝒦.unit N.gen * N.rank)

theorem cost_length_add_share_eq_div (μ θ X) : 𝒦.length N N.source X + μ * N.share 𝒦.γ θ X =
    (len N.source X + μ * 𝒦.unit N.gen * 𝒦.γ.lenShare (vanish N.source N.kernel fun _ => θ) X) / (𝒦.unit N.gen * N.rank) := by
  have := h.unit_pos
  rw [length, Amb.share]; field_simp

theorem hull_le {μ} (p : 0 ≤ μ) (θ) (l : X ≤ N.source) (w : N.source ≲ X) : 𝒦.gaussHull N μ θ ≤ 𝒦.length N N.source X + μ * N.share 𝒦.γ θ X := by
  rw [h.cost_length_add_share_eq_div]
  exact div_le_div_of_nonneg_right (𝒦.γ.lenHull_le _ _ l w (by within_all) (mul_nonneg p h.unit_pos.le)) h.scale_pos.le

theorem hull_le_diagonal {μ} (q : 0 ≤ μ) (p : k ∈ Icc 0 (min a b)) : 𝒦.gaussHull N μ k ≤ diagonal a b k + ε + μ * ε := by
  obtain ⟨I, l, w, -, s, c : 𝒦.length N N.source I ≤ _⟩ := h.counts.upper ⟨true, rfl⟩ (h.depth p) p.2 ⟨le_rfl, p.1⟩
  rw [sub_zero] at c
  linarith [h.hull_le q k l w, mul_le_mul_of_nonneg_left s q]

theorem jet_le (p : k ∈ Icc 0 (min a b)) : N.share 𝒦.γ k (𝒦.jet N k) ≤ 3 * ε ∧ |𝒦.gauss N k N.source - diagonal a b k| ≤ 7 * (M ^ 3 * ε) := by
  have ⟨_, _, _, _⟩ := h.errors
  have j := h.isJet k
  have q : 0 < M ^ 2 := by have := h.one_le; positivity
  have u := h.hull_le_diagonal (μ := 4 * M ^ 2) (by positivity) p
  rw [gaussHull, ← j.eq, ← h.cost_length_add_share_eq_div] at u
  have l : _ ≤ 𝒦.length N N.source _ + _ + _ := h.counts.lower (h.depth p) p.2 ⟨le_rfl, by linarith [h.one_le]⟩ j.le j.within
  rw [Amb.share_eq_zero _ (by simpa using j.le)] at l
  have n := N.share_nonneg 𝒦.γ k _ h.valid j.le
  have := mul_le_mul_of_nonneg_right (h.prices p).2.2 n; have := mul_nonneg q.le n
  rw [gauss, abs_le]
  refine ⟨le_of_mul_le_mul_left ?_ q, ?_, ?_⟩ <;> linarith

theorem gauss_le (p : k ∈ Icc 0 (min a b)) (l : X ≤ N.source) : 𝒦.gauss N k X ≤ (a + b) * k * N.share 𝒦.γ k X + 17 * (M ^ 3 * ε) := by
  have j := h.isJet k
  have ⟨s, d⟩ := h.jet_le p
  have := h.lower_gauss (t := N.share 𝒦.γ k X) 3 p (sup_le l j.le) (j.within.trans_le le_sup_right)
    (by linarith [h.errors.2.1, N.share_sup_le 𝒦.γ k _ _ h.valid l j.le])
  rw [gauss] at d ⊢; linarith [𝒦.length_split l j.within, le_of_abs_le d]

theorem jet_generates (p : k ∈ Icc 0 (min a b)) (q : θ ∈ Icc 0 M) (l : X ≤ N.source) :
    (a - k) * (b - k) * (θ - N.share 𝒦.w θ X) ≤ 𝒦.length N (𝒦.jet N k) (X ⊔ 𝒦.zero N θ) + 17 * (M ^ 3 * ε) := by
  have j := h.isJet k; have v := h.valid
  have ⟨s, d⟩ := h.jet_le p
  have ⟨_, _, _, _⟩ := h.errors
  have z : 𝒦.zero N θ ≤ _ := zero_le q.1
  have w := j.within.inf ((𝒦.source_within_zero N θ).trans_le (le_sup_right (a := X)))
  have := h.lower (s := N.share 𝒦.w θ X) (t := 0) 3 p q (inf_le_left.trans j.le) w
    (by linarith [(h.share_zero q).1, N.share_le_of_le_sup 𝒦.w θ (inf_le_right (a := 𝒦.jet N k)) v l z])
    (by linarith [N.share_le_share 𝒦.γ k (inf_le_left (b := X ⊔ 𝒦.zero N θ)) v j.le])
  rw [length, len_inf_eq _ _ _ w, inf_of_le_right j.le, add_div] at this
  rw [gauss] at d; rw [length] at d ⊢; linarith [le_of_abs_le d]

theorem exists_glue (p : k ∈ Icc 0 (min a b)) (q : m ∈ Icc 0 k) (c : S.Countable) (d : Disjoint S N.sites) : ∃ I : Bool → K.Mod Unit,
    (∀ i, I i ≤ N.source ∧ N.source ≲ I i ∧ Lies Sᶜ (I i) ∧ N.share (𝒦.page i) m (I i) ≤ ε) ∧ N.share 𝒦.γ k (I true ⊔ I false) ≤ 2 * ε ∧
      𝒦.length N N.source (I true ⊔ I false) ≤ diagonal a b k + 13 * (M ^ 3 * ε) := by
  have v := h.valid
  have ⟨_, _, _, _⟩ := h.errors
  have all (i) : ∃ I ≤ N.source, N.source ≲ I ∧ Lies Sᶜ I ∧ N.share (𝒦.page i) m I ≤ ε ∧ N.share 𝒦.γ k I ≤ ε ∧
      𝒦.length N N.source I ≤ diagonal a b k + (𝒦.page i).mass * (a * b * m + diagonal a b (k - m) - diagonal a b k) + ε := by
    obtain ⟨I, l, w, x⟩ := h.counts.upper ⟨i, rfl⟩ (h.depth p) p.2 q
    obtain ⟨J, l, w, o, e, f⟩ := v.exists_off c d l w
    exact ⟨J, l, w, o, by simpa only [f, length, e, page, Weight.mass_restrict, Amb.colen] using x⟩
  choose I l w o s g c using all
  refine ⟨I, fun i => ⟨l i, w i, o i, s i⟩, by linarith [g true, g false, N.share_sup_le 𝒦.γ k _ _ v (l true) (l false)], ?_⟩
  have w₂ := (w true).inf (w false)
  have l₂ : I true ⊓ I false ≤ _ := inf_le_left.trans (l true)
  have e₁ := len_modular_right (l true) (I false) w₂
  have e₂ := len_eq_of_le_left (twist_le N.source q.1) _ w₂
  rw [len_twist_left _ _ _ w₂, ← len_inf' N.source (twist _ _)] at e₂
  have x := h.lower_points (s := 0) 2 ⟨q.1, q.2.trans (h.depth p).2⟩ (sup_le (twist_le N.source q.1) l₂) (w₂.trans_le le_sup_right) (by
    rw [sup_comm, Amb.share_sup_twist, ← 𝒦.share_page_add_share_page_not true, Bool.not_true]
    linarith [s true, s false, N.share_le_share (𝒦.page true) m (inf_le_left (b := I false)) v (l true),
      N.share_le_share (𝒦.page false) m (inf_le_right (a := I true)) v (l false)])
  have y := h.lower_gauss (t := 0) (k := k - m) (X := twist (-m) (I true ⊓ I false) ⊓ N.source) 1 ⟨by linarith [q.2], by linarith [q.1, p.2]⟩ inf_le_right
    (by within) (by
    have := N.share_slice 𝒦.γ m (k - m) _ v l₂ (by linarith [q.2])
    rw [add_sub_cancel] at this
    linarith [N.share_nonneg 𝒦.γ m _ v l₂, g true, N.share_le_share 𝒦.γ k (inf_le_left (b := I false)) v (l true)])
  have e : 𝒦.length N N.source (I true ⊔ I false) + (𝒦.length N N.source (twist m N.source ⊔ I true ⊓ I false) +
      𝒦.length N N.source (twist (-m) (I true ⊓ I false) ⊓ N.source)) = 𝒦.length N N.source (I true) + 𝒦.length N N.source (I false) := by
    simp only [length, ← add_div, ← e₂, e₁]
  have c₁ := c true
  rw [eq_sub_of_add_eq (𝒦.mass_add true), Bool.not_true] at c₁
  linarith [c false]

theorem glue (p : k ∈ Icc 0 (min a b)) (q : m ∈ Icc 0 k) (Z) : ∃ I : Bool → K.Mod Unit, (∀ i, I i ≤ N.source ∧ N.share (𝒦.page i) m (I i) ≤ ε) ∧
    𝒦.length N (𝒦.jet N k) (I true ⊔ I false ⊔ Z) ≤ 29 * (M ^ 3 * ε) := by
  obtain ⟨I, i, g, c⟩ := h.exists_glue p q countable_empty (empty_disjoint _)
  have j := h.isJet k
  have l := sup_le (i true).1 (i false).1
  have w := (i true).2.1.trans_le (le_sup_left (b := I false))
  refine ⟨I, fun k => ⟨(i k).1, (i k).2.2.2⟩, (h.length_mono le_rfl le_sup_left (by within [j.le])).trans ?_⟩
  linarith [𝒦.length_split j.le w, h.lower_gauss (t := 0) 5 p (sup_le j.le l) (w.trans_le le_sup_right)
    (by linarith [h.errors.2.1, (h.jet_le p).1, N.share_sup_le 𝒦.γ k _ _ h.valid j.le l])]

theorem sq_le (e : 4 * (M ^ 3 * ε) ≤ 1) (p : k ∈ Icc 1 (min a b)) (l : X ≤ N.source) (w : N.source ≲ X) (s0 : 0 ≤ s) (d : N.share 𝒦.γ k X + s ≤ k) :
    (a + b) * s ^ 2 / 3 ≤ 𝒦.length N N.source X + 4 * k ^ 3 := by
  obtain ⟨k1, p⟩ := p
  rcases le_or_gt ((a + b) * s ^ 2) (12 * k ^ 3) with big | big
  · linarith [h.length_nonneg N.source X]
  have ⟨_, _, _, _⟩ := h.errors
  have o := h.one_le
  have sk : s ≤ k := by linarith [N.share_nonneg 𝒦.γ k _ h.valid l]
  have B : 0 ≤ a + b := add_nonneg h.fst.1 h.snd.1
  have μ := mul_nonneg B s0
  have k3 : k ≤ k ^ 3 := le_self_pow₀ k1 (by norm_num)
  obtain ⟨τ, t⟩ : ∃ τ, s ^ 2 = 4 * k * τ := ⟨s ^ 2 / (4 * k), by field_simp⟩
  have τ1 : 1 ≤ M * τ := le_of_mul_le_mul_left (by nlinarith only [big, k3, k1, t, mul_le_mul_of_nonneg_right (add_le_add h.fst.2 h.snd.2) (sq_nonneg s), congrArg (M * ·) t])
    (by linarith : 0 < k)
  have τ0 : 0 < τ := by nlinarith only [τ1, o]
  have τs : τ ≤ s := by nlinarith only [t, sk, s0, τ0, k1]
  have hi := h.hull_le_diagonal (k := s - τ) μ ⟨by linarith, by linarith⟩
  have lo : diagonal a b s - M ^ 3 * ε ≤ 𝒦.gaussHull N ((a + b) * s) s ∧ diagonal a b s - ε ≤ 𝒦.gaussHull N ((a + b) * s) s := by
    suffices _ from ⟨le_trans (by linarith) this, this⟩
    refine (le_div_iff₀ h.scale_pos).2 (𝒦.γ.le_lenHull fun J l w => (le_div_iff₀ h.scale_pos).1 ?_)
    have : _ ≤ 𝒦.length N N.source _ + _ + _ := h.counts.lower (h.depth ⟨s0, sk.trans p⟩) (sk.trans p) ⟨le_rfl, by linarith⟩ l w
    rw [Amb.share_eq_zero _ (by simpa)] at this
    rw [← h.cost_length_add_share_eq_div]; linarith
  have cx : (k - (s - τ)) * 𝒦.gaussHull N ((a + b) * s) s ≤
      (k - s) * 𝒦.gaussHull N ((a + b) * s) (s - τ) + (s - (s - τ)) * 𝒦.gaussHull N ((a + b) * s) k := by
    rcases sk.eq_or_lt with rfl | sk
    · simp
    simp only [gaussHull, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right ((𝒦.γ.convexOn_lenHull _ N.source N.kernel (by within [h.valid.integral])
      (mul_nonneg μ h.unit_pos.le)).secant_mono_aux1 (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) (by linarith) sk) h.scale_pos.le
  have slope : τ * ((a + b) * s - ((a + b) * τ / 2 + s ^ 2 + 1)) ≤ 𝒦.gaussHull N ((a + b) * s) s - 𝒦.gaussHull N ((a + b) * s) (s - τ) := by
    have := lo.2
    simp only [Lift.diagonal] at hi this
    linarith [mul_le_mul_of_nonneg_right (h.prices ⟨s0, sk.trans p⟩).2.2 h.nonneg, mul_le_mul_of_nonneg_left τ1 (by linarith : 0 ≤ M ^ 2 * ε),
      mul_le_mul_of_nonneg_left e τ0.le, mul_le_mul_of_nonneg_left τs (sq_nonneg τ), pow_pos τ0 3]
  have : 𝒦.gaussHull N ((a + b) * s) s + (k - s) * ((a + b) * s - ((a + b) * τ / 2 + s ^ 2 + 1)) ≤ 𝒦.gaussHull N ((a + b) * s) k :=
    le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left slope (sub_nonneg.2 sk)]) τ0
  have lo := lo.1
  rw [Lift.diagonal] at lo
  linarith [h.hull_le μ k l w, mul_le_mul_of_nonneg_left d μ, congrArg ((a + b) * ·) t, mul_nonneg μ τ0.le, pow_nonneg s0 3,
    (by gcongr : k * s ^ 2 ≤ k * k ^ 2)]

end Fits
end Kit.Data
end RankTwoForms.Lift
