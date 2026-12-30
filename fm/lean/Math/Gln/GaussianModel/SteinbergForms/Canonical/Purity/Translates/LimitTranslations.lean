import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Translates.BoundedTranslations
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.AlgebraicReading
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Toric.SeparatingForms

noncomputable section
namespace SteinbergForms.Canonical.Folding.Based
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Finset Filling Filling.FilledFibreForms Canonical.Map Canonical.Limit
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Filling.Divisor (std deg)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ} {V : ValuedProd 𝒰 K M}
  {𝒴 : Sequence n V} (L : 𝒴.Limit) {p q : 𝒴.Fun} {f g : L.Pt → Bop V.K} {D : Filling.Divisor n} {S : Set Site} {t ε : ℝ}
set_option linter.unusedSectionVars false

theorem comap_inr_sup {L : Lin} {ι κ : Type} [Finite ι] [Finite κ] (R : L.Sub (ι ⊕ κ)) (A B) : (R ⊔ .map .inl A ⊔ .map .inr B).comap .inr = B ⊔ R.relImage A := by
  ext y; simp only [Lin.Sub.mem_comap, Lin.Sub.mem_sup, Lin.Sub.mem_map, mem_relImage, Lin.Sub.Rel]
  constructor
  · rintro ⟨_, ⟨r, m, _, ⟨a, k, rfl⟩, rfl⟩, _, ⟨b, l, rfl⟩, e⟩
    obtain rfl := eq_sub_of_add_eq (eq_sub_of_add_eq e)
    exact ⟨b, l, y - b, ⟨-a, neg_mem k, by convert m using 1; ext (_ | _) <;> simp⟩, by simp⟩
  · rintro ⟨b, l, x, ⟨a, k, m⟩, rfl⟩
    exact ⟨_, ⟨_, m, _, ⟨-a, neg_mem k, rfl⟩, rfl⟩, _, ⟨b, l, rfl⟩, by ext (_ | _) <;> simp [add_comm]⟩

abbrev Conv (q : 𝒴.Fun) (f : L.Pt → Bop V.K) : Prop := ∀ᶠ y in L.gauss.mean.ae, Goes V (fun i => q i (L.pt y i)) (f y)

def Above (t : ℝ) (q : 𝒴.Fun) : Prop := ∀ᶠ i in 𝒰, ∀ᶠ y in (𝒴.Y i).gauss.mean.ae, (q i y).lattice ≤ ball (t * M i)

theorem Above.mono {s} (h : Above t q) (l : s ≤ t) : Above s q :=
  Eventually.mono h fun i h => h.mono fun _ h => h.trans (ball_le_ball (mul_le_mul_of_nonneg_right l (𝒴.scaled.pos i).le))

theorem Above.mul {s} (h : Above s p) (k : Above t q) : Above (t + s) (p * q) := (Eventually.and h k).mono fun i h => (h.1.and h.2).mono fun y h => by
  rw [Pi.mul_apply, Pi.mul_apply, Bop.lattice, map_mul, act_mul, add_mul, ← twist_ball]
  exact (act_mono _ h.2).trans ((act_ball ..).trans_le ((twist _).mono h.1))

theorem Above.add (h : Above t p) (k : Above t q) : Above t (p + q) := (Eventually.and h k).mono fun _ h => (h.1.and h.2).mono fun _ h => (act_add_le ..).trans (sup_le h.1 h.2)

theorem Above.sum {α : Type} {q : α → 𝒴.Fun} (h : ∀ a, Above t (q a)) (s : Finset α) : Above t (∑ a ∈ s, q a) :=
  sum_induction _ _ (fun _ _ => .add) (by simp [Above, Bop.lattice]) fun a _ => h a

theorem ae_eventually {P : ∀ i, (𝒴.Y i).Pt → Prop} (h : ∀ᶠ i in 𝒰, ∀ᶠ y in (𝒴.Y i).gauss.mean.ae, P i y) : ∀ᶠ y in L.gauss.mean.ae, ∀ᶠ i in 𝒰, P i (L.pt y i) :=
  (L.ae_of (p := fun i y => (∀ᶠ y in (𝒴.Y i).gauss.mean.ae, P i y) → P i y) fun _ => eventually_imp_distrib_left.2 id).mono fun _ => h.mp

open Classical in
def limit (q : 𝒴.Fun) (y : L.Pt) : Bop V.K := if h : ∃ b, Goes V (fun i => q i (L.pt y i)) b then h.choose else 0

variable {L} in
theorem goes_limit {y} (h : ∃ b, Goes V (fun i => q i (L.pt y i)) b) : Goes V (fun i => q i (L.pt y i)) (limit L q y) := by
  simpa only [limit, h, dite_true] using h.choose_spec

theorem Above.conv (h : Above t q) : Conv L q (limit L q) := have := 𝒴.countable; (ae_eventually L h).mono fun _ h => goes_limit (exists_goes 𝒴.scaled (h.mono fun _ => Bop.deep_iff.2))

theorem Above.exists_form (h : Above t q) {E : I → Filling.Divisor n} (small : Tendsto (fun i => deg (E i)) 𝒰 (𝓝 0)) (pos : ∀ i, 0 ≤ E i)
    (mem : ∀ᶠ i in 𝒰, q i ∈ (𝒴.Y i).forms (D + E i) ∧ Off S (q i)) : ∃ f ∈ L.forms D, Off S f ∧ Conv L q f := by
  classical
  obtain ⟨s, large, good⟩ := (mem.and h).exists_mem
  obtain ⟨f, m, o, k⟩ := L.exists_form (D := D) (t := t) (S := S) (a := fun i => if i ∈ s then q i else 0)
    ⟨⟨(D + E ·), fun i => ⟨le_add_of_nonneg_right (pos i), by split; exacts [(good i ‹_›).1.1, zero_mem _]⟩, by simpa using small.const_add (deg D)⟩,
      fun i => by split; exacts [(good i ‹_›).2.mono fun _ => Bop.deep_iff.2, .of_forall fun _ => Bop.deep_iff.2 (by simp [Bop.lattice])]⟩ fun i => by split; exacts [(good i ‹_›).1.2, .zero]
  refine ⟨f, m, o, ?_⟩
  filter_upwards [L.gauss.ae_le k, h.conv L] with y a b
  rwa [Goes.unique a b (mem_of_superset large fun i m => by simp [m])]

theorem Above.exists_form' (h : Above t q) (mem : ∀ᶠ i in 𝒰, q i ∈ (𝒴.Y i).forms D ∧ Off S (q i)) : ∃ f ∈ L.forms D, Off S f ∧ Conv L q f :=
  h.exists_form L (E := 0) (by simp) (fun _ => le_rfl) (by simpa only [Pi.zero_apply, add_zero])

variable {L}

theorem Conv.mul (h : Conv L p f) (k : Conv L q g) : Conv L (p * q) (f * g) := (h.and k).mono fun _ h => h.1.mul h.2

theorem Conv.sum {α : Type} [Finite α] {q : α → 𝒴.Fun} {f : α → _} (h : ∀ a, Conv L (q a) (f a)) (s : Finset α) : Conv L (∑ a ∈ s, q a) (∑ a ∈ s, f a) :=
  (eventually_all.2 h).mono fun _ h => by convert Goes.sum s h <;> simp

theorem Conv.unique (h : Conv L q f) (k : Conv L q g) : f =ᶠ[L.gauss.mean.ae] g := (h.and k).mono fun _ h => h.1.unique h.2

theorem Conv.lattice (h : Conv L q f) (big : Tendsto M 𝒰 atTop) {m : ℝ} (e : ∀ᶠ i in 𝒰, ∀ᶠ y in (𝒴.Y i).gauss.mean.ae, ∃ c, |c| ≤ m ∧ (q i y).lattice = ball c) :
    ∀ᶠ y in L.gauss.mean.ae, (f y).lattice = ball 0 := by
  have := 𝒴.countable
  filter_upwards [h, ae_eventually L e] with y h e
  have key {a c b d} (h : Goes V a b) (k : Goes V c d) (l : ∀ᶠ i in 𝒰, twist |m| (a i).lattice ≤ (c i).lattice) : b.lattice ≤ d.lattice :=
    Fills.le_of_tendsto 𝒴.scaled (fills h) (fills k) fun _ => squeeze_zero' (.of_forall fun i => div_nonneg (len_nonneg ..) (𝒴.scaled.pos i).le)
      (l.mono fun i l => div_le_div_of_nonneg_right (len_le_mul_card (abs_nonneg m) (le_sup_of_le_left l)) (𝒴.scaled.pos i).le) (big.const_div_atTop _)
  have one {K : Lin} [Tensor K] [ValuedField K] : (1 : Bop K).lattice = ball 0 := by simp [Bop.lattice]
  refine ((key h .one ?_).antisymm (key .one h ?_)).trans one <;>
    exact e.mono fun i ⟨c, l, e⟩ => by rw [one, e, twist_ball]; exact ball_le_ball (by linarith [abs_le.1 l, le_abs_self m])

theorem mean_congr {P : Type} (w : Weight P) {a b : P → ℝ} (e : ∀ᶠ y in w.ae, a y = b y) (x : Bdd a := by fun_prop) (y : Bdd b := by fun_prop) : w a = w b :=
  (w.mono_ae (e.mono fun _ => Eq.le) x y).antisymm (w.mono_ae (e.mono fun _ => Eq.ge) y x)

theorem rank_eq {K : Lin} [Tensor K] [ValuedField K] (a : Bop K) : a.rank = rk (span a.lattice) := by simp [Bop.lattice, Bop.rank, Lin.Map.range]

theorem Conv.dist_le (h : Conv L q f) {A : ∀ i, (𝒴.Y i).Pt → (K i).Sub Unit} (l : ∀ᶠ i in 𝒰, ((𝒴.Y i).gauss.mean fun y => slack (M i) (q i y) (A i y)) ≤ ε) :
    (L.gauss.mean fun x => dist (Bop.val (f x)).range (V.lim fun i => A i (L.pt x i))) ≤ ε := by
  have := 𝒴.countable
  refine L.mean_le (fun i _ => abs_slack_le (𝒴.scaled.pos i) ..) (h.mono fun x g r t => ?_) l
  have le : (Bop.val (f x)).range ≤ V.lim fun i => (Bop.val (q i (L.pt x i))).range := by simpa using g.image_le fun _ => ⊤
  have d := t.sub ((V.tendsto_rk fun i => (Bop.val (q i (L.pt x i))).range).sub (Canonical.Goes.tendsto 𝒴.scaled g 0 1))
  simp only [slack, Bop.rank, zero_mul, one_mul, add_sub_cancel_right] at d
  have := le_of_forall_gt_imp_ge_of_dense fun _ l => V.dist_lim_le (d.eventually_le_const l)
  linarith [dist_triangle (Bop.val (f x)).range (V.lim fun i => (Bop.val (q i (L.pt x i))).range) (V.lim fun i => A i (L.pt x i)), dist_of_le le,
    show lenIn 0 1 (f x) ≤ rk (Bop.val (f x)).range by simpa [Bop.lattice, Lin.Map.range] using! FilledFibreForms.len_inf_ball_le (f x).lattice 0 1]

structure Mild (q : 𝒴.Fun) : Prop where
  ring (i) : q i ∈ (𝒴.Y i).ring
  poles : ∃ D ∈ coords n, 0 ≤ D ∧ ∀ᶠ i in 𝒰, q i ∈ (𝒴.Y i).forms D
  above : ∃ t, Above t q

theorem Mild.mul : Mild p → Mild q → Mild (p * q) := fun ⟨r, ⟨_, a, b, c⟩, _, d⟩ ⟨r', ⟨_, a', b', c'⟩, _, d'⟩ =>
  ⟨fun i => mul_mem (r i) (r' i), ⟨_, add_mem a a', add_nonneg b b', (c.and c').mono fun i h => (𝒴.Y i).mul_mem h.1 h.2⟩, _, d.mul d'⟩

theorem Mild.add : Mild p → Mild q → Mild (p + q) := fun ⟨r, ⟨_, a, b, c⟩, _, d⟩ ⟨r', ⟨_, a', b', c'⟩, _, d'⟩ =>
  ⟨fun i => add_mem (r i) (r' i), ⟨_, add_mem a a', add_nonneg b b', (c.and c').mono fun i h =>
    add_mem ((𝒴.Y i).forms_mono (le_add_of_nonneg_right b') h.1) ((𝒴.Y i).forms_mono (le_add_of_nonneg_left b) h.2)⟩, _, (d.mono inf_le_left).add (d'.mono inf_le_right)⟩

variable (𝒴) in
structure Motion where
  {Γ : I → Type}
  [group (i) : Group (Γ i)]
  T (i) : (𝒴.Y i).Toric (Γ i)
  x (i) : Γ i × SL(n, ℚ_[ℓ])
  bound : ∃ size m, ∀ᶠ i in 𝒰, (T i).size = size ∧ Bound m (x i).2
  big : Tendsto M 𝒰 atTop

namespace Motion
attribute [instance] group
variable (μ : Motion 𝒴)

def map (q : 𝒴.Fun) : 𝒴.Fun := fun i => q i ∘ (μ.T i).move (μ.x i)

def pt (y : L.Pt) : L.Pt := L.pt.symm fun i => (μ.T i).move (μ.x i) (L.pt y i)

theorem tendsto (mem : D ∈ coords n) (pos : 0 ≤ D) (poles : ∀ᶠ i in 𝒰, q i ∈ (𝒴.Y i).forms D) (h : Above t q) : Above (t - 1) (μ.map q) ∧ ∀ θ ≥ t,
    Tendsto (fun i => (𝒴.Y i).gauss.length (t * M i) (θ * M i) (μ.map q i) / M i - (𝒴.Y i).gauss.length (t * M i) (θ * M i) (q i) / M i) 𝒰 (𝓝 0) := by
  obtain ⟨size, m, bound⟩ := μ.bound
  have one := Filling.Divisor.std_nonneg (n := n) zero_le_one
  have int : ∀ᶠ i in 𝒰, (𝒴.Y i).gauss.Integral (D + std n 1) (pw (-(t * M i)) * q i) := (poles.and h).mono fun i h =>
    (((((𝒴.Y i).gauss.vanishes_iff_ae (t := t * M i) ((𝒴.Y i).forms_mono (le_add_of_nonneg_right one) h.1)).2 (by simpa [height_coords _ mem] using h.2)).vanishes_power_mul _).mono (by simp)).integral
  replace mem := add_mem mem (std_mem 1)
  refine ⟨?_, fun θ l => Metric.tendsto_nhds.2 fun ε pε => ?_⟩
  · filter_upwards [bound, int, μ.big.eventually_ge_atTop (2 * cost size m (deg (D + std n 1)))] with i ⟨e, b⟩ int big
    filter_upwards [b.deep (μ.T i) mem (add_nonneg pos one) int] with y l
    rw [Pi.mul_apply, lattice_power_mul, twist_le_iff, twist_ball, e] at l
    exact l.trans (ball_le_ball (by linarith))
  obtain ⟨ρ, pρ, tiny⟩ := exists_pos_mul_lt pε (θ - t + 1)
  obtain ⟨N, pN, sharp⟩ := exists_keep n pρ
  filter_upwards [bound, int, μ.big.eventually_ge_atTop ((2 * N + 10) * cost size m (deg (D + std n 1)) / ρ)] with i ⟨e, b⟩ int big
  have pM := 𝒴.scaled.pos i
  have p := mul_nonneg (sub_nonneg.2 l) pM.le
  have := b.abs_length (μ.T i) mem (add_nonneg pos one) (Filling.Divisor.ample_std.add_left (Filling.Divisor.deg_nonneg pos)) int p pN
  rw [show (pw (-(t * M i)) * q i) ∘ (μ.T i).move (μ.x i) = pw (-(t * M i)) * μ.map q i from rfl, Frames.List.length_power_mul, Frames.List.length_power_mul, e,
    show (θ - t) * M i - -(t * M i) = θ * M i by ring, zero_sub, neg_neg] at this
  rw [Real.dist_0_eq_abs, ← sub_div, abs_div, abs_of_pos pM, div_lt_iff₀ pM]
  linarith [(div_le_iff₀ pρ).1 big, mul_lt_mul_of_pos_right tiny pM, mul_le_mul_of_nonneg_right sharp p]

theorem above (h : Mild q) : ∃ t, Above t (μ.map q) := let ⟨_, ⟨_, a, b, c⟩, _, d⟩ := h; ⟨_, (μ.tendsto a b c d).1⟩

variable (L) in
theorem conv (h : Mild q) : Conv L (μ.map q) (limit L q ∘ μ.pt) := ((μ.above h).choose_spec.conv L).mono fun y k => by
  simpa [pt, map] using goes_limit (q := q) (y := μ.pt y) ⟨_, by simpa [pt, map] using k⟩

variable (L) in
abbrev forms : Filling.Forms n V.K where
  Pt := L.Pt
  large := ⊥
  ord := 0
  ord_coord := trivial
  forms _ := {
    carrier := {f | (∃ S : Set Site, S.Countable ∧ ∀ y, (f y).On S) ∧ ∃ q, Mild q ∧ Conv L q f ∧ Conv L (μ.map q) (f ∘ μ.pt)}
    zero_mem' := ⟨⟨_, Set.countable_empty, fun _ => by simpa using Off.zero (K := V.K) (S := .univ) ()⟩, 0,
      ⟨fun _ => zero_mem _, ⟨0, by simp⟩, 0, by simp [Above, Bop.lattice]⟩, .of_forall fun _ => .zero, .of_forall fun _ => .zero⟩
    add_mem' := fun ⟨⟨_, c, o⟩, _, m, a, b⟩ ⟨⟨_, c', o'⟩, _, m', a', b'⟩ => ⟨⟨_, c.union c', fun y => ((o y).mono Set.subset_union_left).add ((o' y).mono Set.subset_union_right)⟩,
      _, m.add m', (a.and a').mono fun _ h => h.1.add h.2, (b.and b').mono fun _ h => h.1.add h.2⟩
    neg_mem' := fun ⟨⟨_, c, o⟩, q, ⟨r, m, t, d⟩, a, b⟩ => ⟨⟨_, c, (o · |>.neg)⟩, -q, ⟨fun i => neg_mem (r i), by simpa only [Pi.neg_apply, neg_mem_iff] using m, t,
      by simpa [Above, Bop.lattice] using d⟩, a.mono fun _ => .neg, b.mono fun _ => .neg⟩ }
  forms_mono _ _ _ := le_rfl
  const_mem c := by
    have := 𝒴.countable
    obtain ⟨t, a, deep, goes⟩ := exists_goes_to 𝒴.scaled c
    exact ⟨L.exists_on (L.const_mem c), fun i _ => a i, ⟨fun i => ⟨_, (𝒴.Y i).const_mem _⟩, ⟨0, zero_mem _, le_rfl, .of_forall fun i => (𝒴.Y i).const_mem _⟩, t,
      .of_forall fun i => .of_forall fun _ => Bop.deep_iff.1 (deep i)⟩, .of_forall fun _ => goes, .of_forall fun _ => goes⟩
  mul_mem := fun ⟨⟨_, c, o⟩, _, m, a, b⟩ ⟨⟨_, c', o'⟩, _, m', a', b'⟩ =>
    ⟨⟨_, c.union c', fun y => ((o y).mono Set.subset_union_left).mul ((o' y).mono Set.subset_union_right)⟩, _, m.mul m', a.mul a', b.mul b'⟩
  perm_mem := fun g ⟨⟨_, c, o⟩, q, ⟨r, ⟨D, x, y, m⟩, t, d⟩, a, b⟩ => ⟨⟨_, c.image g, on_perm o g⟩, (g • q ·), ⟨fun i => (r i).imp fun _ => (𝒴.Y i).perm_mem g,
    ⟨D, x, y, m.mono fun i => (𝒴.Y i).perm_mem g⟩, t, by simpa [Above] using d⟩, a.mono fun _ h => h.perm g, b.mono fun _ h => h.perm g⟩
  exists_on := And.left
  bounded _ := ⟨0, trivial⟩

variable (L) in
theorem _root_.SteinbergForms.Canonical.Folding.Based.limit_on (h : ∀ i, q i ∈ (𝒴.Y i).ring) : ∃ S : Set Site, S.Countable ∧ ∀ y, (limit L q y).On S := by
  have := 𝒴.countable
  choose S c o using fun i => (𝒴.Y i).exists_on (h i).choose_spec
  refine ⟨_, Set.countable_iUnion c, fun y => ?_⟩
  unfold limit; split_ifs with k
  exacts [k.choose_spec.lies fun i => (o i _).mono (Set.subset_iUnion S i), by simpa using Off.zero (K := V.K) (S := (⋃ i, S i)ᶜ) ()]

variable (L) in
theorem limit_mem (h : Mild q) : limit L q ∈ (μ.forms L).ring := ⟨0, limit_on L h.ring, q, h, h.above.choose_spec.conv L, μ.conv L h⟩

theorem length_eq (h : f ∈ (μ.forms L).ring) (θ) : ∀ᶠ t in atBot, L.gauss.length t θ (f ∘ μ.pt) = L.gauss.length t θ f := by
  obtain ⟨_, _, q, ⟨_, ⟨_, a, b, c⟩, s, d⟩, x, y⟩ := h
  filter_upwards [eventually_le_atBot s, eventually_le_atBot θ] with t l k
  exact sub_eq_zero.1 (tendsto_nhds_unique ((L.tendsto_length y t θ).sub (L.tendsto_length x t θ)) ((μ.tendsto a b c (d.mono l)).2 θ k))

theorem rank_eq (h : f ∈ (μ.forms L).ring) : L.gauss.rank (f ∘ μ.pt) = L.gauss.rank f := by
  obtain ⟨_, _, q, ⟨_, ⟨D, a, b, c⟩, t, d⟩, x, y⟩ := h
  have key {q f s} {E : I → _} (h : Conv L q f) (d : Above s q) (e : ∀ i, deg (E i) = deg D) (mem : ∀ᶠ i in 𝒰, q i ∈ (𝒴.Y i).forms (E i)) :
      Tendsto (fun θ => L.gauss.length t θ f / θ) atTop (𝓝 (L.gauss.rank f)) := by
    choose ν level _ using fun i => exists_level (𝒴.Y i) (D := D - E i) (by simp [e]) Set.infinite_univ
    have up : Above 0 ν := .of_forall fun i => (level i).lattice.mono fun _ e => by simp [e]
    obtain ⟨g, m, _, k⟩ := (d.mul up).exists_form' L (S := ∅) (mem.mono fun i m =>
      have m := (𝒴.Y i).mul_mem' m (level i).mem (add_sub_cancel ..); ⟨m, fun y => (((𝒴.Y i).exists_on m).choose_spec.2 y).mono (by simp)⟩)
    have same : ∀ᶠ y in L.gauss.mean.ae, (g y).lattice = (f y).lattice := by
      filter_upwards [k.unique (h.mul (up.conv L)), (up.conv L).lattice μ.big (.of_forall fun i => (level i).lattice.mono fun _ e => ⟨0, le_rfl, e⟩)] with y e l
      rw [e, Bop.lattice, Pi.mul_apply, map_mul, act_mul]; exact congrArg _ l
    rw [← show L.gauss.rank g = L.gauss.rank f from mean_congr _ (same.mono fun _ e => by simp only [Based.rank_eq, e])]
    exact (L.gauss.tendsto_length m t).congr fun θ => congrArg (· / θ) (mean_congr _ (same.mono fun _ e => by simp only [lenIn, e]))
  refine tendsto_nhds_unique_of_eventuallyEq (key y (μ.tendsto a b c d).1 (fun _ => deg_moved ..) (c.mono fun i => (μ.T i).move_mem (μ.x i))) (key x d (fun _ => rfl) c)
    ((eventually_ge_atTop t).mono fun θ l => congrArg (· / θ) ?_)
  exact sub_eq_zero.1 (tendsto_nhds_unique ((L.tendsto_length y t θ).sub (L.tendsto_length x t θ)) ((μ.tendsto a b c d).2 θ l))

variable {ι κ : Type} [Fintype ι] [Fintype κ] {A B : L.Pt → V.K.Sub ι}

def Spans (A : L.Pt → V.K.Sub ι) : Prop := ∀ ε > 0, ∃ (κ : Type) (_ : Fintype κ) (f : L.Pt → V.K.Map κ ι), (μ.forms L).IsMatrix 0 f ∧
  ∀ g ∈ ({id, μ.pt} : Set (L.Pt → L.Pt)), (L.gauss.mean fun y => dist (f (g y)).range (A (g y))) ≤ ε

namespace Spans
variable {μ}

theorem range {f : L.Pt → V.K.Map κ ι} (h : (μ.forms L).IsMatrix 0 f) : μ.Spans (f · |>.range) := fun _ p => ⟨κ, ‹_›, f, h, fun _ _ => by simpa using p.le⟩

theorem const (X : V.K.Sub ι) : μ.Spans fun _ : L.Pt => X := by
  obtain ⟨f, e⟩ := exists_act_ball (lat_le_ball X).within
  simpa only [show f.range = X by simpa [Lin.Map.range] using congr(span $e)] using range (μ := μ) (L := L) (.const (e.le.trans (lat_le_ball X)).within)

theorem sup (a : μ.Spans A) (b : μ.Spans B) : μ.Spans fun y => A y ⊔ B y := fun ε p => by
  obtain ⟨_, _, f, m, x⟩ := a _ (half_pos p)
  obtain ⟨_, _, f', m', x'⟩ := b _ (half_pos p)
  refine ⟨_, _, _, m.copair m', fun g h => (Weight.mono _ (g := fun y => dist (f (g y)).range (A (g y)) + dist (f' (g y)).range (B (g y))) fun y => ?_).trans ?_⟩
  · rw [show ((f (g y)).copair (f' (g y))).range = (f (g y)).range ⊔ (f' (g y)).range from le_antisymm
      (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (Lin.Sub.mem_sup.2 ⟨_, Lin.Map.mem_image.2 ⟨x ∘ .inl, trivial, rfl⟩, _, Lin.Map.mem_image.2 ⟨x ∘ .inr, trivial, rfl⟩, by simp; rfl⟩))
      (sup_le (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨Sum.elim x 0, by simp⟩))
        (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨Sum.elim 0 x, by simp⟩)))]
    exact dist_sup_sup ..
  · simpa using add_le_add (x g h) (x' g h)

theorem map (a : μ.Spans A) (φ : Mat ι κ) : μ.Spans fun y => (A y).map φ := fun ε p => by
  obtain ⟨_, _, f, m, x⟩ := a _ p
  exact ⟨_, _, _, (Forms.IsMatrix.ofMat φ).comp m (add_zero _), fun g h => (x g h).trans' (Weight.mono _ fun y => by
    simpa only [Lin.Map.range, Lin.Map.image_comp, Lin.Map.image_ofMat] using dist_map_le ..)⟩

theorem pi {A : κ → L.Pt → V.K.Sub ι} (h : ∀ k, μ.Spans (A k)) : μ.Spans fun y => .pi (A · y) := by
  classical
  have (s : Finset κ) : μ.Spans fun y => s.sup fun k => (A k y).map (.push (k, ·)) := by
    induction s using Finset.cons_induction with
    | empty => exact const ⊥
    | cons k s _ ih => simpa only [sup_cons] using ((h k).map _).sup ih
  convert this univ with y
  refine le_antisymm (fun x m => ?_) (Finset.sup_le fun k _ => Lin.Sub.map_le_iff.2 fun x m => ?_)
  · rw [show x = ∑ k, (Mat.push (k, ·)).app fun i => x (k, i) by ext ⟨k, i⟩; simp [sum_filter, ite_and]]
    exact sum_mem fun k l => le_sup (f := fun k => (A k y).map (.push (k, ·))) l (Lin.Sub.mem_map.2 ⟨_, Lin.Sub.mem_pi.1 m k, rfl⟩)
  · simp only [Lin.Sub.mem_comap, Lin.Sub.mem_pi]; intro j
    obtain rfl | ne := eq_or_ne k j
    exacts [by simpa [sum_filter], by simpa [ne] using! zero_mem (A j y)]

theorem rk_eq (a : μ.Spans A) : (L.gauss.mean fun y => rk (A (μ.pt y))) = L.gauss.mean fun y => rk (A y) := eq_of_forall_dist_le fun ε p => by
  obtain ⟨_, _, f, ⟨a, m, e⟩, x⟩ := a _ (half_pos p)
  obtain ⟨r, b, m, k⟩ := (μ.forms L).exists_rank_eq (a := a) fun i j => ⟨0, m i j⟩
  simp only [e] at k
  have near (g h) : |r * L.gauss.rank (b ∘ g) - L.gauss.mean fun y => rk (A (g y))| ≤ ε / 2 :=
    (x g h).trans' (le_of_eq_of_le (by simp [k, Frames.List.rank]) ((L.gauss.mean.abs_le (f := fun y => rk (f (g y)).range - rk (A (g y)))).trans (Weight.mono _ fun _ => abs_rk_sub_le ..)))
  have u := near id (by simp); have v := near μ.pt (by simp)
  rw [μ.rank_eq m] at v; simp only [Function.comp_id, id] at u
  exact abs_le.2 ⟨by linarith [abs_le.1 u, abs_le.1 v], by linarith [abs_le.1 u, abs_le.1 v]⟩

theorem rk_relImage {B} (a : μ.Spans A) (b : μ.Spans B) (R : V.K.Sub (ι ⊕ κ)) :
    (L.gauss.mean fun y => rk (B (μ.pt y) ⊔ R.relImage (A (μ.pt y)))) = L.gauss.mean fun y => rk (B y ⊔ R.relImage (A y)) := by
  have z := ((const R).sup (a.map .inl)).sup (b.map .inr)
  have this (y) : rk (B y ⊔ R.relImage (A y)) = rk (R ⊔ (A y).map .inl ⊔ (B y).map .inr) - rk ((R ⊔ (A y).map .inl ⊔ (B y).map .inr).map .fst) := by
    rw [← rk_map_fst_add (R := R ⊔ _ ⊔ _), add_sub_cancel_left, comap_inr_sup]
  simpa [this] using congr($z.rk_eq - $((z.map .fst).rk_eq))

theorem of_spanning {A : ∀ i, (𝒴.Y i).Pt → (K i).Sub Unit} (h : Spanning 𝒴.Y A)
    (near : ∀ i, HodgeMetricFramesVote.Approx (𝒴.Y i) {(𝒴.Y i).gauss.mean, (𝒴.Y i).gauss.mean.map ((μ.T i).move (μ.x i))} (A i)) : μ.Spans fun y => V.lim fun i => A i (L.pt y i) := fun ε p => by
  obtain ⟨w, s, h⟩ := h.exists_tight (half_pos p)
  have eff := Filling.Divisor.std_nonneg (n := n) (abs_nonneg w)
  have mem : ∀ᶠ i in 𝒰, s i ∈ (𝒴.Y i).forms (std n |w|) := .of_forall fun i =>
    (𝒴.Y i).forms_mono (by simpa using Filling.Divisor.std_nonneg (n := n) (sub_nonneg.2 (le_abs_self w))) (h i).1.mem
  have up : Above 0 s := .of_forall fun i => by simpa using (h i).1.vanishes.ae
  have mild : Mild s := ⟨fun i => ⟨_, (h i).1.mem⟩, ⟨_, std_mem _, eff, mem⟩, _, up⟩
  refine ⟨_, _, _, .of_mem (μ.limit_mem L mild).choose_spec, ?_⟩
  rintro _ (rfl | rfl)
  · exact (up.conv L).dist_le (.of_forall fun i => (h i).2.trans (half_le_self p.le))
  simp only [pt, Equiv.apply_symm_apply]
  refine (μ.conv L mild).dist_le (A := fun i => A i ∘ (μ.T i).move (μ.x i)) ((((μ.tendsto (std_mem _) eff mem up).2 1 zero_le_one).eventually_const_le (neg_neg_of_pos (half_pos p))).mono fun i l => ?_)
  have a := (HodgeMetricFramesVote.Approx.val (h i).1.mem).mean_excess_move (μ.T i) (by simp) (near i) (u := μ.x i) (by simp)
  have b := (near i).mean_excess_move (μ.T i) (by simp) (.val (h i).1.mem) (u := μ.x i) (by simp)
  have c := (μ.T i).rank_move (h i).1.mem (μ.x i)
  have d := (h i).2
  simp [slack, dist_eq_excess_add_excess, Motion.map, Frames.List.rank, Frames.List.length] at a b c d l ⊢
  linarith

end Spans
end Motion
end SteinbergForms.Canonical.Folding.Based
