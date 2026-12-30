import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.SpannedFamilies
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.DivisorForms
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.UltraproductSections

noncomputable section
namespace SteinbergForms.Canonical.Map
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub
open SteinbergRankThree (Bop)
open Filling.Divisor (std deg)
set_option linter.unusedSectionVars false

theorem mean_const {P : Type} (w : Weight P) [w.IsMean] (c : ℝ) : (w fun _ => c) = c := by simp

section
variable {K : Lin} [Tensor K] (a b : K.Map Unit Unit)

theorem range_mul : (a * b).range = a.image b.range := Lin.Map.image_comp ..

theorem rk_mul_le : rk (a * b).range ≤ rk a.range ∧ rk (a * b).range ≤ rk b.range := range_mul a b ▸ ⟨rk_mono (Lin.Map.image_mono _ le_top), Lin.Map.rk_image_le ..⟩

theorem rk_add_le (X) : rk ((a + b).image X) ≤ rk (a.image X) + rk (b.image X) := le_trans (rk_mono (Lin.Map.image_le_iff.2 fun x m =>
  Lin.Map.mem_preimage.2 (mem_sup.2 ⟨a x, Lin.Map.mem_image.2 ⟨x, m, rfl⟩, b x, Lin.Map.mem_image.2 ⟨x, m, rfl⟩, by simp⟩))) (rk_sup_le ..)

variable {a b} in
theorem commute_of_on [Complete K] {S T} (p : On S a.graph) (q : On T b.graph) (d : Disjoint S T) : Commute a b := Lin.Map.ext fun z => funext fun i => by
  have e (x) : Reduction.ValuationRanks.Valuations.diag Unit b x = b x := Reduction.ValuationRanks.Valuations.diag_apply ..
  simpa [e] using congr($(diag_comm (On.indep p q d)) z i)

theorem le_rk_mul : rk a.range + rk b.range ≤ rk (a * b).range + 1 := by
  have := Lifting.rk_image_add a ⊤
  simp only [top_inf_eq, rk_top, Nat.card_unique, Nat.cast_one] at this
  rw [range_mul]; linarith [Lifting.rk_image_add a b.range, rk_mono (inf_le_right (a := b.range) (b := a.ker))]
end

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {J : Type} (l : Filter J) {K : J → Lin} [∀ j, Tensor (K j)] [∀ j, ValuedField (K j)] (Y : ∀ j, Fibre n (K j))

abbrev Ops := ∀ j, (Y j).Pt → (K j).Map Unit Unit
abbrev BoundedOperatorFamily := ∀ j, (Y j).Pt → Bop (K j)

variable {Y} in
def size (x : Ops Y) (j : J) : ℝ := (Y j).gauss.mean fun y => rk (x j y).range

variable {Y} in
theorem size_mem (x : Ops Y) (j) : size x j ∈ Set.Icc 0 1 := ⟨Weight.nonneg _ fun _ => rk_nonneg _, Weight.le_const _ fun _ => rk_le_one _⟩

variable {Y} in
theorem size_add (x y : Ops Y) (j) : size (x + y) j ≤ size x j + size y j := (Weight.mono _ fun _ => rk_add_le ..).trans (Weight.map_add ..).le

def nulls : TwoSidedIdeal (Ops Y) := .mk' {x | Tendsto (size x) l (𝓝 0)} (tendsto_const_nhds.congr (by simp [size, Lin.Map.range]))
  (fun a b => squeeze_zero (size_mem _ · |>.1) (size_add _ _) (by simpa using a.add b))
  (fun {x} => squeeze_zero (size_mem _ · |>.1) fun j => Weight.mono _ fun y => by simpa using (rk_mul_le (-1) (x j y)).2)
  (squeeze_zero (size_mem _ · |>.1) fun _ => Weight.mono _ fun _ => (rk_mul_le ..).2) (squeeze_zero (size_mem _ · |>.1) fun _ => Weight.mono _ fun _ => (rk_mul_le ..).1)

def Germs := (nulls l Y).ringCon.Quotient deriving Ring

variable {Y}

def germ : Ops Y →+* Germs l Y := RingCon.mk' _

def vals : BoundedOperatorFamily Y →+* Ops Y := RingHom.pi fun j => (Bop.val.compLeft _).comp (Pi.evalRingHom _ j)

def form : BoundedOperatorFamily Y →+* Germs l Y := (germ l).comp vals

variable {l} {f g : Ops Y} {x y : Germs l Y} {a u : BoundedOperatorFamily Y} {D E : J → Filling.Divisor n} {S : Set Site}

theorem germ_surjective : Function.Surjective (germ (Y := Y) l) := RingCon.mk'_surjective _

theorem germ_eq : germ l f = germ l g ↔ Tendsto (size (f - g)) l (𝓝 0) := (RingCon.eq _).trans ((TwoSidedIdeal.rel_iff ..).trans (TwoSidedIdeal.mem_mk' ..))

theorem germ_eq_zero : germ l f = 0 ↔ Tendsto (size f) l (𝓝 0) := by simpa using germ_eq (l := l) (f := f) (g := 0)

theorem form_congr (h : ∀ᶠ j in l, a j =ᶠ[(Y j).large] u j) : form l a = form l u := sub_eq_zero.1 <| (map_sub ..).symm.trans <| germ_eq_zero.2 <|
  tendsto_const_nhds.congr' <| h.mono fun j e => .symm (((Y j).gauss.rank_congr (eventuallyEq_iff_sub.1 e)).trans (by simp [Frames.List.rank]))

def Germs.IsGermOnSites (S : Set Site) (x : Germs l Y) : Prop := ∃ f, germ l f = x ∧ ∀ j y, GaussianFoundations.On S (f j y).graph

theorem Germs.IsGermOnSites.commute {T} : x.IsGermOnSites S → y.IsGermOnSites T → Disjoint S T → Commute x y := by
  rintro ⟨f, rfl, a⟩ ⟨g, rfl, b⟩ d
  exact Commute.map (funext₂ fun j y => commute_of_on (a j y) (b j y) d) _

theorem on_form (o : ∀ j y, (a j y).On S) : (form l a).IsGermOnSites S := ⟨_, rfl, o⟩

def Germs.Full (x : Germs l Y) : Prop := ∃ f, germ l f = x ∧ Tendsto (size f) l (𝓝 1)

theorem tendsto_one {g : J → ℝ} (t : Tendsto g l (𝓝 1)) (h : ∀ j, g j ≤ size f j) : Tendsto (size f) l (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le t tendsto_const_nhds h (size_mem _ · |>.2)

theorem Germs.Full.tendsto : (germ l f).Full → Tendsto (size f) l (𝓝 1) := fun ⟨g, e, t⟩ =>
  tendsto_one (by simpa using t.sub (germ_eq.1 e)) fun j => by simpa using size_add f (g - f) j

theorem Germs.Full.mul : x.Full → y.Full → (x * y).Full := by
  rintro ⟨f, rfl, a⟩ ⟨g, rfl, b⟩
  refine ⟨_, map_mul .., tendsto_one (by simpa using (a.add b).sub_const 1) fun j => ?_⟩
  simpa [size] using (Y j).gauss.mean.mono fun y => le_rk_mul (f j y) (g j y)

variable (l) in
def Poles (D : J → Filling.Divisor n) (a : BoundedOperatorFamily Y) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ j in l, a j ∈ (Y j).forms (D j + ε • std n 1)

theorem Poles.of_mem (h : ∀ᶠ j in l, a j ∈ (Y j).forms (D j)) : Poles l D a := fun _ p =>
  h.mono fun j => ((Y j).forms_mono (le_add_of_nonneg_right (smul_nonneg p.le (Filling.Divisor.std_nonneg zero_le_one))) ·)

theorem Poles.mul (h : Poles l D a) (k : Poles l E u) : Poles l (D + E) (a * u) := fun _ p =>
  ((h _ (half_pos p)).and (k _ (half_pos p))).mono fun j m => (Y j).mul_mem' m.1 m.2 (by rw [Pi.add_apply]; module)

def Germs.IsForm (D : J → Filling.Divisor n) (x : Germs l Y) : Prop := ∃ u a, Poles l 0 u ∧ (form l u).Full ∧ Poles l D a ∧ x * form l u = form l a

theorem full_one : (1 : Germs l Y).Full := ⟨1, map_one _, tendsto_const_nhds.congr (by simp [size, Lin.Map.range])⟩

theorem Poles.isForm (h : Poles l D a) : (form l a).IsForm D := ⟨1, a, .of_mem (.of_forall fun j => (Y j).one_mem le_rfl), by simpa using full_one, h, by simp⟩

variable [Unbounded l]

theorem exists_slow {A : J → Type*} [∀ j, Nonempty (A j)] {p : ℝ → ∀ j, A j → Prop} (h : ∀ ε > 0, ∀ᶠ j in l, ∃ a, ∀ δ ≥ ε, p δ j a) : ∃ a : ∀ j, A j, ∀ ε > 0, ∀ᶠ j in l, p ε j (a j) := by
  obtain ⟨a, k⟩ := exists_diagonal (l := l) (p := fun (k : ℕ) j a => ∀ δ ≥ 1 / (k + 1 : ℝ), p δ j a) fun s => (h _ (Nat.one_div_pos_of_nat (n := s.sup id))).mono fun _ =>
    .imp fun _ h _ m δ l => h δ ((Nat.one_div_le_one_div (Finset.le_sup (f := id) m)).trans l)
  exact ⟨a, fun _ p => let ⟨m, l⟩ := exists_nat_one_div_lt p; (k m).mono fun _ h => h _ l.le⟩

theorem full_of_rank (h : ∀ ε > 0, ∀ᶠ j in l, 1 - ε ≤ (Y j).gauss.rank (u j)) : (form l u).Full := ⟨_, rfl, tendsto_order.2
  ⟨fun r k => (h _ (half_pos (sub_pos.2 k))).mono fun _ => lt_of_lt_of_le (by linarith), fun _ k => .of_forall fun _ => (size_mem ..).2.trans_lt k⟩⟩

theorem isForm_of (h : ∀ ε > 0, ∀ᶠ j in l, ∃ N, (∀ k, deg N k < ε) ∧ ∃ u ∈ (Y j).forms N, ∃ a ∈ (Y j).forms (D j + N), 1 - ε ≤ (Y j).gauss.rank u ∧
    ((Y j).gauss.mean fun y => rk (f j y * Bop.val (u y) - Bop.val (a y)).range) ≤ ε) : (germ l f).IsForm D := by
  obtain ⟨c, k⟩ := exists_slow (l := l) (p := fun ε j (c : _ × _) => (Y j).Narrow ε c.1 ∧ c.2 ∈ (Y j).forms (D j + ε • std n 1) ∧
      ((Y j).gauss.mean fun y => rk (f j y * Bop.val (c.1 y) - Bop.val (c.2 y)).range) ≤ ε) fun ε p => (h ε p).mono fun j ⟨N, lt, u, mu, a, ma, big, near⟩ => by
    obtain ⟨c, mc, -, full⟩ := (Y j).gauss.exists_full (D := ε • std n 1 - N) (fun k => by simpa using lt k) Set.countable_empty
    replace full := (full 1 zero_le_one).trans ((Y j).gauss.length_le (by linarith) c)
    refine ⟨(u * c, a * c), fun δ le => ⟨⟨(Y j).forms_mono (Filling.Divisor.smul_std_le le) ((Y j).mul_mem' mu mc.mem), ?_⟩,
      (Y j).forms_mono (add_le_add le_rfl (Filling.Divisor.smul_std_le le)) ((Y j).mul_mem' ma mc.mem), le_trans (Weight.mono _ fun y => ?_) (near.trans le)⟩⟩
    · have := (Y j).gauss.mean.mono fun y => le_rk_mul (Bop.val (u y)) (Bop.val (c y))
      simp only [Frames.List.rank, Bop.rank, Pi.mul_apply, map_mul, Weight.map_add, mean_const] at *; linarith
    · simpa only [Pi.mul_apply, map_mul, sub_mul, mul_assoc] using (rk_mul_le (f j y * Bop.val (u y) - Bop.val (a y)) (Bop.val (c y))).1
  exact ⟨(c · |>.1), (c · |>.2), fun ε p => (k ε p).mono fun _ h => by simpa using h.1.mem, full_of_rank fun ε p => (k ε p).mono fun _ h => h.1.rank,
    fun ε p => (k ε p).mono fun _ h => h.2.1, (map_mul ..).symm.trans (germ_eq.2 (Twigs.tendsto_zero (size_mem _ · |>.1) fun ε p => (k ε p).mono fun _ h => h.2.2))⟩

theorem Germs.IsForm.eventually {ε} (p : 0 < ε) : (germ l f).IsForm D → ∀ᶠ j in l, ∃ u, (Y j).Narrow ε u ∧ ∃ a ∈ (Y j).forms (D j + ε • std n 1),
    ((Y j).gauss.mean fun y => rk (f j y * Bop.val (u y) - Bop.val (a y)).range) ≤ ε := fun ⟨u, a, mu, full, ma, e⟩ => by
  filter_upwards [mu ε p, ma ε p, full.tendsto.eventually_const_le (sub_lt_self _ p), (germ_eq.1 ((map_mul ..).trans e)).eventually_le_const p] with j x y r k
  exact ⟨u j, ⟨by simpa using x, r⟩, a j, y, k⟩

theorem Poles.ore {w} (h : Poles l D a) (e : ∀ j, deg (D j) = w) (k : Poles l 0 u) (full : (form l u).Full) :
    ∃ c b, Poles l 0 c ∧ (form l c).Full ∧ Poles l D b ∧ form l a * form l c = form l u * form l b := by
  obtain ⟨c, k⟩ := exists_slow (l := l) (p := fun ε j (c : _ × _) => (Y j).Narrow ε c.1 ∧ c.2 ∈ (Y j).forms (D j + ε • std n 1) ∧ a j * c.1 =ᶠ[(Y j).large] u j * c.2) fun ε p => by
    have pv := ((Filling.Divisor.ample_std (n := n)).smul p).volume_pos
    let B := std n w + ε • std n 1
    obtain ⟨δ, q, small⟩ := (((Filling.Divisor.continuous_volume (std n 1) B).sub ((continuous_sub_left 1).const_mul B.volume)).continuousAt.eventually_lt (x₀ := 0)
      (continuousAt_const (y := (ε • std n 1).volume * ε)) (by simpa using mul_pos pv p)).exists_gt
    filter_upwards [h δ q, k δ q, full.tendsto.eventually_const_le (sub_lt_self _ q)] with j x y (r : _ ≤ (Y j).gauss.rank (u j))
    obtain ⟨c, mc, b, mb, eq, big⟩ := (Y j).exists_ore x y (ε • std n 1)
    rw [show D j + δ • std n 1 + ε • std n 1 - ((0 : J → _) j + δ • std n 1) = D j + ε • std n 1 by rw [Pi.zero_apply]; abel] at mb big
    rw [Filling.Divisor.volume_congr (D := D j + _ + _) (E := δ • std n 1 + B) (by simp only [B, map_add, e, Filling.Divisor.deg_std]; abel),
      Filling.Divisor.volume_congr (D := D j + _) (E := B) (by simp [B, e])] at big
    exact ⟨(c, b), fun η le => ⟨⟨(Y j).forms_mono (Filling.Divisor.smul_std_le le) mc, by dsimp at small ⊢; nlinarith [B.volume_nonneg]⟩,
      (Y j).forms_mono (add_le_add le_rfl (Filling.Divisor.smul_std_le le)) mb, eq⟩⟩
  exact ⟨(c · |>.1), (c · |>.2), fun ε p => (k ε p).mono fun _ h => by simpa using h.1.mem, full_of_rank fun ε p => (k ε p).mono fun _ h => h.1.rank,
    fun ε p => (k ε p).mono fun _ h => h.2.1, by simp only [← map_mul]; exact form_congr ((k 1 one_pos).mono fun _ h => h.2.2)⟩

namespace Germs.IsForm

theorem mul {w} (e : ∀ j, deg (E j) = w) : x.IsForm D → y.IsForm E → (x * y).IsForm (D + E) := fun ⟨u, a, mu, fu, ma, p⟩ ⟨v, _, mv, fv, mb, q⟩ =>
  let ⟨c, d, mc, fc, md, r⟩ := mb.ore e mu fu
  ⟨v * c, a * d, by simpa using mv.mul mc, by simpa using fv.mul fc, ma.mul md, by rw [map_mul, mul_assoc, ← mul_assoc y, q, r, ← mul_assoc, p, map_mul]⟩

theorem exists_common {ι : Type} {x : ι → Germs l Y} (h : ∀ i, (x i).IsForm D) (s : Finset ι) :
    ∃ u, Poles l 0 u ∧ (form l u).Full ∧ ∀ i ∈ s, ∃ a, Poles l D a ∧ x i * form l u = form l a := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, .of_mem (.of_forall fun j => (Y j).one_mem le_rfl), by simpa using full_one⟩
  | cons i s _ ih =>
    obtain ⟨u, mu, fu, k⟩ := ih
    obtain ⟨c, a, mc, fc, ma, e⟩ := (h i).mul (w := 0) (by simp) mu.isForm
    refine ⟨u * c, by simpa using mu.mul mc, by simpa using fu.mul fc, (Finset.forall_mem_cons ..).2 ⟨⟨a, by simpa using ma, by simp [← e, mul_assoc]⟩, fun i m => ?_⟩⟩
    obtain ⟨b, mb, e⟩ := k i m
    exact ⟨b * c, by simpa using mb.mul mc, by simp [← e, mul_assoc]⟩

theorem sum {ι : Type} [Fintype ι] {x : ι → Germs l Y} (h : ∀ i, (x i).IsForm D) : (∑ i, x i).IsForm D := by
  obtain ⟨u, mu, fu, k⟩ := exists_common h .univ
  choose a ma e using fun i => k i (by simp)
  exact ⟨u, ∑ i, a i, mu, fu, fun ε p => (eventually_all.2 (ma · ε p)).mono fun j m => by simpa using sum_mem fun i _ => m i, by simp [Finset.sum_mul, e]⟩

theorem closed (h : ∀ δ > (0 : ℝ), ∃ N, (∀ k, deg N k ≤ δ) ∧ ∃ y : Germs l Y, y.Full ∧ y.IsForm (fun _ => N) ∧ (x * y).IsForm (D + fun _ => N)) : x.IsForm D := by
  obtain ⟨f, rfl⟩ := germ_surjective x
  refine isForm_of fun ε p => ?_
  obtain ⟨N, le, y, full, ⟨u, c, mu, fu, mc, e⟩, k⟩ := h (ε / 3) (by positivity)
  obtain ⟨v, a, mv, fv, ma, q⟩ := k.mul (w := 0) (by simp) mu.isForm
  replace full := (full.mul fu).mul fv
  rw [e, ← map_mul] at full
  rw [mul_assoc _ y, e, mul_assoc, ← map_mul] at q
  filter_upwards [mc.mul mv (ε / 3) (by positivity), ma (ε / 3) (by positivity), full.tendsto.eventually_const_le (sub_lt_self _ p),
    (germ_eq.1 ((map_mul ..).trans q)).eventually_le_const p] with j x y r k
  exact ⟨_, fun k => by simp; linarith [le k], _, x, a j, by simpa [add_assoc] using y, r, k⟩

end Germs.IsForm
end SteinbergForms.Canonical.Map
