import Gln.GaussianModel.MaassForms.Variety.Hull.Basic
import Gln.GaussianModel.MaassForms.Variety.Order.Covering
import Gln.GaussianModel.MaassForms.Variety.Order.LargeNumbers

namespace Maass.Varieties.Order
open GaussianFoundations GaussianFoundations.Galois Filter Topology Finsupp
open scoped Classical
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X Y : ∀ n, Sys (Ω n)} {ξ η : (∀ n, Sys (Ω n)) →₀ ℝ} {α : Type}

theorem le_of_mixtures [Fintype α] {X : α → ∀ n, Sys (Ω n)} {p q : α → ℝ} (hp : IsLaw p) (hq : IsLaw q) (x : ∀ j, 𝓕.Over (X j))
    (h : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∀ M : Sys (Ω n), M.Over (𝓕.const n) ⊤ → ∀ Λ, 0 ≤ Λ →
      ∑ j, q j * (X j n * M).hull (𝓕.const n) Λ ≤ ∑ j, p j * (X j n * M).hull (𝓕.const n) Λ + ε * Λ)
    {a : ℕ} (a0 : 0 < a) : IsCoveredByLineBundle 𝓕 (∏ j, X j ^ ⌊a * q j - 1⌋₊) (∏ j, X j ^ ⌈a * p j + 1⌉₊) := fun ε e => by
  filter_upwards [eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat (2 * Fintype.card α * a : ℝ)).eventually_le_const (half_pos e)] with m m0 small
  refine .of_covers ?_ (by positivity)
  filter_upwards [h (ε / 2 / (a * m)) (by positivity), eventually_all.2 x] with n h x M o Λ l
  have ov (v : α → ℕ) : (∏ j, X j n ^ v j).Over (𝓕.const n) ⊤ := .prod fun j _ => (x j).top.pow _
  have add (v w : α → ℕ) : (∏ j, X j n ^ (v + w) j) * M = (∏ j, X j n ^ w j) * ((∏ j, X j n ^ v j) * M) := by
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]; ac_rfl
  have one (b) : ∏ j, X j n ^ (Pi.single b 1 : α → ℕ) j = X b n := by simp [Pi.single_apply]
  have m0' : (0 : ℝ) < m := mod_cast m0
  have := large_numbers (g := fun v => ((∏ j, X j n ^ v j) * M).hull (𝓕.const n) Λ) hp hq (Λ := Λ) (η := ε / 2 / (a * m) * Λ)
    (fun v w le => by
      obtain ⟨w, rfl⟩ := exists_add_of_le le
      simp only [add, mul_comm (∏ j, X j n ^ w j)]
      exact Sys.hull_le_mul (𝓕.term n).rich ((ov v).mul o).source (ov w) l)
    (fun v => ⟨Sys.hull_nonneg l, ((ov v).mul o).hull_le l⟩)
    (fun v => by simpa only [draw, add, one] using h _ ((ov v).mul o) Λ l) (a * m)
    (e := fun j => ⌈a * p j + 1⌉₊ * m) (e' := fun j => ⌊a * q j - 1⌋₊ * m) m0'
    (fun j => by push_cast; nlinarith [Nat.le_ceil (a * p j + 1)])
    (fun j => (le_total (a * q j - 1) 0).imp (fun h => by simp only [Nat.floor_of_nonpos h, zero_mul]) fun h => by
      simp only [Nat.cast_mul]; nlinarith [Nat.floor_le h])
  simp only [Pi.pow_apply, Finset.prod_apply, ← Finset.prod_pow, ← pow_mul]
  refine this.trans ?_
  rw [add_assoc]
  gcongr _ + ?_
  calc _ = (ε / 2 + 2 * Fintype.card α * a / m) * Λ := by push_cast; field_simp
    _ ≤ _ := by gcongr; linarith

variable (𝓕)

def real (X : ∀ n, Sys (Ω n)) : ∀ n, Sys (Ω n) := if 𝓕.Rational X then X else 1

def size (ξ : (∀ n, Sys (Ω n)) →₀ ℝ) : ℝ := ξ.sum fun X c => |c| * ∑ i, 𝓕.deg (real 𝓕 X) i

def prodOf (p : (∀ n, Sys (Ω n)) →₀ ℕ) : ∀ n, Sys (Ω n) := p.prod fun X m => real 𝓕 X ^ m

def Exact (ξ : (∀ n, Sys (Ω n)) →₀ ℝ) : Prop := ∃ p q, IsCoveredByLineBundle 𝓕 (prodOf 𝓕 q) (prodOf 𝓕 p) ∧ ∀ X, ξ X = p X - q X

def Good (ξ : (∀ n, Sys (Ω n)) →₀ ℝ) : Prop := ∀ ε > 0, ∀ᶠ t : ℝ in atTop, ∃ η, Exact 𝓕 η ∧ size 𝓕 (t • ξ - η) ≤ ε * t

theorem rational_real (X) : 𝓕.Rational (real 𝓕 X) := by unfold real; split <;> simp [*]

theorem weight_nonneg (X) : 0 ≤ ∑ i, 𝓕.deg (real 𝓕 X) i := Finset.sum_nonneg fun _ _ => deg_nonneg ..

theorem size_nonneg (ξ) : 0 ≤ size 𝓕 ξ := Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (weight_nonneg ..)

theorem size_eq {s} (h : ξ.support ⊆ s) : size 𝓕 ξ = ∑ X ∈ s, |ξ X| * ∑ i, 𝓕.deg (real 𝓕 X) i := sum_of_support_subset _ h _ (by simp)

theorem size_add (ξ η) : size 𝓕 (ξ + η) ≤ size 𝓕 ξ + size 𝓕 η := by
  rw [size_eq 𝓕 support_add, size_eq 𝓕 (Finset.subset_union_left (s₂ := η.support)), size_eq 𝓕 (Finset.subset_union_right (s₁ := ξ.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun X _ => (mul_le_mul_of_nonneg_right (abs_add_le ..) (weight_nonneg ..)).trans (add_mul ..).le

theorem size_smul (t : ℝ) (ξ) : size 𝓕 (t • ξ) = |t| * size 𝓕 ξ := by
  rw [size_eq 𝓕 support_smul, size_eq 𝓕 subset_rfl, Finset.mul_sum]; simp [mul_assoc]

theorem prodOf_spec (p) : 𝓕.Rational (prodOf 𝓕 p) ∧ ∀ i, 𝓕.deg (prodOf 𝓕 p) i = ∑ X ∈ p.support, p X * 𝓕.deg (real 𝓕 X) i := by
  unfold prodOf Finsupp.prod
  induction p.support using Finset.cons_induction with
  | empty => simp
  | cons X s _ h =>
    have r := rational_real 𝓕 X
    simp only [Finset.prod_cons, Finset.sum_cons]
    exact ⟨(r.pow _).mul h.1, fun i => by rw [deg_mul (r.pow _) h.1, deg_pow r, h.2]⟩

theorem prodOf_add (p q) : prodOf 𝓕 (p + q) = prodOf 𝓕 p * prodOf 𝓕 q := prod_add_index' (by simp) fun _ => pow_add _

variable {𝓕}

theorem prodOf_single (x : 𝓕.Rational X) (m : ℕ) : prodOf 𝓕 (single X m) = X ^ m := by simp [prodOf, real, x]

theorem Exact.zero : Exact 𝓕 0 := ⟨0, 0, .refl (prodOf_spec 𝓕 0).1.over, by simp⟩

theorem Exact.add : Exact 𝓕 ξ → Exact 𝓕 η → Exact 𝓕 (ξ + η) := fun ⟨p, q, l, e⟩ ⟨p', q', l', e'⟩ =>
  ⟨p + p', q + q', by simpa only [prodOf_add] using (l.mul_right (prodOf_spec 𝓕 q').1.over).trans (l'.mul_left (prodOf_spec 𝓕 p).1.over),
    fun X => by simp [e, e']; ring⟩

theorem IsCoveredByLineBundle.exact [Fintype α] {X : α → ∀ n, Sys (Ω n)} {e e' : α → ℕ} (h : IsCoveredByLineBundle 𝓕 (∏ j, X j ^ e' j) (∏ j, X j ^ e j)) (x : ∀ j, 𝓕.Rational (X j)) :
    Exact 𝓕 (∑ j, (e j - e' j : ℝ) • single (X j) 1) := by
  have (e : α → ℕ) (s : Finset α) : prodOf 𝓕 (∑ j ∈ s, single (X j) (e j)) = ∏ j ∈ s, X j ^ e j := by
    induction s using Finset.cons_induction with
    | empty => simp [prodOf]
    | cons j s _ h => rw [Finset.sum_cons, prodOf_add, h, prodOf_single (x j), Finset.prod_cons]
  refine ⟨∑ j, single (X j) (e j), ∑ j, single (X j) (e' j), by rwa [this, this], fun Y => ?_⟩
  simp only [finsetSum_apply, Nat.cast_sum, ← Finset.sum_sub_distrib, smul_single_one, single_apply]
  exact Finset.sum_congr rfl fun _ _ => by split <;> simp

theorem Exact.good (h : Exact 𝓕 ξ) : Good 𝓕 ξ := fun ε e => by
  have (m : ℕ) : Exact 𝓕 ((m : ℝ) • ξ) := by
    induction m with
    | zero => simpa using .zero
    | succ m e => simpa [add_smul] using e.add h
  filter_upwards [eventually_ge_atTop 0, (tendsto_id.const_mul_atTop e).eventually_ge_atTop (size 𝓕 ξ)] with t t0 l
  refine ⟨_, this ⌊t⌋₊, le_trans ?_ l⟩
  rw [← sub_smul, size_smul]
  exact mul_le_of_le_one_left (size_nonneg ..) (abs_le.2 ⟨by linarith [Nat.floor_le t0], by linarith [Nat.lt_floor_add_one t]⟩)

theorem Good.add (h : Good 𝓕 ξ) (k : Good 𝓕 η) : Good 𝓕 (ξ + η) := fun ε e => by
  filter_upwards [h _ (half_pos e), k _ (half_pos e)] with t ⟨a, x, l⟩ ⟨b, y, m⟩
  refine ⟨_, x.add y, ?_⟩
  rw [smul_add, add_sub_add_comm]
  exact (size_add ..).trans (by linarith)

theorem Good.smul (h : Good 𝓕 ξ) {c : ℝ} (c0 : 0 ≤ c) : Good 𝓕 (c • ξ) := by
  obtain rfl | c0 := c0.eq_or_lt
  · simpa using Exact.zero.good
  intro ε e
  filter_upwards [(tendsto_id.atTop_mul_const c0).eventually (h (ε / c) (by positivity))] with t ⟨a, x, l⟩
  exact ⟨a, x, by rw [smul_smul]; exact l.trans_eq (by dsimp; field_simp)⟩

theorem Good.closed (C : ℝ) (h : ∀ m : ℕ, ∃ η, Good 𝓕 η ∧ size 𝓕 (ξ - η) ≤ C / (m + 1)) : Good 𝓕 ξ := fun ε e => by
  obtain ⟨m, lt⟩ := (((tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)).eventually_le_const (half_pos e)).exists
  obtain ⟨η, g, l⟩ := h m
  filter_upwards [g _ (half_pos e), eventually_ge_atTop 0] with t ⟨a, x, k⟩ t0
  have := size_add 𝓕 (t • (ξ - η)) (t • η - a)
  rw [size_smul, abs_of_nonneg t0, smul_sub, sub_add_sub_cancel] at this
  exact ⟨a, x, by simp at lt; nlinarith⟩

theorem good_of_positivePartCoversNegativePart [Fintype α] {X : α → ∀ n, Sys (Ω n)} {c : α → ℝ} (x : ∀ j, 𝓕.Rational (X j)) (h : 𝓕.PositivePartCoversNegativePart .univ c X) :
    Good 𝓕 (∑ j, c j • single (X j) 1) := by
  cases isEmpty_or_nonempty α
  · simpa using Exact.zero.good
  obtain ⟨C, hC⟩ : ∃ C, ∑ j, (|c j| + 1) = C := ⟨_, rfl⟩
  have C0 : 0 < C := hC ▸ Finset.sum_pos (fun _ _ => by positivity) Finset.univ_nonempty
  have hq : IsLaw (fun j => (|c j| + 1) / C) := ⟨fun _ => by positivity, by rw [← Finset.sum_div, hC, div_self C0.ne']⟩
  have hp : IsLaw (fun j => (|c j| + 1 + c j) / C) := ⟨fun j => div_nonneg (by linarith [neg_abs_le (c j)]) C0.le,
    by rw [← Finset.sum_div, Finset.sum_add_distrib, hC, h.1, add_zero, div_self C0.ne']⟩
  obtain ⟨p, q, hp, hq, e⟩ : ∃ p q, IsLaw p ∧ IsLaw q ∧ ∀ j, c j = C * (p j - q j) := ⟨_, _, hp, hq, fun j => by field_simp; ring⟩
  refine .closed (∑ j, 4 * C * size 𝓕 (single (X j) 1)) fun m => ⟨_, ((le_of_mixtures hp hq (fun j => (x j).over) (fun ε e0 => ?_) m.succ_pos).exact x).good.smul
    (c := C / (m + 1)) (by positivity), ?_⟩
  · filter_upwards [h.2 (C * ε) (by positivity)] with n h M o Λ l
    have := h M o Λ l
    simp only [e, mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib] at this
    nlinarith
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine (Finset.le_sum_of_subadditive _ (by simp [size]) (size_add 𝓕) ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [smul_smul, ← sub_smul, size_smul, mul_div_right_comm _ (size ..), Nat.cast_succ]
  refine mul_le_mul_of_nonneg_right ?_ (size_nonneg ..)
  have a := mul_nonneg (by positivity : (0 : ℝ) ≤ m + 1) (hp.1 j)
  have b := mul_nonneg (by positivity : (0 : ℝ) ≤ m + 1) (hq.1 j)
  rw [show c j = C / (m + 1) * ((m + 1) * p j - (m + 1) * q j) by rw [e]; field_simp, ← mul_sub, abs_mul, abs_of_pos (by positivity), mul_div_assoc, mul_comm 4]
  gcongr
  generalize (m + 1 : ℝ) * p j = u, (m + 1 : ℝ) * q j = v at a b
  have : (⌊v - 1⌋₊ : ℝ) ≤ v := (Nat.cast_le.2 (Nat.floor_mono (by linarith))).trans (Nat.floor_le b)
  exact abs_le.2 ⟨by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ u + 1), Nat.lt_floor_add_one (v - 1)], by linarith [Nat.le_ceil (u + 1)]⟩

theorem good_of_eff (h : 𝓕.Eff ξ) : Good 𝓕 ξ := by
  have null {ξ} (z : size 𝓕 ξ = 0) : Good 𝓕 ξ := .closed 0 fun _ => ⟨0, Exact.zero.good, by simp [z]⟩
  induction h with
  | zero => exact Exact.zero.good
  | add _ _ a b => exact a.add b
  | smul t _ a => exact a.smul t
  | limit ρ _ a =>
    refine .closed (size 𝓕 ρ) fun m => ⟨_, a m, ?_⟩
    rw [sub_add_cancel_left, ← neg_smul, size_smul, abs_neg, abs_of_pos (by positivity), inv_mul_eq_div]
  | junk t n => exact null (by simp [size, real, n])
  | null t r z => exact null (by simp [size, real, r, z])
  | @mul X Y t x y =>
    have r (j) : 𝓕.Rational (![X * Y, X, Y] j) := by fin_cases j; exacts [x.mul y, x, y]
    have a := (IsCoveredByLineBundle.exact (e := ![1, 0, 0]) (e' := ![0, 1, 1]) (by simpa [Fin.prod_univ_three] using IsCoveredByLineBundle.refl (x.mul y).over) r).good
    have b := (IsCoveredByLineBundle.exact (e' := ![1, 0, 0]) (e := ![0, 1, 1]) (by simpa [Fin.prod_univ_three] using IsCoveredByLineBundle.refl (x.mul y).over) r).good
    convert (a.smul (c := |t| + t) (by linarith [neg_abs_le t])).add (b.smul (abs_nonneg t)) using 1
    simp only [Fin.sum_univ_three, Matrix.cons_val]
    module
  | @covers α s c X x h =>
    rw [← s.sum_coe_sort]
    exact good_of_positivePartCoversNegativePart (fun j : s => x j j.2) ⟨(s.sum_coe_sort c).trans h.1, fun ε e => (h.2 ε e).mono fun n h M m Λ l => (h M m Λ l).trans (s.sum_coe_sort _).ge⟩

theorem le_of_cls_le (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (h : 𝓕.cls X ≤ 𝓕.cls Y) : IsCoveredByLineBundle 𝓕 X Y := .closed x y.over fun ε e => by
  obtain ⟨a, ⟨η, ⟨p, q, l, eq⟩, s⟩, a0⟩ :=
    ((tendsto_natCast_atTop_atTop.eventually (good_of_eff (𝓕.clsOf_le_iff.1 h) ε e)).and (eventually_gt_atTop 0)).exists
  obtain ⟨ρ, s, eq⟩ : ∃ ρ, size 𝓕 ρ ≤ ε * a ∧ ∀ Z, ρ Z = (single Y a + q) Z - (single X a + p) Z := ⟨_, s, fun Z => by simp [eq, single_apply, mul_sub]; ring⟩
  generalize hP : single X a + p = P, hQ : single Y a + q = Q at eq
  refine ⟨a, prodOf 𝓕 (P - Q), prodOf 𝓕 q, a0, (prodOf_spec ..).1, (prodOf_spec ..).1, fun i => le_trans ?_ s, ?_⟩
  · rw [(prodOf_spec ..).2, size_eq 𝓕 (Finset.subset_union_right (s₁ := (P - Q).support))]
    refine le_trans (Finset.sum_le_sum fun Z _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => mul_nonneg (abs_nonneg _) (weight_nonneg ..))
    refine mul_le_mul ?_ (Finset.single_le_sum (f := 𝓕.deg (real 𝓕 Z)) (fun _ _ => deg_nonneg ..) (Finset.mem_univ i)) (deg_nonneg ..) (abs_nonneg _)
    rw [eq, tsub_apply]
    obtain o | o := le_total (P Z) (Q Z)
    · simp [Nat.sub_eq_zero_of_le o]
    · rw [Nat.cast_sub o, abs_sub_comm]; exact le_abs_self _
  have e : prodOf 𝓕 P * prodOf 𝓕 (Q - P) = prodOf 𝓕 Q * prodOf 𝓕 (P - Q) := by
    rw [← prodOf_add, ← prodOf_add]; congr 1; ext; simp; omega
  have k := IsCoveredByLineBundle.le_mul (prodOf_spec 𝓕 P).1.over (prodOf_spec 𝓕 (Q - P)).1.over
  rw [e] at k
  generalize prodOf 𝓕 (P - Q) = Z at k
  rw [← hP, ← hQ, prodOf_add, prodOf_add, prodOf_single x, prodOf_single y, mul_right_comm] at k
  exact (l.mul_left (x.over.pow a)).trans k

end
end Maass.Varieties.Order
