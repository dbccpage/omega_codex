import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.BoundedSeries
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.AnalyticTests

noncomputable section
namespace SteinbergForms.Length
open Filter Topology GaussianFoundations Maass SteinbergRankThree SteinbergRankThree.Half Finset
open scoped NNReal

variable [SteinbergRankThree.Datum] {𝕜 : Coef} {σ : Scale} {ι α : Type} {r s t η : ℝ}

class Sizes (A : Type) [Ring A] where
  Bd : Coef → ℝ → A → Prop
  mono : ∀ {𝕜 𝕜' r s x}, Bd 𝕜 r x → 𝕜 ≤ 𝕜' → r ≤ s → Bd 𝕜' s x
  zero : ∀ {𝕜 r}, 0 ≤ r → Bd 𝕜 r 0
  neg : ∀ {𝕜 r x}, Bd 𝕜 r x → Bd 𝕜 r (-x)
  add : ∀ {𝕜 r x y}, Bd 𝕜 r x → Bd 𝕜 r y → Bd 𝕜 r (x + y)
  mul : ∀ {𝕜 r s x y}, Bd 𝕜 r x → Bd 𝕜 s y → Bd 𝕜 (r * s) (x * y)

export Sizes (Bd)

instance : Sizes Cl := ⟨Below, fun h k => (h.field k).mono, .zero, .neg, .add, .mul⟩

instance : Sizes (MvPowerSeries ι Cl) := ⟨SeriesBound₂, fun h k l d => ((h d).field k).mono l, fun p _ => .zero p, fun h d => (h d).neg, .add, .mul⟩

instance {A : Type} [Ring A] [Sizes A] [Fintype α] [DecidableEq α] : Sizes (Matrix α α A) where
  Bd 𝕜 r M := ∀ u v, Bd 𝕜 r (M u v)
  mono h k l u v := Sizes.mono (h u v) k l
  zero p _ _ := Sizes.zero p
  neg h u v := Sizes.neg (h u v)
  add h k u v := Sizes.add (h u v) (k u v)
  mul h k u v := by rw [Matrix.mul_apply]; exact sum_induction_nonempty _ _ (fun _ _ => Sizes.add) ⟨u, mem_univ u⟩ fun w _ => Sizes.mul (h u w) (k w v)

variable {A B : σ → Type} [∀ i, Ring (A i)] [∀ i, Sizes (A i)] [∀ i, Ring (B i)] [∀ i, Sizes (B i)] {x y : ∀ i, A i}

def Sized (s : ℝ) (x : ∀ i, A i) : Prop := ∃ 𝕜, ∃ c ≥ (0 : ℝ), ∀ᶠ i in σ.𝒰, Bd 𝕜 (c * (ℓ : ℝ) ^ (s * σ.N i)) (x i)

namespace Sized

theorem map {y : ∀ i, B i} (h : Sized s x) (k : ∀ i 𝕜, ∀ r ≥ 0, Bd 𝕜 r (x i) → Bd 𝕜 r (y i)) : Sized s y :=
  let ⟨𝕜, c, p, h⟩ := h
  ⟨𝕜, c, p, h.mono fun i => k i _ _ (by positivity)⟩

theorem congr (h : Sized s x) (e : ∀ i, x i = y i) : Sized s y := funext e ▸ h

theorem zero : Sized s fun i => (0 : A i) := ⟨⊥, 0, le_rfl, .of_forall fun _ => Sizes.zero (by simp)⟩

theorem mono (h : Sized s x) (l : s ≤ t) : Sized t x :=
  let ⟨𝕜, c, p, h⟩ := h
  ⟨𝕜, c, p, h.mono fun i h => Sizes.mono h le_rfl (by have := one_lt_l.le; gcongr)⟩

theorem add (h : Sized s x) (k : Sized s y) : Sized s fun i => x i + y i :=
  let ⟨⟨𝕜, c, p, h⟩, 𝕜', d, _, k⟩ := And.intro h k
  ⟨𝕜 ⊔ 𝕜', c ⊔ d, le_sup_of_le_left p, (h.and k).mono fun i h =>
    Sizes.add (Sizes.mono h.1 le_sup_left (by gcongr; simp)) (Sizes.mono h.2 le_sup_right (by gcongr; simp))⟩

theorem neg (h : Sized s x) : Sized s fun i => -x i := h.map fun _ _ _ _ => Sizes.neg

theorem sub (h : Sized s x) (k : Sized s y) : Sized s fun i => x i - y i := (h.add k.neg).congr fun _ => (sub_eq_add_neg ..).symm

theorem mul (h : Sized s x) (k : Sized t y) : Sized (s + t) fun i => x i * y i :=
  let ⟨⟨𝕜, c, p, h⟩, 𝕜', d, q, k⟩ := And.intro h k
  ⟨𝕜 ⊔ 𝕜', c * d, mul_nonneg p q, (h.and k).mono fun i h => by
    rw [add_mul, Real.rpow_add l_pos, mul_mul_mul_comm]; exact Sizes.mul (Sizes.mono h.1 le_sup_left le_rfl) (Sizes.mono h.2 le_sup_right le_rfl)⟩

theorem sum (S : Finset α) {x : α → ∀ i, A i} (h : ∀ a, Sized s (x a)) : Sized s fun i => ∑ a ∈ S, x a i := by
  induction S using Finset.cons_induction with
  | empty => exact zero
  | cons a S _ k => simpa only [sum_cons] using (h a).add k

theorem const {A : Type} [Ring A] [Sizes A] {x : A} (h : Bd 𝕜 r x) : Sized 0 fun _ : σ => x :=
  ⟨𝕜, |r|, abs_nonneg r, .of_forall fun _ => Sizes.mono h le_rfl (by simp [le_abs_self])⟩

theorem of_pow (p : 0 < r) {n : σ → ℕ} (e : ∀ᶠ i in σ.𝒰, n i = η * σ.N i) (h : ∀ i, Bd 𝕜 (r ^ n i) (x i)) : Sized (η * Real.logb ℓ r) x :=
  ⟨𝕜, 1, zero_le_one, e.mono fun i e => by
    rw [mul_right_comm, ← e, one_mul, mul_comm, Real.rpow_mul_natCast l_pos.le, Real.rpow_logb l_pos one_lt_l.ne' p]; exact h i⟩

theorem eventually (h : Sized s x) : ∃ 𝕜, ∀ᶠ i in σ.𝒰, Bd 𝕜 (((ℓ : ℝ) ^ (s + 1)) ^ σ.N i) (x i) := h.imp fun 𝕜 ⟨c, _, h⟩ => by
  filter_upwards [h, ((tendsto_pow_atTop_atTop_of_one_lt one_lt_l).comp σ.tendsto_N).eventually_ge_atTop c] with i h (l : c ≤ (ℓ : ℝ) ^ σ.N i)
  exact Sizes.mono h le_rfl (by grw [l, Real.rpow_mul_natCast l_pos.le, Real.rpow_add_one l_pos.ne', mul_pow, mul_comm])

end Sized

variable {V : σ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {P : Type} [Leaf P] {Y Z : Set P} {z : P} {C : ℕ}

theorem Sized.ordinary {x : ∀ i, Matrix (V i) (V i) Cl} (h : Sized s x) : Ordinary x := h.eventually.elim Ordinary.of_le

theorem Sized.uniform {S : Set α} (n : S.Nonempty) {x : ∀ i, α → Matrix (V i) (V i) Cl} (h : ∀ f : σ → α, (∀ i, f i ∈ S) → Sized s fun i => x i (f i)) :
    ∀ᶠ i in σ.𝒰, ∀ a ∈ S, ∀ u v, ‖x i a u v‖ ≤ ((ℓ : ℝ) ^ (s + 1)) ^ σ.N i := by
  have := n.to_subtype
  by_contra k
  obtain ⟨f, k⟩ := (Filter.skolem (α := fun _ => S) (P := fun i a => ¬∀ u v, ‖x i a u v‖ ≤ ((ℓ : ℝ) ^ (s + 1)) ^ σ.N i)).1 ((Ultrafilter.eventually_not.2 k).mono fun i k => not_forall.1 fun h => k fun a m => h ⟨a, m⟩)
  obtain ⟨_, h⟩ := (h _ fun i => (f i).2).eventually
  obtain ⟨i, h, k⟩ := (h.and k).exists
  exact k fun u v => (h u v).2

theorem Thin.bound [Finite ι] (Λ : Thin ι η V) : ∀ᶠ 𝕜 in atTop, ∀ᶠ i in σ.𝒰, ∀ r F, SeriesBound₂ 𝕜 r F → MatrixBound 𝕜 r (Λ.act i F) := by
  classical
  obtain ⟨𝕜₀, int⟩ := Λ.int
  filter_upwards [eventually_ge_atTop 𝕜₀] with 𝕜 le
  filter_upwards [Λ.null] with i null r F b
  have e := null (F - ∑ d ∈ (Finsupp.finite_of_degree_le (σ := ι) ⌊η * σ.N i⌋₊).toFinset, F.coeff d • .monomial d 1) fun d l => by
    simp [MvPowerSeries.coeff_monomial, Nat.le_floor l.le]
  rw [map_sub, sub_eq_zero, map_sum] at e
  intro u v
  rw [e, Matrix.sum_apply]
  refine .sum (b 0).nonneg fun d => ?_
  have : MatrixBound 𝕜 1 (Λ.act i (.monomial d 1)) := by
    rw [MvPowerSeries.monomial_one_eq]
    let M : Submonoid (MvPowerSeries ι Cl) := ⟨⟨{F | MatrixBound 𝕜 1 (Λ.act i F)}, fun a b => by simpa using MatrixBound.mul a b⟩, fun u v => by
      rw [map_one, Matrix.one_apply]; split; exacts [.one, .zero zero_le_one]⟩
    exact M.prod_mem fun j _ => M.pow_mem (fun u v => ⟨le (int i j u v).1, (int i j u v).2⟩) _
  simpa using (b d).mul (this u v)

abbrev seriesAt (C : ℕ) (z : P) (f : P → Cl) := MvPowerSeries.rescale (fun _ => (ℓ : Cl) ^ C) (taylor z f)

def Deep (C : ℕ) (Z : Set P) (z : P) : Prop := ‖(ℓ : Cl)‖₊ ^ C * height z < 1 ∧ disc z (‖(ℓ : Cl)‖₊ ^ C) ⊆ Z

theorem Deep.bound (d : Deep C Z z) {f} (h : IsFn 𝕜 f) (k : 𝕜.Has z) (l : ∀ y ∈ Z, ‖f y‖ ≤ r) : SeriesBound₂ 𝕜 r (seriesAt C z f) := fun e => by
  lift r to ℝ≥0 using (norm_nonneg _).trans (l z (d.2 (by simp)))
  rw [MvPowerSeries.coeff_rescale, Finsupp.prod, prod_pow_eq_pow_sum]
  exact ⟨mul_mem (pow_mem (pow_mem (natCast_mem ..) _) _) (h.coeff_mem k e), by
    rw [norm_mul, norm_pow, norm_pow, mul_comm]; exact (h.cauchy (B := r) d.1).1 (fun y m => l y (d.2 m)) e⟩

theorem Inner.subset : Inner Y Z → Y ⊆ Z
  | ⟨R, _, _, _, l, _, _, a, b⟩, z, m => b z (region_mono R.le_succ (a z m).1) fun f k => ((a z m).2 f k).trans l.le

theorem Inner.exists_deep (h : Inner Y Z) : ∃ U, Inner U Z ∧ ∀ᶠ C in atTop, ∀ z ∈ Y, Deep C U z := by
  obtain ⟨R, 𝕜, F, ρ, l, fin, fn, a, b⟩ := h
  refine ⟨{z ∈ region P R | ∀ f ∈ F, ‖f z‖ ≤ max ρ 2⁻¹}, ⟨R, 𝕜, F, _, max_lt l two_inv_lt_one, fin, fn, fun _ => id, b⟩, ?_⟩
  have lt : ‖(ℓ : Cl)‖₊ < 1 := norm_l_lt
  have rad {z} (m : z ∈ region P R) : ‖(ℓ : Cl)‖₊ ^ (R + 1) * height z < 1 := mul_height_lt m (by simpa [pow_succ', ell_pos.ne'] using lt)
  have (f) (m : f ∈ F) : ∀ᶠ C : ℕ in atTop, ∀ z ∈ region P R, ∀ y ∈ disc z (‖(ℓ : Cl)‖₊ ^ (C + (R + 1))), ‖f y - f z‖₊ ≤ 2⁻¹ := by
    obtain ⟨n, b⟩ := (fn f m).exists_bound
    filter_upwards [((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one lt).mul_const (ℓ ^ (n * (R + 1)) : ℝ≥0)).eventually_le_const (u := 2⁻¹) (by simp)] with C l z v y d
    exact ((fn f m).nnnorm_sub_le (rad v) (fun y d => b R y (disc_subset_region v (rad v) d)) (pow_le_one' lt.le C) (by rwa [← pow_add, add_comm])).trans ((mul_comm ..).trans_le l)
  rw [← map_add_atTop_eq_nat (R + 1), eventually_map]
  filter_upwards [fin.eventually_all.2 this] with C k z m
  obtain ⟨v, a⟩ := a z m
  have s := (mul_le_mul_left (pow_le_pow_right_of_le_one' lt.le (Nat.le_add_left (R + 1) C)) _).trans_lt (rad v)
  exact ⟨s, fun y d => ⟨disc_subset_region v s d, fun f m => by
    rw [← sub_add_cancel (f y) (f z)]; exact ultrametric_norm_add_le₇ (le_max_of_le_right (k f m z v y d)) (le_max_of_le_left (a f m))⟩⟩

theorem Inner.deep (h : Inner Y Z) : ∀ᶠ C in atTop, ∀ z ∈ Y, Deep C Z z :=
  let ⟨_, i, d⟩ := h.exists_deep
  d.mono fun _ d z m => ⟨(d z m).1, (d z m).2.trans i.subset⟩

theorem Thin.exists_scale (Λ : Thin (Var P) η V) {D : ℕ} (l : C ≤ D) (k : η ≤ t) : ∃ Λ' : Thin (Var P) t V, Λ'.at C = Λ.at D := by
  refine ⟨⟨fun i => (Λ.act i).comp (MvPowerSeries.rescaleAlgHom fun _ => (ℓ : Cl) ^ (D - C)), Λ.int.imp fun 𝕜 h i j u v => ?_,
    Λ.null.mono fun i h F z => h _ fun d l => by simp [MvPowerSeries.rescaleAlgHom_apply, z d (l.trans_le (by gcongr))]⟩, ?_⟩
  · rw [AlgHom.comp_apply, show MvPowerSeries.rescaleAlgHom (fun _ => (ℓ : Cl) ^ (D - C)) (.X j) = (ℓ : Cl) ^ (D - C) • .X j by
      rw [MvPowerSeries.rescaleAlgHom, MvPowerSeries.substAlgHom_X]; rfl, map_smul]
    exact mul_mem (pow_mem (natCast_mem ..) _) (h i j u v)
  · funext z i f; simp [Thin.at, MvPowerSeries.rescaleAlgHom_apply, MvPowerSeries.rescale_rescale, Pi.mul_def, ← pow_add, l]

end SteinbergForms.Length
