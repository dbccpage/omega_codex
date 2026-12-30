import Gln.GaussianModel.SteinbergForms.Lamination.Lists.StepFunctions
import Gln.GaussianModel.SteinbergForms.HalfSpace.Building.Peaks
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.ThreeCircles

noncomputable section
namespace SteinbergForms.Lam.Cells
open SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergForms.Lam.Lists Filter Finset IsUltrametricDist
open MvPowerSeries (coeff)
open SteinbergRankThree (monomialAt taylor_monomialAt)
open scoped NNReal
variable [SteinbergRankThree.Datum] {𝔪 R : ℕ} {𝕜 : Coef} {a : Fin 2 → ℕ} {z : Fin 2 → Hs 𝔪} {f g : (Fin 2 → Hs 𝔪) → Cl}

structure InBox (𝕜 : Coef) (z : Fin 2 → Hs 𝔪) (a : Fin 2 → ℕ) (f : (Fin 2 → Hs 𝔪) → Cl) : Prop where
  isFn : IsFn 𝕜 f
  out (d) : (∀ j, orders d j < a j) → coeff d (SteinbergRankThree.Half.taylor z f) = 0

theorem orders_eq (d : Var (Fin 2 → Hs 𝔪) →₀ ℕ) (j) : orders d j = ∑ v, d ⟨j, v⟩ := by simp [orders, Finsupp.degree_eq_sum, Finsupp.split_apply]
theorem sum_orders (d : Var (Fin 2 → Hs 𝔪) →₀ ℕ) : ∑ j, orders d j = d.degree := by simp only [orders_eq, Finsupp.degree_eq_sum]; exact (Fintype.sum_sigma _).symm

namespace InBox
theorem add (h : InBox 𝕜 z a f) (k : InBox 𝕜 z a g) : InBox 𝕜 z a (f + g) :=
  ⟨h.1.add k.1, fun d l => by rw [h.1.taylor_add k.1, map_add, h.2 d l, k.2 d l, add_zero]⟩

theorem mul (h : InBox 𝕜 z a f) (k : IsFn 𝕜 g) : InBox 𝕜 z a (f * g) := ⟨h.1.mul k, fun d l => by
  rw [h.1.taylor_mul k, MvPowerSeries.coeff_mul]
  refine sum_eq_zero fun p e => mul_eq_zero_of_left (h.2 _ fun j => (l j).trans_le' ?_) _
  simp [← mem_antidiagonal.1 e, orders_eq, sum_add_distrib]⟩

theorem coord (h : 𝕜.Has z) (v) : InBox 𝕜 z a fun y => (coord y v - coord z v) ^ a v.1 := by
  refine ⟨((isFn_coord v).sub (isFn_const (h v))).pow _, fun d l => ?_⟩
  rw [show (fun y => (Leaf.coord y v - Leaf.coord z v) ^ a v.1) = monomialAt z (.single v (a v.1)) by ext; simp [monomialAt, Finsupp.single_apply],
    taylor_monomialAt, MvPowerSeries.coeff_monomial_ne]
  rintro rfl; obtain ⟨j, v⟩ := v; simpa [orders_eq, Finsupp.single_apply] using l j
end InBox

theorem exists_separator {x : Fin 2 → Hs 𝔪} (n : x ≠ z) : ∃ B : ℝ≥0, ∀ 𝕜 : Coef, 𝕜.Has z → 𝕜.Has x → ∀ a : Fin 2 → ℕ, ∃ f, InBox 𝕜 x a f ∧ InBox 𝕜 z a (1 - f) ∧
    ∀ y, ‖f y‖₊ ≤ ∏ j, (B * height (y j) ^ 2) ^ a j := by
  obtain ⟨v, n⟩ := Function.ne_iff.1 (coord_injective.ne n)
  obtain ⟨c, e⟩ : ∃ c, (coord x v - coord z v)⁻¹ = c := ⟨_, rfl⟩
  refine ⟨(1 ⊔ ‖c‖₊ * (height x ⊔ height z)) ^ 2, fun 𝕜 h k a => ?_⟩
  have o : c ∈ 𝕜 := e ▸ inv_mem (sub_mem (k v) (h v))
  have := h v; have := k v
  let T (i) (y : Fin 2 → Hs 𝔪) := (c * (coord y v - coord z v)) ^ i * (-c * (coord y v - coord x v)) ^ (2 * a v.1 - i) * (2 * a v.1).choose i
  have S {x} {s : Finset ℕ} (h : ∀ i ∈ s, InBox 𝕜 x a (T i)) (k : 𝕜.Has x) : InBox 𝕜 x a (∑ i ∈ s, T i) :=
    sum_induction _ _ (fun _ _ => .add) (by simpa using (InBox.coord (a := a) k v).mul (g := 0) isFn_zero) h
  refine ⟨∑ i ∈ range (a v.1), T i, S (fun i l => ?_) k, ?_, fun y => ?_⟩
  · convert (InBox.coord (a := a) k v).mul (g := fun y => (c * (coord y v - coord z v)) ^ i * (-c) ^ a v.1 * (-c * (coord y v - coord x v)) ^ (a v.1 - i) *
      (2 * a v.1).choose i) (by is_fn) using 1
    ext y; simp only [T, Pi.mul_apply, show 2 * a v.1 - i = a v.1 + (a v.1 - i) by grind, pow_add, mul_pow]; ring
  · convert S (s := Ico (a v.1) (2 * a v.1 + 1)) (fun i l => ?_) h using 1
    · rw [sub_eq_iff_eq_add', sum_range_add_sum_Ico _ (by omega)]
      ext y; simp only [Finset.sum_apply, T, ← add_pow]
      rw [show c * _ + _ = c * (coord x v - coord z v) by ring, ← e, inv_mul_cancel₀ (sub_ne_zero.2 n), one_pow, Pi.one_apply]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (mem_Ico.1 l).1
    convert (InBox.coord (a := a) h v).mul (g := fun y => (c * (coord y v - coord z v)) ^ i * c ^ a v.1 * (-c * (coord y v - coord x v)) ^ (2 * a v.1 - (a v.1 + i)) *
      (2 * a v.1).choose (a v.1 + i)) (by is_fn) using 1
    ext y; simp only [T, Pi.mul_apply, pow_add, mul_pow]; ring
  have b {w : Fin 2 → Hs 𝔪} (l : height w ≤ height x ⊔ height z) : ‖c‖₊ * ‖coord y v - coord w v‖₊ ≤ (1 ⊔ ‖c‖₊ * (height x ⊔ height z)) * height (y v.1) := by
    grw [← le_sup_right (a := (1 : ℝ≥0)), ← l, mul_assoc, sub_eq_add_neg, nnnorm_add_le_max, nnnorm_neg]; gcongr
    exact max_le (le_mul_of_one_le_of_le (by simp) (coord_le_height (y v.1) v.2)) (le_mul_of_le_of_one_le (coord_le_height ..) (by simp))
  refine le_trans ?_ (single_le_prod (fun j _ => one_le_pow₀ (one_le_mul (one_le_pow₀ le_sup_left) (one_le_pow₀ (one_le_height _)))) (mem_univ v.1))
  rw [Finset.sum_apply]; refine nnnorm_sum_le_of_forall_le fun i l => ?_
  simp only [T, nnnorm_mul, nnnorm_pow, nnnorm_neg]
  grw [b le_sup_left, b le_sup_right, nnnorm_natCast_le_one, ← pow_add, mul_one, ← mul_pow, ← pow_mul, Nat.add_sub_cancel' (by grind)]

theorem exists_separators (S : Finset (Fin 2 → Hs 𝔪)) (n : z ∉ S) : ∃ B : ℝ≥0, ∀ᶠ 𝕜 : Coef in atTop, ∀ a : Fin 2 → ℕ, ∃ f, IsFn 𝕜 f ∧
    (∀ x ∈ S, InBox 𝕜 x a f) ∧ InBox 𝕜 z a (1 - f) ∧ ∀ y, ‖f y‖₊ ≤ ∏ j, (B * height (y j) ^ (2 * #S)) ^ a j := by
  induction S using Finset.cons_induction with
  | empty => exact ⟨1, .of_forall fun _ _ => ⟨1, isFn_one, by simp, ⟨isFn_one.sub isFn_one, by simp⟩, by simp⟩⟩
  | cons x S _ ih =>
    obtain ⟨B, h⟩ := exists_separator (x := x) (z := z) (by grind)
    obtain ⟨C, k⟩ := ih (by grind)
    use B * C
    filter_upwards [k, Coef.eventually_has z, Coef.eventually_has x] with 𝕜 k u v a
    obtain ⟨⟨f, p, q, b⟩, g, r, s, t, c⟩ := And.intro (h 𝕜 u v a) (k a)
    refine ⟨f * g, p.1.mul r, (forall_mem_cons ..).2 ⟨p.mul r, fun y l => mul_comm g f ▸ (s y l).mul p.1⟩, by convert q.add (t.mul p.1) using 1; ring, fun y => ?_⟩
    grw [Pi.mul_apply, nnnorm_mul, b, c, ← prod_mul_distrib, card_cons]; exact (prod_congr rfl fun _ _ => by ring).le

theorem expand_le_height {B D} (h : f ∈ Sec 𝕜 (region _ R) fun _ => B) (r : z ∈ region _ R) (l : ∀ d ∈ D, ∀ j, orders d j < a j) (y) :
    ‖expand D z f y‖₊ ≤ B * ∏ j, (ℓ ^ (R + 1) * (ℓ ^ R * height (y j))) ^ a j := nnnorm_sum_le_of_forall_le fun d k => by
  have o := inv_pow_mul_height_lt r R.lt_add_one
  have c := (h.1.cauchy (B := B) o).1 (fun y k => h.2 y (disc_subset_region r o k)) d
  have := ell_pos; have u (R) : (1 : ℝ≥0) ≤ ℓ ^ R := one_le_pow₀ one_lt_ell.le
  have b : ‖monomialAt z d y‖₊ ≤ ∏ j, (ℓ ^ R * height (y j)) ^ orders d j := by
    simp only [monomialAt, nnnorm_prod, nnnorm_pow, orders_eq, ← prod_pow_eq_pow_sum]
    refine (Fintype.prod_sigma _).trans_le (prod_le_prod fun j _ => prod_le_prod fun v _ => pow_le_pow_left' ?_ _)
    grw [sub_eq_add_neg, nnnorm_add_le_max, nnnorm_neg]
    exact max_le (le_mul_of_one_le_of_le (u R) (coord_le_height (y j) v)) (le_mul_of_le_of_one_le (r.1 _) (by simp))
  rw [inv_pow, inv_pow, mul_inv_le_iff₀ (by positivity), ← sum_orders, ← prod_pow_eq_pow_sum] at c
  grw [nnnorm_mul, c, b, mul_assoc, ← prod_mul_distrib]; gcongr with j
  rw [← mul_pow]; exact pow_le_pow_right' (one_le_mul (u _) (one_le_mul (u _) (by simp))) (l d k j).le

theorem exists_interpolation (S : Finset (Fin 2 → Hs 𝔪)) (n : z ∉ S) (r : z ∈ region _ R) : ∃ B : ℝ≥0, ∀ᶠ 𝕜 : Coef in atTop, ∀ a b : Fin 2 → ℕ,
    (∀ j, (2 * #S + 2) * a j ≤ b j) → ∀ h ∈ Sec 𝕜 (region _ R) 1, ∃ f, IsFn 𝕜 f ∧ (∀ x ∈ S, InBox 𝕜 x a f) ∧ InBox 𝕜 z a (h - f) ∧
      ∀ y, ‖f y‖₊ ≤ ∏ j, B ^ b j * (height (y j))⁻¹ ^ a j * canon (y j) ^ (peakDeg 𝔪 * b j) := by
  obtain ⟨B, k⟩ := exists_separators S n
  obtain ⟨C, c⟩ := (domain_region ⊥ R).exists_le (isInv_peak (m := 𝔪)).isFn.nefOn
  use C * (1 ⊔ ℓ ^ (R + 1) * ℓ ^ R * B) * ℓ
  filter_upwards [k, Coef.eventually_has z] with 𝕜 k has a b l h o
  obtain ⟨e, p, q, s, t⟩ := k a
  let θ (y : Fin 2 → Hs 𝔪) := ∏ j, peak (y j) ^ b j
  have u : IsFn 𝕜 θ := .prod fun j _ => (isFn_peak.comp (isFn_apply j)).pow _
  have v : IsInv 𝕜 θ := .prod fun j _ => .pow (isInv_peak.isFn.comp (f := fun y : Fin 2 → Hs 𝔪 => y j) (isFn_apply j)) _
  have w : h / θ ∈ Sec 𝕜 (region _ R) fun _ => ∏ j, C ^ b j := ⟨o.1.div v, fun y k => by
    simp only [Pi.div_apply, div_eq_mul_inv, nnnorm_mul, θ, ← prod_inv_distrib, ← inv_pow, nnnorm_prod, nnnorm_pow]
    exact mul_le_of_le_one_of_le (o.2 y k) (prod_le_prod fun j _ => pow_le_pow_left' (c _ (mem_region_pi.1 k j)) _)⟩
  obtain ⟨g, x, i, d⟩ : ∃ g, IsFn 𝕜 g ∧ InBox 𝕜 z a (h / θ - g) ∧ ∀ y, ‖g y‖₊ ≤ (∏ j, C ^ b j) * ∏ j, (ℓ ^ (R + 1) * (ℓ ^ R * height (y j))) ^ a j := by
    have x : IsFn 𝕜 (expand (piJets fun j => lowJets _ (a j)) z (h / θ)) := (isLinear_expand (isFn_point has) _).isFn w.1
    exact ⟨_, x, ⟨w.1.sub x, fun d l => by rw [w.1.taylor_sub x, map_sub, coeff_expand (mem_piJets.2 fun j => mem_lowJets.2 (l j)), sub_self]⟩,
      expand_le_height w r fun d k j => mem_lowJets.1 (mem_piJets.1 k j)⟩
  refine ⟨e * (θ * g), p.mul (u.mul x), fun y k => (q y k).mul (u.mul x), ?_, fun y => ?_⟩
  · convert (s.mul o.1).add ((i.mul u).mul p) using 1
    ext y; have : θ y ≠ 0 := by simp [θ]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.one_apply]; field_simp; ring
  simp only [Pi.mul_apply, nnnorm_mul, θ, nnnorm_prod, nnnorm_pow]
  grw [t, d]; simp only [← prod_mul_distrib]; refine prod_le_prod fun j _ => ?_
  have := height_pos (y j); have := canon_pos (y j)
  rw [mul_pow _ (ℓ : ℝ≥0), mul_pow C]
  grw [← pow_le_pow_left' (peak_mul_height (y j)) (b j), mul_pow _ (height _) (b j), ← pow_le_pow_right' (one_le_height _) (l j),
    ← pow_le_pow_right' le_sup_left ((Nat.le_mul_of_pos_left _ (by simp)).trans (l j)), ← le_sup_right (a := (1 : ℝ≥0))]
  exact le_of_eq (by simp only [div_pow, inv_pow]; field_simp; ring)

end SteinbergForms.Lam.Cells
