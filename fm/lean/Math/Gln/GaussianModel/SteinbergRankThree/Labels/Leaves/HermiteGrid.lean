import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.HermiteInterpolation
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.Boxes
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.RationalTranslates
import Gln.GaussianModel.SteinbergRankThree.Labels.Formulas.GenericFilter

noncomputable section

namespace SteinbergRankThree
open Half Finset Filter Topology
open MvPowerSeries (coeff monomial)
open scoped NNReal

variable [Datum] {P : Type} [Leaf P] {n ρ s : ℕ} {𝕜 : Coef} {f : P → Cl} {y z : P} {B : ℝ}

namespace Hermite

theorem coeff_monomialAt (y z : P) (a e : Var P →₀ ℕ) :
    coeff e (taylor y (monomialAt z a)) = ∏ j, (coord y j - coord z j) ^ (a j - e j) * (a j).choose (e j) := by
  classical
  obtain ⟨𝕜, h⟩ := Jet.exists_has z
  have c (j) : IsFn 𝕜 fun x : P => coord x j - coord z j := (isFn_coord j).sub (isFn_const (h j))
  have t (j) : taylor y (fun x => (coord x j - coord z j) ^ a j) =
      ∑ m ∈ range (a j + 1), monomial (.single j m) ((coord y j - coord z j) ^ (a j - m) * (a j).choose m) := by
    rw [Jet.taylor_pow (c j), Jet.taylor_sub (isFn_coord (𝕜 := 𝕜) j) (isFn_const (h j)), taylor_coord, taylor_const, add_sub_right_comm, ← map_sub,
      add_comm, add_pow]
    refine sum_congr rfl fun m _ => ?_
    rw [← map_natCast MvPowerSeries.C, mul_assoc, ← map_pow, ← map_mul, MvPowerSeries.X_pow_eq, ← MvPowerSeries.monomial_zero_eq_C_apply,
      MvPowerSeries.monomial_mul_monomial, add_zero, one_mul]
  unfold monomialAt
  rw [Jet.taylor_prod fun j => (c j).pow _]
  simp only [t, prod_univ_sum, MvPowerSeries.prod_monomial, map_sum, MvPowerSeries.coeff_monomial]
  rw [sum_eq_single ⇑e]
  · simp
  · exact fun m _ n => ite_eq_right fun h => n (by ext j; simp [h, Finsupp.single_apply])
  · simp only [Fintype.mem_piFinset, mem_range, not_forall, not_lt, forall_exists_index, ite_eq_right_iff]
    exact fun j l _ => prod_eq_zero (mem_univ j) (by simp [Nat.choose_eq_zero_of_lt l])

theorem taylor_sum {α : Type} (T : Finset α) {g : α → P → Cl} (h : ∀ a, IsFn 𝕜 (g a)) : taylor z (fun x => ∑ a ∈ T, g a x) = ∑ a ∈ T, taylor z (g a) := by
  induction T using Finset.cons_induction with
  | empty => simp
  | cons a T _ k => simp only [sum_cons]; rw [Jet.taylor_add (h a) (.sum fun a _ => h a), k]

theorem hasSum_coeff (h : IsFn 𝕜 f) (l : ∀ x ∈ region P ρ, ‖f x‖ ≤ B) (m : z ∈ region P ρ) (d : y ∈ disc z ((ℓ : ℝ≥0)⁻¹ ^ (ρ + 2))) (e) :
    HasSum (fun a => coeff a (taylor z f) * coeff e (taylor y (monomialAt z a))) (coeff e (taylor y f)) := by
  classical
  wlog k : 𝕜.Has z generalizing 𝕜
  · obtain ⟨𝕜', k, l⟩ := ((Coef.eventually_has z).and (eventually_ge_atTop 𝕜)).exists
    exact this (h.mono l) k
  lift B to ℝ≥0 using (norm_nonneg _).trans (l z m)
  have pos := ell_pos
  have small := inv_pow_mul_height_lt m (by omega : ρ < ρ + 2)
  have lt := inv_lt_one_of_one_lt₀ one_lt_ell
  refine Metric.tendsto_atTop.2 fun ε p => ?_
  lift ε to ℝ≥0 using p.le
  obtain ⟨n, hn⟩ := (((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one lt).const_mul B).eventually_lt_const
    (u := ε * ((ℓ : ℝ≥0)⁻¹ ^ (ρ + 2)) ^ Finsupp.degree e) (by rw [mul_zero]; exact mul_pos p (by positivity))).exists
  refine ⟨(Finsupp.finite_of_degree_lt n).toFinset, fun T t => ?_⟩
  have c (a) : IsFn 𝕜 fun x => coeff a (taylor z f) * monomialAt z a x := (isFn_const (h.coeff_mem k a)).mul (isFn_monomialAt k a)
  have g := h.sub (.sum (s := T) fun a _ => c a)
  have eq (x e) : coeff e (taylor x fun x => f x - ∑ a ∈ T, coeff a (taylor z f) * monomialAt z a x) =
      coeff e (taylor x f) - ∑ a ∈ T, coeff a (taylor z f) * coeff e (taylor x (monomialAt z a)) := by
    rw [Jet.taylor_sub h (.sum fun a _ => c a), taylor_sum T c]
    simp [Jet.taylor_mul (isFn_const (h.coeff_mem k _)) (isFn_monomialAt k _)]
  have b := (g.cauchy (B := B * (ℓ : ℝ≥0)⁻¹ ^ n) small).2 fun a => by
    by_cases o : a ∈ T <;> simp only [eq, taylor_monomialAt, MvPowerSeries.coeff_monomial, mul_ite, mul_one, mul_zero, sum_ite_eq, o, ↓reduceIte]
    · simp
    have b : ‖coeff a (taylor z f)‖₊ ≤ B * ℓ ^ ((ρ + 1) * a.degree) := by rw [← NNReal.coe_le_coe]; simpa using norm_coeff_le h l m a
    grw [sub_zero, b, ← pow_le_pow_of_le_one zero_le lt.le (not_lt.1 fun l => o (t (by simpa)) : n ≤ a.degree), mul_assoc, pow_mul, ← mul_pow]
    rw [pow_succ _ (ρ + 1), inv_pow _ (ρ + 1), mul_inv_cancel_left₀ (by positivity)]
  have := ((g.cauchy (z := y) (by rwa [height_eq_of_mem_disc small d])).1 (fun x m => b x (Jet.disc_le d le_rfl m)) e).trans_lt hn
  rw [dist_comm, dist_eq_norm, ← eq]; exact NNReal.coe_lt_coe.2 (lt_of_mul_lt_mul_right' this)

end Hermite

def IsGrid (y : Box P n → P) : Prop := ∃ x : Var P → Fin n → Cl, (∀ j, (x j).Injective) ∧ ∀ b j, coord (y b) j = x j (Box.equiv b j)

theorem Box.prod_sum (g : Var P → Fin n → Cl) : ∏ j, ∑ x, g j x = ∑ b : Box P n, ∏ j, g j (Box.equiv b j) := by
  classical rw [Fintype.prod_sum, ← Box.equiv.sum_comp]

theorem IsGrid.exists_weights {y : Box P n → P} (g : IsGrid y) (m : z ∈ region P ρ) (p : 0 < s)
    (near : ∀ b, y b ∈ disc z ((ℓ : ℝ≥0)⁻¹ ^ (ρ + 1 + s))) : ∃ (𝕜 : Coef) (C : ℝ), ∀ (top : Box P n) (k w) (d : Var P →₀ ℕ), 0 < w →
      (∀ j, d j + w ≤ (top.exp j + 1) * k) → ∃ u : Box P n → Box P k → Cl, (∀ b e, u b e ∈ 𝕜 ∧ ‖u b e‖ ≤ C ^ k) ∧ (∀ b, ¬b.exp ≤ top.exp → u b = 0) ∧
        ∀ 𝕜' f (B : ℝ), IsFn 𝕜' f → (∀ x ∈ region P ρ, ‖f x‖ ≤ B) →
          ‖coeff d (taylor z f) - ∑ b, ∑ e, u b e * coeff e.exp (taylor (y b) f)‖ ≤ B * ℓ ^ ((ρ + 1) * d.degree) * (ℓ : ℝ)⁻¹ ^ (s * w) := by
  classical
  obtain ⟨𝕜, hz, hy⟩ := ((Coef.eventually_has z).and (eventually_all.2 fun b => Coef.eventually_has (y b))).exists
  obtain ⟨x, inj, e⟩ := g
  refine ⟨𝕜, (eventually_all (l := atTop).2 fun top => ?_).exists⟩
  have pos : (0 : ℝ) < ℓ := one_pos.trans_le one_le_ell_real
  have one (a : ℕ) : (ℓ : ℝ)⁻¹ ^ a ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ one_le_ell_real)
  choose C c H using fun j => Hermite.exists_weights (𝕜 := 𝕜) (s := Iic (Box.equiv top j)) (x := fun b => x j b - coord z j) (π := ℓ ^ (ρ + 1 + s))
    (r := (ℓ : ℝ)⁻¹ ^ (ρ + 1)) nonempty_Iic (sub_left_injective.comp (inj j))
    (fun b => by
      rw [show x j b = _ from (e (Box.equiv.symm fun _ => b) j).symm]
      exact ⟨sub_mem (hy _ j) (hz j), by simpa using NNReal.coe_le_coe.2 (near _ j)⟩)
    (pow_mem (natCast_mem ..) _) (by rw [norm_pow, norm_ell, pow_add]) (by positivity) (by positivity) (one s)
  filter_upwards [eventually_ge_atTop (∏ j, C j)] with D hD k w d hw hd
  choose u hu zero same other using fun j => H j k w (d j) hw (by simpa using hd j)
  beta_reduce at same
  refine ⟨fun b e => ∏ j, u j (Box.equiv b j) (Box.equiv e j), fun b e => ⟨prod_mem fun j _ => (hu j _ _).1, ?_⟩, fun b n => ?_, fun 𝕜' f B h l => ?_⟩
  · refine le_trans ?_ (pow_le_pow_left₀ (prod_nonneg fun j _ => c j) hD k)
    rw [norm_prod, ← prod_pow]; gcongr with j; exact (hu j _ _).2
  · obtain ⟨j, n⟩ := not_forall.1 n
    exact funext fun e => prod_eq_zero (mem_univ j) (congrFun (zero j _ (by simpa using n)) _)
  have B0 := (norm_nonneg _).trans (l z m)
  let Λ (a : Var P →₀ ℕ) := ∏ j, ∑ b, ∑ e, u j b e * ((x j b - coord z j) ^ (a j - e) * (a j).choose e)
  have t : HasSum (fun a => coeff a (taylor z f) * Λ a)
      (∑ b, ∑ e : Box P k, (∏ j, u j (Box.equiv b j) (Box.equiv e j)) * coeff e.exp (taylor (y b) f)) := by
    refine (hasSum_sum fun b _ => hasSum_sum fun e _ => .mul_left _ <| Hermite.hasSum_coeff h l m
      (fun j => (near b j).trans (pow_le_pow_of_le_one zero_le (inv_le_one_of_one_le₀ one_lt_ell.le) (by omega))) _).congr_fun fun a => ?_
    simp only [Λ, Box.prod_sum, mul_sum, Hermite.coeff_monomialAt, e, Box.exp_apply]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [prod_mul_distrib, mul_left_comm]
  rw [← ((hasSum_ite_eq d (coeff d (taylor z f))).sub t).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun a => ?_
  obtain rfl | ne := eq_or_ne a d
  · simp only [Λ, same, ↓reduceIte, prod_const_one, mul_one, sub_self, norm_zero]; positivity
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 ne
  have b : ‖Λ a‖ ≤ ∏ j, ((ℓ : ℝ)⁻¹ ^ (ρ + 1)) ^ a j / ((ℓ : ℝ)⁻¹ ^ (ρ + 1)) ^ d j * if j = i then (ℓ : ℝ)⁻¹ ^ (s * w) else 1 := by
    rw [norm_prod]
    gcongr with j
    by_cases e : a j = d j
    · rw [e, same, div_self (by positivity), ite_eq_right (by grind)]; simp
    refine (other j _ e).trans ?_
    gcongr
    rw [← pow_mul]; split; exacts [le_rfl, one _]
  rw [prod_mul_distrib, prod_div_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, ← Finsupp.degree_eq_sum] at b
  grw [ite_eq_right ne, zero_sub, norm_neg, norm_mul, norm_coeff_le h l m, b]
  simp only [prod_ite_eq', mem_univ, ↓reduceIte, inv_pow, ← pow_mul]
  field_simp; rfl

end SteinbergRankThree
