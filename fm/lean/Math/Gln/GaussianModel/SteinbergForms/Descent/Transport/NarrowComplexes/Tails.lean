import Gln.GaussianModel.SteinbergForms.Descent.Transport.Towers.SectorBoundary

noncomputable section

namespace SteinbergForms.Descent.Transport
open SteinbergRankThree.Picard.Slices Triangles Real Filter Topology Finset

variable {C C' W : Type*} [Triangles C] [Triangles C'] (σ : Angles C) {τ : Angles C'} {l : Filter W} {M : W → C'} {G : C} {θ b r : ℝ}

def wide (ψ : ℝ) (E : C) : ℝ := σ.above ψ E + σ.below ψ E

theorem above_le_wide (ψ E) : σ.above ψ E ≤ wide σ ψ E := le_add_of_nonneg_right (σ.below_nonneg ..)
theorem below_le_wide (ψ E) : σ.below ψ E ≤ wide σ ψ E := le_add_of_nonneg_left (σ.above_nonneg ..)
theorem wide_nonneg (ψ E) : 0 ≤ wide σ ψ E := (σ.above_nonneg ..).trans (above_le_wide ..)
theorem abs_lin_le (t E) : |σ.lin t E| ≤ σ.mass E := by grw [σ.lin_eq, abs_mul, abs_sin_le_one, abs_norm, mul_one, σ.norm_Z_le_mass]

theorem wide_add_le (ψ E) (p : 0 ≤ r) : wide σ (ψ + r) E ≤ wide σ ψ E + r * σ.mass E := by
  have : σ.above _ E ≤ σ.above _ E := σ.above_anti E (le_add_of_nonneg_right (a := ψ) p)
  unfold wide; linarith [σ.below_le_add E (le_add_of_nonneg_right (a := ψ) p)]

theorem abs_χ_sub_ite_le (m : r ∈ Set.Ioc 0 1) (ψ t E) : |σ.χ t E - if ψ ≤ t then σ.lin t E else 0| ≤ 8 * r * σ.mass E + wide σ ψ E / r := by
  have := m.1; have := σ.mass_nonneg E
  split
  · grw [σ.abs_χ_sub_le_add E m (θ := ψ) (by linarith), above_le_wide]
  · grw [sub_zero, σ.abs_χ_le_add E m (θ := ψ) (by linarith), below_le_wide]; gcongr; norm_num

theorem exists_wide_le (Θ : ℝ) {ε : ℝ} (pos : 0 < ε) : ∃ δ > 0, ∀ {C C' : Type 1} [Triangles C] [Triangles C'] {σ : Angles C} {τ : Angles C'} {ψ u c G V},
    |ψ| ≤ Θ → 0 < c → σ.mass G ≤ u → wide σ ψ G ≤ δ * u → wide τ ψ V ≤ c * (δ * u) → (∀ t, τ.lin t V ≤ c * (σ.lin t G + δ * u)) →
      wide τ 0 V ≤ c * (wide σ 0 G + ε * u) := by
  obtain ⟨a, a0, K, K0, sector⟩ := exists_sector.{1} pi_pos
  let e (r δ : ℝ) := 8 * r * (a * (1 + δ) + K * δ + 1) + 2 * (δ / r) + δ
  obtain ⟨r, hr, small⟩ := ((eventually_mem_set.2 (Ioc_mem_nhdsGT one_pos)).and (nhdsWithin_le_nhds
    ((Continuous.tendsto' (f := fun r : ℝ => 4 * Θ * (8 * r * (a + 1))) (by fun_prop) 0 0 (by simp)).eventually_lt_const pos))).exists
  obtain ⟨δ, δ0, small⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi 0)).and (nhdsWithin_le_nhds
    ((Continuous.tendsto' (f := fun δ : ℝ => δ + 4 * Θ * e r δ) (by fun_prop) 0 (4 * Θ * (8 * r * (a + 1))) (by simp [e])).eventually_le_const small))).exists
  refine ⟨δ, δ0, fun {_ _ _ _ σ τ ψ u c G V} near c0 m g v lin => ?_⟩
  have r0 := hr.1; have u0 := (σ.mass_nonneg G).trans m
  replace δ0 : 0 < δ := δ0
  have mass : τ.mass V ≤ c * (a * (1 + δ) + K * δ) * u := by
    grw [sector τ ψ, add_zero, lin, le_abs_self (σ.lin ..), abs_lin_le, m, ← wide, v]; linarith
  have χ (t) : |τ.χ t V - c * σ.χ t G| ≤ c * e r δ * u := by
    have p := abs_χ_sub_ite_le τ hr ψ t V; have q := abs_χ_sub_ite_le σ hr ψ t G
    grw [mass, v] at p; grw [m, g] at q
    have s := lin (t + π); have z : 0 ≤ c * (δ * u) := by positivity
    simp only [Angles.lin_add_pi] at s
    rw [abs_le] at p q ⊢; split_ifs at p q
    exacts [⟨by linear_combination p.1 + c * q.2 + s, by linear_combination p.2 + c * q.1 + lin t⟩,
      ⟨by linear_combination p.1 + c * q.2 + z, by linear_combination p.2 + c * q.1 + z⟩]
  have int (x) : |τ.above x V - τ.above (x + ψ) V - c * (σ.above x G - σ.above (x + ψ) G)| ≤ 2 * (c * e r δ * u) * Θ := by
    rw [τ.above_sub_above, σ.above_sub_above, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (τ.integrable_h V).intervalIntegrable ((σ.integrable_h G).const_mul c).intervalIntegrable]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (E := ℝ) (C := 2 * (c * e r δ * u)) fun t _ => ?_).trans (by rw [add_sub_cancel_left]; gcongr)
    grw [norm_eq_abs, Angles.h, Angles.h, mul_add, add_sub_add_comm, abs_add_le, χ, χ, two_mul]
  have p := τ.above_add_below (-π) V; have q := τ.above_add_below (-π + ψ) V
  have p' := σ.above_add_below (-π) G; have q' := σ.above_add_below (-π + ψ) G
  have i := le_of_abs_le (int 0)
  simp only [neg_add_cancel, neg_add_cancel_comm, zero_add] at p q p' q' i
  have n := wide_nonneg σ ψ G
  replace small : δ + 4 * Θ * e r δ ≤ ε := small
  unfold wide at *
  linear_combination i + neg_le_of_abs_le (int (-π)) + p - q - c * (p' - q') + v + c * n + c * u * small

variable (l τ M G) in
def Approaches : Prop := ∀ t, ∀ ε > 0, ∀ᶠ w in l, ∀ s : Finset ℤ, ∑ n ∈ s, |τ.h (t + n * π) (M w) - σ.h (t + n * π) G| ≤ ε

theorem sum_mesh (m : r ∈ Set.Ioo 0 (π / 2)) (θ E) {i j : ℤ} (l : i ≤ j) :
    σ.above (θ + i * (2 * r)) E - σ.above (θ + j * (2 * r)) E + tan r * σ.h (θ + j * (2 * r)) E ≤ 2 * tan r * ∑ n ∈ Icc i j, σ.h (θ + n * (2 * r)) E ∧
    2 * sin r * ∑ n ∈ Icc i j, σ.h (θ + n * (2 * r)) E ≤ σ.above (θ + i * (2 * r) - r) E - σ.above (θ + j * (2 * r) + r) E := by
  have k := σ.h_le_sub E (Set.Ioo_subset_Icc_self m)
  induction j, l using Int.leInduction with
  | base => simp only [Icc_self, sum_singleton]; exact ⟨by linarith [mul_nonneg (tan_pos_of_pos_of_lt_pi_div_two m.1 m.2).le (σ.h_nonneg (θ + i * (2 * r)) E)], k _⟩
  | succ j l h =>
    rw [← insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp), Int.cast_add, Int.cast_one, add_one_mul, ← add_assoc θ]
    generalize θ + j * (2 * r) = t at h
    have a := σ.above_le_tan E (θ := t) (t := t + 2 * r) (by linarith [m.1]) (by linarith [m.2])
    have b := k (t + 2 * r)
    rw [show (t + 2 * r - t) / 2 = r by ring] at a; rw [show t + 2 * r - r = t + r by ring] at b
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

namespace Approaches
variable {σ} (h : Approaches σ τ l M G)
include h

theorem mesh (θ) {n : ℕ} (two : 2 ≤ n) (e : r = π / 2 / n) {ε} (pos : 0 < ε) : ∀ᶠ w in l,
    τ.above θ (M w) ≤ σ.above (θ - r) G / cos r + ε ∧ τ.below (θ + π) (M w) ≤ σ.below (θ + r + π) G / cos r + ε := by
  have r0 : 0 < r := by rw [e]; positivity
  have m : r ∈ Set.Ioo 0 (π / 2) := ⟨r0, e ▸ div_lt_self (by positivity) (by norm_cast)⟩
  have t0 := tan_pos_of_pos_of_lt_pi_div_two m.1 m.2
  have c0 := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], m.2⟩
  filter_upwards [(Ico (0 : ℤ) n).eventually_all.2 fun k _ => h (θ + k * (2 * r)) (ε / (2 * tan r) / n) (by positivity)] with w near
  have sum (s : Finset ℤ) : ∑ i ∈ s, (τ.h (θ + i * (2 * r)) (M w) - σ.h (θ + i * (2 * r)) G) ≤ ε / (2 * tan r) := by
    rw [← sum_fiberwise_of_maps_to (t := Ico (0 : ℤ) n) (g := (· % n)) fun i _ => mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩]
    refine (sum_le_sum fun k m => le_trans ?_ (near k m ({i ∈ s | i % n = k}.image (· / n)))).trans (by simp; field_simp; rfl)
    rw [sum_image fun i a j b e => Int.ext_ediv_emod e ((mem_filter.1 a).2.trans (mem_filter.1 b).2.symm)]
    refine sum_le_sum fun i a => ?_
    rw [show θ + k * (2 * r) + (i / n : ℤ) * π = θ + (i % n + n * (i / n) : ℤ) * (2 * r) by rw [(mem_filter.1 a).2, e]; push_cast; field_simp; ring,
      Int.emod_add_mul_ediv]; exact le_abs_self _
  have main {i j : ℤ} (l : i ≤ j) : τ.above (θ + i * (2 * r)) (M w) - τ.above (θ + j * (2 * r)) (M w) ≤
      (σ.above (θ + i * (2 * r) - r) G - σ.above (θ + j * (2 * r) + r) G) / cos r + ε := by
    have a := (le_div_iff₀ (by positivity)).1 (sum (Icc i j))
    rw [sum_sub_distrib] at a
    linear_combination a + (sum_mesh τ m θ (M w) l).1 + (sum_mesh σ m θ G l).2 / cos r + tan r * τ.h_nonneg (θ + j * (2 * r)) (M w) +
      2 * (∑ n ∈ Icc i j, σ.h (θ + n * (2 * r)) G) * tan_eq_sin_div_cos r
  obtain ⟨j, j0, top⟩ := ((eventually_ge_atTop 0).and ((tendsto_atTop_add_const_left _ θ
    (tendsto_intCast_atTop_atTop.atTop_mul_const (mul_pos two_pos r0))).eventually (τ.above_atTop (M w)))).exists
  obtain ⟨i, i0, bot⟩ := ((eventually_le_atBot 0).and ((tendsto_atBot_add_const_right _ π (tendsto_atBot_add_const_left _ θ
    ((tendsto_intCast_atBot_iff.2 tendsto_id).atBot_mul_const (mul_pos two_pos r0)))).eventually (τ.below_atBot (M w)))).exists
  have a := main j0; have b := main i0
  simp only [Int.cast_zero, zero_mul, add_zero, id] at a b bot
  exact ⟨by linear_combination a + top + σ.above_nonneg (θ + j * (2 * r) + r) G / cos r, by
    linear_combination b + τ.above_add_below θ (M w) - τ.above_add_below (θ + i * (2 * r)) (M w) + bot +
      (σ.above_le_mass (θ + i * (2 * r) - r) G - σ.above_add_below (θ + r) G) / cos r⟩

theorem tails (θ) {ε} (pos : 0 < ε) : ∀ᶠ w in l, τ.above θ (M w) ≤ σ.above θ G + ε ∧ τ.below (θ + π) (M w) ≤ σ.below (θ + π) G + ε := by
  have t := tendsto_const_div_atTop_nhds_zero_nat (π / 2)
  have c := (continuous_cos.tendsto' 0 1 cos_zero).comp t
  have k (a : ℝ) := (((t.mul_const (σ.mass G)).const_add a).div c one_ne_zero).eventually_le_const (u := a + ε / 2) (by simpa)
  obtain ⟨n, two, c0, a, b⟩ := ((eventually_ge_atTop 2).and ((c.eventually_const_lt one_pos).and ((k (σ.above θ G)).and (k (σ.below (θ + π) G))))).exists
  have r0 : 0 ≤ π / 2 / n := by positivity
  simp only [Pi.div_apply, Function.comp_apply] at a b c0
  refine (h.mesh θ two rfl (half_pos pos)).mono fun w h => ⟨?_, ?_⟩
  · linear_combination h.1 + a + σ.above_le_add G (sub_le_self θ r0) / cos (π / 2 / n)
  · linear_combination h.2 + b + σ.below_le_add G (show θ + π ≤ θ + π / 2 / n + π by linarith) / cos (π / 2 / n)

theorem wide (p : wide σ θ G < b) : ∀ᶠ w in l, wide τ θ (M w) ≤ b := by
  filter_upwards [h.tails θ (half_pos (sub_pos.2 p)), h.tails (θ - π) (half_pos (sub_pos.2 p))] with w x y
  simp only [sub_add_cancel, Transport.wide] at x y ⊢; linarith [x.1, y.2]

theorem mass (p : σ.mass G < b) : ∀ᶠ w in l, τ.mass (M w) ≤ b :=
  (h.tails 0 (sub_pos.2 p)).mono fun w x => by linarith [x.1, x.2, τ.above_add_below 0 (M w), σ.above_add_below 0 G]

theorem lin {ε} (pos : 0 < ε) : ∀ᶠ w in l, ∀ t, |τ.lin t (M w) - σ.lin t G| ≤ ε := by
  have k (t) : ∀ᶠ w in l, |τ.lin t (M w) - σ.lin t G| ≤ ε / 2 := (h t _ (half_pos pos)).mono fun w near => by
    obtain ⟨i, a, b⟩ := ((tendsto_atBot_add_const_left _ t ((tendsto_intCast_atBot_iff.2 tendsto_id).atBot_mul_const pi_pos)).eventually
      ((τ.χ_atBot (M w)).and (σ.χ_atBot G))).exists
    obtain ⟨j, l, c, d⟩ := ((eventually_ge_atTop i).and ((tendsto_atTop_add_const_left _ t (tendsto_intCast_atTop_atTop.atTop_mul_const pi_pos)).eventually
      ((τ.χ_atTop (M w)).and (σ.χ_atTop G)))).exists
    refine le_trans (le_of_eq_of_le (b := |τ.χ (t + j * π) (M w) - σ.χ (t + j * π) G|) ?_ ?_) (near (Ico i j))
    · simp only [c, d, sin_add_int_mul_pi, cos_add_int_mul_pi, mul_assoc, ← mul_sub]; simp [Angles.lin]
    clear c d
    induction j, l using Int.leInduction with
    | base => simp only [id] at a b; simp [a, b]
    | succ j l k =>
      grw [← insert_Ico_right_eq_Ico_add_one l, sum_insert (by simp), ← k, ← abs_sub]; refine (congrArg abs ?_).le
      simp only [Angles.h, Int.cast_add, Int.cast_one, add_one_mul, add_assoc]; ring
  filter_upwards [k 0, k (π / 2)] with w a b t
  grw [show τ.lin t (M w) - σ.lin t G = cos t * (τ.lin 0 (M w) - σ.lin 0 G) + sin t * (τ.lin (π / 2) (M w) - σ.lin (π / 2) G) by simp [Angles.lin]; ring,
    abs_add_le, abs_mul, abs_mul, abs_cos_le_one, abs_sin_le_one]; linarith

end Approaches
end SteinbergForms.Descent.Transport
