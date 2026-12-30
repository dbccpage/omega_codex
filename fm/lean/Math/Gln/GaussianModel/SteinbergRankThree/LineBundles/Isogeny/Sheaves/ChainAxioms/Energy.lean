import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.IncrementAndSpread
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
namespace SteinbergRankThree.Isogeny.Sheaf
open GaussianFoundations Lin.Sub MeasureTheory Filter Topology ENNReal
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] {ν ι α : Type} [Fintype ν] [Fintype ι] {τ : Bool → ℍ}
  {V : ι → Twist τ ν} {A B S T : Subsheaf K ν ι} {Z Z' : Cls ν} {u v c : ℝ}

theorem netGain_smul (h : 0 < c) (v u) : netGain V A B (c • Z) (c * v) (c * u) = c * netGain V A B Z v u := by
  simp only [netGain, gain_smul h.le, mul_le_mul_iff_right₀ h, Cls.deg_smul]; split <;> ring

theorem energy_smul (h : 0 < c) (v) : energy V A B (c • Z) (c * v) = .ofReal (c ^ 2) * energy V A B Z v := by
  rw [energy_def, ← Real.smul_map_volume_mul_left h.ne', lintegral_smul_measure, (measurableEmbedding_mulLeft₀ h.ne').lintegral_map]
  simp only [netGain_smul h, sq, ofReal_mul h.le, abs_of_pos h, lintegral_const_mul' _ _ ofReal_ne_top, energy_def, smul_eq_mul]; ring

theorem energy_le_integral {f : ℝ → ℝ} (i : Integrable f) (p : ∀ u, 0 ≤ f u) (h : ∀ u, netGain V A B Z v u ≤ f u) :
    energy V A B Z v ≤ .ofReal (2 * ∫ u, f u) := by
  rw [ofReal_mul zero_le_two, ofReal_ofNat, energy_def, ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ p)]; gcongr; exact h _

theorem energy_self (a : Algebraic V A) (Z v) : energy V A A Z v = 0 := by
  simpa using energy_le_integral (V := V) (A := A) (B := A) (Z := Z) (v := v) (integrable_zero ..) (fun _ => le_rfl) fun u =>
    sub_nonpos.2 <| gain_le a le_rfl fun S s => by simp only [s.2.2.antisymm s.2.1, deg_of_sub]; simp

theorem energy_zero (a : Algebraic V A) (l : A ≤ B) : energy V A B 0 0 = 0 := by
  have o (M : Cls ν) : M.deg 0 = 0 := M.degL.map_zero
  simpa using energy_le_integral (V := V) (A := A) (B := B) (Z := 0) (v := 0) (integrable_zero ..) (fun _ => le_rfl) fun u =>
    sub_nonpos.2 <| gain_le a l fun S s => by simp only [o]; split <;> nlinarith [rk_mono s.2.1, rk_mono s.2.2]

theorem pair_le_spread (l : A ≤ B) (n : spread V A B Z ≠ ⊤) (s : Finset α) (t d r : α → ℝ) (hd : ∑ k ∈ s, d k = (cls V B - cls V A).deg Z)
    (hr : ∑ k ∈ s, r k = rk B - rk A) (h : ∀ w u, ∑ k ∈ s with w ≤ t k, (d k - u * r k) ≤ gain V A B Z u) (p : 0 < c) :
    2 * c * ∑ k ∈ s, t k * (d k - (cls V B - cls V A).deg Z / (rk B - rk A) * r k) ≤ (spread V A B Z).toReal + c ^ 2 * ∑ k ∈ s, r k * t k ^ 2 := by
  rw [← sub_le_iff_le_add, ← ofReal_le_iff_le_toReal n, spread_eq_energy l]
  generalize (cls V B - cls V A).deg Z / (rk B - rk A) = v
  refine le_trans (le_of_eq ?_) (sum_le_energy s (c * t · + v) d r hd hr (fun u => ?_) v)
  · simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]; congr! 2; ring
  · simpa only [div_le_iff₀' p, sub_le_iff_le_add] using h ((u - v) / c) u

variable [Complete K]

theorem energy_convex (a : Algebraic V A) (l : A ≤ B) (z : Z.Nonneg) (z' : Z'.Nonneg) {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) (e : x + y = 1) :
    energy V A B (x • Z + y • Z') v ≤ .ofReal x * energy V A B Z v + .ofReal y * energy V A B Z' v := by
  simp only [energy_def, mul_left_comm _ (2 : ℝ≥0∞), ← mul_add, ← lintegral_const_mul' _ _ ofReal_ne_top]
  rw [← lintegral_add_left ((measurable_netGain a l z v).const_mul _)]; gcongr 2 * ∫⁻ u, ?_ with u
  rw [← ofReal_mul p, ← ofReal_mul q]; refine (ofReal_le_ofReal ?_).trans ofReal_add_le
  have := gain_add a l (z.smul p) (z'.smul q) (x * u) (y * u)
  rw [← add_mul, e, one_mul, gain_smul p, gain_smul q] at this
  simp only [netGain, Cls.deg_add, Cls.deg_smul]; split
  · linear_combination this - u * (rk B - rk A) * e
  · linarith

theorem energy_split (a : Algebraic V A) (b : Algebraic V B) (s : S ∈ between V A B) (z : Z.Nonneg) (v) :
    energy V A B Z v ≤ energy V A S Z v + energy V S B Z v := by
  simp only [energy_def, ← mul_add, ← lintegral_add_left (measurable_netGain a s.2.1 z v)]
  gcongr 2 * ∫⁻ u, ?_ with u; refine (ofReal_le_ofReal ?_).trans ofReal_add_le
  simp only [netGain, deg_of_sub]; split <;> linarith [gain_split a b s z u]

theorem semicontinuous_energy (a : Algebraic V A) (l : A ≤ B) {Z : ℝ → Cls ν} (c : Continuous Z) (z : ∀ t, (Z t).Nonneg) (v) :
    LowerSemicontinuous fun t => energy V A B (Z t) v := by
  have d (M : Cls ν) : Continuous fun t => M.deg (Z t) := M.degL.continuous_of_finiteDimensional.comp c
  have g (u) : LowerSemicontinuous fun t => gain V A B (Z t) u := fun t y h => by
    obtain ⟨_, ⟨S, s, rfl⟩, k⟩ := exists_lt_of_lt_csSup (by exact ⟨_, A, ⟨a, le_rfl, l⟩, rfl⟩) h
    filter_upwards [(((d _).sub continuous_const).tendsto t).eventually_const_lt k] with t k using k.trans_le (le_gain (z t) s u)
  have n (u) : LowerSemicontinuous fun t => ENNReal.ofReal (netGain V A B (Z t) v u) :=
    continuous_ofReal.comp_lowerSemicontinuous
      ((g u).add (Continuous.if_const _ ((d _).sub continuous_const) continuous_const).neg.lowerSemicontinuous) ofReal_mono
  refine (ENNReal.continuous_const_mul ofNat_ne_top).comp_lowerSemicontinuous (lowerSemicontinuous_iff_le_liminf.2 fun t => ?_) mul_right_mono
  exact (lintegral_mono fun u => (n u).le_liminf t).trans (lintegral_liminf_le fun t => measurable_netGain a l (z t) v)

theorem energy_le_sq (a : Algebraic V A) (b : Algebraic V B) (l : A ≤ B) (z : Z.Nonneg) (p : 0 ≤ c) (h : ∀ S ∈ between V A B,
    (cls V S - cls V A).deg Z ≤ (v + c) * (rk S - rk A) ∧ (v - c) * (rk B - rk S) ≤ (cls V B - cls V S).deg Z) :
    energy V A B Z v ≤ .ofReal (c ^ 2 * (rk B - rk A)) := by
  simp only [deg_of_sub] at h
  obtain ⟨x, e⟩ : ∃ x, x * (2 * c) = (cls V B).deg Z - (cls V A).deg Z - (v - c) * (rk B - rk A) := ⟨_, div_mul_cancel_of_imp fun o => by
    obtain rfl : c = 0 := by linarith
    linarith [(h A ⟨a, le_rfl, l⟩).2, (h B ⟨b, l, le_rfl⟩).1]⟩
  obtain ⟨i, j⟩ := integral_moveGain ((v + c) * x) x v (v + c)
  obtain ⟨i', j'⟩ := integral_moveGain ((v - c) * (rk B - rk A - x)) (rk B - rk A - x) v (v - c)
  refine ((fun k => energy_le_integral (i.add i') (fun u => (netGain_nonneg a b l z v u).trans (k u)) k) fun u => ?_).trans_eq ?_
  · refine sub_le_iff_le_add.2 (gain_le a l fun S s => ?_)
    obtain ⟨m, n⟩ := h S s; have r := rk_mono s.2.1; have r' := rk_mono s.2.2
    clear h i j i' j'
    simp only [Pi.add_apply, moveGain, deg_of_sub]
    rcases le_total x (rk S - rk A) with o | o <;> split_ifs <;> nlinarith
  · rw [integral_add' i i', j, j']; congr 1; ring
