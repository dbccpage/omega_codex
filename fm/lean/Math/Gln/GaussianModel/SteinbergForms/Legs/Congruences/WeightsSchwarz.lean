import Gln.GaussianModel.SteinbergForms.Legs.Congruences.IntegralAutomorphisms

noncomputable section

namespace SteinbergForms.Legs.Congr
open Abelian MvPowerSeries
open scoped NNReal

variable {ι : Type} {K : Type} [Field K] {v : Valuation K ℝ≥0} {w : ι → ℝ} {ν ν' κ κ' : ℝ} {f g : MvPowerSeries ι K} {ϖ : ℝ≥0} {L Z : Germ ι ι K}

def Van (w : ι → ℝ) (ν : ℝ) (f : MvPowerSeries ι K) : Prop := ∀ d : ι →₀ ℕ, Finsupp.weight w d < ν → coeff d f = 0

def Adapted (w : ι → ℝ) (L : Germ ι ι K) : Prop := ∀ i, Van w (w i) (L i)

theorem Van.mono (h : Van w ν f) (l : ν' ≤ ν) : Van w ν' f := fun d k => h d (k.trans_le l)

def disc (ϖ : ℝ≥0) (κ : ℝ) (w : ι → ℝ) (i : ι) : ℝ≥0 := ϖ ^ (κ * w i)

@[simp] theorem disc_zero : disc ϖ 0 w = 1 := by ext1; simp [disc]

theorem le_weight (p : ∀ i, 0 < w i) {d : ι →₀ ℕ} {i} (h : d i ≠ 0) : w i ≤ Finsupp.weight w d := Finsupp.le_weight_of_ne_zero (fun i => (p i).le) h

theorem degree_le_weight (l : ∀ i, ν ≤ w i) (d : ι →₀ ℕ) : d.degree * ν ≤ Finsupp.weight w d := by
  induction d using exponent_induction with
  | zero => simp
  | step d i ih => simpa [add_mul, Finsupp.weight_single] using add_le_add ih (l i)

variable [Fintype ι]

theorem rad_disc (p : 0 < ϖ) (d : ι →₀ ℕ) : rad (disc ϖ κ w) d = ϖ ^ (κ * Finsupp.weight w d) := by
  induction d using exponent_induction with
  | zero => simp
  | step d i ih => simp [ih, disc, mul_add, NNReal.rpow_add p.ne', Finsupp.weight_single]

open Classical in
theorem van_iff : Van w ν f ↔ IsBoundedOnPolydisc 1 (disc 2⁻¹ 1 w) (2⁻¹ ^ ν) f := forall_congr' fun d => by
  by_cases h : coeff d f = 0
  · simp [h]
  · rw [Valuation.one_apply_of_ne_zero h, rad_disc (by norm_num), one_mul, one_mul, ← NNReal.coe_le_coe, NNReal.coe_rpow, NNReal.coe_rpow,
      Real.rpow_le_rpow_left_iff_of_base_lt_one (by norm_num) (by norm_num)]
    simp [h]

open Classical in
theorem adapted_iff : Adapted w L ↔ Maps 1 (disc 2⁻¹ 1 w) (disc 2⁻¹ 1 w) L := forall_congr' fun i => by rw [van_iff, disc, one_mul]

theorem Van.mul_left (h : Van w ν f) (p : ∀ i, 0 < w i) (g) : Van w ν (g * f) := by
  have : Van w 0 g := fun d k => (k.not_ge (by simpa using degree_le_weight (fun i => (p i).le) d)).elim
  rw [van_iff] at *
  simpa using this.mul h

theorem Adapted.pull (h : Adapted w L) (k : Van w ν f) : Van w ν (L.pull f) := van_iff.2 ((adapted_iff.1 h).pull (van_iff.1 k))
theorem Adapted.comp (h : Adapted w L) (k : Adapted w Z) : Adapted w (L.comp Z) := fun i => k.pull (h i)

theorem Adapted.inv [DecidableEq ι] (h : Adapted w L) (u : IsUnit (jacobian L)) : Adapted w L.inv := by
  let _ := u.invertible
  have t := Matrix.blockTriangular_inv_of_blockTriangular (M := jacobian L) (b := w) fun i j l => h i _ (by simpa [Finsupp.weight_single] using l)
  refine adapted_iff.2 ((adapted_iff.1 h).inv (Matrix.inv_mul_of_invertible _) (.ofMatrix fun i j => ?_))
  obtain l | l := lt_or_ge (w j) (w i)
  · simp [t l]
  · exact (mul_le_of_le_one_left' (by classical exact Valuation.one_apply_le_one _)).trans (NNReal.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by simpa))

theorem Van.le (h : Van w ν f) (p : 0 < ϖ) (o : ϖ ≤ 1) (l : IsBoundedOnPolydisc v (disc ϖ (κ - κ') w) 1 f) (k : 0 ≤ κ') : IsBoundedOnPolydisc v (disc ϖ κ w) (ϖ ^ (κ' * ν)) f := fun d => by
  obtain a | a := lt_or_ge (Finsupp.weight w d) ν
  · simp [h d a]
  · have := mul_le_mul' (l d) (NNReal.rpow_le_rpow_of_exponent_ge p o (mul_le_mul_of_nonneg_left a k))
    rwa [rad_disc p, mul_assoc, ← NNReal.rpow_add p.ne', ← add_mul, sub_add_cancel, one_mul, ← rad_disc p] at this

theorem IsBoundedOnPolydisc.exists_van {t : ℝ} (l : IsBoundedOnPolydisc v (disc ϖ κ w) (ϖ ^ t) f) (p : 0 < ϖ) (o : ϖ ≤ 1) (k : 0 ≤ κ) (ν) : ∃ g, Van w ν g ∧ IsBoundedOnPolydisc v 1 (ϖ ^ (t - κ * ν)) (f - g) := by
  obtain ⟨g, e⟩ : ∃ g : MvPowerSeries ι K, ∀ d, coeff d g = if Finsupp.weight w d < ν then 0 else coeff d f := ⟨fun _ => _, fun _ => rfl⟩
  refine ⟨g, fun d h => by simp [e, h], le_one_iff.2 fun d => ?_⟩
  rw [map_sub, e]; split_ifs with h
  · rw [sub_zero, NNReal.rpow_sub p.ne', le_div_iff₀ (NNReal.rpow_pos p)]
    exact (mul_le_mul' le_rfl (rad_disc p d ▸ NNReal.rpow_le_rpow_of_exponent_ge p o (mul_le_mul_of_nonneg_left h.le k))).trans (l d)
  · simp

variable (v) in
def Schwarz (ϖ : ℝ≥0) (w : ι → ℝ) (κ κ' : ℝ) (L : Germ ι ι K) : Prop :=
  ∀ ν u f, Van w ν f → IsBoundedOnPolydisc v 1 1 (u * L.pull f) → IsBoundedOnPolydisc v (disc ϖ κ w) (ϖ ^ (κ' * ν)) (u * L.pull f)

theorem Adapted.schwarz (h : Adapted w L) (W : ∀ i, 0 < w i) (p : 0 < ϖ) (o : ϖ ≤ 1) (k : 0 ≤ κ) : Schwarz v ϖ w κ κ L := fun _ u _ a l =>
  ((h.pull a).mul_left W u).le p o (by simpa) k

theorem schwarz_of_maps [DecidableEq ι] (h : Adapted w (L.comp Z.inv)) (j : jacobian Z = 1) (m : Maps v (disc ϖ κ w) (disc ϖ κ w) Z)
    (m' : Maps v (disc ϖ (κ - κ') w) (disc ϖ (κ - κ') w) Z) (W : ∀ i, 0 < w i) (p : 0 < ϖ) (o : ϖ ≤ 1) (k : 0 ≤ κ') (k' : κ' ≤ κ) :
    Schwarz v ϖ w κ κ' L := fun ν u f a l => by
  have V : Van w ν (Z.inv.pull (u * L.pull f)) := by rw [map_mul, ← Germ.comp_pull]; exact (h.pull a).mul_left W _
  have := m.pull (V.le p o ((m'.inv (A := 1) (by simp [j]) (by simpa using Maps.id)).pull
    (l.anti fun i => NNReal.rpow_le_one o (mul_nonneg (sub_nonneg.2 k') (W i).le))) k)
  rwa [← Germ.comp_pull, Germ.inv_comp (j ▸ isUnit_one), Germ.id_pull] at this

end SteinbergForms.Legs.Congr
