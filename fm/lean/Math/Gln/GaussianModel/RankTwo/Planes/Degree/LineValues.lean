import Gln.GaussianModel.RankTwo.Planes.Degree.DegreeCount
import Gln.GaussianModel.RankTwo.Planes.Degree.CongruentDirections
import Gln.GaussianModel.RankTwo.Planes.Degree.ScaleSeparation
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Primes

namespace RankTwoForms.Planes.Rules
open GaussianFoundations Maass Lattices Real Filter Degree
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (Y : Rules W) {s w r : Leg} {h ε : ℝ}

variable (W) in
theorem _root_.RankTwoForms.Planes.exists_depthDiv (Z : Finset ℤ) {θ} (o : 0 < θ) (R : ℕ) : ∃ C, ∀ᶠ ζ : ℕ in atTop, ∃ V : Z → L.Div, Pairwise (fun z u => V z ⊓ V u = 0) ∧
    ∀ z, Modulus W (V z) ∧ θ * (log ζ - C) ≤ ddeg (V z) ∧ Divides W (V z) θ (ζ - z) ∧ ∃ D : Depths, D.Divides R (ζ - z.1) ∧ V z = θ • depthDiv W D := by
  obtain ⟨C, H⟩ := exists_generic' (fun z : Z => z.1) 1 (by simp) (fun t u n => by simpa using n.symm) R
  use C
  filter_upwards [H, (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop C] with ζ ⟨D, dis, H⟩ big
  simp only [Pi.one_apply, one_mul, ← degree_depthDiv (W := W)] at H
  exact ⟨fun z => θ • depthDiv W (D z), fun i j ne => smul_inf_smul o.le (depthDiv_inf (H i).2.nonneg (H j).2.nonneg (dis ne)), fun z =>
    ⟨(modulus_depthDiv (H z).2.nonneg ((sub_pos.2 big).trans_le (H z).1)).smul o, by grw [(H z).1, map_smul, smul_eq_mul],
      fun _ r => by simpa using (H z).2.vanishes r, _, (H z).2, rfl⟩⟩

noncomputable def along (B : G) (s w : Leg) (t : ℤ) : L.Sub Unit := Y.val ⟨B * upper (t : Adele), s, w, 0⟩

theorem agrees {B} {Z : Finset ℤ} (l : (w : ℝ) ≤ s) (k : 0 < h) (e : 0 ≤ ε) (small : 16 * (Y.C * h) ≤ ε ^ 2)
    (x : ∀ t ∈ Z, Y.ex ⟨B * upper (t : Adele), s, w, 0⟩ ≤ 6 * (Y.C * h)) : Agrees W (Y.along B s w) Z (h * w) ε := by
  have q := w.pos
  obtain ⟨C, H⟩ := exists_depthDiv W Z (mul_pos k q) ⌊(s : ℝ) / w⌋₊
  have c := Y.C_pos
  have T := (tendsto_atTop_add_const_right _ (-C) (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop (mul_pos k q)
  use C
  filter_upwards [H, eventually_all.2 fun t : Z => (T.atTop_mul_const (mul_pos c k)).eventually_ge_atTop (Y.C * (8 * s * log (size (B * upper (t : Adele)))))]
    with ζ ⟨V, d, H⟩ big
  refine ⟨V, d, fun t => ?_⟩
  obtain ⟨m, deg, div, D, con, E⟩ := H t
  have := le_of_mul_le_mul_left (c := Y.C * h) ((Y.mul_defect_le m (Problem.size_line l)).trans ((big t).trans (by gcongr; exact deg))) m.pos
  have near := Y.distAt_le m (E ▸ Depths.Divides.exact (B := B) (γ := .upper t.1) (γ' := .upper (ζ : ℤ)) (by simpa using con) l le_rfl k.le).congruent
  rw [ofInt_upper, ofInt_upper, map_intCast, map_intCast] at near
  exact ⟨m, div, deg, le_of_sq_le_sq (near.trans (by linarith [x t t.2])) e⟩

theorem exists_takes (B) {g} (l : (1 : ℝ) ≤ r) (k : 0 < h) (e : 0 ≤ ε) (small : 16 * (Y.C * h) ≤ ε ^ 2) (x : ∀ w, Y.ex ⟨g, r * w, w, 0⟩ ≤ Y.C * h) :
    ∃ c > (0 : ℝ), ∀ᶠ p : RayPrime in cofinite, ∀ m : ℕ, m ≤ c * p + 1 → ∀ R : Leg, (1 : ℝ) ≤ R → Beside h p.leg (R / r) → ∀ w : Leg, ∃ Z,
      Takes W p (h * w) ε m (Y.along B (R * w) w) Z (Y.val ⟨g, r * w, w, 0⟩) ∧ Agrees W (Y.along B (R * w) w) Z (h * w) ε := by
  obtain ⟨c, o, H⟩ := exists_nodes' W B g l k
  have C := mul_pos Y.C_pos k
  use c, o
  filter_upwards [H, Y.eventually_defect (P := ⟨g, r, 1, 0⟩) k C] with p H d m le R big near w
  obtain ⟨Z, card, dis, H⟩ := H m le R near
  have v := modulus_power (W := W) (p := p) (mul_pos k w.pos)
  replace d := d w
  simp only [Problem.scale_mk, mul_comm w, mul_comm (w : ℝ), one_mul] at d
  have con t m := H t m w
  refine ⟨Z, ⟨card, dis, fun t m => ?_⟩, Y.agrees (by rw [Leg.coe_mul]; exact le_mul_of_one_le_left w.pos.le big) k e small fun t m => ?_⟩
  · rw [distAt_comm v.1]; exact le_of_sq_le_sq ((Y.distAt_le v (con t m)).trans (by linarith [x w])) e
  · linarith [(le_add_of_nonneg_right (Y.defect_nonneg ..)).trans (Y.local_le v (con t m)), x w]

end RankTwoForms.Planes.Rules
