import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.BallIntersectionNumbers
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Recursion
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.NefProperty
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.IntersectionNumbers

noncomputable section
namespace RankTwoForms.Hybrid.Origins₃
open GaussianFoundations GaussianFoundations.Galois Maass Multi Filter Finset Surf
open scoped Nat
variable {A A' : Multi} {n q : ℕ} [NeZero n] (O : Origins₃ A) (u : ℕ → ℕ) (B : Ball) (l : Fin q → Fin n)

def ballCurve (g : Fin q → ℝ) (T : (A.upow (nestedTupleUltrafilter n q)).Test n) : ℝ := -∑ b, g b / (2 * l b + 1)! *
  Cyc.deg _ ((T.f.ns (O.ballAt u B (fun b => Iic (l b)) b)).cyc ^ (2 * (l b).1 + 1) * (∏ k ∈ (Iic (l b))ᶜ, T.B.pt u k) * (NS.cls (T.B.scaled u n) T.X).cyc)

def curve (x : ∀ j : Fin n, (A.S j).SystemClass₂) (w : Fin n → ℝ) (g : Fin q → ℝ) : (A.upow (nestedTupleUltrafilter n q)).Test n → ℝ :=
  O.ballCurve u B l g + ∑ j, w j • slot u j ((A.diag _).cl j (x j))

theorem ballCurve_smul (c : ℝ) (g) : O.ballCurve u B l (c • g) = c • O.ballCurve u B l g := by
  ext; simp only [ballCurve, Pi.smul_apply, smul_eq_mul, mul_neg, mul_sum, mul_div_assoc, mul_assoc]

theorem curve_smul (c : ℝ) (x w g) : O.curve u B l x (c • w) (c • g) = c • O.curve u B l x w g := by
  simp only [curve, ballCurve_smul, smul_add, smul_sum, Pi.smul_apply, smul_assoc]

theorem curve_add (x w g g') : O.curve u B l x w (g + g') = O.curve u B l x w g + O.ballCurve u B l g' := by
  ext; simp only [curve, ballCurve, Pi.add_apply, add_div, add_mul, sum_add_distrib]; ring

def IsPower (x : ∀ j : Fin n, (A.S j).SystemClass₂) (w : Fin n → ℝ) (g : Fin q → ℝ) : Prop := ∃ ξ : NS ((A.upow (nestedTupleUltrafilter n q)).scaled u n), Steady ξ ∧ ∃ κ ≥ 0,
  ∀ {L} (f : (A.upow (nestedTupleUltrafilter n q)).Hom L) (ζ), gamma (f.comp (A.diag _)) l (fun b => f.ns (O.ballAt u B (fun b => Iic (l b)) b)) x w g ζ =
    κ * Cyc.deg _ ((f.ns ξ).cyc ^ (2 * n - 1) * ζ.cyc)

variable {O u B l} {x : ∀ j : Fin n, (A.S j).SystemClass₂} {D : ℝ}

theorem sum_dot_le (nef : ∀ j, Nef (x j)) (norm : ∀ j, ‖x j‖ ≤ 2) (d : ∀ j, (O.of j).degree B ≤ D) {W : Fin n → ℝ} {c} (c0 : 0 ≤ c) (w : ∀ i, W i ≤ c) (s) :
    ∑ i ∈ s, W i * dot (x i) ((A.S i).cls ((O.of i).prod B.members)) ≤ n * (c * (4 * D)) := by
  have := ((O.of 0).degree_nonneg B).trans (d 0)
  refine (sum_le_card_nsmul s _ (c * (4 * D)) fun i _ => ?_).trans (by rw [nsmul_eq_mul]; gcongr; simpa using s.card_le_univ)
  have y := nef_cls (S := A.S i) ((O.of i).prod B.members)
  have a (k) : (x i).1 k ≤ 2 := (le_abs_self _).trans ((norm_le_pi_norm _ k).trans ((norm_fst_le _).trans (norm i)))
  have : ((A.S i).cls ((O.of i).prod B.members)).1 1 + ((A.S i).cls ((O.of i).prod B.members)).1 0 ≤ D := by simpa [Origin₃.degree] using d i
  exact mul_le_mul (w i) (by nlinarith [(nef i).dot_le y, a 0, a 1, y.fst_nonneg 0, y.fst_nonneg 1]) ((nef i).dot_nonneg y) c0

namespace Small
variable (h : O.Small B) (pos : ∀ i, 0 < u i) (top : Tendsto u (hyperfilter ℕ) atTop)
include pos top

theorem _root_.RankTwoForms.Hybrid.Origins₃.curve_apply (nef : ∀ j, Nef (x j)) (w g T) : O.curve u B l x w g T =
    gamma (T.f.comp (A.diag _)) l (fun b => T.f.ns (O.ballAt u B (fun b => Iic (l b)) b)) x w g (NS.cls (T.B.scaled u n) T.X) := by
  rw [gamma_apply, curve, Pi.add_apply, ballCurve, neg_add_eq_sub, Finset.sum_apply]
  congr 2 with j
  rw [Pi.smul_apply, slot_eq pos top j (((A.diag _).change j).nef (nef j)), smul_eq_mul]
  congr 6; exact (Ground.Hom.cl_comp (T.f.ground j) ((A.diag _).ground j) _).symm

theorem _root_.RankTwoForms.Hybrid.Origins₃.IsPower.mem {w g} {c : ℝ} (k : O.IsPower u B l x w g) (nef : ∀ j, Nef (x j)) (c0 : 0 ≤ c) :
    c • O.curve u B l x w g ∈ (A.upow (nestedTupleUltrafilter n q)).curves u n := by
  obtain ⟨ξ, s, κ, k, e⟩ := k
  convert Submodule.smul_mem _ ⟨c * κ, by positivity⟩ (s.mem_curves pos) using 1
  funext T; rw [Pi.smul_apply, curve_apply pos top nef, e]; exact (mul_assoc ..).symm

omit pos top in
theorem _root_.RankTwoForms.Hybrid.Origins₃.IsPower.monotone {w g} (k : O.IsPower u B l x w g) :
    Monotone (gamma (A.diag _) l (O.ballAt u B fun b => Iic (l b)) x w g) := fun a b le => by
  obtain ⟨ξ, s, κ, k, e⟩ := k
  replace e := e (Multi.id _)
  simp only [Hom.numericalMap_id, mul_comm (_ ^ _)] at e
  exact (e a).trans_le ((mul_le_mul_of_nonneg_left (Cyc.deg_mul_mono le ((Cyc.Moving.of s.nef).pow _)) k).trans (e b).ge)

include h

theorem curve_ballCurve (f : A.Hom A') (g) : (f.upow _).curve (O.ballCurve u B l g) = (O.map f).ballCurve u B l g := by
  funext T
  have (b : Fin q) : (T.f.comp (f.upow _)).ns (O.ballAt u B (fun b => Iic (l b)) b) = T.f.ns ((O.map f).ballAt u B (fun b => Iic (l b)) b) := by
    rw [Hom.neronSeveri_comp, ballAt, ← Hom.neronSeveri_comp _ (f.upow _), ← centre_comp_ultrapower, Hom.neronSeveri_comp, h.neronSeveri_ball₂ nonempty_Iic pos top]
  simp only [Hom.curve, ballCurve, this]

theorem isPower {v ρ : ℝ} {R π Y : ℕ → ℝ} {t : Fin q → ℝ} (mono : Monotone l) (s : Sized x (v * R ·)) (norm : ∀ j, ‖x j‖ ≤ 2)
    (d : ∀ j, (O.of j).degree B ≤ D) (v2 : 1 / 2 ≤ v) (r : ρ ∈ Set.Ioo 0 1) (t0 : ∀ b, 0 ≤ t b) (thin : ∀ b, 64 * n * D * t b < ρ ^ n)
    (mass : ∀ j : Fin n, ∑ b with l b = j.1, t b ^ (2 * j.1 + 2) * O.mass u (Iic (l b)) B = π j * ρ ^ j.1 * v ^ (j.1 + 1))
    (p : ∀ j ≠ 0, π j = 1 - ρ) (y : ∀ j, Y j ∈ Set.Icc (1 / 8) 1) (lin : ∀ j, ρ * Y (j + 1) + π j ≤ Y j * R j) :
    O.IsPower u B l x (fun j => ρ ^ j.1 / v) fun b => t b ^ (2 * (l b).1 + 1) / v ^ ((l b).1 + 1) := by
  have ⟨r0, r1⟩ := r
  have v0 : 0 < v := by linarith
  have R0 (j) : 0 < R j := pos_of_mul_pos_right (s.pos j) v0.le
  obtain ⟨w, c, one, k⟩ := Recursion.exists_scales r R0 (fun j => ⟨by linarith [(y j).1], (y j).2⟩) p lin
  choose w0 c0 next root low using k
  have s' : Sized (fun j => (w j / R j) • x j) fun j => v * (w j ^ 2 / R j) :=
    ⟨fun j => (s.nef j).smul (div_pos (w0 j) (R0 j)).le, fun j => mul_pos v0 (div_pos (pow_pos (w0 j) 2) (R0 j)), fun j => by
      have := R0 j; rw [dot_smul_left, dot_smul_right, s.sq]; field_simp⟩
  have prod (j) : ∏ i ∈ range (j + 1), v * (w i ^ 2 / R i) = v ^ (j + 1) * c j ^ (2 * j + 1) := by rw [prod_mul_distrib, root, prod_const, card_range]
  have U (j) (k : j ≤ n) : room l (fun b => O.mass u (Iic (l b)) B) (fun b => c (l b) * t b) (fun j => v * (w j ^ 2 / R j)) j = ρ ^ j * w j := by
    induction j with
    | zero => simp [one]
    | succ j e =>
      have := c0 j
      rw [room_succ, e (by omega), prod, sum_congr rfl fun b k => by rw [(mem_filter.1 k).2, mul_pow, mul_assoc], ← mul_sum, mass ⟨j, k⟩, ← next j]
      field_simp; ring
  have N : (⊤ : Fin n).1 + 1 = n := by have := NeZero.pos n; simp; omega
  have st := h.steady_tower pos top s' mono (t := fun b => c (l b) * t b) (fun b => mul_nonneg (c0 _).le (t0 b)) (j := ⊤) (fun _ => le_top) fun b => by
    have := c0 (l b)
    have := t0 b
    rw [U _ (l b).2, sum_congr rfl (g := fun i : Fin n => ρ ^ i.1 / v * dot (x i) ((A.S i).cls ((O.of i).prod B.members))) fun i _ => by
      have := w0 i; have := R0 i; rw [U _ i.2.le, dot_smul_left]; field_simp]
    calc _ ≤ c (l b) * t b * (n * (2 * (4 * D))) := by
          gcongr; exact sum_dot_le s.nef norm d zero_le_two (fun i => (div_le_iff₀ v0).2 ((pow_le_one₀ r0.le r1.le).trans (by linarith))) _
      _ < ρ ^ n * (1 / 8 * c (l b)) := by nlinarith [thin b]
      _ ≤ _ := mul_le_mul (pow_le_pow_of_le_one r0.le r1.le (l b).2) (le_trans (by gcongr; exact (y _).1) (low _)) (by positivity) (by positivity)
  obtain ⟨κ, e, k0⟩ : ∃ κ, κ = (2 * (⊤ : Fin n) + 1)! * ∏ i ∈ range ((⊤ : Fin n) + 1), v * (w i ^ 2 / R i) ∧ 0 < κ :=
    ⟨_, rfl, mul_pos (by positivity) (prod_pos fun i _ => s'.pos i)⟩
  refine ⟨_, st, κ⁻¹, by positivity, fun f ζ => ?_⟩
  have := (h.placed pos top mono f).deg_curve s' (fun b => c (l b) * t b) (j := ⊤) (fun _ => le_top) ζ
  rw [← e, show 2 * (⊤ : Fin n).1 + 1 = 2 * n - 1 by omega, show (Iic (⊤ : Fin n))ᶜ = ∅ by simp, prod_empty, mul_one] at this
  simp only [← Hom.numericalMap_pullback pos top _ _ (s'.nef _), Hom.neronSeveri_comp] at this ⊢
  rw [map_sub, map_sum, map_sum]
  simp only [map_smul f.ns]
  rw [this, inv_mul_cancel_left₀ k0.ne', gamma_apply, gamma_apply]
  congr 2 with i
  · have := w0 i; have := R0 i
    simp only [mem_Iic, le_top, ite_true, U _ i.2.le, map_smul, NS.coe_smul, smul_mul_assoc, smul_eq_mul]; field_simp
  · have := c0 (l i)
    rw [prod, mul_pow]; congr 2; field_simp

end Small
end RankTwoForms.Hybrid.Origins₃
