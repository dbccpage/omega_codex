import Gln.GaussianModel.Foundations.Lines.Closure.UltralimitSpace
import Gln.GaussianModel.Foundations.Lines.LatticeModel.Main
import Gln.GaussianModel.Foundations.Lines.Points.Main
import Gln.GaussianModel.Foundations.Lines.Graph.Main

noncomputable section
namespace GaussianFoundations.Lines
open Galois Space Model
open NewPoints (onLeft)
variable {Ω : Lin} [Tensor Ω] [Complete Ω]

namespace Closure
variable {Λ : Type}

theorem three {L : Type} [CompleteLattice L] [Legs Λ L] {i j k} {T : Tripod L i} {T' : Tripod L j} {T'' : Tripod L k} {D D₁ D₂ 𝔞 u v}
    (h : T.IsGraph T' D) (h₁ : T.IsGraph T'' D₁) (h₂ : T'.IsGraph T'' D₂) (a : proj (T.deg u) (D₁ u) 𝔞 ≤ 𝔞) (b : proj (T'.deg v) (D₂ v) 𝔞 ≤ 𝔞) :
    (𝔞 ⊔ (D₁ u ⊔ D₂ v)) ⊓ (T.deg u ⊓ T'.deg v) ≤ 𝔞 := (h.rem_rem h₁ h₂ u v 𝔞).ge.trans ((proj_mono b).trans a)

theorem pull_le [Finite Λ] [Nonempty Λ] {E : Λ → Space Ω} [∀ i, Nontrivial (E i).Sub] {S T : Set Λ} {F F' G : Space Ω} {c : Chart E S (F.tens F')}
    {d : Chart E T G} {X : F.Sub} {Y} (l : c (X.tens ⊤) ≤ d Y) (e : S = T) {f : G.I → F.I × F'.I} (h : ∀ p, f (d.get p) = c.get p) {σ τ : Site ↪ Site}
    (a : ∀ s, d.sites (σ s) = c.sites (leftHalf s)) (b : ∀ s, d.sites (τ s) = c.sites (rightHalf s)) :
    ((X.1.shift σ).cross (F'.top.shift τ)).pull f ≤ Y.1 := by
  subst e
  obtain ⟨Z, z⟩ := d.exists_placement_eq (c.toPlace.lies (X.tens (⊤ : F'.Sub)).1)
  have m : Z ∈ Set.Icc G.bot G.top := by
    constructor <;> rw [← d.placement_le_placement_iff, z]
    exacts [(d.bot.trans c.bot.symm).trans_le (c.placement_le_placement_iff.2 (X.tens ⊤).2.1), (c.placement_le_placement_iff.2 (X.tens ⊤).2.2).trans (d.top.trans c.top.symm).ge]
  refine le_trans (b := Z) ?_ ((d.le_iff (X := ⟨Z, m⟩)).1 ((congrArg (layers E).induce z).trans_le l))
  rw [← d.placement_le_placement_iff, z]
  refine le_trans ?_ (c.placement_le_placement_iff.2 (le_sup_right.trans (X.val_tens ⊤).ge))
  rw [Place.placement_apply, Ind.shift, Ind.map_pull]
  refine ((c.lift_pull d.toCoords _ rfl h).trans (congrArg c.lift (?_ : _ = (X.1.tens F'.top).map (shiftEmb Ω c.sites)))).le
  rw [Ind.tens_eq, Ind.map_cross, Ind.map_cross]
  congr 1 <;> refine (Ind.shift_shift ..).trans (.trans (congrArg (Ind.shift · _) (DFunLike.ext _ _ ?_)) (Ind.shift_shift ..).symm)
  exacts [a, b]

end Closure

namespace Flags
variable {A : Flags Ω} {D : ℝ → (A.space.tens A.space).Sub} {𝔞 : A.space.Sub}

def IsIdeal (D : ℝ → (A.space.tens A.space).Sub) (𝔞 : A.space.Sub) : Prop :=
  ∀ c, 0 < c → proj ((A.deg c).tens ⊤) (D c) (.tens ⊤ 𝔞) ≤ .tens ⊤ 𝔞

end Flags

namespace Closure
variable {A : Flags Ω} [A.IsLine] {D : ℝ → (A.space.tens A.space).Sub} {𝔞 : A.space.Sub} {c : ℝ}

variable (A) in
theorem exists_line : ∃ B : Line (Model fun _ : Unit × Fin 8 => A.space) (), B.Models A := A.exists_models _ () fun _ => rfl

variable (A) in
theorem rank_deg (c) : (A.deg c).rank = .ofReal (A.unit * c) := by
  have h : A.IsTripod := Flags.IsLine.tripod
  simpa [h.flag_x.top, h.flag_m.top] using h.rank c le_rfl le_rfl

theorem deg_eq_bot (h : c ≤ 0) : A.deg c = ⊥ := by
  rw [← Sub.rank_eq_zero, rank_deg, ENNReal.ofReal_eq_zero]; exact mul_nonpos_of_nonneg_of_nonpos Flags.IsLine.tripod.unit_pos.le h

theorem ideal (h : A.IsIdeal D 𝔞) (c) : (.tens ⊤ 𝔞 ⊔ D c) ⊓ (A.deg c).tens ⊤ ≤ .tens ⊤ 𝔞 :=
  (lt_or_ge 0 c).elim (h c) fun l => by simp [deg_eq_bot l]

theorem isCompl_step (a : A.Point) (c) : IsCompl (A.deg c) (a.step c) := by
  obtain ⟨B, h⟩ := exists_line A
  have := ((h.point a).graded 0).isCompl c
  simpa only [isCompl_iff, disjoint_iff, codisjoint_iff, ← (h.leg 0).inj, map_inf, map_sup, map_bot, map_top, Line.Point.graded_deg,
    Line.Point.graded_x, h.step_point, (h.tripod 0).deg] using this

theorem rank_step (a : A.Point) : (A.deg 2 ⊓ a.step 1).rank = (A.deg 1).rank := by
  obtain ⟨B, h⟩ := exists_line A
  have := ((h.point a).graded 0).rank_piece 2 zero_le_one
  rw [rank_deg, ← (h.leg 0).rank_eq, map_inf]
  simpa only [Line.Point.graded_deg, Line.Point.graded_x, Line.Point.graded_unit, h.step_point, (h.tripod 0).deg, h.unit,
    show (2 - 1 : ℝ) = 1 by norm_num] using this

variable (g : A.IsGraph A D)
include g

theorem isIdeal_bot : A.IsIdeal D ⊥ := fun c _ => by
  obtain ⟨B, h⟩ := exists_line A
  have n : (0 : Fin 8) ≠ 1 := by decide
  rw [← (h.pair h n).le_iff, Sub.tens_bot, proj, bot_sup_eq]
  simpa only [map_inf, map_bot, map_top, Chart.pair_tens, inf_top_eq, (h.tripod 0).deg, h.diag g n] using ((B.isGraph n).isCompl c).symm.inf_eq_bot.le

theorem step_inf (a : A.Point) : (A.deg 2 ⊓ a.step 1).tens ⊤ ⊓ D 1 = ⊥ := by
  obtain ⟨B, h⟩ := exists_line A
  obtain ⟨b, ne⟩ := exists_ne (h.point a)
  have n : (0 : Fin 8) ≠ 1 := by decide
  have : (B.tripod 0).deg 2 ⊓ (h.point a).step 0 1 ⊓ B.diag 0 1 1 = ⊥ :=
    (((B.about _ b ne.symm).isGraph n).disjoint (t := 2) (s := 1) (c := 1) (by norm_num)).eq_bot
  rw [← (h.pair h n).inj]
  simpa only [map_inf, map_bot, map_top, Chart.pair_tens, inf_top_eq, h.step_point, (h.tripod 0).deg, h.diag g n] using this

theorem tens_le (c w t) : (A.deg w).tens (A.deg t) ≤ (A.deg c).tens (A.deg (w + t)) ⊔ D c := by
  obtain ⟨B, h⟩ := exists_line A
  have n : (0 : Fin 8) ≠ 1 := by decide
  have l : total (B.tripod 0).deg (B.tripod 1).deg (w + t) ≤ (B.tripod 1).deg (w + t) := iSup_le fun s =>
    (le_total s 0).elim (fun l => by simp [Graded.deg_eq_bot _ l]) fun l => inf_le_right.trans ((B.tripod 1).mono (by linarith))
  have := (le_proj_sup ((B.isGraph n).isCompl c)).trans (sup_le_sup_right (le_inf proj_le
    (((B.isGraph n).rem_total_deg (Y := (B.tripod 0).deg w ⊓ (B.tripod 1).deg t) c (le_iSup_of_le w (by simp))).trans l)) _)
  rw [← (h.pair h n).le_iff]
  simpa only [map_sup, Chart.pair_tens, (h.tripod _).deg, h.diag g n] using this

theorem exists_kernel (i : A.IsIdeal D 𝔞) (u v) : ∃ Y : ((A.space.tens A.space).tens A.space).Sub,
    .tens ⊤ 𝔞 ≤ Y ∧ Y ⊓ ((A.deg u).tens (A.deg v)).tens ⊤ ≤ .tens ⊤ 𝔞 ∧ (D (u + v)).tens ⊤ ≤ Y ∧
    (((.tens ⊤ 𝔞 ⊔ D u).1.shift (onLeft leftHalf)).cross (A.space.top.shift (rightHalf.trans leftHalf))).pull (fun p => ((p.1.1, p.2), p.1.2)) ≤ Y.1 ∧
    (((.tens ⊤ 𝔞 ⊔ D v).1.shift (onLeft rightHalf)).cross (A.space.top.shift (leftHalf.trans leftHalf))).pull (fun p => ((p.1.2, p.2), p.1.1)) ≤ Y.1 := by
  obtain ⟨B, h⟩ := exists_line A
  obtain ⟨n, n₁, n₂⟩ : (0 : Fin 8) ≠ 1 ∧ (0 : Fin 8) ≠ 2 ∧ (1 : Fin 8) ≠ 2 := by decide
  let d := (h.pair h n).tens (h.leg 2) (by simp)
  have := (h.leg 2).lies 𝔞
  obtain ⟨Y, y⟩ := d.exists_eq (Y := h.leg 2 𝔞 ⊔ (B.diag 0 2 u ⊔ B.diag 1 2 v)) (by legs)
  have a {k} (n : k ≠ 2) (c) : proj ((B.tripod k).deg c) (B.diag k 2 c) (h.leg 2 𝔞) ≤ h.leg 2 𝔞 := by
    simpa only [proj, map_inf, map_sup, map_top, Chart.pair_tens, inf_top_eq, top_inf_eq, (h.tripod _).deg, h.diag g n]
      using (h.pair h n).le_iff.2 (ideal i c)
  have q {k l} (n : k ≠ 2) (c e) : (h.pair h n).tens (h.leg l) e ((.tens ⊤ 𝔞 ⊔ D c).tens ⊤) = h.leg 2 𝔞 ⊔ B.diag k 2 c := by
    rw [Chart.tens_tens]; simp only [map_sup, map_top, Chart.pair_tens, inf_top_eq, top_inf_eq, h.diag g n]
  refine ⟨Y, ?_, ?_, ?_, pull_le ((q (l := 1) n₁ u (by simp)).trans_le ((sup_le_sup_left le_sup_left _).trans y.ge)) (by grind) (fun _ => rfl) ?s₁ ?s₂,
    pull_le ((q (l := 0) n₂ v (by simp)).trans_le ((sup_le_sup_left le_sup_right _).trans y.ge)) (by grind) (fun _ => rfl) ?s₃ ?s₄⟩
  case s₁ | s₂ | s₃ | s₄ => exact NewPoints.forall_halves.2 (by simp [d, Chart.tens, Chart.pair, Place.prod, onLeft, leftHalf, rightHalf])
  all_goals rw [← d.le_iff]; simp only [map_inf, y]; simp only [d, Chart.tens_tens, Chart.pair_tens, map_top, inf_top_eq, top_inf_eq]
  · exact le_sup_left
  · simpa only [(h.tripod _).deg] using three (B.isGraph n) (B.isGraph n₁) (B.isGraph n₂) (a n₁ u) (a n₂ v)
  · exact le_sup_of_le_right ((congrFun (h.diag g n) _).ge.trans ((B.isGraph n).box_three (B.isGraph n₁) (B.isGraph n₂) u v))

end Closure
end GaussianFoundations.Lines
