import Gln.GaussianModel.RationalPoints.Elliptic.ScalarFields.PointOfLine
import Gln.GaussianModel.RationalPoints.Elliptic.ScalarFields.GroupLawIndependence
import Gln.GaussianModel.RationalPoints.Elliptic.Sites.HeightsAndLimits

noncomputable section
namespace GaussianFoundations.Points
variable {k k' : Type} [Field k] [Ground k] [Field k'] [Ground k'] {L : Lin} [Module k L.M] [Linear k L] [Module k' L.M] [Linear k' L]

variable (k) in
theorem exists_lPoint_iff {W : L.Sub Unit} {X : L.Sub (Fin 4)} :
    (∃ P : LPoint (M k) L, P.base = W ∧ P line = X) ↔ IsLine {v | (fun _ => v) ∈ W} (X : Set (Fin 4 → L.M)) := by
  refine ⟨by rintro ⟨P, rfl, rfl⟩; exact P.toV.isLine, fun h => ?_⟩
  obtain ⟨P, b, l⟩ := IsLine.exists_vpoint (W := (W.toSubmodule k).comap (.pi fun _ => .id)) (Y := X.toSubmodule k) h
  obtain ⟨Q, w, rfl⟩ := LPoint.exists_toV P W (SetLike.ext_iff.1 b) fun _ => ⟨X, SetLike.ext_iff.1 l⟩
  exact ⟨Q, w, Lin.Sub.ext fun x => Submodule.ext_iff.1 l x⟩

variable (k) in
theorem exists_point_iff {X : L.Sub (Fin 4)} : (∃ P : Point k L, P line = X) ↔ ∀ n, (lineRule n).Holds X := by
  refine .trans ⟨fun ⟨P, h⟩ => ⟨P.toL, rfl, h⟩, fun ⟨P, b, h⟩ => ?_⟩ ((exists_lPoint_iff k (W := ⊤)).trans isLine_iff)
  have : P.Full := ⟨b⟩
  exact ⟨P.toPoint, h⟩

namespace Point
variable {P Q R : Point k L} {P' Q' R' : Point k' L}

theorem holds (P : Point k L) (n) : (lineRule n).Holds (P line) := (exists_point_iff k).1 ⟨P, rfl⟩ n

variable (k') in
def change (P : Point k L) : Point k' L := ((exists_point_iff k').2 P.holds).choose

@[simp] theorem change_line (P : Point k L) : P.change k' line = P line := ((exists_point_iff k').2 P.holds).choose_spec
theorem change_eq_iff : P.change k' = P' ↔ P line = P' line := by simp [Point.ext_iff]
@[simp] theorem change_change (P : Point k L) : (P.change k').change k = P := ext (by simp)

theorem zsmul_congr (h : P line = P' line) (n : ℤ) : (P fun p => line (n • p)) = P' fun p => line (n • p) :=
  (LPoint.Agree.zsmul (P := P.toL) (P' := P'.toL) ⟨.id, .id, h⟩ n).eq

theorem nsmul_congr (h : P line = P' line) (n : ℕ) : (P fun p => line (n • p)) = P' fun p => line (n • p) := by
  simpa using zsmul_congr h n

theorem neg_line (P : Point k L) : (-P) line = negLine (P line) := (P.neg_apply .line).trans (P.toL.line_neg .id)

theorem Joint.add_line (h : Joint ![P, Q]) : (P + Q) line = addLine (P line) (Q line) := by
  obtain ⟨R, _, rfl, rfl⟩ := h.exists_pair
  rw [R.add_point, R.point_line, R.point_line, R.point_line, R.line_add (.fst .id) (.snd .id)]

theorem change_zsmul (P : Point k L) (n : ℤ) : (n • P).change k' = n • P.change k' := ext (by simp [zsmul_apply, zsmul_congr P.change_line])
theorem change_nsmul (P : Point k L) (n : ℕ) : (n • P).change k' = n • P.change k' := ext (by simp [nsmul_apply, nsmul_congr P.change_line])
theorem change_neg (P : Point k L) : (-P).change k' = -P.change k' := ext (by simp [neg_line])
@[simp] theorem change_zero : (0 : Point k L).change k' = 0 := by simpa [← natCast_smul] using change_nsmul (k' := k') (0 : Point k L) 0

section
variable [Ranked L] [Degrees L]

omit [Ground k] [Ground k'] [Linear k L] [Linear k' L] in
theorem naive_congr (h : P line = P' line) : P.naive = P'.naive := by rw [naive, naive, h]

theorem tate_congr (h : P line = P' line) : P.tateHeightQuotient = P'.tateHeightQuotient := funext fun r => by rw [tateHeightQuotient, tateHeightQuotient, nsmul_congr h]
theorem canonical_congr (h : P line = P' line) : P.canonical = P'.canonical := by rw [canonical, canonical, tate_congr h]
theorem over_congr {K : Class L} [K.HasScalars k] [K.HasScalars k'] (h : P line = P' line) : P.Over K ↔ P'.Over K := by simp only [over_iff, h]

end

theorem change_add [Tensor L] [Siteless k L] [Siteless k' L] (h : Indep (P line) (Q line)) : (P + Q).change k' = P.change k' + Q.change k' :=
  ext (by rw [change_line, (joint_of_indep h).add_line, (joint_of_indep (by simpa)).add_line, change_line, change_line])

theorem IsSum.change [Tensor L] [Siteless k L] [Siteless k' L] (h : P.IsSum Q R) (p : P line = P' line) (q : Q line = Q' line)
    (r : R line = R' line) : P'.IsSum Q' R' := by
  obtain ⟨i, rfl⟩ := isSum_iff.1 h
  rw [← change_eq_iff] at p q r; subst p q r
  exact isSum_iff.2 ⟨by simpa, change_add i⟩

omit [Linear k L] [Linear k' L] in
theorem IsTurn.change (h : P.IsTurn Q) (i : ∀ v : L.M, (Ground.i : k) • v = (Ground.i : k') • v) (p : P line = P' line) (q : Q line = Q' line) :
    P'.IsTurn Q' := fun v => by rw [← p, ← q, ← i, h]

variable (i : ∀ v : L.M, (Ground.i : k) • v = (Ground.i : k') • v)
include i

theorem change_smul (P : Point k L) (a : GaussianInt) : (a • P).change k' = a • P.change k' := by
  rw [change_eq_iff, smul_apply _ _ .line, smul_apply _ _ .line]
  exact (LPoint.Agree.smul (P := P.toL) (P' := (P.change k').toL) i ⟨.id, .id, P.change_line.symm⟩ a).eq

theorem comb_congr {σ : Type} [Fintype σ] {P : σ → Point k L} {P' : σ → Point k' L} (h : Joint P) (h' : Joint P') (e : ∀ j, P j line = P' j line) (a) :
    comb a P line = comb a P' line := by
  rw [comb_apply _ _ .line, comb_apply _ _ .line]
  exact LPoint.row_congr i (by simp) (by rwa [h.lines, h'.lines]) a

theorem change_comb [Tensor L] [Siteless k L] [Siteless k' L] {σ : Type} [Fintype σ] {P : σ → Point k L} (h : OnDistinctSites P) (a) :
    (comb a P).change k' = comb a fun j => (P j).change k' :=
  change_eq_iff.2 (comb_congr i h.joint (OnDistinctSites.joint (by simpa [OnDistinctSites] using h)) (by simp) a)

end Point
end GaussianFoundations.Points
