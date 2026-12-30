import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.Triangle.Columns
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.Triangle.TwoFactors
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.ArithmeticCurve
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Cover

noncomputable section
namespace QuaternionForms.Global.Export
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers MulOpposite Filter Triangle
variable {Λ : Lin} [World Λ] {Θ : Theta Λ} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {A B C P Q : Profile Z} {k w w' : ℕ} {ε : ℝ} (M : Model N)

namespace Triangle

theorem far : Disjoint M.curve.σ.sites (M.swap '' M.curve.σ.sites) :=
  Disjoint.mono M.sites (Frame.image_range ▸ Set.image_mono M.sites) (show Disjoint (Set.range M.frame) (Set.range (M.swap • M.frame)) from (Set.subset_compl_iff_disjoint_left.1 (Frame.lies_iff.1 (Frame.apart_iff.1 M.apart))))

theorem coe_adj (P : Profile Z) : ⇑P.adj = Z.adj P := funext fun _ => P.adj_apply

theorem mass_coe (P : Profile Z) : GaussianFoundations.Rules.mass P = P.mass := P.mass_eq.symm

theorem mild_adj (m : M.Mild P) : M.Mild P.adj := by rw [Model.Mild, coe_adj]; exact m.adj

theorem fits [Large Λ] (h : B.Fits C P) : GaussianFoundations.Rules.Fits M.curve.square.box P B (Z.adj C) := fun σ τ => by
  obtain b | b := (B.nonneg (σ * τ)).eq_or_lt
  · simp [← b]
  obtain c | c := (C.nonneg τ⁻¹).eq_or_lt
  · simp [Flow.adj, ← c]
  have := M.curve.hasZeros (Join.weilBound ℚ).zeta
  refine M.curve.square.box_le ((h _ _ b c).trans_eq (by simp)) le_rfl (le_of_eq ?_) ((Motives.GaloisCurveConstruction.arithmetic M.R).zeros.binomial b.le (div_pos c (expPosition_pos _)).le)
  simp [Flow.adj, discExp_flow_eq_exp]; ring

theorem exists_mild_le (P : Profile Z) (h : 0 < ε) : ∃ Q, M.Mild Q ∧ Q ≤ P ∧ P.mass - ε ≤ Q.mass :=
  let ⟨_, a, b⟩ := P.exists_mass_inside (sub_lt_self _ h); let ⟨Q, m, c, d⟩ := M.exists_mild a; ⟨Q, m, d.le, b.le.trans (Profile.mass_mono c.le)⟩

theorem exists_mild_ge (P : Profile Z) (h : 0 < ε) : ∃ Q, M.Mild Q ∧ P ⋐ Q ∧ Q.mass ≤ P.mass + ε :=
  let ⟨_, a, b⟩ := P.exists_mass_outside (lt_add_of_pos_right _ h); let ⟨Q, m, c, d⟩ := M.exists_mild a; ⟨Q, m, c, (Profile.mass_mono d.le).trans b.le⟩

theorem rel_inner (k w) (P : Profile Z) : M.span.Rel (inner M.curve k w P) ((M.K k P).left _) := Rel.left _ (M.rel_K k P)
theorem rel_outer (k w) (P : Profile Z) : M.span.Rel (outer M.curve k w M.swap P) ((perm M.swap (M.K w P)).right _) := Rel.right _ (Rel.copy _ (M.rel_K w P))

theorem D_le [Large Λ] (m : M.Mild P) (h : B.Fits C P) : M.D k w P ≤ (M.K k C.adj).left _ ⊔ (perm M.swap (M.K w B)).right _ :=
  (Rel.le_iff (m.rel_D k w) (Rel.sup (rel_inner M ..) (rel_outer M ..))).1
    (diag_le (far M) m B.isOpenProfile.profile C.adj.isOpenProfile.profile (coe_adj C ▸ fits M h))

end Triangle

end QuaternionForms.Global.Export
