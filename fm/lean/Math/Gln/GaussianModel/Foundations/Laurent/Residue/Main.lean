import Gln.GaussianModel.Foundations.Laurent.Residue.ResidueFieldExtensions
import Gln.GaussianModel.Foundations.Laurent.Residue.ConnectedSubstitutions
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.RationalFunctions

noncomputable section
namespace GaussianFoundations.Laurent
open Ser GaussianFoundations.Lie

variable [Gauss]

namespace Cover
variable {F F' : Type} [OpField F] [OpField F'] {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] [IsLie G]
  {Y Y' : Cover (Ser F) G} {φ : F →ₒ F'}

theorem Meromorphic.stronglyConnected [AlgClosed F] (m : Y.Meromorphic) (h : ∀ n : ℕ, (n : Scalar F) ≠ 0 → (Y.image (Ser.expand n)).Connected) :
    Y.StronglyConnected := m.stronglyConnected_of fun _ n z => (m.expand n).connected_map_iff.2 (h n z)

theorem StronglyConnected.iso_of_map (h : Y.StronglyConnected) (m : Y'.Meromorphic) (z : Subgroup.center G = ⊥)
    (i : Y.image (Ser.map φ) ≋ Y'.image (Ser.map φ)) : Y ≋ Y' := by
  obtain ⟨Γ, γ⟩ := (Y.prod Y').exists_group
  obtain ⟨H, -, k, N, l, n, E, _, ψ, -, r⟩ := (h.meromorphic.prod m).exists_normal γ φ
  rw [image_prod] at k r
  obtain ⟨g, d⟩ := k.iso_iff.1 i
  have top := connected_iff.1 (h.connected_map ψ) _ ((r.push (.fst G G)).of_iso prod_push_fst)
  refine γ.iso_iff.2 ⟨g, fun x a => ?_⟩
  rw [mem_diagSub, ← inv_mul_eq_one, ← Subgroup.mem_bot, ← z, Subgroup.mem_center_iff]
  intro y
  obtain ⟨w, b, e : w.1 = _⟩ := top.ge (Subgroup.mem_top (g.1 * y * g.1⁻¹))
  have f : w.2 = g.2 * y * g.2⁻¹ := by have := d w (l b); simp [e, mul_assoc] at this; simp [this]
  have q : (g⁻¹ * x * g).1 * y * (g⁻¹ * x * g).1⁻¹ = (g⁻¹ * x * g).2 * y * (g⁻¹ * x * g).2⁻¹ := by simpa [e, f, mul_assoc] using d _ (l (n x a w b))
  generalize g⁻¹ * x * g = u at q
  simpa [mul_assoc] using congrArg (u.1⁻¹ * · * u.2) q

omit [Gauss] [IsLie G] in
theorem map_dilate {E : Type} [OpField E] (Y : Cover (Ser F) G) (k : F →ₒ E) (ψ : E →ₒ F') (c) :
    (Y.image ((dilate c).comp (Ser.map k))).image (Ser.map ψ) = Y.image ((dilate (ψ.scalar c)).comp (Ser.map (ψ.comp k))) := by
  rw [← Y.image_image, map_subst]; simp

theorem Tame.iso_rational (k : Y.Tame) (h : Y.StronglyConnected) (z : Subgroup.center G = ⊥) :
    Y.image ((dilate (RatFn.var F)).comp (Ser.map RatFn.C)) ≋ Y.image (Ser.map RatFn.C) := by
  refine ((h.map RatFn.C).iso_of_map (φ := RatFn.expansion 1) ?_ z ?_).symm
  · rw [← image_image]; exact (h.meromorphic.map _).subst _
  · rw [map_dilate]; simpa using k.iso_dilate.symm

theorem Tame.iso_boundary (k : Y.Tame) (h : Y.StronglyConnected) (z : Subgroup.center G = ⊥) : Y.image mulVar ≋ Y.image (Ser.map C) := by
  have := (k.iso_rational h z).image (Ser.map (RatFn.expansion 0))
  rw [map_dilate] at this; simpa [mulVar] using this

end Cover

instance : Residue where
  out m := {
    trivial h := h.iso_one m
    unramified := Cover.Poles.unramified
    invariant h := h.iso_subst m
    normal _ _ := m.exists_unramified
    reduces _ _ := m.reduces_map_iff.1
    strongly := m.stronglyConnected
    connected := by
      rintro s n h z o (k | ⟨c, rfl⟩)
      exacts [h.subst o k, h.monomial (by rintro rfl; simp at o; omega) z]
    boundary := Cover.Tame.iso_boundary }

end GaussianFoundations.Laurent
