import Gln.GaussianModel.Foundations.Laurent.Statements
import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.Main
import Gln.GaussianModel.Foundations.Laurent.Transport.Main

noncomputable section
namespace GaussianFoundations.Laurent.Cover
open Function Ser

variable {F F' : Type} [OpField F] [OpField F'] {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H] {Y Y' : Cover (Ser F) G} {φ : F →ₒ F'} {n : ℕ}

theorem map_subst (Y : Cover (Ser F) G) (φ : F →ₒ F') (s) :
    (Y.image (subst s)).image (map φ) = (Y.image (map φ)).image (subst ((map φ).scalar s)) := by simp [map_comp_subst]

theorem map_expand (Y : Cover (Ser F) G) (φ : F →ₒ F') (n) : (Y.image (expand n)).image (map φ) = (Y.image (map φ)).image (expand n) := by
  simp [map_comp_expand]

theorem Isomorphic.unramified (i : Y ≋ 1) : Y.Unramified := ⟨F, _, .id F, by simpa⟩
@[simp] theorem unramified_one : (1 : Cover (Ser F) G).Unramified := (Isomorphic.refl _).unramified

@[simp] theorem unramified_C (X : Cover F G) : (X.image C).Unramified :=
  ⟨_, _, AlgClosure.emb F, by simpa using (AlgClosed.iso_one (X.image (AlgClosure.emb F))).image C⟩

namespace Unramified

theorem of_iso (h : Y.Unramified) (i : Y ≋ Y') : Y'.Unramified := let ⟨_, _, φ, k⟩ := h; ⟨_, _, φ, (i.symm.image _).trans k⟩
theorem push (h : Y.Unramified) (π : G →ₜ* H) : (Y.push π).Unramified := let ⟨_, _, φ, k⟩ := h; ⟨_, _, φ, by simpa using k.push π⟩
theorem of_map (h : (Y.image (map φ)).Unramified) : Y.Unramified := let ⟨_, _, ψ, k⟩ := h; ⟨_, _, ψ.comp φ, by simpa using k⟩

protected theorem subst (h : Y.Unramified) (s) : (Y.image (subst s)).Unramified :=
  let ⟨_, _, φ, k⟩ := h; ⟨_, _, φ, by grw [map_subst, k, image_one]⟩

protected theorem expand (h : Y.Unramified) (n) : (Y.image (expand n)).Unramified := h.subst _

end Unramified

theorem Isomorphic.unramified_iff (i : Y ≋ Y') : Y.Unramified ↔ Y'.Unramified := ⟨(·.of_iso i), (·.of_iso i.symm)⟩

theorem Poles.unramified (h : Y.Poles 0) : Y.Unramified := (unramified_C _).of_iso h.iso_atZero.symm

namespace StronglyConnected
variable (h : Y.StronglyConnected)
include h

theorem connected_map (φ : F →ₒ F') : (Y.image (map φ)).Connected := by simpa using h.out φ one_ne_zero
theorem connected : Y.Connected := by simpa using h.connected_map (.id F)
theorem connected_expand (z : n ≠ 0) : (Y.image (expand n)).Connected := by simpa using h.out (.id F) z

theorem of_iso (i : Y ≋ Y') (m : Y'.Meromorphic) : Y'.StronglyConnected := ⟨m, fun φ _ z => (h.out φ z).of_iso ((i.image _).image _)⟩

theorem push {π : G →ₜ* H} (s : Surjective π) : (Y.push π).StronglyConnected :=
  ⟨h.meromorphic.push π, fun φ _ z => by simpa using (h.out φ z).push s⟩

protected theorem map (φ : F →ₒ F') : (Y.image (map φ)).StronglyConnected :=
  ⟨h.meromorphic.map φ, fun ψ _ z => by rw [← map_expand, image_image, map_comp_map]; exact h.out _ z⟩

protected theorem expand (z : n ≠ 0) : (Y.image (expand n)).StronglyConnected :=
  ⟨h.meromorphic.expand n, fun φ m y => by rw [Y.image_image, expand_comp_expand y z]; exact h.out φ (mul_ne_zero y z)⟩

theorem subsingleton (u : Y.Unramified) : Subsingleton G := let ⟨_, _, φ, k⟩ := u; (h.connected_map φ).subsingleton k

end StronglyConnected

end GaussianFoundations.Laurent.Cover
