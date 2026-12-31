import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.Main
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Separation.Main
import Gln.GaussianModel.SteinbergRankThree.Labels.GroundFields

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Half Coordinates

variable [Datum]

@[reducible] def LeafTransversalData.base {Z : Set G} (w : IsWindow Z) : LeafTransversalData := { P := Hs, Γ := SteinbergRankThree.Γ, H := G, window := Z, isWindow := w }

@[reducible] def LeafTransversalData.affine {Z : Set AffineTransversal} (w : IsWindow Z) : LeafTransversalData := { P := AffineLeaf, Γ := Aff, H := AffineTransversal, window := Z, isWindow := w }

theorem LeafTransversalData.base_separates {Z : Set G} (w : IsWindow Z) : (base w).Separates := fun _ 𝔇 =>
  let ⟨_, _, b⟩ := (manySolutions 𝔇 (P := (⊤ : SubField _).toClass) fun _ _ => trivial).exists_basic rich_top.packings; b.separated

theorem LeafTransversalData.affine_separates {Z : Set AffineTransversal} (w : IsWindow Z) : (affine w).Separates := fun _ 𝔇 =>
  let ⟨_, _, b⟩ := (manySolutions 𝔇 (P := (⊤ : SubField _).toClass) fun _ _ => trivial).exists_basic rich_top.packings; b.separated_aff

end SteinbergRankThree
