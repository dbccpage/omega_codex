import Gln.GaussianModel.Ramanujan.Gaussian.DistanceEntropy
import Gln.GaussianModel.Ramanujan.Gaussian.Tensor
import Gln.GaussianModel.Ramanujan.Gaussian.Models
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Ultrapower

namespace RamanujanBound
open GaussianFoundations Gauss

variable {p : ℕ} (F : Fld p) [IsHard F.L]

theorem Fld.exists_productModel {ι : Type} [Fintype ι] [DecidableEq ι] (Ω : ι → Type) [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] :
    ∃ F' ≥ F, Nonempty (ProductModel F'.L Ω) := by
  obtain ⟨K, _, _, _, ⟨j⟩⟩ := Laurent.exists_products (L := Gauss.Star (Gauss.Star (Gauss.Star F.L))) Maass.rich_top
  have : Maass.IsRich K := ⟨Laurent.Products.out.rich⟩
  have : HasChar K p := .of_hom j.toHom
  have c : ι ↪ Site := (Fintype.equivFin ι).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding _))
  obtain ⟨F', l, u, h, k⟩ := exists_local (Numbered.frame (Ω := Ω)) (.of (p := p) K) (fun X _ _ => (nonempty_cubes X hasEntropic).some.map j.toEmb) c
  exact ⟨F', ((((F.le_ultrapower _).trans (le_ultrapower ..)).trans (le_ultrapower ..)).trans ⟨j⟩).trans l, nonempty_productModel c u h k⟩

theorem Fld.exists_gaussian : ∃ F' ≥ F, IsHard F'.L ∧ IsGaussian F'.L := by
  have hard {G : Fld p} (l : F ≤ G) : IsHard G.L := .map l.some.toEmb
  obtain ⟨s, onto⟩ := exists_surjective_nat (Σ N, Fin N → ℕ+)
  choose next le model using fun (n : ℕ) (G : {G // F ≤ G}) => have := hard G.2; G.1.exists_productModel fun i => Fin ((s n).2 i)
  let G : ℕ → {G // F ≤ G} := Nat.rec ⟨F, le_rfl⟩ fun n G => ⟨next n G, G.2.trans (le n G)⟩
  obtain ⟨F', l⟩ := exists_ge (monotone_nat_of_le_succ (f := fun n => (G n).1) fun n => le n (G n)).directed_le
  refine ⟨F', l 0, hard (l 0), ⟨fun {ι} _ _ Ω _ _ => ?_⟩⟩
  have : ∀ x : Σ N, Fin N → ℕ+, Nonempty (ProductModel F'.L fun i => Fin (x.2 i)) := onto.forall.2 fun n => (model n (G n)).map (·.map (l (n + 1)).some)
  exact (this ⟨_, fun i => ⟨Fintype.card (Ω ((Fintype.equivFin ι).symm i)), Fintype.card_pos⟩⟩).map
    (·.congr (Fintype.equivFin ι).symm fun _ => (Fintype.equivFin _).symm)

end RamanujanBound
