import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.Defs
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Ultrapower
import Gln.GaussianModel.Foundations.Nullstellensatz.Hensel.Main
import Gln.GaussianModel.Foundations.Nullstellensatz.Imaginaries.Classes
import Gln.GaussianModel.Ramanujan.HardFields.Main

noncomputable section

namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz Maass

theorem products_ultrapower (L : Lin) [Tensor L] [Complete L] [IsRich L] : Products (FieldUltrapower (hyperfilter ℕ) L) := by
  have e : Families.supported (fun _ : ℕ => L) = ⊤ := by
    unfold Families.supported; congr; ext; exact iff_true_intro Families.supported_of_countable
  obtain ⟨Λ, _⟩ : ∃ Λ : UltraOn (L := fun _ => L) (hyperfilter ℕ) ⊤ (FieldUltrapower (hyperfilter ℕ) L), Λ.Termwise := e ▸ ⟨FieldUltraproduct.ultra _ _, inferInstance⟩
  exact products_ultra Λ fun _ => IsRich.out

theorem exists_closed_extension (K : Lin) [Tensor K] [Complete K] [IsRich K] :
    ∃ (k : Lin) (_ : Tensor k) (_ : Complete k) (_ : Products k) (_ : SitedFieldEmbedding K k), SeparablyClosed k := by
  obtain ⟨C⟩ := Hensel.nonempty_closure (IsRich.out (k := K))
  have : IsRich C.Ω := ⟨Imaginaries.topHasPackingsAndExchange_of_range_le C IsRich.out le_top⟩
  exact ⟨_, _, inferInstance, products_ultrapower C.Ω, (udiag _ _).comp C.j,
    theorem89Closed (hyperfilter ℕ) _ (fun _ => this.out) _ (FieldUltraproduct.ultra _ _) fun _ => Imaginaries.separablyClosed C IsRich.out⟩

theorem exists_closed_hard : ∃ (k : Lin) (_ : Tensor k) (_ : Complete k) (_ : Products k), RamanujanBound.IsHard k ∧ SeparablyClosed k := by
  obtain ⟨F, _⟩ := RamanujanBound.exists_isHard 2
  obtain ⟨k, _, _, p, j, c⟩ := exists_closed_extension F.L
  exact ⟨k, _, _, p, .map j.toEmb, c⟩

end FormsAsCovers.Tuples
