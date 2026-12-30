import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.TateModule.Statements
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.TateModule.SubvarietyLinearAlgebra
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.KernelAndImage
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.ClosedSubgroups
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.TorsionPointsShort
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.FrobeniusEndomorphism
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.Polarisation
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.TorsionCoordinates
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.GaloisDescent
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.EndomorphismRing
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.GraphsAndIsogenies
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.PoincareReducibility
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.Retraction
import Gln.Results.Clauses.AbelianVarieties.TateModules.Coordinates

noncomputable section
namespace AbelianMotives.ClassicalResults₂
open CategoryTheory AlgebraicGeometry MonObj

namespace TateModuleKernel
open MainClauses.AbelianCuspForms
variable {K : Type} [Field K] [CharZero K]

theorem exists_split (A : AbelianVariety K) (φ : A.X ⟶ A.X) [IsMonHom φ] :
    ∃ (B C : AbelianVariety K) (j : B.X ⟶ A.X) (π : A.X ⟶ B.X) (k : C.X ⟶ A.X) (q : A.X ⟶ C.X) (n : ℕ),
      IsMonHom j ∧ IsMonHom k ∧ IsMonHom q ∧ IsClosedImmersion j.left ∧ 0 < n ∧ (π ≫ j) * (q ≫ k) = 𝟙 A.X ^ n ∧
      j ≫ φ = 1 ∧ Finite {y : C.BarPt // y ≫ k ≫ φ = 1} := by
  have hker : St_kernel := MainClauses.AbelianCuspForms.kernel subgroup_law
  have ht : St_torsion := torsion torsion_dense base_change base_hom conjugate product
  obtain ⟨B, j, hj, cj, hφ, -, hB⟩ := hker K A A φ inferInstance
  obtain ⟨π, n, hπ, hn, hjπ⟩ := retraction retraction_closed morphismStabiliserFiniteIndex_holds descend_hom K A B j hj cj
  obtain ⟨C, k, q, hk, hq, -, hkq, hjq, -, hs⟩ := PoincareReducibility.exists_complement hker j π hjπ
  refine ⟨B, C, j, π, k, q, n, hj, hk, hq, cj, hn, hs, hφ, ?_⟩
  obtain ⟨E, c, hc, cc, hc₁, hfin, -⟩ := hker K C A (k ≫ φ) inferInstance
  obtain ⟨e, -, he⟩ := hB E (c ≫ k) inferInstance (by rw [Category.assoc, hc₁])
  have h1 : c ^ n = 1 := by
    have := congrArg (· ≫ q) he
    simp only [Category.assoc, hjq, hkq, MonObj.comp_one, MonObj.comp_pow, Category.comp_id] at this
    exact this.symm
  have h2 : 𝟙 E.X = 1 := PoincareReducibility.id_eq_one ht E hn (PoincareReducibility.cancel c cc (by
    rw [MonObj.pow_comp, Category.id_comp, h1, MonObj.one_comp]))
  have h3 : c = 1 := by rw [← Category.id_comp c, h2, MonObj.one_comp]
  have := finite_hom K C A (k ≫ φ) inferInstance (hfin h3)
  exact MGraph.finite_ker (k ≫ φ)

theorem exists_coord (ℓ : ℕ) [Fact ℓ.Prime] (B : AbelianVariety K) : ∃ m, Nonempty (Coord ℓ m B.BarPt) := by
  obtain ⟨g, hg, -⟩ := dimension K B
  exact ⟨2 * g, coord_exists ℓ _ _ (GaloisAveragedRetraction.mul_comm' B _) fun m =>
    count K _ _ B g _ hg (Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero))⟩

end TateModuleKernel

theorem kernel : StKernel := by
  intro K _ _ A ℓ _ n ρ S φ _ f hf
  obtain ⟨B, C, j, π, k, q, m, hj, hk, hq, cj, hm, hs, hφ, hfin⟩ := TateModuleKernel.exists_split ⟨A.X⟩ φ
  obtain ⟨r, ⟨T⟩⟩ := TateModuleKernel.exists_coord ℓ B
  exact ⟨⟨B.X⟩, TateModuleKernel.tateModule_ker (B := ⟨B.X⟩) S φ f hf j (fun _ _ h => MainClauses.AbelianCuspForms.PoincareReducibility.cancel j cj h) hφ
    (TateModuleKernel.factor (B := ⟨B.X⟩) (C := ⟨C.X⟩) S φ _ hf j π k q hm hs hφ hfin) T.p T.ker T.range⟩

end AbelianMotives.ClassicalResults₂
