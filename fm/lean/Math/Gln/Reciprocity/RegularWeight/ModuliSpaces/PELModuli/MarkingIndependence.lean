import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LevelStructure
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyRelation
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped MonoidalCategory
open AlgebraicGeometry.Polarisation
noncomputable section
namespace SG.MarkingIndependence
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.LevelStructurePoints
export _root_.UnitaryShimuraModels.LevelStructurePoints (toId toId_inj)
open AbS UnitaryShimuraModels.Cl
variable {Ω : Type} [Field Ω] {g : ℕ}





theorem indep {k : Type} [Field k] [NumberField k] {D : Dat k} {X : AbS Ω D.g} (η : D.V →+ X.P Ω)
    (hker : ∀ y, η y = 0 ↔ y ∈ D.Λ) (n : ℕ) (hn : 0 < n) (c c' : Fin (2 * D.g) → Fin n)
    (h : ∑ i, (c i : ℕ) • toId X (η ((n : ℚ)⁻¹ • D.e i)) = ∑ i, (c' i : ℕ) • toId X (η ((n : ℚ)⁻¹ • D.e i))) :
    c = c' := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hy : ∀ i, n • (n : ℚ)⁻¹ • D.e i = D.e i := fun i => by
    rw [← Nat.cast_smul_eq_nsmul ℚ n, smul_smul, mul_inv_cancel₀ hn', one_smul]
  have e : ∀ c : Fin (2 * D.g) → Fin n, ∑ i, (c i : ℕ) • toId X (η ((n : ℚ)⁻¹ • D.e i)) =
      toId X (η (∑ i, (c i : ℕ) • (n : ℚ)⁻¹ • D.e i)) := fun c => by
    simp only [map_sum, map_nsmul]
  rw [e, e] at h
  have h2 := toId_inj X h
  set z : D.V := ∑ i, (c i : ℕ) • (n : ℚ)⁻¹ • D.e i - ∑ i, (c' i : ℕ) • (n : ℚ)⁻¹ • D.e i with hz
  have hzΛ : z ∈ D.Λ := (hker z).1 (by rw [hz, map_sub, h2, sub_self])
  have hsum : ∑ j, ((c j : ℤ) - (c' j : ℤ)) • D.e j = n • z := by
    rw [hz, smul_sub, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : ∀ a : ℕ, n • a • (n : ℚ)⁻¹ • D.e j = a • D.e j := fun a => by rw [smul_comm n a, hy]
    rw [hj, hj, sub_smul, natCast_zsmul, natCast_zsmul]
  funext j
  have hd := D.e_ind n _ z hzΛ hsum j
  have h0 := Int.eq_zero_of_abs_lt_dvd hd (by
    have h1 := (c j).2
    have h2 := (c' j).2
    rw [abs_lt]; omega)
  exact Fin.ext (by omega)




end SG.MarkingIndependence

end
end
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped MonoidalCategory
open NumberField
open AlgebraicGeometry.Polarisation AlgebraicGeometry.PolarisedAbelianScheme
noncomputable section
namespace SG.MarkingIndependence
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.LevelStructurePoints
export _root_.UnitaryShimuraModels.LevelStructurePoints (HCl HEt EulerCharacteristicProperty PolarisationKernelFinite HTh finrank_pol fld_indep fld_span ktriv locIso ofType root specMap_algebraMap_self_eq_id toId toId_val very)
open AbS UnitaryShimuraModels.Cl

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω}

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem tor_pt {X : AbS Ω D.g} (η : D.V →+ X.P Ω) (hker : ∀ y, η y = 0 ↔ y ∈ D.Λ) (n : ℕ) (y : D.V)
    (h : n • y ∈ D.Λ) : n • toId X (η y) = 0 := by
  rw [← map_nsmul, ← map_nsmul, (hker _).2 h, map_zero]

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem mem_e (i : Lev D) (j : Fin (2 * D.g)) : i.n • (i.n : ℚ)⁻¹ • D.e j ∈ D.Λ := by
  have hn' : (i.n : ℚ) ≠ 0 := by
    have := i.hn
    exact_mod_cast (by omega : i.n ≠ 0)
  rw [← Nat.cast_smul_eq_nsmul ℚ i.n, smul_smul, mul_inv_cancel₀ hn', one_smul]
  exact D.e_mem j

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem pt_eq {X : AbS Ω D.g} (x : X.P Ω) : x.1 ≫ 𝟙 X.A = spm (algebraMap Ω Ω) ≫ (toId X x).1 := by
  have key : ∀ a : Sp Ω ⟶ X.A, a ≫ 𝟙 _ = spm (algebraMap Ω Ω) ≫ a := fun a => by
    rw [specMap_algebraMap_self_eq_id, Category.comp_id, Category.id_comp]
  rw [toId_val]
  exact key x.1

def mkU (H1 : PolarisationKernelFinite) (H2 : EulerCharacteristicProperty) (H3 : HCl) (p : InfiniteLevelPoint D s) (i : Lev D) :
    PolarisedAbelianScheme D.g (i.t ^ D.g - 1 + 1) i.n Ω where
  A := p.X.A
  f := p.X.f
  L := p.X.L
  comm := p.X.comm
  bundle := p.X.bundle
  dim_fibre := p.X.dim
  P := fun j => toId p.X (p.μ.η ((i.n : ℚ)⁻¹ • D.e j))
  P_torsion := fun j => tor_pt p.μ.η p.μ.ker i.n _ (mem_e i j)
  P_indep := fld_indep i.n _ (fun c c' => indep p.μ.η p.μ.ker i.n (by have := i.hn; omega) c c')
  P_span := fld_span i.n (by have := i.hn; omega) _ (fun j => tor_pt p.μ.η p.μ.ker i.n _ (mem_e i j))
    (fun c c' => indep p.μ.η p.μ.ker i.n (by have := i.hn; omega) c c')
  pol := tp p.L i.t
  pol_isInvertible := invertible_tensorPower p.inv i.t
  pol_veryAmple := very H3 p.inv (ktriv p.ker) p.pos i.t i.ht
  pol_finrank := fun k _ _ sk => finrank_pol H1 H2 p.inv (ktriv p.ker) p.pos i.t (by have := i.ht; omega) k sk

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem normalised_tensorPower (hR : RosatiCalculus) (p : InfiniteLevelPoint D s) (t : ℕ) : Nrm p.X p.i (D.a : D.O) (tp p.L t) :=
  ((hR Ω D.g p.X D.O p.i).2.2.2.2 (D.a : D.O) D.t₀ D.a.2 D.odd D.a_tr).2.1 _ t p.inv p.nrm

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem rosati_tensorPower (hR : RosatiCalculus) (p : InfiniteLevelPoint D s) (t : ℕ) (ht : 0 < t) : Ros p.X p.i (tp p.L t) :=
  ((hR Ω D.g p.X D.O p.i).2.1 _ t p.inv ht).2 p.ros

theorem theta_mk (H1 : PolarisationKernelFinite) (H2 : EulerCharacteristicProperty) (H3 : HCl) (H4 : HEt) (H5 : HTh) (hR : RosatiCalculus) (p : InfiniteLevelPoint D s) (i : Lev D) :
    PolarisedAbelianScheme.ThetaTypeLocally (fun _ : Fin D.g => i.t) Ω (mkU H1 H2 H3 p i) := by
  have ht : 0 < i.t := by have := i.ht; omega
  have hn : 0 < i.n := by have := i.hn; omega
  have hK : KernelTrivial p.X.f p.X.L p.L := ktriv p.ker
  refine H5 (fun _ : Fin D.g => i.t) (by simp [Nat.sub_add_cancel (Nat.pow_pos ht)]) i.hn
    (IsUnit.mk0 _ (Nat.cast_ne_zero.2 hn.ne')) (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (by omega))) _
    ⟨(normalised_tensorPower hR p i.t).1, ?_, ?_⟩
  · exact ofType H4 (mkU H1 H2 H3 p i) p.L p.inv hK i.t ht (IsUnit.mk0 _ (Nat.cast_ne_zero.2 ht.ne')) rfl _
      fun _ => rfl
  · exact root (mkU H1 H2 H3 p i) p.L p.inv hK i.t (by omega) ⟨Iso.refl _⟩

def mkN (H1 : PolarisationKernelFinite) (H2 : EulerCharacteristicProperty) (H3 : HCl) (H4 : HEt) (H5 : HTh) (hR : RosatiCalculus) (p : InfiniteLevelPoint D s) (i : Lev D) :
    NaiveModuliObject i Ω where
  u := mkU H1 H2 H3 p i
  theta := theta_mk H1 H2 H3 H4 H5 hR p i
  ι := p.i
  nrm := normalised_tensorPower hR p i.t
  ros := rosati_tensorPower hR p i.t (by have := i.ht; omega)
  Q := fun r => toId p.X (p.μ.η (i.x r))
  Q_tors := fun r => tor_pt p.μ.η p.μ.ker i.m _ (i.hx r)

theorem levelImage_mk (H1 : PolarisationKernelFinite) (H2 : EulerCharacteristicProperty) (H3 : HCl) (H4 : HEt) (H5 : HTh) (hR : RosatiCalculus) (p : InfiniteLevelPoint D s) (i : Lev D) :
    IsImageAtLevel i p (mkN H1 H2 H3 H4 H5 hR p i) := by
  refine ⟨Hom.id p.X, ?_, fun b => Hom.ext' ((Category.comp_id _).trans (Category.id_comp _).symm), ?_,
    fun j => ?_, fun r => ?_⟩
  · show IsIso (𝟙 p.X.A)
    infer_instance
  · exact locIso _ ((Scheme.Modules.pullbackId _).app _)
  · exact pt_eq _
  · exact pt_eq _

theorem entry (H1 : PolarisationKernelFinite) (H2 : EulerCharacteristicProperty) (H3 : HCl) (H4 : HEt) (H5 : HTh) (hR : RosatiCalculus) : Entry :=
  fun _ _ _ _ _ _ _ _ _ i p => ⟨_, levelImage_mk H1 H2 H3 H4 H5 hR p i⟩
end SG.MarkingIndependence

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry GoodReductionJacobian
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (RosatiCalculus)
theorem exists_levelImage_of_rosatiCalculus (hR : RosatiCalculus) : Entry :=
  MarkingIndependence.entry (fun k _ _ _ f L M hM hK => Polarisation.kernelPts_finite_of_kernelTrivial k f L M hM hK)
    (fun K _ _ f L hA 𝒦 M hM hK => AbelianSchemePropertyBundle.eulerChar_sq_eq_one_of_kernelTrivial K f L hA 𝒦 M hM hK)
    (fun k _ _ _ f L hc hA M hM hK hp n hn N e =>
      Polarisation.closedImmersionBySections_of_iso_tensorPow_of_kernelTrivial_of_finrank_pos k f L hc hA M hM hK hp n hn N e)
    (fun L hc hA g hd n hn hu δ hδ =>
      AbelianSchemePropertyBundle.exists_etale_typeGroup_nsmul_eq_one_iff_of_isUnit L hc hA g hd n hn hu δ hδ)
    (fun δ _ hδ hn _ _ hn' hd u hu =>
      PolarisedAbelianScheme.thetaTypeLocally_of_rootedSymmetricOfType δ hδ hn hn' hd u hu) hR
end SG

end
end
end IwahoriModel
end
end
