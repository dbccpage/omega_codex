import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModuliScheme
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.EndomorphismBaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.UnramifiedAlgebraPoints
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.FrobeniusSymmetricTensors
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.CountablyManyConjugates
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.ValuationRingHomomorphisms
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModuliBaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.ForgetfulMapEtale
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ForgetLevel
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Uniqueness
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.RelationCalculus
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace IwahoriModel
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl
namespace DivisibilityAtPlaceDescent
section plain
variable {R S : Type} [CommRing R] [CommRing S] {g g' g'' : ℕ} {φ : R →+* S}
  {X : AbS R g} {Y : AbS R g'} {Z : AbS R g''} {X' : AbS S g} {Y' : AbS S g'} {Z' : AbS S g''}
  {a : X'.A ⟶ X.A} {b : Y'.A ⟶ Y.A} {e : Z'.A ⟶ Z.A}
theorem baseChange_hom_unique (hY : IsBC φ Y Y' b) {u v : Hom X' Y'} {f : Hom X Y}
    (hu : Hom.m u ≫ b = a ≫ Hom.m f) (hv : Hom.m v ≫ b = a ≫ Hom.m f) : u = v :=
  Hom.ext' (hY.pb.hom_ext (hu.trans hv.symm) (by rw [Hom.over, Hom.over]))
theorem exists_baseChange_hom (hX : IsBC φ X X' a) (hY : IsBC φ Y Y' b) (f : Hom X Y) :
    ∃ f' : Hom X' Y', Hom.m f' ≫ b = a ≫ Hom.m f :=
  ⟨_, ((bcHom_holds R S φ g g' X X' a Y Y' b hX hY).choose_spec f).1⟩
theorem baseChange_hom_comp {f : Hom X Y} {f' : Hom X' Y'} {h : Hom Y Z} {h' : Hom Y' Z'}
    (hf : Hom.m f' ≫ b = a ≫ Hom.m f) (hh : Hom.m h' ≫ e = b ≫ Hom.m h) :
    Hom.m (Hom.comp h' f') ≫ e = a ≫ Hom.m (Hom.comp h f) := by
  simp only [Hom.comp_m, Category.assoc, hh]; rw [reassoc_of% hf]
theorem baseChange_hom_id : Hom.m (Hom.id X') ≫ a = a ≫ Hom.m (Hom.id X) :=
  (Category.id_comp _).trans (Category.comp_id _).symm
theorem baseChange_hom_nsmul (hX : IsBC φ X X' a) (hY : IsBC φ Y Y' b) (n : ℕ) {f : Hom X Y} {f' : Hom X' Y'}
    (hf : Hom.m f' ≫ b = a ≫ Hom.m f) : Hom.m (n • f') ≫ b = a ≫ Hom.m (n • f) := by
  obtain ⟨β, hβ⟩ := bcHom_holds R S φ g g' X X' a Y Y' b hX hY
  rw [(hβ f).2 f' hf, ← map_nsmul]; exact (hβ _).1
theorem quasiInvertible_baseChange {X Y : AbS R g} {X' Y' : AbS S g} {a : X'.A ⟶ X.A} {b : Y'.A ⟶ Y.A}
    (hX : IsBC φ X X' a) (hY : IsBC φ Y Y' b) {f : Hom X Y} {f' : Hom X' Y'}
    (hf : Hom.m f' ≫ b = a ≫ Hom.m f) (h : HasQuasiInverse f) : HasQuasiInverse f' := by
  obtain ⟨ψ, n, hn, E⟩ := h
  obtain ⟨ψ', hψ⟩ := exists_baseChange_hom hY hX ψ
  exact ⟨ψ', n, hn, baseChange_hom_unique hX (baseChange_hom_comp hf hψ) (by rw [E]; exact baseChange_hom_nsmul hX hX n baseChange_hom_id)⟩
theorem multiplier_baseChange {X Y : AbS R g} {X' Y' : AbS S g} {a : X'.A ⟶ X.A} {b : Y'.A ⟶ Y.A}
    (hX : IsBC φ X X' a) (hY : IsBC φ Y Y' b) {f : Hom X Y} {f' : Hom X' Y'}
    (hf : Hom.m f' ≫ b = a ≫ Hom.m f) {c : Pic X.A} {c' : Pic Y.A} {m : ℕ} (h : Mult c c' f m) :
    Mult (pbc a c) (pbc b c') f' m := fun T s x y => by
  rw [Obj.pairing_pushforwardPoint hY c' s _ rfl, Obj.pairing_pushforwardPoint hX c s _ rfl, Hf.pushPoint_app hX hY hf s _ rfl,
    Hf.pushPoint_app hX hY hf s _ rfl, h]
end plain
section obj
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {R S : Type} [CommRing R] [CommRing S]
  {g : ℕ} {φ : R →+* S} {X Y Z : AbelianSchemeWithAction O R g} {X' Y' Z' : AbelianSchemeWithAction O S g}
  {a : X'.X.A ⟶ X.X.A} {b : Y'.X.A ⟶ Y.X.A} {e : Z'.X.A ⟶ Z.X.A}
theorem orderLinear_baseChange (oa : IsActionBaseChange φ X X' a) (ob : IsActionBaseChange φ Y Y' b) {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X}
    (hf : Hom.m f' ≫ b = a ≫ Hom.m f) (h : IsOrderLinearHom X.i Y.i f) : IsOrderLinearHom X'.i Y'.i f' := fun c =>
  baseChange_hom_unique ob.bc (baseChange_hom_comp (oa.lin c) hf) (by rw [h c]; exact baseChange_hom_comp hf (ob.lin c))
theorem isLinearQuasiInvertible_baseChange (oa : IsActionBaseChange φ X X' a) (ob : IsActionBaseChange φ Y Y' b) {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X}
    (hf : Hom.m f' ≫ b = a ≫ Hom.m f) (h : IsLinearQuasiInvertible (X := X) (Y := Y) f) : IsLinearQuasiInvertible (X := X') (Y := Y') f' :=
  ⟨orderLinear_baseChange oa ob hf h.1, quasiInvertible_baseChange oa.bc ob.bc hf h.2⟩
theorem dvdAt_baseChange (L : SplitPlaceIdempotents O W) (w : W) (oa : IsActionBaseChange φ X X' a) (ob : IsActionBaseChange φ Y Y' b) (oe : IsActionBaseChange φ Z Z' e)
    {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} {h : Hom X.X Z.X} {h' : Hom X'.X Z'.X}
    (hf : Hom.m f' ≫ b = a ≫ Hom.m f) (hh : Hom.m h' ≫ e = a ≫ Hom.m h) (H : L.DividesAtPlace w f h) : L.DividesAtPlace w f' h' := by
  obtain ⟨c, ρ, hc, E⟩ := H
  obtain ⟨ρ', hρ⟩ := exists_baseChange_hom ob.bc oe.bc ρ
  exact ⟨c, ρ', hc, baseChange_hom_unique oe.bc (baseChange_hom_comp (oa.lin c) hh) (by rw [E]; exact baseChange_hom_comp hf hρ)⟩
theorem mul_primePow_commute_baseChange (L : SplitPlaceIdempotents O W) (oa : IsActionBaseChange φ X X' a) (r : ℕ) :
    Hom.m (L.mul X' r) ≫ a = a ≫ Hom.m (L.mul X r) := baseChange_hom_nsmul oa.bc oa.bc _ baseChange_hom_id
theorem isogenyAt_baseChange (L : SplitPlaceIdempotents O W) (w : W) (r : ℕ) (oa : IsActionBaseChange φ X X' a) (ob : IsActionBaseChange φ Y Y' b)
    {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} (hf : Hom.m f' ≫ b = a ≫ Hom.m f) {c : Pic X.X.A} {c' : Pic Y.X.A}
    (H : L.AtW w r c c' f) : L.AtW w r (pbc a c) (pbc b c') f' where
  lin := orderLinear_baseChange oa ob hf H.lin
  qi := by
    obtain ⟨k, E⟩ := H.qi
    obtain ⟨k', hk⟩ := exists_baseChange_hom ob.bc oa.bc k
    exact ⟨k', baseChange_hom_unique oa.bc (baseChange_hom_comp hf hk) (by rw [E]; exact mul_primePow_commute_baseChange L oa _)⟩
  mult := multiplier_baseChange oa.bc ob.bc hf H.mult
  off u h1 h2 := ⟨dvdAt_baseChange L u oa ob oa hf (mul_primePow_commute_baseChange L oa r) (H.off u h1 h2).1,
    dvdAt_baseChange L u oa oa ob (mul_primePow_commute_baseChange L oa r) hf (H.off u h1 h2).2⟩
theorem isPolarisation_baseChange (oa : IsActionBaseChange φ X X' a) {c : Pic X.X.A} {t : ℕ} (H : IsPol X c t) : IsPol X' (pbc a c) t where
  ros q T s x y := by
    rw [Obj.pairing_pushforwardPoint oa.bc c s _ rfl, Obj.pairing_pushforwardPoint oa.bc c s _ rfl, orderActionOnPoints, orderActionOnPoints,
      Hf.pushPoint_app oa.bc oa.bc (oa.lin _) s _ rfl, Hf.pushPoint_app oa.bc oa.bc (oa.lin _) s _ rfl]
    exact H.ros q _ _ _ _
  ker T _ _ x hx := by
    letI : Algebra R T := ((algebraMap S T).comp φ).toAlgebra
    have hu : spm (algebraMap S T) ≫ spm φ = spm (algebraMap R T) := (AbelianSchemeRigidity.specMap_comp₂₉ φ (algebraMap S T)).symm
    apply Obj.pushforwardPoint_injective oa.bc _ _ hu
    rw [map_nsmul, map_zero]
    refine H.ker T _ fun T' ψ y => ?_
    obtain ⟨y', rfl⟩ := Obj.exists_pu_eq oa.bc (ψ ≫ spm (algebraMap S T)) _ (by rw [Category.assoc, hu]) y
    rw [← hx T' ψ y', Obj.pairing_pushforwardPoint oa.bc c _ (ψ ≫ spm (algebraMap R T)) (by rw [Category.assoc, hu])]
    rfl
end obj
section ord
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {g : ℕ} {X : AbS R g} {X' : AbS S g}
  {a : X'.A ⟶ X.A}
open FiniteSubgroupOrder
theorem ord_gen [Nontrivial S] (hX : IsBC (algebraMap R S) X X' a) {A : PointSubfunctor X} {A' : PointSubfunctor X'}
    (hK : ∀ (T : Type) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T] (x : X'.P T),
      A' T x ↔ A T (bx bcPt_holds hX T x)) {n : ℕ} (hO : Ord X A n) : Ord X' A' n := by
  obtain ⟨𝒯, _, _, x₀, hfin, hfree, hrank, hrep⟩ := hO
  let inR : 𝒯 →ₐ[R] S ⊗[R] 𝒯 := Algebra.TensorProduct.includeRight
  obtain ⟨x₀', hx₀'⟩ := bx_surjective bcPt_holds hX (S ⊗[R] 𝒯) (P.map X inR x₀)
  refine ⟨S ⊗[R] 𝒯, inferInstance, inferInstance, x₀', inferInstance, inferInstance, ?_, ?_⟩
  · haveI : Nontrivial R := (algebraMap R S).domain_nontrivial
    rw [Module.finrank_baseChange]; exact hrank
  · intro T _ _
    letI : Algebra R T := ((algebraMap S T).comp (algebraMap R S)).toAlgebra
    haveI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have key : ∀ h' : S ⊗[R] 𝒯 →ₐ[S] T,
        bx bcPt_holds hX T (P.map X' h' x₀') = P.map X ((h'.restrictScalars R).comp inR) x₀ := by
      intro h'; rw [algebraPointBaseChange_map, hx₀', pmap_comp]
    intro x
    constructor
    · rw [hK]
      constructor
      · intro hk
        obtain ⟨h, hh⟩ := ((hrep T _).1).1 hk
        refine ⟨Algebra.TensorProduct.lift (Algebra.ofId S T) h (fun _ _ => Commute.all _ _),
          algebraPointBaseChange_injective bcPt_holds hX T ?_⟩
        rw [key, ← hh]; congr 1; ext t; simp [inR]
      · rintro ⟨h', rfl⟩
        rw [key]; exact ((hrep T _).1).2 ⟨_, rfl⟩
    · intro h₁ h₂ e
      have e' := congrArg (bx bcPt_holds hX T) e
      rw [key, key] at e'
      have e'' := (hrep T (0 : X.P T)).2 _ _ e'
      exact Algebra.TensorProduct.ext (Subsingleton.elim _ _) e''
end ord
open FiniteSubgroupOrder
section bc
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {R S : Type} [CommRing R] [CommRing S]
  {g : ℕ} {φ : R →+* S} {X Y Z : AbelianSchemeWithAction O R g} {X' Y' Z' : AbelianSchemeWithAction O S g}
  {a : X'.X.A ⟶ X.X.A} {b : Y'.X.A ⟶ Y.X.A} {e : Z'.X.A ⟶ Z.X.A}
theorem primaryPart_restrict (L : SplitPlaceIdempotents O W) (w : W) {T T' : SmallScheme₄} {t : T ⟶ Sp R} {t' : T' ⟶ Sp R} (ψ : T' ⟶ T) (h : ψ ≫ t = t')
    {x : X.X.Pt t} (H : L.IsPrimaryPoint X w x) : L.IsPrimaryPoint X w (Pt.res X.X ψ h x) := by
  obtain ⟨n, h1, h2⟩ := H
  exact ⟨n, by rw [← map_nsmul, h1, map_zero], by rw [orderActionOnPoints, Hom.app_res, show Hom.app (End.h (X.i ((1 - L.e w) ^ n))) t x = 0 from h2, map_zero]⟩
theorem primaryAt_iff_primaryAt_baseChange (L : SplitPlaceIdempotents O W) (w : W) [Algebra R S] (hX : IsBC (algebraMap R S) X.X X'.X a)
    (hl : ∀ c, Hom.m (End.h (X'.i c)) ≫ a = a ≫ Hom.m (End.h (X.i c))) (T : Type) [CommRing T] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] (x : X'.X.P T) : L.IsPrimaryPoint X' w x ↔ L.IsPrimaryPoint X w (bx bcPt_holds hX T x) := by
  have e2 : ∀ c, orderActionOnPoints X.i c (bx bcPt_holds hX T x) = bx bcPt_holds hX T (orderActionOnPoints X'.i c x) :=
    fun c => (app_algebraPointBaseChange bcPt_holds hX hX T _ _ (hl c) x)
  have inj := algebraPointBaseChange_injective bcPt_holds hX T
  constructor
  · rintro ⟨n, h1, h2⟩
    exact ⟨n, by rw [← map_nsmul, h1, map_zero], by rw [e2, h2, map_zero]⟩
  · rintro ⟨n, h1, h2⟩
    exact ⟨n, inj (by rw [map_nsmul, h1, map_zero]), inj (by rw [← e2, h2, map_zero])⟩
theorem degree_baseChange (L : SplitPlaceIdempotents O W) (w : W) [Nontrivial S] (oa : IsActionBaseChange φ X X' a) (ob : IsActionBaseChange φ Y Y' b)
    {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} (hf : Hom.m f' ≫ b = a ≫ Hom.m f) {d : ℕ} (H : L.HasKernelDegreeAtPlace w f d) :
    L.HasKernelDegreeAtPlace w f' d := by
  letI : Algebra R S := φ.toAlgebra
  have hX : IsBC (algebraMap R S) X.X X'.X a := oa.bc
  have hY : IsBC (algebraMap R S) Y.X Y'.X b := ob.bc
  refine ord_gen hX (fun T _ _ _ _ x => ?_) H
  have e1 := app_algebraPointBaseChange bcPt_holds hX hY T f f' hf x
  have injY := algebraPointBaseChange_injective bcPt_holds hY T
  exact and_congr ⟨fun h => by rw [e1, h, map_zero], fun h => injY (by rw [← e1, h, map_zero])⟩
    (primaryAt_iff_primaryAt_baseChange L w hX oa.lin T x)
theorem epi_spec_of_faithfullyFlat {T U : Type} [CommRing T] [CommRing U] (j : T →+* U) (h : j.FaithfullyFlat) : Epi (spm j) := by
  have h1 : Flat (spm j) := Flat.SpecMap_iff.2 h.flat
  have h2 : Surjective (spm j) := ⟨((RingHom.FaithfullyFlat.iff_flat_and_comap_surjective).1 h).2⟩
  exact Flat.epi_of_flat_of_surjective _
theorem divisibility_descent [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [IsNoetherianRing R] [IsNoetherianRing S]
    (dv : DivisibilityAtPlaceCalculus) (L : SplitPlaceIdempotents O W) (w : W) (hφ : φ.FaithfullyFlat) (oa : IsActionBaseChange φ X X' a) (ob : IsActionBaseChange φ Y Y' b)
    (oe : IsActionBaseChange φ Z Z' e) {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} {h : Hom X.X Z.X} {h' : Hom X'.X Z'.X}
    (hf : Hom.m f' ≫ b = a ≫ Hom.m f) (hh : Hom.m h' ≫ e = a ≫ Hom.m h) (hq : IsLinearQuasiInvertible (X := X) (Y := Y) f)
    (hl : IsOrderLinearHom X.i Z.i h) (H : L.DividesAtPlace w f' h') : L.DividesAtPlace w f h := by
  have le' := ((dv O W L g S).2.2.2.2.2 w X' Y' Z' f' h' (isLinearQuasiInvertible_baseChange oa ob hf hq) (orderLinear_baseChange oa oe hh hl)).1.1 H
  refine ((dv O W L g R).2.2.2.2.2 w X Y Z f h hq hl).1.2 ?_
  rintro T _ _ x ⟨hx, hp⟩
  refine ⟨?_, hp⟩
  letI : Algebra R S := φ.toAlgebra
  haveI : Module.FaithfullyFlat R S := hφ
  have hX : IsBC (algebraMap R S) X.X X'.X a := oa.bc
  have hY : IsBC (algebraMap R S) Y.X Y'.X b := ob.bc
  have hZ : IsBC (algebraMap R S) Z.X Z'.X e := oe.bc
  let j : T →ₐ[R] T ⊗[R] S := Algebra.TensorProduct.includeLeft
  letI : Algebra S (T ⊗[R] S) := (Algebra.TensorProduct.includeRight : S →ₐ[R] T ⊗[R] S).toRingHom.toAlgebra
  haveI : IsScalarTower R S (T ⊗[R] S) := IsScalarTower.of_algebraMap_eq fun r => by
    show algebraMap R T r ⊗ₜ[R] (1 : S) = (1 : T) ⊗ₜ[R] (algebraMap R S r)
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
  obtain ⟨x', hx'⟩ := bx_surjective bcPt_holds hX (T ⊗[R] S) (P.map X.X j x)
  have hj : Epi (spm j.toRingHom) := epi_spec_of_faithfullyFlat _ ((RingHom.faithfullyFlat_algebraMap_iff).2
    (inferInstance : Module.FaithfullyFlat T (T ⊗[R] S)))
  have k1 : Hom.app f' _ x' = 0 := algebraPointBaseChange_injective bcPt_holds hY _ (by
    rw [← app_algebraPointBaseChange bcPt_holds hX hY _ f f' hf, hx', map_zero]
    exact (Hom.app_res f _ _ x).trans (by rw [hx, map_zero]))
  have k2 : L.IsPrimaryPoint X' w x' := (primaryAt_iff_primaryAt_baseChange L w hX oa.lin _ x').2 (hx' ▸ primaryPart_restrict L w _ _ hp)
  have k3 := (le' _ x' ⟨k1, k2⟩).1
  have k4 := app_algebraPointBaseChange bcPt_holds hX hZ _ h h' hh x'
  rw [k3, map_zero, hx'] at k4
  have k5 : P.map Z.X j (Hom.app h _ x) = P.map Z.X j 0 := by
    rw [map_zero]; exact (Hom.app_res h _ _ x).symm.trans k4
  exact Subtype.ext ((cancel_epi (spm j.toRingHom)).1 (congrArg Subtype.val k5))
end bc
end DivisibilityAtPlaceDescent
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
noncomputable section
namespace SG.Md
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Md
export _root_.UnitaryShimuraModels.Md (PolarisedLocalBaseChange SmallPolarisedAbelianScheme em isBaseChange_id_iff specMap_ringHom_comp₂ specMap_ringHom_id₆)
open AbS Cl
variable {T T' T'' : Type} [CommRing T] [CommRing T'] [CommRing T''] {g d n : ℕ}
namespace BCL
open _root_.UnitaryShimuraModels.Md.PolarisedLocalBaseChange
export _root_.UnitaryShimuraModels.Md.PolarisedLocalBaseChange (comp refl)
variable {φ : T →+* T'} {ψ : T' →+* T''} {u : SmallPolarisedAbelianScheme g d n T} {u' : SmallPolarisedAbelianScheme g d n T'} {u'' : SmallPolarisedAbelianScheme g d n T''}
end BCL
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D}
structure NaiveObjectBaseChange (φ : T →+* T') (u : NaiveModuliObject i T) (u' : NaiveModuliObject i T') (gA : u'.X.A ⟶ u.X.A) : Prop where
  b : PolarisedLocalBaseChange φ u.u u'.u gA
  ι : ∀ b, em (u'.ι b) ≫ gA = gA ≫ em (u.ι b)
  Q : ∀ s, (u'.Q s).1 ≫ gA = spm φ ≫ (u.Q s).1
namespace NaiveObjectBaseChange
open _root_.UnitaryShimuraModels.Md.NaiveObjectLocalBaseChange
variable {φ : T →+* T'} {ψ : T' →+* T''} {u : NaiveModuliObject i T} {u' : NaiveModuliObject i T'} {u'' : NaiveModuliObject i T''}
theorem refl (u : NaiveModuliObject i T) : NaiveObjectBaseChange (RingHom.id T) u u (𝟙 _) :=
  ⟨PolarisedLocalBaseChange.refl _, fun _ => by simp, fun _ => by rw [specMap_ringHom_id₆]; simp⟩
theorem comp {a : u'.X.A ⟶ u.X.A} {b : u''.X.A ⟶ u'.X.A} (h : NaiveObjectBaseChange φ u u' a) (h' : NaiveObjectBaseChange ψ u' u'' b) {χ : T →+* T''}
    (e : ψ.comp φ = χ) : NaiveObjectBaseChange χ u u'' (b ≫ a) :=
  ⟨h.b.comp h'.b e, fun c => by rw [← Category.assoc, h'.ι, Category.assoc, h.ι, Category.assoc],
    fun j => by rw [← e, ← Category.assoc, h'.Q, Category.assoc, h.Q, specMap_ringHom_comp₂, Category.assoc]⟩
theorem symm {u v : NaiveModuliObject i T} {a : v.X.A ⟶ u.X.A} (h : NaiveObjectBaseChange (RingHom.id T) u v a) :
    ∃ b, NaiveObjectBaseChange (RingHom.id T) v u b := by
  obtain ⟨b, e, hb⟩ := h.b.cancel (ψ := RingHom.id _) (PolarisedLocalBaseChange.refl u.u) (RingHom.id_comp _)
  have := (isBaseChange_id_iff.1 h.b.bc).1
  refine ⟨b, hb, fun c => ?_, fun j => ?_⟩
  · rw [← cancel_mono a, Category.assoc, Category.assoc, h.ι, e, ← Category.assoc, e]; simp
  · rw [← cancel_mono a, Category.assoc, Category.assoc, h.Q, e, specMap_ringHom_id₆]; simp
theorem iso_iff {u v : NaiveModuliObject i T} : u.Iso v ↔ ∃ θ, NaiveObjectBaseChange (RingHom.id T) v u θ := by
  constructor
  · rintro ⟨θ, h0, h1, h2, h3, h4⟩
    exact ⟨Hom.m θ, ⟨isBaseChange_id_iff.2 ⟨h0, Hom.over θ, θ.2⟩,
      (locIso_iff u.u.f (invertible_pullback _ v.u.pol_isInvertible) u.u.pol_isInvertible).1 h2,
      fun j => by rw [specMap_ringHom_id₆, Category.id_comp]; exact h3 j⟩, fun b => congrArg Hom.m (h1 b),
      fun j => by rw [specMap_ringHom_id₆, Category.id_comp]; exact h4 j⟩
  · rintro ⟨θ, h⟩
    obtain ⟨h0, w, hh⟩ := isBaseChange_id_iff.1 h.b.bc
    exact ⟨⟨⟨θ, w⟩, hh⟩, h0, fun b => Hom.ext' (h.ι b),
      (locIso_iff u.u.f (invertible_pullback _ v.u.pol_isInvertible) u.u.pol_isInvertible).2 h.b.li,
      fun j => (h.b.P j).trans (by rw [specMap_ringHom_id₆]; exact Category.id_comp _),
      fun j => (h.Q j).trans (by rw [specMap_ringHom_id₆]; exact Category.id_comp _)⟩
end NaiveObjectBaseChange
theorem iso_u {u v : NaiveModuliObject i T} (h : u.Iso v) : u.u.Iso v.u := by
  obtain ⟨θ, h0, -, h2, h3, -⟩ := h
  exact ⟨@asIso _ _ _ _ (Hom.m θ) h0, Hom.over θ, fun t x y => congrArg Subtype.val (θ.2 t x y), h3, h2⟩
theorem nonempty_moduli_baseChange {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (M : Mod i R) : Nonempty (Mod i R') := by
  obtain ⟨m, N, h, j, hh, hj, hq, e⟩ := M.qp
  let _ := ρ.toAlgebra
  let p := ProjSpace.map R R' m
  let π := pullback.snd h (pullback.fst j p) ≫ pullback.snd j p ≫ ProjSpace.π R' m
  have hp : IsPullback (pullback.fst h (pullback.fst j p)) π M.π (spm ρ) := by
    rw [← e]
    exact (IsPullback.of_hasPullback h _).paste_vert
      ((IsPullback.of_hasPullback j p).paste_vert (ProjSpace.isPullback_map R R' m))
  have w : ∀ {T : Type} [CommRing T] (s : R' →+* T) (u : NaiveModuliObject i T), M.pt (s.comp ρ) u ≫ M.π = spm s ≫ spm ρ :=
    fun s u => by rw [M.pt_over, specMap_ringHom_comp₂]
  refine ⟨⟨_, π, ⟨m, _, pullback.snd h _, pullback.snd j p, inferInstance, inferInstance, inferInstance, rfl⟩,
    fun s u => hp.lift _ _ (w s u), fun s u => hp.lift_snd _ _ _, fun s x hx => ?_, fun s u u' => ?_,
    fun s φ u u' gA hb => ?_⟩⟩
  · obtain ⟨u, hu⟩ := M.pt_surj (s.comp ρ) (x ≫ pullback.fst _ _)
      (by rw [Category.assoc, hp.w, ← Category.assoc, hx, specMap_ringHom_comp₂])
    exact ⟨u, hp.hom_ext (by rw [hp.lift_fst, hu]) (by rw [hp.lift_snd, hx])⟩
  · rw [← M.pt_iff (s.comp ρ)]
    exact ⟨fun h => by simpa only [hp.lift_fst] using congrArg (· ≫ pullback.fst _ _) h,
      fun h => hp.hom_ext (by rw [hp.lift_fst, hp.lift_fst, h]) (by rw [hp.lift_snd, hp.lift_snd])⟩
  · refine hp.hom_ext ?_ ?_
    · rw [hp.lift_fst, Category.assoc, hp.lift_fst]; exact M.pt_bc (s.comp ρ) φ u u' gA hb
    · rw [hp.lift_snd, Category.assoc, hp.lift_snd, specMap_ringHom_comp₂]
end SG.Md

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS HomBaseChange IsogOf Sp ofPolarisedAbelianScheme spm)
namespace Md
open _root_.UnitaryShimuraModels.Md
export _root_.UnitaryShimuraModels.Md (PolarisedLocalBaseChange FinRep ActionTorsionFunctor Sys bcE endBaseChange_comp bcP torsion_nsmul_pointBaseChange_eq_zero pointBaseChange_comp cond_baseChange end_ext factor glue io nrm_iff pt_ext rm rosati_iff_isRosatiFamily specMap_ringHom_comp₂ specMap_ringHom_id₆ str_fin)
open AbS Cl PolarisedAbelianScheme
variable {k : Type} [Field k] [NumberField k] {D : Dat k} (i : Lev D)
theorem nonempty_moduli_of_finiteType (bh : HomBaseChange) (io : IsogOf) (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] (hn : IsUnit (i.n : R))
    (ht : IsUnit (i.t : R)) : Nonempty (Mod i R) := by
  have hd : i.t ^ D.g - 1 + 1 = i.t ^ D.g := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by have := i.ht; omega))
  obtain ⟨M, π, pt, hM, -, hqc, hlfp, -, qn, qι, hq, eq⟩ :=
    Satisfying.exists_isFineModuli_thetaTypeLocally_quasiProjective D.g (i.t ^ D.g - 1) i.n (fun _ => i.t)
      (by simp [hd]) i.hn R hn (by rw [hd, Nat.cast_pow]; exact ht.pow _)
  have h0 : ∀ {T : Type} [CommRing T] (x : Sp T ⟶ M), ∃ w, (pt T (x ≫ π) w).1 = x := fun x => by
    obtain ⟨w, hw⟩ := hM.pt_surjective _ (x ≫ π) ⟨x, rfl⟩
    exact ⟨w, congrArg Subtype.val hw⟩
  choose w hw using @h0
  have un : ∀ {T : Type} [CommRing T] (x : Sp T ⟶ M), IsUnit (i.n : T) := fun x => by
    simpa using hn.map (rm (x ≫ π))
  have h1 : ∀ {T T' : Type} [CommRing T] [CommRing T'] (ψ : T →+* T') (s : Sp T ⟶ Sp R) v {x' : Sp T' ⟶ M},
      spm ψ ≫ (pt T s v).1 = x' → ∃ a, PolarisedLocalBaseChange ψ v.val (w x').val a := by
    intro T T' _ _ ψ s v x' h
    obtain ⟨u', hu'⟩ := exists_isPullback ψ v.val
    have e := hM.pt_pullback T T' ψ s (x' ≫ π) (by rw [← h, Category.assoc, (pt T s v).2]) v
      ⟨u', thetaTypeLocally_of_isPullback _ ψ _ _ hu' v.prop⟩ hu'
    obtain ⟨θ, hθ⟩ := PolarisedLocalBaseChange.of_iso (hM.pt_injective T' (x' ≫ π) (w x') _ (Subtype.ext ((hw x').trans (e.trans h).symm)))
    obtain ⟨a, ha⟩ := PolarisedLocalBaseChange.polarisedLocalBaseChange_of_isPullback hu'
    exact ⟨_, ha.comp hθ (RingHom.id_comp _)⟩
  have h2 : ∀ {T T' : Type} [CommRing T] [CommRing T'] (ψ : T →+* T') {x : Sp T ⟶ M} {x' : Sp T' ⟶ M},
      spm ψ ≫ x = x' → ∃ a, PolarisedLocalBaseChange ψ (w x).val (w x').val a := fun ψ x x' h => h1 ψ _ (w x) (by rw [hw, h])
  choose gm hgm using @h2
  let Y : Sys M D.g (i.t ^ D.g - 1 + 1) :=
    { X := fun x => ofPolarisedAbelianScheme (w x).val, L := fun x => (w x).val.pol, inv := fun x => (w x).val.pol_isInvertible
      va := fun x => (w x).val.pol_veryAmple, h0 := fun x => (w x).val.pol_finrank
      gm := fun ψ _ _ h => gm ψ h, bc := fun ψ _ _ h => (hgm ψ h).bc, localIso := fun ψ _ _ h => (hgm ψ h).li
      gm_id := fun {_ _ x} h => (hgm _ h).uniq i.hn (un x) (PolarisedLocalBaseChange.refl _)
      gm_comp := fun ψ ψ' _ _ x'' h h' h'' => ((hgm ψ h).comp (hgm ψ' h') rfl).uniq i.hn (un x'') (hgm _ h'') }
  let F := ActionTorsionFunctor bh Y (D.a : D.O) i.r i.m
  obtain ⟨Z, ζ, hζ, ⟨r⟩⟩ := glue F fun T _ x => by
    obtain ⟨A, _, _, σ, y, rfl⟩ := factor π x
    exact FinRep.loc_loc (G := F) (str_fin bh io D.g_pos (Y.loc y) _ _ i.hm) σ
  let toN : ∀ {T : Type} [CommRing T] {x : Sp T ⟶ M}, F.obj x → NaiveModuliObject i T := fun {_ _ x} a =>
    ⟨(w x).val, (w x).prop, a.1.1, (nrm_iff _ _ (Y.inv x)).2 a.2.2, (rosati_iff_isRosatiFamily _ (Y.inv x)).2 a.2.1,
      fun j => (a.1.2 j).1, fun j => (a.1.2 j).2⟩
  have nb_map : ∀ {T T' : Type} [CommRing T] [CommRing T'] (ψ : T →+* T') {x : Sp T ⟶ M} {x' : Sp T' ⟶ M}
      (h : spm ψ ≫ x = x') (a : F.obj x), NaiveObjectBaseChange ψ (toN a) (toN (F.map ψ h a)) (gm ψ h) := fun ψ _ _ h a =>
    ⟨hgm ψ h, fun b => endBaseChange_comp bh (Y.bc ψ h) _, fun j => pointBaseChange_comp (Y.bc ψ h) _⟩
  have nb_uniq : ∀ {T T' : Type} [CommRing T] [CommRing T'] {ψ : T →+* T'} {u : NaiveModuliObject i T} {x' : Sp T' ⟶ M}
      {a a' : F.obj x'} {g g'}, NaiveObjectBaseChange ψ u (toN a) g → NaiveObjectBaseChange ψ u (toN a') g' → a = a' := by
    intro T T' _ _ ψ u x' a a' g g' h h'
    obtain rfl : g = g' := h.b.uniq i.hn (un x') h'.b
    exact Subtype.ext (Prod.ext (RingHom.ext fun b => end_ext h.b.bc ((h.ι b).trans (h'.ι b).symm))
      (funext fun j => Subtype.ext (pt_ext h.b.bc ((h.Q j).trans (h'.Q j).symm))))
  let xu : ∀ {T : Type} [CommRing T], (R →+* T) → NaiveModuliObject i T → (Sp T ⟶ M) := fun s u =>
    (pt _ (spm s) ⟨u.u, u.theta⟩).1
  have h3 : ∀ {T : Type} [CommRing T] (s : R →+* T) (u : NaiveModuliObject i T), ∃ (a : F.obj (xu s u)) (g : _),
      NaiveObjectBaseChange (RingHom.id T) u (toN a) g := fun s u => by
    obtain ⟨g, hg⟩ := h1 (RingHom.id _) (spm s) ⟨u.u, u.theta⟩ (x' := xu s u) (by rw [specMap_ringHom_id₆]; simp [xu])
    exact ⟨⟨((bcE bh hg.bc).comp u.ι, fun j => ⟨bcP hg.bc (u.Q j), torsion_nsmul_pointBaseChange_eq_zero _ (u.Q_tors j)⟩),
      cond_baseChange bh hg.bc hg.li ⟨(rosati_iff_isRosatiFamily _ u.u.pol_isInvertible).1 u.ros, (nrm_iff _ _ u.u.pol_isInvertible).1 u.nrm⟩⟩,
      g, hg, fun b => endBaseChange_comp bh hg.bc _, fun j => pointBaseChange_comp hg.bc _⟩
  choose str gs hs using @h3
  have key : ∀ {T T' : Type} [CommRing T] [CommRing T'] (s : R →+* T) (s' : R →+* T') (φ : T →+* T') (u : NaiveModuliObject i T)
      (u' : NaiveModuliObject i T') (g), NaiveObjectBaseChange φ u u' g → spm φ ≫ xu s u = xu s' u' → r.pt (str s' u') = spm φ ≫ r.pt (str s u) := by
    intro T T' _ _ s s' φ u u' g h e
    rw [← r.nat φ e, nb_uniq (h.comp (hs s' u') (RingHom.id_comp _))
      ((hs s u).comp (nb_map φ e _) (RingHom.comp_id _))]
  have : QuasiCompact (qι ≫ ProjSpace.π R qn) := eq ▸ hqc
  refine ⟨⟨Z, ζ ≫ π, ⟨qn, M, ζ, qι, hζ, hq, QuasiCompact.of_comp qι (ProjSpace.π R qn), by rw [eq]⟩,
    fun s u => r.pt (str s u), fun s u => ?_, fun {T _} s z hz => ?_, fun {T _} s u u' => ⟨fun h => ?_, fun h => ?_⟩,
    fun {T T' _ _} s φ u u' g h => ?_⟩⟩
  · rw [← Category.assoc, r.ovr]; exact (pt _ _ _).2
  · obtain ⟨a, ha⟩ := r.surj z rfl
    have e : spm (RingHom.id T) ≫ z ≫ ζ = xu s (toN a) := by
      rw [specMap_ringHom_id₆, Category.id_comp]
      refine (hw (z ≫ ζ)).symm.trans ?_
      have cg : ∀ s s' v, s = s' → (pt T s v).1 = (pt T s' v).1 := by rintro _ _ _ rfl; rfl
      exact cg _ _ _ (by rw [Category.assoc, hz])
    refine ⟨toN a, ?_⟩
    change r.pt _ = z
    rw [nb_uniq (hs s (toN a)) (nb_map _ e a), r.nat, ha, specMap_ringHom_id₆, Category.id_comp]
  · have e : spm (RingHom.id T) ≫ xu s u = xu s u' := by
      rw [specMap_ringHom_id₆, Category.id_comp, ← r.ovr (str s u), ← r.ovr (str s u')]; exact congrArg (· ≫ ζ) h
    have e1 : F.map _ e (str s u) = str s u' := r.inj _ _ (by rw [r.nat, specMap_ringHom_id₆, Category.id_comp]; exact h)
    obtain ⟨b, hb⟩ := ((hs s u).comp (nb_map _ e _) (RingHom.comp_id _)).symm
    rw [e1] at *
    exact NaiveObjectBaseChange.iso_iff.2 ⟨_, (hs s u').comp hb (RingHom.comp_id _)⟩
  · obtain ⟨θ, hθ⟩ := NaiveObjectBaseChange.iso_iff.1 h
    have := key s s _ u' u θ hθ (by
      rw [specMap_ringHom_id₆, Category.id_comp]
      exact (congrArg Subtype.val (hM.pt_iso T (spm s) ⟨u.u, u.theta⟩ ⟨u'.u, u'.theta⟩ (iso_u h))).symm)
    rwa [specMap_ringHom_id₆, Category.id_comp] at this
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact key s _ φ u u' g ⟨⟨h1, PolarisedLocalBaseChange.picClass_sub_mem_of_pullback_iso h3, h4⟩, h2, h5⟩ (hM.pt_pullback T T' φ (spm s) (spm (φ.comp s))
      (specMap_ringHom_comp₂ _ _).symm ⟨u.u, u.theta⟩ ⟨u'.u, u'.theta⟩ ⟨g, h1.pb, h1.add, h4, h3⟩).symm
end Md
theorem moduli_existence_holds (bh : HomBaseChange) (io : IsogOf) : ModEx := by
  intro k _ _ D i R _ hn ht
  let c : ℤ := i.n * i.t
  have hu : IsUnit ((i.n : Localization.Away c) * i.t) := by
    simpa [c] using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away c) c
  obtain ⟨M⟩ := @Md.nonempty_moduli_of_finiteType _ _ _ _ _ i bh io (Localization.Away c) _ (Md.ft _ _
    (@Algebra.FiniteType.of_finitePresentation _ _ _ _ _
      (IsLocalization.Away.finitePresentation c (S := Localization.Away c))))
    (isUnit_of_mul_isUnit_left hu) (isUnit_of_mul_isUnit_right hu)
  exact Md.nonempty_moduli_baseChange (IsLocalization.Away.lift c (g := Int.castRingHom R) (by simpa [c] using hn.mul ht)) M
end SG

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS AbelianSchemeBaseChangeExists HomBaseChange Glue Sp spm)
open AbS

theorem HeckeLevelMaps.torsion_locus_holds (ob : ObjectBaseChange₂) (gl : Glue) (lc : LevelStructureCalculus) : HeckeLevelMaps.TorsLoc := by
  intro k _ _ D i M hM K _ _ s₀ S hs₀ T _ w hw s u hu r
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := S.red
  have : IsReduced (Sp T) := isReduced_of_isOpenImmersion w
  obtain ⟨h1, -⟩ := HeckeLevelMaps.shimuraModel_locallyOfFiniteType_and_isSeparated S
  have := u.X.bundle.proper
  have hs : spm s = w ≫ S.f := by
    rw [← S.pt_over s u, hu]
    rfl
  have : LocallyOfFiniteType (spm s) := by rw [hs]; infer_instance
  let q := Fin.castAdd (2 * D.g) r
  apply Subtype.ext
  refine (gl K Ω (algebraMap K Ω) (Sp T) u.X.A (w ≫ S.f) (u.X.f ≫ spm s)).1 inferInstance _ _ ?_ ?_
    fun x hx => ?_
  · rw [← Category.assoc, (i.m • u.Q q).2, _root_.CategoryTheory.Category.id_comp, hs]
  · rw [← Category.assoc, (0 : u.X.Pt (𝟙 _)).2, _root_.CategoryTheory.Category.id_comp, hs]
  · obtain ⟨ψ, rfl⟩ := Hf.exists_ringHom_spm_eq x
    obtain ⟨uψ, gA, hb⟩ := (ob k D T Ω ψ).1 (i.full M hM) u
    have e1 : S.pt (ψ.comp s) uψ = spm ψ ≫ w ≫ S.c := by rw [S.pt_bc s ψ u uψ gA hb, hu]
    have hsc : spm ψ ≫ w ≫ S.f = spm (ψ.comp s) := by
      rw [← hs, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    obtain ⟨u₁, p, hu₁, hp⟩ := HeckeLevelMaps.pts S hs₀ lc (ψ.comp s) (spm ψ ≫ w) (by rw [Category.assoc]; exact hsc)
    have iso : uψ.Iso u₁ := (S.pt_iff _ uψ u₁).1 (by rw [e1, hu₁, Category.assoc])
    have hψ : i.m • uψ.Q q = 0 := HeckeLevelMaps.tors_iso iso _ (HeckeLevelMaps.torsion_smul_levelPoint_eq_zero_of_levelImage hp r)
    have hh : spm ψ ≫ 𝟙 (Sp T) = spm ψ := _root_.CategoryTheory.Category.comp_id _
    have e2 : Obj.pu hb.1 (𝟙 _) (spm ψ) (_root_.CategoryTheory.Category.id_comp _) (uψ.Q q) = Pt.res u.X (spm ψ) hh (u.Q q) :=
      Subtype.ext (by rw [Obj.pushforwardPoint_val, Pt.res_val]; exact hb.2.2.2.2 q)
    have e3 : Pt.res u.X (spm ψ) hh (i.m • u.Q q) = Pt.res u.X (spm ψ) hh 0 := by
      rw [map_nsmul, ← e2, ← map_nsmul, hψ, map_zero, map_zero]
    have := congrArg Subtype.val e3
    simpa only [Pt.res_val] using this

theorem EtFor_pf2 (fe : HeckeLevelMaps.ForgetFE) (bc : AbelianSchemeBaseChangeExists) (bh : HomBaseChange) (gl : Glue) (lc : LevelStructureCalculus) (en : Entry)
    (rc : RelCalc) : EtFor :=
  etaleForget_of_local (HeckeLevelMaps.ForgetLoc_of (objectBaseChange_of_hom_baseChange bc bh) (HeckeLevelMaps.torsion_locus_holds (objectBaseChange_of_hom_baseChange bc bh) gl lc) lc en rc) fe gl lc en rc
end SG

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG.HeckeLevelMaps
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeMaps
open AbS Md
variable {k : Type} [Field k] [NumberField k] {D : _root_.IwahoriModel.SG.Dat k} {T C E : Type} [CommRing T] [CommRing C]
  [CommRing E]

def add {i : _root_.IwahoriModel.SG.Lev D} (M : ℕ) (hM : 0 < M) (v : _root_.IwahoriModel.SG.NaiveModuliObject i T) (q : Fin (2 * D.g) → v.X.Pt (𝟙 _))
    (hq : ∀ j, (i.m * M) • q j = 0) : _root_.IwahoriModel.SG.NaiveModuliObject (i.full M hM) T where
  u := v.u
  theta := v.theta
  ι := v.ι
  nrm := v.nrm
  ros := v.ros
  Q := Fin.append v.Q q
  Q_tors s := by
    refine Fin.addCases (fun a => ?_) (fun j => ?_) s
    · rw [Fin.append_left]
      show (i.m * M) • v.Q a = 0
      rw [mul_comm, mul_smul, v.Q_tors, smul_zero]
    · rw [Fin.append_right]
      exact hq j

theorem add_new {i : _root_.IwahoriModel.SG.Lev D} {M : ℕ} {hM : 0 < M} (v : _root_.IwahoriModel.SG.NaiveModuliObject i T) (q : Fin (2 * D.g) → v.X.Pt (𝟙 _)) (hq) (j) :
    ((_root_.IwahoriModel.SG.HeckeLevelMaps.add M hM v q hq).Q (Fin.natAdd i.r j)).1 = (q j).1 :=
  congrArg Subtype.val (Fin.append_right _ _ _)

theorem add_point_castAdd {i : _root_.IwahoriModel.SG.Lev D} {M : ℕ} {hM : 0 < M} (v : _root_.IwahoriModel.SG.NaiveModuliObject i T) (q : Fin (2 * D.g) → v.X.Pt (𝟙 _)) (hq) (a) :
    ((_root_.IwahoriModel.SG.HeckeLevelMaps.add M hM v q hq).Q (Fin.castAdd (2 * D.g) a)).1 = (v.Q a).1 :=
  congrArg Subtype.val (Fin.append_left _ _ _)

theorem levelBaseChange_of_baseChange {l : _root_.IwahoriModel.SG.Lev D} {φ : T →+* C} {u : _root_.IwahoriModel.SG.NaiveModuliObject l T} {u' : _root_.IwahoriModel.SG.NaiveModuliObject l C} {a : u'.X.A ⟶ u.X.A}
    (h : u.IsNaiveObjectBaseChange φ u' a) : NaiveObjectBaseChange φ u u' a :=
  ⟨⟨h.1, PolarisedLocalBaseChange.picClass_sub_mem_of_pullback_iso h.2.2.1, h.2.2.2.1⟩, h.2.1, h.2.2.2.2⟩

theorem levelBaseChange_cancel {l : _root_.IwahoriModel.SG.Lev D} {φ : T →+* C} {ψ : C →+* E} {χ : T →+* E} {u : _root_.IwahoriModel.SG.NaiveModuliObject l T} {u' : _root_.IwahoriModel.SG.NaiveModuliObject l C}
    {u'' : _root_.IwahoriModel.SG.NaiveModuliObject l E} {a : u'.X.A ⟶ u.X.A} {κ : u''.X.A ⟶ u.X.A} (h : NaiveObjectBaseChange φ u u' a) (h' : NaiveObjectBaseChange χ u u'' κ)
    (e : ψ.comp φ = χ) : ∃ b, b ≫ a = κ ∧ NaiveObjectBaseChange ψ u' u'' b := by
  obtain ⟨b, h1, hb⟩ := h.b.cancel h'.b e
  refine ⟨b, h1, hb, fun c => ?_, fun s => ?_⟩
  · apply h.b.bc.pb.hom_ext
    · rw [Category.assoc, h1, h'.ι, Category.assoc, h.ι, ← Category.assoc, h1]
    · rw [Category.assoc, Category.assoc, Hom.over (End.h (u'.ι c)), hb.bc.pb.w, ← Category.assoc,
        Hom.over (End.h (u''.ι c)), ← hb.bc.pb.w]
  · apply h.b.bc.pb.hom_ext
    · rw [Category.assoc, h1, h'.Q, Category.assoc, h.Q, ← e, _root_.UnitaryShimuraModels.Md.specMap_ringHom_comp₂, Category.assoc]
    · rw [Category.assoc, hb.bc.pb.w, ← Category.assoc, (u''.Q s).2, Category.assoc, (u'.Q s).2]
      simp


variable {K : Type} [Field K] [CharZero K] {s₀ : 𝓞 k →+* K} {i : _root_.IwahoriModel.SG.Lev D} {M : ℕ} {hM : 0 < M}

theorem levelBaseChange_add_lift {φ : T →+* C} {v : _root_.IwahoriModel.SG.NaiveModuliObject i T} {vC : _root_.IwahoriModel.SG.NaiveModuliObject i C} {gC : vC.X.A ⟶ v.X.A} (hC : NaiveObjectBaseChange φ v vC gC)
    (q : Fin (2 * D.g) → vC.X.Pt (𝟙 _)) (hq : ∀ j, (i.m * M) • q j = 0)
    {e : T →+* E}
    (ex : ∀ y : Fin (2 * D.g) → v.X.Pt (spm e), (∀ j, (i.m * M) • y j = 0) →
      ∃ ζ : C →+* E, ζ.comp φ = e ∧ ∀ j, spm ζ ≫ (q j).1 ≫ gC = (y j).1)
    (u : _root_.IwahoriModel.SG.NaiveModuliObject (i.full M hM) E) (h) {κ : u.X.A ⟶ v.X.A} (hκ : NaiveObjectBaseChange e v (forget u h) κ) :
    ∃ ζ : C →+* E, ζ.comp φ = e ∧ ∃ b, NaiveObjectBaseChange ζ (_root_.IwahoriModel.SG.HeckeLevelMaps.add M hM vC q hq) u b := by
  let y : Fin (2 * D.g) → v.X.Pt (spm e) := fun j =>
    Obj.pu hκ.b.bc (𝟙 _) (spm e) (_root_.CategoryTheory.Category.id_comp _) (u.Q (Fin.natAdd i.r j))
  have hy : ∀ j, (i.m * M) • y j = 0 := fun j => by
    show (i.m * M) • Obj.pu hκ.b.bc (𝟙 _) (spm e) (_root_.CategoryTheory.Category.id_comp _) (u.Q (Fin.natAdd i.r j)) = 0
    rw [← map_nsmul]
    have := u.Q_tors (Fin.natAdd i.r j)
    erw [this, map_zero]
  obtain ⟨ζ, h1, h2⟩ := ex y hy
  obtain ⟨b, hb1, hb⟩ := levelBaseChange_cancel hC hκ h1
  refine ⟨ζ, h1, b, hb.b, hb.ι, fun s => ?_⟩
  refine Fin.addCases (fun a => ?_) (fun j => ?_) s
  · exact (hb.Q a).trans (congrArg (spm ζ ≫ ·) (add_point_castAdd vC q hq a).symm)
  · refine Eq.trans ?_ (congrArg (spm ζ ≫ ·) (add_new vC q hq j).symm)
    let x : Sp E ⟶ u.X.A := (u.Q (Fin.natAdd i.r j)).1
    let b' : u.X.A ⟶ vC.X.A := b
    have hx : x ≫ u.X.f = 𝟙 _ := (u.Q (Fin.natAdd i.r j)).2
    have hw : b' ≫ vC.X.f = u.X.f ≫ spm ζ := hb.b.bc.pb.w
    have hb1' : b' ≫ gC = κ := hb1
    show x ≫ b' = spm ζ ≫ (q j).1
    apply hC.b.bc.pb.hom_ext
    · rw [Category.assoc, hb1', Category.assoc, h2 j]
      rfl
    · show (x ≫ b') ≫ vC.X.f = (spm ζ ≫ (q j).1) ≫ vC.X.f
      have hq' : (q j).1 ≫ vC.X.f = 𝟙 _ := (q j).2
      rw [Category.assoc, hw, ← Category.assoc, hx, Category.assoc, hq']
      simp

theorem pt_comp_of_levelBaseChange (ob : ObjectBaseChange₂) (S : _root_.IwahoriModel.SG.Sh (i.full M hM) s₀) {s : K →+* C} {ζ : C →+* E}
    {uC : _root_.IwahoriModel.SG.NaiveModuliObject (i.full M hM) C} {u : _root_.IwahoriModel.SG.NaiveModuliObject (i.full M hM) E} {b : u.X.A ⟶ uC.X.A} (h : NaiveObjectBaseChange ζ uC u b) :
    S.pt (ζ.comp s) u = spm ζ ≫ S.pt s uC := by
  obtain ⟨u₁, g₁, b₁⟩ := (ob k D C E ζ).1 _ uC
  obtain ⟨θ, -, hθ⟩ := levelBaseChange_cancel (ψ := _root_.RingHom.id _) h (levelBaseChange_of_baseChange b₁) (_root_.RingHom.id_comp _)
  rw [← S.pt_bc s ζ uC u₁ g₁ b₁]
  exact ((S.pt_iff _ u₁ u).2 (NaiveObjectBaseChange.iso_iff.2 ⟨θ, hθ⟩)).symm

theorem inj_pt (ob : ObjectBaseChange₂) (S : _root_.IwahoriModel.SG.Sh (i.full M hM) s₀) {φ : T →+* C} {v : _root_.IwahoriModel.SG.NaiveModuliObject i T} {vC : _root_.IwahoriModel.SG.NaiveModuliObject i C}
    {gC : vC.X.A ⟶ v.X.A} (hC : NaiveObjectBaseChange φ v vC gC) (q : Fin (2 * D.g) → vC.X.Pt (𝟙 _))
    (hq : ∀ j, (i.m * M) • q j = 0) (s : K →+* C) (hn : IsUnit (i.n : E)) (ζ₁ ζ₂ : C →+* E)
    (e₁ : ζ₁.comp φ = ζ₂.comp φ) (es : ζ₂.comp s = ζ₁.comp s)
    (hp : spm ζ₁ ≫ S.pt s (_root_.IwahoriModel.SG.HeckeLevelMaps.add M hM vC q hq) = spm ζ₂ ≫ S.pt s (_root_.IwahoriModel.SG.HeckeLevelMaps.add M hM vC q hq)) (j) :
    spm ζ₁ ≫ (q j).1 ≫ gC = spm ζ₂ ≫ (q j).1 ≫ gC := by
  obtain ⟨u₁, g₁, b₁⟩ := (ob k D C E ζ₁).1 _ (_root_.IwahoriModel.SG.HeckeLevelMaps.add M hM vC q hq)
  obtain ⟨u₂, g₂, b₂⟩ := (ob k D C E ζ₂).1 _ (_root_.IwahoriModel.SG.HeckeLevelMaps.add M hM vC q hq)
  have n₁ := levelBaseChange_of_baseChange b₁
  have n₂ := levelBaseChange_of_baseChange b₂
  have p₁ := S.pt_bc s ζ₁ _ u₁ g₁ b₁
  have p₂ := S.pt_bc s ζ₂ _ u₂ g₂ b₂
  rw [es] at p₂
  have iso : u₁.Iso u₂ := (S.pt_iff _ u₁ u₂).1 (p₁.trans (hp.trans p₂.symm))
  obtain ⟨θ, nθ⟩ := NaiveObjectBaseChange.iso_iff.1 iso
  have A₁ : PolarisedLocalBaseChange (ζ₁.comp φ) v.u u₁.u (g₁ ≫ gC) := hC.b.comp n₁.b rfl
  have A₂ : PolarisedLocalBaseChange (ζ₁.comp φ) v.u u₂.u (g₂ ≫ gC) := hC.b.comp n₂.b e₁.symm
  have A₃ : PolarisedLocalBaseChange (ζ₁.comp φ) v.u u₁.u (θ ≫ g₂ ≫ gC) := A₂.comp nθ.b (_root_.RingHom.id_comp _)
  have heq := _root_.UnitaryShimuraModels.Md.PolarisedLocalBaseChange.uniq i.hn hn A₁ A₃
  have c₁ := n₁.Q (Fin.natAdd i.r j)
  have c₂ := n₂.Q (Fin.natAdd i.r j)
  have c₃ := nθ.Q (Fin.natAdd i.r j)
  have c₁' : (u₁.Q (Fin.natAdd i.r j)).1 ≫ g₁ = spm ζ₁ ≫ (q j).1 :=
    c₁.trans (congrArg (spm ζ₁ ≫ ·) (add_new vC q hq j))
  have c₂' : (u₂.Q (Fin.natAdd i.r j)).1 ≫ g₂ = spm ζ₂ ≫ (q j).1 :=
    c₂.trans (congrArg (spm ζ₂ ≫ ·) (add_new vC q hq j))
  rw [_root_.UnitaryShimuraModels.Md.specMap_ringHom_id₆, _root_.CategoryTheory.Category.id_comp] at c₃
  let x₁ : Sp E ⟶ u₁.X.A := (u₁.Q (Fin.natAdd i.r j)).1
  let x₂ : Sp E ⟶ u₂.X.A := (u₂.Q (Fin.natAdd i.r j)).1
  let g₁' : u₁.X.A ⟶ vC.X.A := g₁
  let g₂' : u₂.X.A ⟶ vC.X.A := g₂
  let qq : Sp E ⟶ vC.X.A := spm ζ₁ ≫ (q j).1
  calc spm ζ₁ ≫ (q j).1 ≫ gC = (x₁ ≫ g₁') ≫ gC := by
        rw [← Category.assoc]; exact congrArg (· ≫ gC) c₁'.symm
    _ = x₁ ≫ g₁' ≫ gC := Category.assoc _ _ _
    _ = x₁ ≫ θ ≫ g₂' ≫ gC := congrArg (x₁ ≫ ·) heq
    _ = (x₁ ≫ θ) ≫ g₂' ≫ gC := (Category.assoc _ _ _).symm
    _ = x₂ ≫ g₂' ≫ gC := congrArg (· ≫ g₂' ≫ gC) c₃
    _ = (x₂ ≫ g₂') ≫ gC := (Category.assoc _ _ _).symm
    _ = spm ζ₂ ≫ (q j).1 ≫ gC := by
        rw [← Category.assoc (spm ζ₂)]; exact congrArg (· ≫ gC) c₂'
end SG.HeckeLevelMaps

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG.HeckeLevelMaps
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeMaps
open AbS Md
variable {k : Type} [Field k] [NumberField k] {D : _root_.IwahoriModel.SG.Dat k} {T C E : Type} [CommRing T] [CommRing C]
  [CommRing E] {K : Type} [Field K] [CharZero K] {s₀ : 𝓞 k →+* K} {i : _root_.IwahoriModel.SG.Lev D} {M : ℕ} {hM : 0 < M}

theorem lift_red {l : _root_.IwahoriModel.SG.Lev D} (S : _root_.IwahoriModel.SG.Sh l s₀) {Z : SmallScheme₄} [IsReduced Z] (f : Z ⟶ S.M)
    (h : Set.range f.base ⊆ Set.range S.c.base) : ∃ g : Z ⟶ S.X, g ≫ S.c = f := by
  have := S.cl
  have : Surjective (pullback.snd S.c f) := ⟨fun z => by
    have hz : z ∈ Set.range (pullback.snd S.c f).base := by
      rw [Scheme.Pullback.range_snd]
      exact h ⟨z, rfl⟩
    exact hz⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.snd S.c f)
  exact ⟨inv (pullback.snd S.c f) ≫ pullback.fst S.c f, by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

theorem torsion_nsmul_add_point_castAdd_eq_zero {v : _root_.IwahoriModel.SG.NaiveModuliObject i T} {q : Fin (2 * D.g) → v.X.Pt (𝟙 _)} (hq : ∀ j, (i.m * M) • q j = 0)
    (r : Fin i.r) : i.m • (_root_.IwahoriModel.SG.HeckeLevelMaps.add M hM v q hq).Q (Fin.castAdd (2 * D.g) r) = 0 := by
  have e : (_root_.IwahoriModel.SG.HeckeLevelMaps.add M hM v q hq).Q (Fin.castAdd (2 * D.g) r) = v.Q r := Fin.append_left _ _ _
  rw [e]
  exact v.Q_tors r

theorem forget_add_iso {v : _root_.IwahoriModel.SG.NaiveModuliObject i T} {q : Fin (2 * D.g) → v.X.Pt (𝟙 _)} (hq : ∀ j, (i.m * M) • q j = 0) (h) :
    (forget (_root_.IwahoriModel.SG.HeckeLevelMaps.add M hM v q hq) h).Iso v :=
  NaiveObjectBaseChange.iso_iff.2 ⟨𝟙 v.X.A, (_root_.IwahoriModel.SG.Md.NaiveObjectBaseChange.refl v).b, (_root_.IwahoriModel.SG.Md.NaiveObjectBaseChange.refl v).ι, fun s =>
    (congrArg (· ≫ 𝟙 v.X.A) (add_point_castAdd v q hq s)).trans ((_root_.IwahoriModel.SG.Md.NaiveObjectBaseChange.refl v).Q s)⟩

theorem pt_forget_eq_comp (S' : _root_.IwahoriModel.SG.Sh i s₀) {s : K →+* T} {φ : T →+* C} {v : _root_.IwahoriModel.SG.NaiveModuliObject i T} {vC : _root_.IwahoriModel.SG.NaiveModuliObject i C}
    {gC : vC.X.A ⟶ v.X.A} (bC : v.IsNaiveObjectBaseChange φ vC gC) (q : Fin (2 * D.g) → vC.X.Pt (𝟙 _))
    (hq : ∀ j, (i.m * M) • q j = 0) {ψ : C →+* E} {u₁ : _root_.IwahoriModel.SG.NaiveModuliObject (i.full M hM) E}
    {g₁ : u₁.X.A ⟶ (_root_.IwahoriModel.SG.HeckeLevelMaps.add M hM vC q hq).X.A} (b₁ : (_root_.IwahoriModel.SG.HeckeLevelMaps.add M hM vC q hq).IsNaiveObjectBaseChange ψ u₁ g₁) (h) :
    S'.pt (ψ.comp (φ.comp s)) (forget u₁ h) = spm ψ ≫ spm φ ≫ S'.pt s v := by
  have b' := baseChange_forget₂ (torsion_nsmul_add_point_castAdd_eq_zero hq) h b₁
  exact (S'.pt_bc (φ.comp s) ψ (forget (_root_.IwahoriModel.SG.HeckeLevelMaps.add M hM vC q hq) (torsion_nsmul_add_point_castAdd_eq_zero hq)) _ g₁ b').trans
    (congrArg (spm ψ ≫ ·) (((S'.pt_iff _ _ _).2 (forget_add_iso hq _)).trans (S'.pt_bc s φ v vC gC bC)))

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

theorem pt_W (ob : ObjectBaseChange₂) (lc : LevelStructureCalculus) (rc : RelCalc) {S : _root_.IwahoriModel.SG.Sh (i.full M hM) s₀} {S' : _root_.IwahoriModel.SG.Sh i s₀}
    (hs₀ : Function.Injective s₀) {a : S.X ⟶ S'.X} (ha : IsHeckeMap S S' 1 a) {s : K →+* T} {φ : T →+* C}
    {v : _root_.IwahoriModel.SG.NaiveModuliObject i T} {vC : _root_.IwahoriModel.SG.NaiveModuliObject i C} {gC : vC.X.A ⟶ v.X.A} (bC : v.IsNaiveObjectBaseChange φ vC gC)
    (q : Fin (2 * D.g) → vC.X.Pt (𝟙 _)) (hq : ∀ j, (i.m * M) • q j = 0) (x : Sp Ω ⟶ S.X) (ψ : C →+* Ω)
    (hx : x ≫ S.c = spm ψ ≫ S.pt (φ.comp s) (_root_.IwahoriModel.SG.HeckeLevelMaps.add M hM vC q hq)) :
    x ≫ a ≫ S'.c = spm ψ ≫ spm φ ≫ S'.pt s v := by
  obtain ⟨u₁, g₁, b₁⟩ := (ob k D C Ω ψ).1 _ (_root_.IwahoriModel.SG.HeckeLevelMaps.add M hM vC q hq)
  have p₁ := S.pt_bc (φ.comp s) ψ _ u₁ g₁ b₁
  have hxf : x ≫ S.f = spm (ψ.comp (φ.comp s)) := by
    show x ≫ S.c ≫ S.π = _
    rw [← Category.assoc, hx, ← p₁, S.pt_over]
  obtain ⟨u', p, hu', hp⟩ := pts S hs₀ lc _ x hxf
  have e₁ : S.pt _ u' = S.pt _ u₁ := hu'.trans (hx.trans p₁.symm)
  have iso : u'.Iso u₁ := (S.pt_iff _ u' u₁).1 e₁
  have iso₂ : u₁.Iso u' := (S.pt_iff _ u₁ u').1 e₁.symm
  have h' := torsion_smul_levelPoint_eq_zero_of_levelImage hp
  have h₁ : ∀ r, i.m • u₁.Q (Fin.castAdd _ r) = 0 := fun r => tors_iso iso₂ _ (h' r)
  have e := ha.2 Ω _ p p u' (forget u' h') x ((rc k D Ω _).1 p) hp (levelImage_forget h' hp) hu'.symm
  rw [e, (S'.pt_iff _ _ _).2 (iso_forget h' h₁ iso)]
  exact pt_forget_eq_comp S' bC q hq b₁ h₁

theorem pt_S (ob : ObjectBaseChange₂) (lc : LevelStructureCalculus) (rc : RelCalc) {S : _root_.IwahoriModel.SG.Sh (i.full M hM) s₀} {S' : _root_.IwahoriModel.SG.Sh i s₀}
    (hs₀ : Function.Injective s₀) {a : S.X ⟶ S'.X} (ha : IsHeckeMap S S' 1 a) {s : K →+* T} {φ : T →+* C}
    {v : _root_.IwahoriModel.SG.NaiveModuliObject i T} {vC : _root_.IwahoriModel.SG.NaiveModuliObject i C} {gC : vC.X.A ⟶ v.X.A} (bC : v.IsNaiveObjectBaseChange φ vC gC)
    (q : Fin (2 * D.g) → vC.X.Pt (𝟙 _)) (hq : ∀ j, (i.m * M) • q j = 0) {w : Sp T ⟶ S'.X}
    (hv : S'.pt s v = w ≫ S'.c) (e : T →+* Ω)
    (ex : ∀ y : Fin (2 * D.g) → v.X.Pt (spm e), (∀ j, (i.m * M) • y j = 0) →
      ∃ ζ : C →+* Ω, ζ.comp φ = e ∧ ∀ j, spm ζ ≫ (q j).1 ≫ gC = (y j).1)
    (x : Sp Ω ⟶ S.X) (hx : x ≫ S.f = spm (e.comp s)) (hw : x ≫ a = spm e ≫ w) :
    ∃ ζ : C →+* Ω, ζ.comp φ = e ∧ x ≫ S.c = spm ζ ≫ S.pt (φ.comp s) (_root_.IwahoriModel.SG.HeckeLevelMaps.add M hM vC q hq) := by
  obtain ⟨u, p, hu, hp⟩ := pts S hs₀ lc _ x hx
  have h := torsion_smul_levelPoint_eq_zero_of_levelImage hp
  have E1 := ha.2 Ω _ p p u (forget u h) x ((rc k D Ω _).1 p) hp (levelImage_forget h hp) hu.symm
  obtain ⟨vΩ, gΩ, bΩ⟩ := (ob k D T Ω e).1 i v
  have E2 := S'.pt_bc s e v vΩ gΩ bΩ
  have iso : (forget u h).Iso vΩ := (S'.pt_iff _ _ _).1 (by
    rw [← E1, E2, hv, ← Category.assoc, hw, Category.assoc])
  obtain ⟨θ, nθ⟩ := NaiveObjectBaseChange.iso_iff.1 iso
  have hκ := (levelBaseChange_of_baseChange bΩ).comp nθ (_root_.RingHom.id_comp _)
  obtain ⟨ζ, h1, b, hb⟩ := levelBaseChange_add_lift (levelBaseChange_of_baseChange bC) q hq ex u h hκ
  refine ⟨ζ, h1, ?_⟩
  have := pt_comp_of_levelBaseChange ob S (s := φ.comp s) hb
  rw [← this, ← hu]
  congr 1
  rw [← h1]
  rfl

theorem pt_mono (ob : ObjectBaseChange₂) (S : _root_.IwahoriModel.SG.Sh (i.full M hM) s₀) {s : K →+* T} {φ : T →+* C} {v : _root_.IwahoriModel.SG.NaiveModuliObject i T}
    {vC : _root_.IwahoriModel.SG.NaiveModuliObject i C} {gC : vC.X.A ⟶ v.X.A} (bC : v.IsNaiveObjectBaseChange φ vC gC) (q : Fin (2 * D.g) → vC.X.Pt (𝟙 _))
    (hq : ∀ j, (i.m * M) • q j = 0)
    (hun : ∀ (W : SmallScheme₄) (z z' : W ⟶ Sp C), z ≫ spm φ = z' ≫ spm φ →
      (∀ j, z ≫ (q j).1 ≫ gC = z' ≫ (q j).1 ≫ gC) → z = z')
    {W : SmallScheme₄} (z₁ z₂ : W ⟶ Sp C) (h₁ : z₁ ≫ spm φ = z₂ ≫ spm φ)
    (h₂ : z₁ ≫ S.pt (φ.comp s) (_root_.IwahoriModel.SG.HeckeLevelMaps.add M hM vC q hq) = z₂ ≫ S.pt (φ.comp s) (_root_.IwahoriModel.SG.HeckeLevelMaps.add M hM vC q hq)) : z₁ = z₂ := by
  refine GenericFibreUniqueness.ext_aff fun B _ r => ?_
  obtain ⟨ζ₁, hζ₁⟩ := exists_specMap_eq (r ≫ z₁)
  obtain ⟨ζ₂, hζ₂⟩ := exists_specMap_eq (r ≫ z₂)
  have e₁ : ζ₁.comp φ = ζ₂.comp φ := _root_.UnitaryShimuraModels.Md.eq_of_specMap_eq₄ (by
    rw [_root_.UnitaryShimuraModels.Md.specMap_ringHom_comp₂, _root_.UnitaryShimuraModels.Md.specMap_ringHom_comp₂, hζ₁, hζ₂, Category.assoc, Category.assoc, h₁])
  have es : ζ₂.comp (φ.comp s) = ζ₁.comp (φ.comp s) := by
    rw [← _root_.RingHom.comp_assoc, ← _root_.RingHom.comp_assoc, e₁]
  have hn : IsUnit (i.n : B) := by
    have hK : IsUnit (i.n : K) := (Nat.cast_ne_zero.2 (by have := i.hn; omega)).isUnit
    simpa using hK.map (ζ₁.comp (φ.comp s))
  have := inj_pt ob S (levelBaseChange_of_baseChange bC) q hq (φ.comp s) hn ζ₁ ζ₂ e₁ es (by
    rw [hζ₁, hζ₂, Category.assoc, Category.assoc, h₂])
  rw [← hζ₁, ← hζ₂]
  exact hun _ _ _ (by rw [hζ₁, hζ₂, Category.assoc, Category.assoc, h₁]) this
end SG.HeckeLevelMaps

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS AbelianSchemeBaseChangeExists HomBaseChange Glue SmallScheme₄ Sp spm)
namespace HeckeLevelMaps
open _root_.UnitaryShimuraModels.HeckeMaps
export _root_.UnitaryShimuraModels.HeckeMaps (noeth exists_affine_representing_tuples)
open AbS Md
variable {k : Type} [Field k] [NumberField k] {D : _root_.IwahoriModel.SG.Dat k} {T : Type} [CommRing T]
  {K : Type} [Field K] [CharZero K] {s₀ : 𝓞 k →+* K} {i : _root_.IwahoriModel.SG.Lev D} {M : ℕ} {hM : 0 < M}

theorem heckeMap_finite_etale_of_openImmersion (ob : ObjectBaseChange₂) (gl : Glue) (lc : LevelStructureCalculus) (rc : RelCalc) {S : _root_.IwahoriModel.SG.Sh (i.full M hM) s₀}
    {S' : _root_.IwahoriModel.SG.Sh i s₀} (hs₀ : Function.Injective s₀) {a : S.X ⟶ S'.X} (ha : IsHeckeMap S S' 1 a)
    (w : Sp T ⟶ S'.X) (hw : IsOpenImmersion w) :
    IsFinite (pullback.snd a w) ∧ Etale (pullback.snd a w) := by
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let σ := algebraMap K Ω
  obtain ⟨h1, h1'⟩ := shimuraModel_locallyOfFiniteType_and_isSeparated S
  obtain ⟨h2, h3⟩ := shimuraModel_locallyOfFiniteType_and_isSeparated S'
  have := S.red
  have := S'.red
  have := S.cl
  have := S'.cl
  have := mono_c S
  have := mono_c S'
  have : IsLocallyNoetherian S'.X := noeth S'.f
  obtain ⟨s, hs⟩ := Hf.exists_ringHom_spm_eq (w ≫ S'.f)
  obtain ⟨v, hv⟩ := S'.pt_surj s (w ≫ S'.c) (by rw [Category.assoc]; exact hs.symm)
  have hN : 0 < i.m * M := Nat.mul_pos i.hm hM
  have hNu : IsUnit ((i.m * M : ℕ) : T) := by
    have hK : IsUnit ((i.m * M : ℕ) : K) := (Nat.cast_ne_zero.2 hN.ne').isUnit
    simpa using hK.map s
  obtain ⟨C, _, φ, qt, hfin, het, htq, hex, hun⟩ := exists_affine_representing_tuples v.X hN hNu (2 * D.g)
  obtain ⟨vC, gC, bC⟩ := (ob k D T C φ).1 i v
  have nC := levelBaseChange_of_baseChange bC
  choose q hq0 using fun j => Obj.exists_pu_eq nC.b.bc (𝟙 _) (spm φ) (_root_.CategoryTheory.Category.id_comp _) (qt j)
  have hq : ∀ j, (i.m * M) • q j = 0 := fun j => Obj.pushforwardPoint_injective nC.b.bc _ _ (_root_.CategoryTheory.Category.id_comp _) (by
    rw [map_nsmul, hq0, htq, map_zero])
  have hqv : ∀ j, (q j).1 ≫ gC = (qt j).1 := fun j => congrArg Subtype.val (hq0 j)
  have EX : ∀ {E : Type} [CommRing E] (e : T →+* E) (y : Fin (2 * D.g) → v.X.Pt (spm e)),
      (∀ j, (i.m * M) • y j = 0) →
      ∃ ζ : C →+* E, ζ.comp φ = e ∧ ∀ j, spm ζ ≫ (q j).1 ≫ gC = (y j).1 := fun {E} _ e y hy => by
    obtain ⟨z, hz1, hz2⟩ := hex (Sp E) (spm e) y hy
    obtain ⟨ζ, rfl⟩ := exists_specMap_eq z
    refine ⟨ζ, _root_.UnitaryShimuraModels.Md.eq_of_specMap_eq₄ (by rw [_root_.UnitaryShimuraModels.Md.specMap_ringHom_comp₂, hz1]), fun j => ?_⟩
    rw [hqv, hz2]
  have UN : ∀ (W : SmallScheme₄) (z z' : W ⟶ Sp C), z ≫ spm φ = z' ≫ spm φ →
      (∀ j, z ≫ (q j).1 ≫ gC = z' ≫ (q j).1 ≫ gC) → z = z' := fun W z z' h h' =>
    hun W z z' h fun j => by simpa only [hqv] using h' j
  let uC := _root_.IwahoriModel.SG.HeckeLevelMaps.add M hM vC q hq
  let cC := S.pt (φ.comp s) uC
  have : IsReduced (Sp T) := isReduced_of_isOpenImmersion w
  have : IsLocallyNoetherian (Sp T) := isLocallyNoetherian_of_isOpenImmersion w
  have : IsReduced (Sp C) := isReduced_of_etale (spm φ)
  obtain ⟨U, hU⟩ := S.opn
  have hU' : ∀ x : S.M, x ∈ U ↔ x ∈ Set.range S.c.base := fun x =>
    hU x (Ideal.eq_bot_of_prime _)
  let Z : (Sp C).Opens := cC ⁻¹ᵁ U
  have hZc : IsClosed (Set.range Z.ι.base) := by
    have e : Set.range Z.ι.base = cC.base ⁻¹' Set.range S.c.base := by
      rw [Scheme.Opens.range_ι]
      ext x
      exact hU' _
    rw [e]
    exact S.c.isClosedEmbedding.isClosed_range.preimage cC.continuous
  have : IsClosedImmersion Z.ι := IsClosedImmersion.of_isPreimmersion _ hZc
  have : IsReduced (Z : SmallScheme₄) := isReduced_of_isOpenImmersion Z.ι
  let p : (Z : SmallScheme₄) ⟶ Sp T := Z.ι ≫ spm φ
  obtain ⟨g, hg⟩ := lift_red S (Z.ι ≫ cC) (by
    rintro _ ⟨z, rfl⟩
    exact (hU' _).1 z.2)
  have hf : p ≫ w ≫ S'.f = g ≫ S.f := by
    show _ = g ≫ S.c ≫ S.π
    have hcC : cC ≫ S.π = spm (φ.comp s) := S.pt_over _ _
    rw [← hs, ← Category.assoc g, hg, Category.assoc Z.ι cC, hcC, _root_.UnitaryShimuraModels.Md.specMap_ringHom_comp₂]
    simp [p]
  have : LocallyOfFiniteType (g ≫ S.f) := by rw [← hf]; infer_instance
  have hW : g ≫ a = p ≫ w := by
    refine (gl K Ω σ (Z : SmallScheme₄) S'.X (g ≫ S.f) S'.f).1 h3 _ _ (by rw [Category.assoc, ha.1])
      (by rw [Category.assoc]; exact hf) fun x hx => ?_
    obtain ⟨ψ, hψ⟩ := exists_specMap_eq (x ≫ Z.ι)
    have := pt_W ob lc rc hs₀ ha bC q hq (x ≫ g) ψ (by
      rw [Category.assoc, hg, ← Category.assoc, hψ])
    rw [← cancel_mono S'.c]
    simp only [Category.assoc] at this ⊢
    rw [this, hv, ← Category.assoc, hψ]
    simp [p]
  let β : (Z : SmallScheme₄) ⟶ pullback a w := pullback.lift g p hW
  have hβ1 : β ≫ pullback.fst a w = g := pullback.lift_fst _ _ _
  have hβ2 : β ≫ pullback.snd a w = p := pullback.lift_snd _ _ _
  have : IsReduced (pullback a w) := isReduced_of_isOpenImmersion (pullback.fst a w)
  have : IsSeparated a := by
    have : IsSeparated (a ≫ S'.f) := by rw [ha.1]; exact h1'
    exact IsSeparated.of_comp a S'.f
  have hp : IsProper β := by
    have : IsProper (β ≫ pullback.snd a w) := by rw [hβ2]; infer_instance
    exact IsProper.of_comp β (pullback.snd a w)
  have hm : Mono β := ⟨fun b₁ b₂ h => by
    rw [← cancel_mono Z.ι]
    refine pt_mono ob S (s := s) bC q hq UN _ _ ?_ ?_
    · have := congrArg (· ≫ pullback.snd a w) h
      simpa only [Category.assoc, hβ2, p] using this
    · have := congrArg (· ≫ pullback.fst a w ≫ S.c) h
      simpa only [Category.assoc, hβ1, reassoc_of% hβ1, hg] using this⟩
  have : LocallyOfFiniteType (β ≫ pullback.fst a w ≫ S.f) := by
    rw [← Category.assoc, hβ1]; infer_instance
  have hiso : IsIso β := by
    refine (gl K Ω σ (pullback a w) (Z : SmallScheme₄) (pullback.fst a w ≫ S.f)
      (β ≫ pullback.fst a w ≫ S.f)).2.2 β rfl hp hm fun y hy => ?_
    obtain ⟨e, he⟩ := exists_specMap_eq (y ≫ pullback.snd a w)
    have hes : e.comp s = σ := _root_.UnitaryShimuraModels.Md.eq_of_specMap_eq₄ (by
      rw [_root_.UnitaryShimuraModels.Md.specMap_ringHom_comp₂, he, hs, Category.assoc, ← pullback.condition_assoc, ha.1, ← Category.assoc] 
      exact hy)
    obtain ⟨ζ, hζ1, hζ2⟩ := pt_S ob lc rc hs₀ ha bC q hq hv e (EX e) (y ≫ pullback.fst a w)
      (by rw [hes, Category.assoc]; exact hy)
      (by rw [he, Category.assoc, pullback.condition, Category.assoc])
    have hz : Set.range (spm ζ).base ⊆ Set.range Z.ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t, rfl⟩
      refine (hU' _).2 ?_
      refine ⟨(y ≫ pullback.fst a w).base t, ?_⟩
      have := congrArg (fun f : Sp Ω ⟶ S.M => f.base t) hζ2
      simpa [cC, uC] using this
    let z' := IsOpenImmersion.lift Z.ι (spm ζ) hz
    have hz' : z' ≫ Z.ι = spm ζ := IsOpenImmersion.lift_fac _ _ _
    refine ⟨z', ?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc, hβ1, ← cancel_mono S.c, Category.assoc, Category.assoc, hg, ← Category.assoc, hz',
        ← hζ2, Category.assoc]
    · rw [Category.assoc, hβ2]
      show z' ≫ Z.ι ≫ spm φ = _
      rw [← Category.assoc, hz', ← he, ← hζ1, _root_.UnitaryShimuraModels.Md.specMap_ringHom_comp₂]
  have e : pullback.snd a w = inv β ≫ p := by rw [IsIso.eq_inv_comp, hβ2]
  rw [e]
  exact ⟨inferInstance, inferInstance⟩
end HeckeLevelMaps

theorem HeckeLevelMaps.forget_finite_etale (ob : ObjectBaseChange₂) (gl : Glue) (lc : LevelStructureCalculus) (rc : RelCalc) : HeckeLevelMaps.ForgetFE := by
  intro k _ _ D i M hM K _ _ s₀ S S' hs₀ a ha
  constructor
  · exact IsZariskiLocalAtTarget.of_openCover (P := @IsFinite) S'.X.affineCover fun j =>
      (HeckeLevelMaps.heckeMap_finite_etale_of_openImmersion ob gl lc rc hs₀ ha (S'.X.affineCover.f j) (S'.X.affineCover.map_prop j)).1
  · exact IsZariskiLocalAtTarget.of_openCover (P := @Etale) S'.X.affineCover fun j =>
      (HeckeLevelMaps.heckeMap_finite_etale_of_openImmersion ob gl lc rc hs₀ ha (S'.X.affineCover.f j) (S'.X.affineCover.map_prop j)).2

theorem EtFor_pf3 (bc : AbelianSchemeBaseChangeExists) (bh : HomBaseChange) (gl : Glue) (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) : EtFor :=
  EtFor_pf2 (HeckeLevelMaps.forget_finite_etale (objectBaseChange_of_hom_baseChange bc bh) gl lc rc) bc bh gl lc en rc
end SG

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace SG.Hf
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Hf
export _root_.UnitaryShimuraModels.Hf (bil_congr exists_isBC_id_of_isBC isBaseChange_of_isIso isBaseChange_refl specMap_ringHom_id₅)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : _root_.IwahoriModel.SG.Dat k} {i : _root_.IwahoriModel.SG.Lev D}
variable {T T' T'' : Type} [CommRing T] [CommRing T'] [CommRing T''] {σ : T →+* T'} {τ : T' →+* T''}
abbrev cL (u : _root_.IwahoriModel.SG.NaiveModuliObject i T) : Pic u.X.A := cl u.u.pol u.u.pol_isInvertible
def LevelPoint₂ (u : _root_.IwahoriModel.SG.NaiveModuliObject i T) (l : Fin (2 * D.g)) : u.X.Pt (𝟙 _) := u.u.P l
structure LevelBaseChange (σ : T →+* T') (u : _root_.IwahoriModel.SG.NaiveModuliObject i T) (u' : _root_.IwahoriModel.SG.NaiveModuliObject i T') (a : u'.X.A ⟶ u.X.A) : Prop where
  bc : IsBC σ u.X u'.X a
  lin : ∀ b, Hom.m (End.h (u'.ι b)) ≫ a = a ≫ Hom.m (End.h (u.ι b))
  cls : ∀ (Z : SmallScheme₄) (v : Z ⟶ Sp T') (t : Z ⟶ Sp T) (e : v ≫ spm σ = t) (y z : u'.X.Pt v),
    bil (cL u') y z = bil (cL u) (Obj.pu bc v t e y) (Obj.pu bc v t e z)
  P : ∀ l, (LevelPoint₂ u' l).1 ≫ a = spm σ ≫ (LevelPoint₂ u l).1
  Q : ∀ s, (u'.Q s).1 ≫ a = spm σ ≫ (u.Q s).1
theorem LevelBaseChange.of_baseChange₂ {u : _root_.IwahoriModel.SG.NaiveModuliObject i T} {u' : _root_.IwahoriModel.SG.NaiveModuliObject i T'} {a} (h : u.IsNaiveObjectBaseChange σ u' a) : LevelBaseChange σ u u' a :=
  ⟨h.1, h.2.1, fun _ _ _ e y z => Obj.pairing_baseChange h.1 _ _ (locIso_of_iso _ h.2.2.1) e y z, h.2.2.2.1, h.2.2.2.2⟩
theorem LevelBaseChange.of_iso {u u' : _root_.IwahoriModel.SG.NaiveModuliObject i T} (h : u.Iso u') : ∃ a, LevelBaseChange (_root_.RingHom.id T) u' u a := by
  obtain ⟨θ, _, h1, h2, h3, h4⟩ := h
  exact ⟨Hom.m θ, isBaseChange_of_isIso θ, fun b => congrArg Hom.m (h1 b),
    fun _ _ _ e y z => Obj.pairing_baseChange (isBaseChange_of_isIso θ) _ _ h2 e y z,
    fun l => by rw [specMap_ringHom_id₅, _root_.CategoryTheory.Category.id_comp]; exact h3 l, fun l => by rw [specMap_ringHom_id₅, _root_.CategoryTheory.Category.id_comp, h4]⟩
theorem LevelBaseChange.refl (u : _root_.IwahoriModel.SG.NaiveModuliObject i T) : LevelBaseChange (_root_.RingHom.id T) u u (𝟙 _) :=
  ⟨isBaseChange_refl _, fun b => by simp, fun _ _ _ _ y z => bil_congr _ (_root_.CategoryTheory.Category.comp_id _).symm (_root_.CategoryTheory.Category.comp_id _).symm,
    fun l => by simp [specMap_ringHom_id₅], fun l => by simp [specMap_ringHom_id₅]⟩
theorem LevelBaseChange.comp {u : _root_.IwahoriModel.SG.NaiveModuliObject i T} {u' : _root_.IwahoriModel.SG.NaiveModuliObject i T'} {u'' : _root_.IwahoriModel.SG.NaiveModuliObject i T''} {a a'} (h : LevelBaseChange σ u u' a) (h' : LevelBaseChange τ u' u'' a') :
    LevelBaseChange (τ.comp σ) u u'' (a' ≫ a) where
  bc := AbelianSchemeRigidity.IsBC.comp' h.bc h'.bc
  lin b := by rw [reassoc_of% (h'.lin b), h.lin, Category.assoc]
  cls Z v t e y z := by
    rw [h'.cls Z v _ rfl, h.cls Z _ _ rfl]
    exact bil_congr _ (Category.assoc _ _ _) (Category.assoc _ _ _)
  P l := by rw [reassoc_of% (h'.P l), h.P, _root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, Category.assoc]
  Q l := by rw [reassoc_of% (h'.Q l), h.Q, _root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, Category.assoc]
theorem LevelBaseChange.exists_factor_of_levelBaseChange {u : _root_.IwahoriModel.SG.NaiveModuliObject i T} {u₁ u₂ : _root_.IwahoriModel.SG.NaiveModuliObject i T'} {a₁ a₂} (h₁ : LevelBaseChange σ u u₁ a₁) (h₂ : LevelBaseChange σ u u₂ a₂) :
    ∃ a, LevelBaseChange (_root_.RingHom.id T') u₂ u₁ a ∧ a ≫ a₂ = a₁ := by
  obtain ⟨a, ha, rfl⟩ := exists_isBC_id_of_isBC h₁.bc h₂.bc
  have w : a ≫ u₂.X.f = u₁.X.f := by rw [ha.pb.w, specMap_ringHom_id₅, _root_.CategoryTheory.Category.comp_id]
  refine ⟨a, ⟨ha, fun b => h₂.bc.pb.hom_ext ?_ ?_, fun Z v t e y z => ?_, fun l => h₂.bc.pb.hom_ext ?_ ?_,
    fun l => h₂.bc.pb.hom_ext ?_ ?_⟩, rfl⟩
  · rw [Category.assoc, h₁.lin, Category.assoc, Category.assoc, h₂.lin]
  · rw [Category.assoc, w, Hom.over, Category.assoc, Hom.over, w]
  · rw [h₁.cls Z v _ rfl, h₂.cls Z _ _ rfl]
    exact bil_congr _ (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm
  · rw [Category.assoc, h₁.P, specMap_ringHom_id₅, _root_.CategoryTheory.Category.id_comp, h₂.P]
  · rw [Category.assoc, w, specMap_ringHom_id₅, _root_.CategoryTheory.Category.id_comp]; exact (LevelPoint₂ u₁ l).2.trans (LevelPoint₂ u₂ l).2.symm
  · rw [Category.assoc, h₁.Q, specMap_ringHom_id₅, _root_.CategoryTheory.Category.id_comp, h₂.Q]
  · rw [Category.assoc, w, specMap_ringHom_id₅, _root_.CategoryTheory.Category.id_comp, (u₁.Q l).2, (u₂.Q l).2]
theorem LevelBaseChange.of_pt (ob : ObjectBaseChange₂) {R : Type} [CommRing R] (S : _root_.IwahoriModel.SG.Mod i R) (s : R →+* T) (u : _root_.IwahoriModel.SG.NaiveModuliObject i T) (u' : _root_.IwahoriModel.SG.NaiveModuliObject i T')
    (h : S.pt (σ.comp s) u' = spm σ ≫ S.pt s u) : ∃ a, LevelBaseChange σ u u' a := by
  obtain ⟨v, a, ha⟩ := (ob k D T T' σ).1 i u
  obtain ⟨b, hb⟩ := LevelBaseChange.of_iso ((S.pt_iff _ u' v).1 (h.trans (S.pt_bc s σ u v a ha).symm))
  exact ⟨_, (LevelBaseChange.of_baseChange₂ ha).comp hb⟩
section sec
variable {g : ℕ} {X : AbS T g} {X' : AbS T' g} {a : X'.A ⟶ X.A}
end sec
def TorsionPointCombination (q : Fin (2 * D.g) → Fin i.r) (u : _root_.IwahoriModel.SG.NaiveModuliObject i T) (c : Fin (2 * D.g) → ℤ) : u.X.Pt (𝟙 _) := ∑ l, c l • u.Q (q l)
theorem LevelBaseChange.torsionPointCombination_comp {u : _root_.IwahoriModel.SG.NaiveModuliObject i T} {u' : _root_.IwahoriModel.SG.NaiveModuliObject i T'} {a} (h : LevelBaseChange σ u u' a) (q c) :
    (TorsionPointCombination q u' c).1 ≫ a = spm σ ≫ (TorsionPointCombination q u c).1 := by
  have : Obj.pu h.bc (𝟙 _) (spm σ) (_root_.CategoryTheory.Category.id_comp _) (Hf.TorsionPointCombination q u' c) =
      Pt.res u.X (spm σ) (_root_.CategoryTheory.Category.comp_id _) (Hf.TorsionPointCombination q u c) := by
    simp only [Hf.TorsionPointCombination, map_sum, map_zsmul]
    exact Finset.sum_congr rfl fun l _ => congrArg _ (Subtype.ext (h.Q _))
  exact congrArg Subtype.val this
theorem Qc_tors (q) (u : _root_.IwahoriModel.SG.NaiveModuliObject i T) (c) : i.m • TorsionPointCombination q u c = 0 := by
  rw [TorsionPointCombination, Finset.smul_sum]
  exact Finset.sum_eq_zero fun l _ => by rw [smul_comm, u.Q_tors, smul_zero]
def Full (q : Fin (2 * D.g) → Fin i.r) (M : ℕ) (u : _root_.IwahoriModel.SG.NaiveModuliObject i T) : Prop :=
  ∀ (F : Type) [Field F] [IsAlgClosed F] (w : Sp F ⟶ Sp T) (x : u.X.Pt w), M • x = 0 → ∃ c, x.1 = w ≫ (TorsionPointCombination q u c).1
theorem Full.down {q M} {u : _root_.IwahoriModel.SG.NaiveModuliObject i T} {u' : _root_.IwahoriModel.SG.NaiveModuliObject i T'} {a} (h : LevelBaseChange σ u u' a) (H : Full q M u) : Full q M u' := by
  intro F _ _ w x hx
  obtain ⟨c, hc⟩ := H F _ (Obj.pu h.bc w _ rfl x) (by rw [← map_nsmul, hx, map_zero])
  refine ⟨c, h.bc.pb.hom_ext ?_ ?_⟩
  · rw [Category.assoc, h.torsionPointCombination_comp, ← Category.assoc]; exact hc
  · rw [x.2, Category.assoc, (TorsionPointCombination q u' c).2, _root_.CategoryTheory.Category.comp_id]
end SG.Hf

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace SG.Hf
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Hf
export _root_.UnitaryShimuraModels.Hf (QI dense_of_inj exists_homScheme hom_ext_fam nrm_hom pushPoint_app exists_QI_of_baseChange isQuasiInverse_iff sec_uniq sec_up sec_zero specMap_ringHom_id₅ tors_open tors_zero)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : _root_.IwahoriModel.SG.Dat k} {i j : _root_.IwahoriModel.SG.Lev D}
variable {T T' : Type} [CommRing T] [CommRing T'] {σ : T →+* T'}
structure Par (i j : _root_.IwahoriModel.SG.Lev D) where
  q : Fin (2 * D.g) → Fin i.r
  Y : (Fin (2 * D.g) → ℤ) → D.V
  M : ℕ
  n₁ : ℕ
  n₂ : ℕ
  hM : 0 < M
  h₂ : 0 < n₂
  hP : ∀ l, ∃ c, Y c - (j.n : ℚ)⁻¹ • D.e l ∈ D.Λ
  hQ : ∀ s, ∃ c, Y c - j.x s ∈ D.Λ
structure Cond (p : Par i j) (u : _root_.IwahoriModel.SG.NaiveModuliObject i T) (v : _root_.IwahoriModel.SG.NaiveModuliObject j T) (Φ : Hom u.X v.X) : Prop where
  lin : IsOrderLinearHom u.ι v.ι Φ
  cls : ∀ (Z : SmallScheme₄) (t : Z ⟶ Sp T) (x y : u.X.Pt t),
    p.n₂ • bil (cL v) (_root_.UnitaryShimuraModels.AbS.Hom.app Φ t x) (_root_.UnitaryShimuraModels.AbS.Hom.app Φ t y) = p.n₁ • bil (cL u) x y
  P : ∀ c l, p.Y c - (j.n : ℚ)⁻¹ • D.e l ∈ D.Λ → _root_.UnitaryShimuraModels.AbS.Hom.app Φ _ (TorsionPointCombination p.q u c) = LevelPoint₂ v l
  Q : ∀ c s, p.Y c - j.x s ∈ D.Λ → _root_.UnitaryShimuraModels.AbS.Hom.app Φ _ (TorsionPointCombination p.q u c) = v.Q s
  k0 : ∀ c, p.Y c ∈ D.Λ → _root_.UnitaryShimuraModels.AbS.Hom.app Φ _ (TorsionPointCombination p.q u c) = 0
  k1 : ∀ c, p.Y c ∉ D.Λ → ∀ (Z : SmallScheme₄) (w : Z ⟶ Sp T),
    w ≫ (_root_.UnitaryShimuraModels.AbS.Hom.app Φ _ (TorsionPointCombination p.q u c)).1 = w ≫ (0 : v.X.Pt (𝟙 _)).1 → IsEmpty Z
  qi : ∃ Ψ, QI p.M Φ Ψ
variable {p : Par i j}
theorem sec_app {u : _root_.IwahoriModel.SG.NaiveModuliObject i T} {v : _root_.IwahoriModel.SG.NaiveModuliObject j T} {u' : _root_.IwahoriModel.SG.NaiveModuliObject i T'} {v' : _root_.IwahoriModel.SG.NaiveModuliObject j T'} {a b} (h : LevelBaseChange σ u u' a)
    {Φ : Hom u.X v.X} {Φ' : Hom u'.X v'.X} (e : Hom.m Φ' ≫ b = a ≫ Hom.m Φ) (c) :
    (_root_.UnitaryShimuraModels.AbS.Hom.app Φ' _ (TorsionPointCombination p.q u' c)).1 ≫ b = spm σ ≫ (_root_.UnitaryShimuraModels.AbS.Hom.app Φ _ (TorsionPointCombination p.q u c)).1 := by
  rw [Hom.app_val, Hom.app_val, Category.assoc, e, reassoc_of% (h.torsionPointCombination_comp p.q c)]
theorem Cond.down (bcH : HomBaseChange) {u : _root_.IwahoriModel.SG.NaiveModuliObject i T} {v : _root_.IwahoriModel.SG.NaiveModuliObject j T} {u' : _root_.IwahoriModel.SG.NaiveModuliObject i T'} {v' : _root_.IwahoriModel.SG.NaiveModuliObject j T'} {a b}
    (h : LevelBaseChange σ u u' a) (h' : LevelBaseChange σ v v' b) {Φ : Hom u.X v.X} {Φ' : Hom u'.X v'.X}
    (e : Hom.m Φ' ≫ b = a ≫ Hom.m Φ) (H : Cond p u v Φ) : Cond p u' v' Φ' where
  lin c := Hom.ext' (h'.bc.pb.hom_ext (by
    have := congrArg Hom.m (H.lin c)
    simp only [Hom.comp_m, Category.assoc] at this ⊢
    rw [e, reassoc_of% (h.lin c), this, h'.lin, reassoc_of% e])
    (by rw [Hom.over, Hom.over]))
  cls Z t x y := by
    rw [h'.cls Z t _ rfl, h.cls Z t _ rfl, pushPoint_app h.bc h'.bc e, pushPoint_app h.bc h'.bc e, H.cls]
  P c l hc := sec_uniq h'.bc (sec_app h e c) (by rw [H.P c l hc]; exact h'.P l)
  Q c l hc := sec_uniq h'.bc (sec_app h e c) (by rw [H.Q c l hc]; exact h'.Q l)
  k0 c hc := sec_uniq h'.bc (sec_app h e c) (by rw [H.k0 c hc]; exact _root_.UnitaryShimuraModels.Hf.sec_zero h'.bc)
  k1 c hc Z w hw := H.k1 c hc Z (w ≫ spm σ) (by
    rw [Category.assoc, Category.assoc, ← sec_app h e c, ← _root_.UnitaryShimuraModels.Hf.sec_zero h'.bc, reassoc_of% hw])
  qi := by
    obtain ⟨Ψ, hΨ⟩ := H.qi
    obtain ⟨β, hβ⟩ := bcH _ _ _ _ _ _ _ _ _ _ _ h'.bc h.bc
    exact ⟨β Ψ, hΨ.down h.bc h'.bc e (hβ Ψ).1⟩
theorem Cond.up (bcE : AbelianSchemeBaseChangeExists) (bcH : HomBaseChange) (isog : IsogOf) (fac : Factor) [IsNoetherianRing T]
    (hu : IsUnit (i.m : T)) {u : _root_.IwahoriModel.SG.NaiveModuliObject i T} {v : _root_.IwahoriModel.SG.NaiveModuliObject j T} (Φ : Hom u.X v.X) (ι : Type) [Finite ι] (Ω : ι → Type)
    [∀ c, Field (Ω c)] (φ : ∀ c, T →+* Ω c) (hφ : ∀ t, (∀ c, φ c t = 0) → t = 0)
    (H : ∀ c, ∃ (u' : _root_.IwahoriModel.SG.NaiveModuliObject i (Ω c)) (v' : _root_.IwahoriModel.SG.NaiveModuliObject j (Ω c)) (a : _) (b : _) (Φ' : Hom u'.X v'.X), LevelBaseChange (φ c) u u' a ∧
      LevelBaseChange (φ c) v v' b ∧ Hom.m Φ' ≫ b = a ≫ Hom.m Φ ∧ Cond p u' v' Φ') : Cond p u v Φ := by
  choose u' v' a b Φ' h h' e H using H
  refine ⟨fun β => hom_ext_fam Ω φ hφ fun c Z t x => ?_, ?_, fun c l hc => sec_up Ω φ hφ fun d => ?_,
    fun c l hc => sec_up Ω φ hφ fun d => ?_, fun c hc => sec_up Ω φ hφ fun d => ?_, fun c hc Z w hw => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := Obj.exists_pu_eq (h c).bc t _ rfl x
    rw [Hom.comp_app, Hom.comp_app, ← pushPoint_app (h c).bc (h c).bc ((h c).lin β), ← pushPoint_app (h c).bc (h' c).bc (e c),
      ← pushPoint_app (h c).bc (h' c).bc (e c), ← pushPoint_app (h' c).bc (h' c).bc ((h' c).lin β), ← Hom.comp_app,
      (H c).lin, Hom.comp_app]
  · obtain ⟨I, hI⟩ := exists_ideal (isBirigidified_mumford (p.n₂ • pbc (Hom.m Φ) (cL v) - p.n₁ • cL u))
    have h0 : I ≤ _root_.RingHom.ker (_root_.RingHom.id T) := fun t ht => hφ t fun c => (hI _ (φ c)).1 (by
      intro Z t t' et x y
      obtain ⟨x, rfl⟩ := Obj.exists_pu_eq (h c).bc t' _ et x
      obtain ⟨y, rfl⟩ := Obj.exists_pu_eq (h c).bc t' _ et y
      rw [picPullback_pair_mum_eq_bil, bil_sub, bil_nsmul, bil_nsmul, bil_picPullback_eq_bil_app, ← pushPoint_app (h c).bc (h' c).bc (e c),
        ← pushPoint_app (h c).bc (h' c).bc (e c), ← (h c).cls, ← (h' c).cls, (H c).cls, sub_self]) ht
    intro Z t x y
    have := (hI _ _).2 h0 Z t t (by rw [specMap_ringHom_id₅, _root_.CategoryTheory.Category.comp_id]) x y
    rwa [picPullback_pair_mum_eq_bil, bil_sub, bil_nsmul, bil_nsmul, bil_picPullback_eq_bil_app, sub_eq_zero] at this
  · rw [← sec_app (h d) (e d), (H d).P c l hc]; exact (h' d).P l
  · rw [← sec_app (h d) (e d), (H d).Q c l hc]; exact (h' d).Q l
  · rw [← sec_app (h d) (e d), (H d).k0 c hc]; exact _root_.UnitaryShimuraModels.Hf.sec_zero (h' d).bc
  · obtain ⟨O, hO⟩ := tors_open v.X i.m i.hm hu (_root_.UnitaryShimuraModels.AbS.Hom.app Φ _ (TorsionPointCombination p.q u c)) (by rw [← map_nsmul, Qc_tors, map_zero])
    refine ⟨fun z => ?_⟩
    obtain ⟨y, hy, hy'⟩ := (dense_of_inj Ω φ hφ).inter_open_nonempty _ O.2 ⟨_, (hO Z w).1 hw ⟨z, rfl⟩⟩
    obtain ⟨d, r, rfl⟩ := Set.mem_iUnion.1 hy'
    have := (hO _ (spm (φ d))).2 (by rintro _ ⟨r', rfl⟩; rwa [Subsingleton.elim r' r])
    refine ((H d).k1 c hc _ (𝟙 _) ?_).elim r
    rw [sec_uniq (h' d).bc (sec_app (h d) (e d) c) ((_root_.UnitaryShimuraModels.Hf.sec_zero (h' d).bc).trans this.symm)]
  · obtain ⟨hs⟩ := exists_homScheme v.X u.X _ v.u.pol_isInvertible v.u.pol_veryAmple _ u.u.pol_isInvertible
      u.u.pol_veryAmple
    refine exists_QI_of_baseChange bcE bcH isog fac Φ hs p.M p.hM ι Ω φ hφ fun c => ?_
    obtain ⟨Ψ, hΨ⟩ := (H c).qi
    exact ⟨_, _, _, _, Φ' c, Ψ, (h c).bc, (h' c).bc, e c, hΨ⟩
theorem Cond.ker (hu : IsUnit (p.M : T)) {u : _root_.IwahoriModel.SG.NaiveModuliObject i T} {v w : _root_.IwahoriModel.SG.NaiveModuliObject j T} {Φ : Hom u.X v.X} {Φ' : Hom u.X w.X}
    (hF : Full p.q p.M u) (H : Cond p u v Φ) (H' : Cond p u w Φ') {Z : SmallScheme₄} (t : Z ⟶ Sp T) (x : u.X.Pt t)
    (hx : _root_.UnitaryShimuraModels.AbS.Hom.app Φ t x = 0) : _root_.UnitaryShimuraModels.AbS.Hom.app Φ' t x = 0 := by
  obtain ⟨Ψ, hΨ⟩ := H.qi
  have hM : p.M • x = 0 := by rw [← hΨ, hx, map_zero]
  refine tors_zero w.X p.M p.hM hu _ (by rw [← map_nsmul, hM, map_zero]) fun F _ _ r => ?_
  obtain ⟨c, hc⟩ := hF F _ (Pt.res u.X r rfl x) (by rw [← map_nsmul, hM, map_zero])
  have e : Pt.res u.X r rfl x = Pt.res u.X (r ≫ t) (_root_.CategoryTheory.Category.comp_id _) (TorsionPointCombination p.q u c) := Subtype.ext hc
  by_cases h : p.Y c ∈ D.Λ
  · rw [← Hom.app_res, e, Hom.app_res, H'.k0 c h, map_zero]
  · refine (H.k1 c h _ (r ≫ t) ?_).elim (IsLocalRing.closedPoint F)
    have : Pt.res v.X (r ≫ t) (_root_.CategoryTheory.Category.comp_id _) (_root_.UnitaryShimuraModels.AbS.Hom.app Φ _ (TorsionPointCombination p.q u c)) =
        Pt.res v.X (r ≫ t) (_root_.CategoryTheory.Category.comp_id _) 0 := by
      rw [← Hom.app_res, ← e, Hom.app_res, hx, map_zero, map_zero]
    exact congrArg Subtype.val this
theorem Cond.iso (bcE : AbelianSchemeBaseChangeExists) (isog : IsogOf) (fac : Factor) [IsNoetherianRing T] (hu : IsUnit (p.M : T))
    {u : _root_.IwahoriModel.SG.NaiveModuliObject i T} {v w : _root_.IwahoriModel.SG.NaiveModuliObject j T} {Φ : Hom u.X v.X} {Φ' : Hom u.X w.X}
    (hF : Full p.q p.M u) (H : Cond p u v Φ) (H' : Cond p u w Φ') :
    ∃ θ : Hom v.X w.X, _root_.UnitaryShimuraModels.AbS.Hom.comp θ Φ = Φ' ∧ IsIso (Hom.m θ) ∧ IsOrderLinearHom v.ι w.ι θ ∧
      LocallyIsomorphicOnBase v.X (pb (Hom.m θ) w.u.pol) v.u.pol ∧ (∀ l, (LevelPoint₂ v l).1 ≫ Hom.m θ = (LevelPoint₂ w l).1) ∧
      ∀ s, (v.Q s).1 ≫ Hom.m θ = (w.Q s).1 := by
  obtain ⟨Ψ, hΨ⟩ := H.qi
  obtain ⟨Ψ', hΨ'⟩ := H'.qi
  obtain ⟨i1, i2⟩ := isog T _ _ _ _ _ _ p.hM (isQuasiInverse_iff.1 hΨ)
  obtain ⟨i3, -⟩ := isog T _ _ _ _ _ _ p.hM (isQuasiInverse_iff.1 hΨ')
  have epi : ∀ {Y Z : AbS T D.g} {f : Hom u.X Y} (_ : IsIsog f) {a b : Hom Y Z},
      Hom.m f ≫ Hom.m a = Hom.m f ≫ Hom.m b → a = b := fun {Y Z f} hf {a b} e =>
    (fac T _ _ _ _ _ _ f (_root_.UnitaryShimuraModels.AbS.Hom.comp a f) hf fun _ _ _ x hx => by rw [Hom.comp_app, hx, map_zero]).unique rfl
      (Hom.ext' e.symm)
  obtain ⟨θ, hθ, -⟩ := fac T _ _ _ _ _ _ Φ Φ' i1 fun _ _ _ x hx => H.ker hu hF H' _ x hx
  obtain ⟨θ', hθ', -⟩ := fac T _ _ _ _ _ _ Φ' Φ i3 fun _ _ _ x hx => H'.ker hu hF H _ x hx
  have e : Hom.m Φ ≫ Hom.m θ = Hom.m Φ' := congrArg Hom.m hθ
  have e' : Hom.m Φ' ≫ Hom.m θ' = Hom.m Φ := congrArg Hom.m hθ'
  haveI : IsIso (Hom.m θ) := ⟨Hom.m θ',
    congrArg Hom.m (epi i1 (a := _root_.UnitaryShimuraModels.AbS.Hom.comp θ' θ) (b := _root_.UnitaryShimuraModels.AbS.Hom.id _) (by
      rw [Hom.comp_m, reassoc_of% e, e']; exact (_root_.CategoryTheory.Category.comp_id _).symm)),
    congrArg Hom.m (epi i3 (a := _root_.UnitaryShimuraModels.AbS.Hom.comp θ θ') (b := _root_.UnitaryShimuraModels.AbS.Hom.id _) (by
      rw [Hom.comp_m, reassoc_of% e', e]; exact (_root_.CategoryTheory.Category.comp_id _).symm))⟩
  have hl : IsOrderLinearHom v.ι w.ι θ := fun b => epi i1 (by
    have h1 := congrArg Hom.m (H.lin b)
    have h2 := congrArg Hom.m (H'.lin b)
    simp only [Hom.comp_m] at h1 h2 ⊢
    rw [← reassoc_of% h1, e, h2, reassoc_of% e])
  refine ⟨θ, hθ, inferInstance, hl, ?_, fun l => ?_, fun s => ?_⟩
  · have hv := v.u.pol_isInvertible
    have hw := w.u.pol_isInvertible
    have hN : 0 < p.n₂ * p.M * p.M := Nat.mul_pos (Nat.mul_pos p.h₂ p.hM) p.hM
    refine ((rosatiCalculus_of_clCalc (clCalc_of_bcEx bcE) T _ v.X D.O v.ι).2.2.2.2 D.a D.t₀ D.a.2 D.odd D.a_tr).1 _ _ (invertible_pullback _ hw) hv
      ?_ (nrm_hom θ hl _ hw w.nrm) v.nrm
    refine ((clCalc_of_bcEx bcE T _ _ v.X v.X).2.2.2.1 _ _ _ (invertible_pullback _ hw) hv hN).1 ?_
    refine (HeckeRelationCalculus.sameCl_tensorPower_pullback_iff θ hw hv _ _).2 ?_
    intro Z t x y
    have h1 := H.cls Z t (_root_.UnitaryShimuraModels.AbS.Hom.app Ψ t x) (_root_.UnitaryShimuraModels.AbS.Hom.app Ψ t y)
    have h2 := H'.cls Z t (_root_.UnitaryShimuraModels.AbS.Hom.app Ψ t x) (_root_.UnitaryShimuraModels.AbS.Hom.app Ψ t y)
    have h3 := isQuasiInverse_iff.2 i2 Z t
    rw [← hθ, Hom.comp_app, Hom.comp_app, ← h1] at h2
    simpa only [h3, map_nsmul, bil_nsmul_left, bil_nsmul_right, mul_smul] using h2
  · obtain ⟨c, hc⟩ := p.hP l
    rw [← H.P c l hc, ← H'.P c l hc, Hom.app_val, Hom.app_val, Category.assoc, e]
  · obtain ⟨c, hc⟩ := p.hQ s
    rw [← H.Q c s hc, ← H'.Q c s hc, Hom.app_val, Hom.app_val, Category.assoc, e]
theorem Cond.uniq (bcE : AbelianSchemeBaseChangeExists) (isog : IsogOf) (fac : Factor) [IsNoetherianRing T] (hu : IsUnit (p.M : T))
    (hn : IsUnit (j.n : T)) {u : _root_.IwahoriModel.SG.NaiveModuliObject i T} {v : _root_.IwahoriModel.SG.NaiveModuliObject j T} {Φ Φ' : Hom u.X v.X}
    (hF : Full p.q p.M u) (H : Cond p u v Φ) (H' : Cond p u v Φ') : Φ = Φ' := by
  obtain ⟨θ, rfl, _, -, h2, h3, -⟩ := H.iso bcE isog fac hu hF H'
  let e : v.X.A ≅ v.X.A := asIso (Hom.m θ)
  have ad : ∀ {Z : SmallScheme₄} (t : Z ⟶ Sp T) (x y : v.X.Pt t), _ :=
    fun t x y => congrArg Subtype.val (map_add (_root_.UnitaryShimuraModels.AbS.Hom.app θ t) x y)
  have := PolarisedAbelianScheme.iso_hom_eq_id_of_three_le j.hn hn v.u e (Hom.over θ) ad h3 h2
  exact Hom.ext' (by rw [Hom.comp_m, show Hom.m θ = 𝟙 _ from this, _root_.CategoryTheory.Category.comp_id])
end SG.Hf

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace SG.Hf
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Hf
export _root_.UnitaryShimuraModels.Hf (bilinear_app_of_locallyIso ex_inv exists_homScheme hom_desc isQuasiInverse_iff specMap_algebraMap_eq_id tors_open)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : _root_.IwahoriModel.SG.Dat k} {i j : _root_.IwahoriModel.SG.Lev D}
theorem cond_desc (bcE : AbelianSchemeBaseChangeExists) (bcH : HomBaseChange) (isog : IsogOf) (fac : Factor) (ob : ObjectBaseChange₂) (p : Par i j) {T : Type}
    [CommRing T] [IsNoetherianRing T] (hu : ∀ n : ℕ, 0 < n → IsUnit (n : T)) (u : _root_.IwahoriModel.SG.NaiveModuliObject i T) (v : _root_.IwahoriModel.SG.NaiveModuliObject j T)
    (hF : Full p.q p.M u) (ι : Type) [Finite ι] (Ω : ι → Type)
    [∀ c, Field (Ω c)] (φ : ∀ c, T →+* Ω c) (hφ : ∀ t, (∀ c, φ c t = 0) → t = 0)
    (H : ∀ c, ∃ (u' : _root_.IwahoriModel.SG.NaiveModuliObject i (Ω c)) (v' : _root_.IwahoriModel.SG.NaiveModuliObject j (Ω c)) (a : _) (b : _) (Φ' : Hom u'.X v'.X), LevelBaseChange (φ c) u u' a ∧
      LevelBaseChange (φ c) v v' b ∧ Cond p u' v' Φ') : ∃ Φ, Cond p u v Φ := by
  obtain ⟨hs⟩ := exists_homScheme u.X v.X _ u.u.pol_isInvertible u.u.pol_veryAmple _ v.u.pol_isInvertible
    v.u.pol_veryAmple
  have un : ∀ {T T' : Type} [CommRing T] [CommRing T'] (σ : T →+* T'), (∀ n : ℕ, 0 < n → IsUnit (n : T)) →
      ∀ n : ℕ, 0 < n → IsUnit (n : T') := fun σ h n hn => by simpa using (h n hn).map σ
  refine hom_desc bcE bcH
    (fun T _ => {o : _root_.IwahoriModel.SG.NaiveModuliObject i T × _root_.IwahoriModel.SG.NaiveModuliObject j T // (∀ n : ℕ, 0 < n → IsUnit (n : T)) ∧ Full p.q p.M o.1})
    (fun o => o.1.1.X) (fun o => o.1.2.X) (fun σ o o' a b => LevelBaseChange σ o.1.1 o'.1.1 a ∧ LevelBaseChange σ o.1.2 o'.1.2 b)
    (fun h => ⟨h.1.bc, h.2.bc⟩) ?_ (fun o => ⟨.refl _, .refl _⟩) (fun h h' => ⟨h.1.comp h'.1, h.2.comp h'.2⟩) ?_
    (fun o Φ => Cond p o.1.1 o.1.2 Φ) (fun B e C => C.down bcH B.1 B.2 e) ?_ ?_ ⟨(u, v), hu, hF⟩ hs ι Ω φ hφ ?_
  · intro T T' _ _ σ o
    obtain ⟨u', a, ha⟩ := (ob k D T T' σ).1 i o.1.1
    obtain ⟨v', b, hb⟩ := (ob k D T T' σ).1 j o.1.2
    exact ⟨⟨(u', v'), un σ o.2.1, o.2.2.down (.of_baseChange₂ ha)⟩, a, b, .of_baseChange₂ ha, .of_baseChange₂ hb⟩
  · intro T T' _ _ σ o o₁ o₂ a₁ b₁ a₂ b₂ h₁ h₂
    obtain ⟨a, ha, ea⟩ := h₁.1.exists_factor_of_levelBaseChange h₂.1
    obtain ⟨b, hb, eb⟩ := h₁.2.exists_factor_of_levelBaseChange h₂.2
    exact ⟨a, b, ⟨ha, hb⟩, ea, eb⟩
  · intro T _ _ o Φ Φ' h h'
    exact h.uniq bcE isog fac (o.2.1 _ p.hM) (o.2.1 _ (by have := j.hn; omega)) o.2.2 h'
  · intro T _ _ o Φ ι _ Ω _ φ hφ H
    refine Cond.up bcE bcH isog fac (o.2.1 _ i.hm) Φ ι Ω φ hφ fun c => ?_
    obtain ⟨o', a, b, Φ', h, e, C⟩ := H c
    exact ⟨_, _, a, b, Φ', h.1, h.2, e, C⟩
  · intro c
    obtain ⟨u', v', a, b, Φ', h, h', C⟩ := H c
    exact ⟨⟨(u', v'), un (φ c) hu, hF.down h⟩, a, b, Φ', ⟨h, h'⟩, C⟩

def yv (D : _root_.IwahoriModel.SG.Dat k) (M : ℕ) (c : Fin (2 * D.g) → ℤ) : D.V := ∑ l, c l • (M : ℚ)⁻¹ • D.e l
theorem nsmul_inv (m : ℕ) (hm : 0 < m) (y : D.V) : m • ((m : ℚ)⁻¹ • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), one_smul]
theorem g_nsmul (δ : D.G) (m : ℕ) (y : D.V) : δ • (m • y) = m • δ • y :=
  (DistribMulAction.toAddMonoidHom D.V δ).map_nsmul m y
theorem exists_sub_torsionRepresentative_mem_lattice {M : ℕ} (hM : 0 < M) {y : D.V} (h : M • y ∈ D.Λ) : ∃ c, y - yv D M c ∈ D.Λ := by
  obtain ⟨c, z, hz, e⟩ := D.e_span M _ hM h
  refine ⟨c, ?_⟩
  have h0 : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have : y - yv D M c = z := by
    apply smul_right_injective D.V h0
    simp only [smul_sub, yv, Finset.smul_sum, Nat.cast_smul_eq_nsmul, e]
    rw [sub_eq_iff_eq_add']
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [smul_comm, _root_.IwahoriModel.SG.Hf.nsmul_inv M hM]
  rwa [this]
theorem ex_c {δ : D.G} {m n₀ N M : ℕ} (hm : 0 < m) (hM : 0 < M) (h1 : ∀ y ∈ D.Λ, m • δ⁻¹ • y ∈ D.Λ)
    (h2 : ∀ y ∈ D.Λ, n₀ • δ • y ∈ D.Λ) (hd : n₀ * (N * m) ∣ M) {z : D.V} (hz : N • z ∈ D.Λ) :
    ∃ c, m • δ⁻¹ • yv D M c - z ∈ D.Λ := by
  obtain ⟨c, hc⟩ := exists_sub_torsionRepresentative_mem_lattice hM (y := δ • (m : ℚ)⁻¹ • z) (by
    obtain ⟨r, rfl⟩ := hd
    rw [mul_comm, mul_smul, mul_smul, ← _root_.IwahoriModel.SG.Hf.g_nsmul δ (N * m), mul_smul, _root_.IwahoriModel.SG.Hf.nsmul_inv m hm]
    exact nsmul_mem (h2 _ hz) _)
  refine ⟨c, ?_⟩
  have := D.Λ.neg_mem (h1 _ hc)
  rwa [smul_sub, smul_sub, inv_smul_smul, _root_.IwahoriModel.SG.Hf.nsmul_inv m hm, neg_sub] at this
variable {Ω : Type} [Field Ω] {M : ℕ} {hM : 0 < M}
theorem eta_Qc (u : _root_.IwahoriModel.SG.NaiveModuliObject (i.full M hM) Ω) (f : D.V →+ u.X.P Ω)
    (h : ∀ r, (f ((i.full M hM).x r)).1 = spm (algebraMap Ω Ω) ≫ (u.Q r).1) (c) :
    (f (yv D M c)).1 = (TorsionPointCombination (i := i.full M hM) (Fin.natAdd i.r) u c).1 := by
  have : f (yv D M c) = Pt.res u.X (spm (algebraMap Ω Ω)) (_root_.CategoryTheory.Category.comp_id _)
      (TorsionPointCombination (i := i.full M hM) (Fin.natAdd i.r) u c) := by
    simp only [yv, TorsionPointCombination, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun l _ => congrArg _ (Subtype.ext ?_)
    rw [Pt.res_val, ← h]
    congr 2
    exact (Fin.append_right i.x (fun j => (M : ℚ)⁻¹ • D.e j) l).symm
  rw [this, Pt.res_val, _root_.UnitaryShimuraModels.Hf.specMap_algebraMap_eq_id, _root_.CategoryTheory.Category.id_comp]
theorem cond_of_rel (isog : IsogOf) (fac : Factor) (rc : RelCalc) [IsAlgClosed Ω] [CharZero Ω] {s : 𝓞 k →+* Ω}
    {δ : D.G} {m c₁ c₂ : ℕ} {c : ℚ} (hm : 0 < m) (h1 : ∀ y ∈ D.Λ, m • δ⁻¹ • y ∈ D.Λ) (hc : D.Sim δ c) (hc0 : 0 < c)
    (hc₂ : 0 < c₂) (he : (c₁ : ℚ) * c = m ^ 2 * c₂) (hd : c₁ ∣ M) (P : Par (i.full M hM) j)
    (e1 : P.q = Fin.natAdd i.r) (e2 : ∀ c, P.Y c = m • δ⁻¹ • yv D M c) (e3 : P.M = M) (e4 : P.n₁ = c₁ * j.t)
    (e5 : P.n₂ = c₂ * i.t) {p p' : _root_.IwahoriModel.SG.InfiniteLevelPoint D s} {u : _root_.IwahoriModel.SG.NaiveModuliObject (i.full M hM) Ω} {v : _root_.IwahoriModel.SG.NaiveModuliObject j Ω} (hr : _root_.IwahoriModel.SG.Rel δ p p')
    (hu : _root_.IwahoriModel.SG.IsImageAtLevel _ p u) (hv : _root_.IwahoriModel.SG.IsImageAtLevel j p' v) : ∃ Φ, Cond P u v Φ := by
  obtain ⟨φ, f1, ⟨ψ, n, hn, f2⟩, f3, f4⟩ := (rc k D Ω s).2.2.2.2.1 δ p p' m hr hm h1
  have f5 := f4 c c₁ c₂ hc hc0 hc₂ he
  obtain ⟨θ, _, a1, a2, -, a4⟩ := hu
  obtain ⟨θ', _, b1, b2, b3, b4⟩ := hv
  obtain ⟨χ, hχ⟩ := ex_inv fac θ
  obtain ⟨χ', hχ'⟩ := ex_inv fac θ'
  have k1 : ∀ {Z : SmallScheme₄} (t : Z ⟶ Sp Ω) x, _root_.UnitaryShimuraModels.AbS.Hom.app θ t (_root_.UnitaryShimuraModels.AbS.Hom.app χ t x) = x := fun t x => Subtype.ext (by simp [hχ])
  have k2 : ∀ {Z : SmallScheme₄} (t : Z ⟶ Sp Ω) x, _root_.UnitaryShimuraModels.AbS.Hom.app χ' t (_root_.UnitaryShimuraModels.AbS.Hom.app θ' t x) = x := fun t x => Subtype.ext (by simp [hχ'])
  have key : ∀ c, (_root_.UnitaryShimuraModels.AbS.Hom.app (_root_.UnitaryShimuraModels.AbS.Hom.comp θ' (_root_.UnitaryShimuraModels.AbS.Hom.comp φ χ)) _ (TorsionPointCombination P.q u c)).1 = (p'.μ.η (P.Y c)).1 ≫ Hom.m θ' := by
    intro c
    have := eta_Qc u ((_root_.UnitaryShimuraModels.AbS.Hom.app θ _).comp p.μ.η) a4 c
    rw [e2, ← f3, smul_inv_smul, Hom.app_val, e1, ← this]
    simp [hχ]
  have eq : ∀ {y z}, y - z ∈ D.Λ → p'.μ.η y = p'.μ.η z := fun h => by rwa [← sub_eq_zero, ← map_sub, p'.μ.ker]
  have z0 : (0 : p'.X.P Ω).1 ≫ Hom.m θ' = (0 : v.X.Pt (𝟙 _)).1 := by
    rw [← Hom.app_val, map_zero, _root_.UnitaryShimuraModels.Cl.zero_val, _root_.UnitaryShimuraModels.Cl.zero_val, _root_.UnitaryShimuraModels.Hf.specMap_algebraMap_eq_id]
  refine ⟨_root_.UnitaryShimuraModels.AbS.Hom.comp θ' (_root_.UnitaryShimuraModels.AbS.Hom.comp φ χ), HeckeRelationCalculus.oLinear_comp (HeckeRelationCalculus.oLinear_comp (fun b => Hom.ext' ?_) f1) b1,
    fun Z t x y => ?_, fun c l h => Subtype.ext ?_, fun c l h => Subtype.ext ?_, fun c h => Subtype.ext ?_,
    fun c h Z w hw => ⟨fun z => h ?_⟩, ?_⟩
  · have := congrArg Hom.m (a1 b)
    simp only [Hom.comp_m, hχ] at this ⊢
    rw [IsIso.comp_inv_eq, Category.assoc, this, IsIso.inv_hom_id_assoc]
  · have := (HeckeRelationCalculus.sameCl_tensorPower_pullback_iff φ p'.inv p.inv _ _).1 f5 Z t (_root_.UnitaryShimuraModels.AbS.Hom.app χ t x) (_root_.UnitaryShimuraModels.AbS.Hom.app χ t y)
    have h2 := bilinear_app_of_locallyIso θ p.inv u.u.pol_isInvertible a2 t (_root_.UnitaryShimuraModels.AbS.Hom.app χ t x) (_root_.UnitaryShimuraModels.AbS.Hom.app χ t y)
    rw [k1, k1] at h2
    rw [Hom.comp_app, Hom.comp_app, Hom.comp_app, Hom.comp_app, bilinear_app_of_locallyIso θ' p'.inv _ b2, h2, e4, e5, smul_smul,
      mul_assoc, mul_comm, mul_smul, this, smul_smul, smul_smul]
    congr 1
    change i.t * j.t * c₁ = c₁ * j.t * i.t
    ring
  · rw [key, eq h, b3, _root_.UnitaryShimuraModels.Hf.specMap_algebraMap_eq_id]; exact _root_.CategoryTheory.Category.id_comp _
  · rw [key, eq h, b4, _root_.UnitaryShimuraModels.Hf.specMap_algebraMap_eq_id, _root_.CategoryTheory.Category.id_comp]
  · rw [key, (p'.μ.ker _).2 h, z0]
  · obtain ⟨O, hO⟩ := tors_open v.X _ (i.full M hM).hm (Nat.cast_ne_zero.2 (i.full M hM).hm.ne').isUnit
      (_root_.UnitaryShimuraModels.AbS.Hom.app (_root_.UnitaryShimuraModels.AbS.Hom.comp θ' (_root_.UnitaryShimuraModels.AbS.Hom.comp φ χ)) _ (TorsionPointCombination P.q u c)) (by rw [← map_nsmul, Qc_tors, map_zero])
    have := (hO _ (𝟙 _)).2 fun r _ => by rw [Subsingleton.elim r (w z)]; exact (hO Z w).1 hw ⟨z, rfl⟩
    rw [_root_.CategoryTheory.Category.id_comp, _root_.CategoryTheory.Category.id_comp, key, ← z0, cancel_mono] at this
    exact (p'.μ.ker _).1 (Subtype.ext this)
  · obtain ⟨ρ, hρ, -⟩ := fac Ω _ _ _ _ _ _ φ (M • _root_.UnitaryShimuraModels.AbS.Hom.id p.X) (isog Ω _ _ _ φ ψ n hn f2).1 fun T _ _ x hx => by
      obtain ⟨r, rfl⟩ := hd
      have := HeckeRelationCalculus.ker_of_sameCl φ p.inv p'.inv 1 c₁ c₂ p.ker f5 T x hx
      rw [one_mul] at this
      rw [_root_.UnitaryShimuraModels.Cl.app_nsmul_id, mul_comm, mul_smul, this, smul_zero]
    refine ⟨_root_.UnitaryShimuraModels.AbS.Hom.comp θ (_root_.UnitaryShimuraModels.AbS.Hom.comp ρ χ'), fun Z t x => ?_⟩
    simp only [Hom.comp_app]
    rw [k2, isQuasiInverse_iff.2 hρ, map_nsmul, k1, e3]
theorem full_of_adm {s : 𝓞 k →+* Ω} {u : _root_.IwahoriModel.SG.NaiveModuliObject (i.full M hM) Ω} (h : u.Adm s) (x : u.X.P Ω) (hx : M • x = 0) :
    ∃ c, x.1 = (TorsionPointCombination (i := i.full M hM) (Fin.natAdd i.r) u c).1 := by
  obtain ⟨-, μ, -, h2⟩ := h
  obtain ⟨y, rfl⟩ := μ.surj x M hM hx
  obtain ⟨c, hc⟩ := exists_sub_torsionRepresentative_mem_lattice hM ((μ.ker _).1 (by rw [map_nsmul, hx]))
  rw [← μ.ker, map_sub, sub_eq_zero] at hc
  exact ⟨c, by rw [hc, eta_Qc u μ.η h2]⟩
end SG.Hf

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace SG.Hf
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Hf
export _root_.UnitaryShimuraModels.Hf (cz ex_geom exists_ringHom_spm_eq sect specMap_algebraMap_eq_id specMap_injective₇)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : _root_.IwahoriModel.SG.Dat k} {i j : _root_.IwahoriModel.SG.Lev D}
theorem full_of_sh (ob : ObjectBaseChange₂) {M : ℕ} {hM : 0 < M} {K : Type} [Field K] [CharZero K] {s₀ : 𝓞 k →+* K}
    (S : _root_.IwahoriModel.SG.Sh (i.full M hM) s₀) {T : Type} [CommRing T] (s : K →+* T) (u : _root_.IwahoriModel.SG.NaiveModuliObject (i.full M hM) T) (x : Sp T ⟶ S.X)
    (h : x ≫ S.c = S.pt s u) : Full (i := i.full M hM) (Fin.natAdd i.r) M u := by
  intro F _ _ w y hy
  obtain ⟨φ, rfl⟩ := exists_ringHom_spm_eq w
  haveI := cz (φ.comp s)
  obtain ⟨u', a, ha⟩ := (ob k D T F φ).1 _ u
  have hA := (S.adm (φ.comp s) u' (φ.comp s).injective).1
    ⟨spm φ ≫ x, by rw [Category.assoc, h, S.pt_bc s φ u u' a ha]⟩
  have e : spm (algebraMap F F) ≫ spm φ = spm φ := by rw [_root_.UnitaryShimuraModels.Hf.specMap_algebraMap_eq_id, _root_.CategoryTheory.Category.id_comp]
  obtain ⟨y', rfl⟩ := Obj.exists_pu_eq ha.1 _ _ e y
  obtain ⟨c, hc⟩ := full_of_adm hA y' (Obj.pushforwardPoint_injective ha.1 _ _ e (by rw [map_nsmul, hy, map_zero]))
  exact ⟨c, by rw [Obj.pushforwardPoint_val, hc, (LevelBaseChange.of_baseChange₂ ha).torsionPointCombination_comp]⟩
end SG.Hf
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS AbelianSchemeBaseChangeExists HomBaseChange Factor IsogOf Sp spm)
open _root_.IwahoriModel.SG.Hf
open _root_.UnitaryShimuraModels.Hf hiding Cond Full IsLocalBaseChange Par Pn ExtraTorsionCombination Qc_tors cL cond_desc cond_of_rel eta_Qc ex_c full_of_adm full_of_sh g_nsmul nsmul_inv sec_app yv exists_sub_mem_lattice_of_nsmul_mem
open AbS Cl
theorem hecke_full_level_holds (bcE : AbelianSchemeBaseChangeExists) (bcH : HomBaseChange) (isog : IsogOf) (fac : Factor) (ob : ObjectBaseChange₂) (rc : RelCalc)
    (act : Act) (ent : Entry) (lv : LevelStructureCalculus) : HeckeFull := by
  intro k _ _ D i j δ
  obtain ⟨m, hm, h1⟩ := D.G_commensurable δ⁻¹
  obtain ⟨n₀, hn₀, h2⟩ := D.G_commensurable δ
  obtain ⟨c, uc, hc0, hc⟩ := D.G_sim δ
  have hjn : 0 < j.n := by have := j.hn; omega
  have hc₂ : 0 < c.num.natAbs := Int.natAbs_pos.2 (Rat.num_ne_zero.2 hc0.ne')
  have he : ((m ^ 2 * c.den : ℕ) : ℚ) * c = m ^ 2 * (c.num.natAbs : ℕ) := by
    rw [Nat.cast_natAbs, abs_of_pos (Rat.num_pos.2 hc0), ← Rat.mul_den_eq_num]; push_cast; ring
  refine ⟨m ^ 2 * c.den * (n₀ * (j.n * j.m * m)), by have := c.den_pos; have := j.hm; positivity, ?_⟩
  intro M hM hd K _ _ s₀ S S' hs₀ hp
  have hd' : n₀ * (j.n * j.m * m) ∣ M := (Dvd.intro_left _ rfl).trans hd
  let P : Par (i.full M hM) j :=
    { q := Fin.natAdd i.r, Y := fun c => m • δ⁻¹ • yv D M c, M := M, n₁ := m ^ 2 * c.den * j.t
      n₂ := c.num.natAbs * i.t, hM := hM, h₂ := Nat.mul_pos hc₂ (by have := i.ht; omega)
      hP := fun l => ex_c hm hM h1 h2 hd' (by
        rw [mul_comm, mul_smul, _root_.IwahoriModel.SG.Hf.nsmul_inv _ hjn]; exact nsmul_mem (D.e_mem l) _)
      hQ := fun s => ex_c hm hM h1 h2 hd' (by rw [mul_smul]; exact nsmul_mem (j.hx s) _) }
  haveI := S.cl
  haveI := S'.cl
  haveI := S.red
  obtain ⟨mm, N, h, jj, hf, hj, hq, e⟩ := S.qp
  haveI : LocallyOfFiniteType S.π := by rw [← e]; infer_instance
  haveI : QuasiCompact S.π := by rw [← e]; infer_instance
  haveI : IsLocallyNoetherian S.X := LocallyOfFiniteType.isLocallyNoetherian S.f
  haveI : CompactSpace S.X := QuasiCompact.compactSpace_of_compactSpace S.f
  haveI : IsNoetherian S.X := {}
  have un : ∀ {T : Type} [CommRing T] (s : K →+* T) (n : ℕ), 0 < n → IsUnit (n : T) := fun s n hn => by
    simpa using ((Nat.cast_ne_zero (R := K)).2 hn.ne').isUnit.map s
  have hdis : D.dis ≠ 0 := by
    rw [_root_.IwahoriModel.SG.Dat.dis]
    exact mul_ne_zero (Int.cast_ne_zero.mpr D.dZ_ne_zero) (Finset.prod_ne_zero_iff.mpr fun l _ =>
      Finset.prod_ne_zero_iff.mpr fun l' hl' => sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hl') (D.sep h).symm)
  have dis : ∀ {Ω : Type} [Field Ω] (s : K →+* Ω), IsUnit ((s.comp s₀) D.dis) := fun s =>
    ((map_ne_zero_iff (s.comp s₀) (s.injective.comp hs₀)).2 hdis).isUnit
  let R : ∀ (T : Type) [CommRing T], (Sp T ⟶ pullback S.f S'.f) → Prop := fun T _ z =>
    ∃ (s : K →+* T) (u : _root_.IwahoriModel.SG.NaiveModuliObject (i.full M hM) T) (v : _root_.IwahoriModel.SG.NaiveModuliObject j T) (Φ : Hom u.X v.X),
      (z ≫ pullback.fst S.f S'.f) ≫ S.c = S.pt s u ∧ (z ≫ pullback.snd S.f S'.f) ≫ S'.c = S'.pt s v ∧ Cond P u v Φ
  have ov : ∀ {T : Type} [CommRing T] {s : K →+* T} {u} {x : Sp T ⟶ S.X}, x ≫ S.c = S.pt s u → x ≫ S.f = spm s :=
    fun h => by rw [← Category.assoc, h, S.pt_over]
  have bc : ∀ (T T' : Type) [CommRing T] [CommRing T'] [IsNoetherianRing T] [IsNoetherianRing T'] (φ : T →+* T') z,
      R T z → R T' (spm φ ≫ z) := by
    rintro T T' _ _ _ _ φ z ⟨s, u, v, Φ, e1, e2, C⟩
    obtain ⟨u', a, ha⟩ := (ob k D T T' φ).1 _ u
    obtain ⟨v', b, hb⟩ := (ob k D T T' φ).1 _ v
    obtain ⟨β, hβ⟩ := bcH _ _ _ _ _ _ _ _ _ _ _ ha.1 hb.1
    refine ⟨φ.comp s, u', v', β Φ, ?_, ?_, C.down bcH (.of_baseChange₂ ha) (.of_baseChange₂ hb) (hβ Φ).1⟩
    · rw [S.pt_bc s φ u u' a ha, ← e1]; simp only [Category.assoc]
    · rw [S'.pt_bc s φ v v' b hb, ← e2]; simp only [Category.assoc]
  have fn : ∀ (T : Type) [CommRing T] [IsNoetherianRing T] z z', R T z → R T z' →
      z ≫ pullback.fst S.f S'.f = z' ≫ pullback.fst S.f S'.f → z = z' := by
    rintro T _ _ z z' ⟨s, u, v, Φ, e1, e2, C⟩ ⟨s', u', v', Φ', e1', e2', C'⟩ e
    obtain rfl : s = s' := _root_.UnitaryShimuraModels.Hf.specMap_injective₇ (by rw [← ov e1, ← ov e1', e])
    obtain ⟨a, ha⟩ := LevelBaseChange.of_iso ((S.pt_iff s u u').1 (by rw [← e1, ← e1', e]))
    obtain ⟨β, hβ⟩ := bcH _ _ _ _ _ _ _ _ _ _ _ ha.bc (_root_.IwahoriModel.SG.Hf.LevelBaseChange.refl v').bc
    obtain ⟨θ, -, hθ⟩ := C.iso bcE isog fac (un s _ hM) (full_of_sh ob S s u _ e1)
      (C'.down bcH ha (.refl v') (hβ Φ').1)
    refine pullback.hom_ext e ?_
    rw [← cancel_mono S'.c, e2, e2']
    exact (S'.pt_iff s v v').2 ⟨θ, hθ⟩
  have rel : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : K →+* Ω) (p p' : _root_.IwahoriModel.SG.InfiniteLevelPoint D (s.comp s₀))
      (u : _root_.IwahoriModel.SG.NaiveModuliObject (i.full M hM) Ω) (v : _root_.IwahoriModel.SG.NaiveModuliObject j Ω) (x : Sp Ω ⟶ S.X), _root_.IwahoriModel.SG.Rel δ p p' → _root_.IwahoriModel.SG.IsImageAtLevel _ p u → _root_.IwahoriModel.SG.IsImageAtLevel j p' v →
      x ≫ S.c = S.pt s u → ∃ z, z ≫ pullback.fst S.f S'.f = x ∧
        (z ≫ pullback.snd S.f S'.f) ≫ S'.c = S'.pt s v ∧ R Ω z := by
    intro Ω _ _ _ s p p' u v x hr hu hv hx
    obtain ⟨y, hy⟩ := (S'.adm s v s.injective).2 (((lv k D Ω _ j (dis s)).1 v).2 ⟨p', hv⟩)
    obtain ⟨Φ, C⟩ := cond_of_rel isog fac rc hm h1 ⟨uc, hc⟩ hc0 hc₂ he ((Dvd.intro _ rfl).trans hd) P rfl
      (fun _ => rfl) rfl rfl rfl hr hu hv
    have w : x ≫ S.f = y ≫ S'.f := by rw [ov hx, ← Category.assoc, hy, S'.pt_over]
    have hy' : (_root_.CategoryTheory.Limits.pullback.lift x y w ≫ pullback.snd S.f S'.f) ≫ S'.c = S'.pt s v := by rw [pullback.lift_snd, hy]
    exact ⟨_root_.CategoryTheory.Limits.pullback.lift x y w, pullback.lift_fst _ _ _, hy', s, u, v, Φ, by rw [pullback.lift_fst, hx], hy', C⟩
  have tot : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ S.X),
      ∃ z, z ≫ pullback.fst S.f S'.f = x ∧ R Ω z := by
    intro Ω _ _ x
    obtain ⟨s, hs⟩ := exists_ringHom_spm_eq (x ≫ S.f)
    haveI := cz s
    obtain ⟨u, hu⟩ := S.pt_surj s (x ≫ S.c) (by rw [hs, Category.assoc])
    obtain ⟨p, hp⟩ := ((lv k D Ω _ _ (dis s)).1 u).1 ((S.adm s u s.injective).1 ⟨x, hu.symm⟩)
    obtain ⟨p', hr⟩ := act k D Ω _ p δ (dis s)
    obtain ⟨v, hv⟩ := ent k D Ω _ j p'
    obtain ⟨z, z1, -, z2⟩ := rel Ω s p p' u v x hr hp hv hu.symm
    exact ⟨z, z1, z2⟩
  haveI : Finite (genericPoints S.X) :=
    (genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents).to_subtype
  choose x hx using fun a : genericPoints S.X => ex_geom a.1
  choose z hz hz' using fun a : genericPoints S.X => tot _ (x a)
  obtain ⟨σ, hσ, -, hR⟩ := _root_.UnitaryShimuraModels.Hf.sect (pullback.fst S.f S'.f) R bc fn
    (fun a : genericPoints S.X => AlgebraicClosure (S.X.residueField a.1)) z
    ((dense_iff_closure_eq.2 genericPoints.closure).mono fun a ha =>
      Set.mem_iUnion.2 ⟨⟨a, ha⟩, IsLocalRing.closedPoint _, by rw [hz, hx]⟩)
    (by
      intro T _ _ w J φ e1 e2
      obtain ⟨s, hs⟩ := exists_ringHom_spm_eq (w ≫ pullback.fst S.f S'.f ≫ S.f)
      obtain ⟨u, hu⟩ := S.pt_surj s ((w ≫ pullback.fst S.f S'.f) ≫ S.c) (by rw [hs]; simp only [Category.assoc])
      obtain ⟨v, hv⟩ := S'.pt_surj s ((w ≫ pullback.snd S.f S'.f) ≫ S'.c)
        (by rw [hs, pullback.condition]; simp only [Category.assoc])
      obtain ⟨Φ, C⟩ := cond_desc bcE bcH isog fac ob P (un s) u v (full_of_sh ob S s u _ hu.symm) J _ φ e2
        fun b => by
          obtain ⟨s', u', v', Φ', f1, f2, C⟩ := hz' b
          obtain rfl : s' = (φ b).comp s := _root_.UnitaryShimuraModels.Hf.specMap_injective₇ (by
            rw [← ov f1, _root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, hs, ← e1]; simp only [Category.assoc])
          obtain ⟨a, ha⟩ := LevelBaseChange.of_pt ob S.toMod s u u' (by rw [← f1, hu, ← e1]; simp only [Category.assoc])
          obtain ⟨a', ha'⟩ := LevelBaseChange.of_pt ob S'.toMod s v v' (by rw [← f2, hv, ← e1]; simp only [Category.assoc])
          exact ⟨u', v', a, a', Φ', ha, ha', C⟩
      exact ⟨s, u, v, Φ, hu.symm, hv.symm, C⟩)
  refine ⟨σ ≫ pullback.snd S.f S'.f, by rw [Category.assoc, ← pullback.condition, reassoc_of% hσ], ?_⟩
  intro Ω _ _ _ s p p' u v x hr hu hv hx
  obtain ⟨z, z1, z2, z3⟩ := rel Ω s p p' u v x hr hu hv hx
  rw [← z2, fn Ω z (x ≫ σ) z3 (hR Ω x) (by rw [z1, Category.assoc, hσ, _root_.CategoryTheory.Category.comp_id])]
  simp only [Category.assoc]
end SG

end
end
end IwahoriModel
end
end
