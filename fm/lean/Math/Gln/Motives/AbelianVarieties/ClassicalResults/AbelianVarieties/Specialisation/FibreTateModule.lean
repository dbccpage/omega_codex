import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.SchemeStatements
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Specialisation.Localisation
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.Specialisation
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.CotangentSpace
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.LieAlgebra

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂.Desc
open CategoryTheory AlgebraicGeometry MonObj Matrix Filter Topology
open MainClauses.AbelianCuspForms (Coord AbelianScheme IsBaseChange specAlongRingHom specAlong GaloisGroup)
open MainClauses.AbelianCuspForms.PointSpecialisation (pointsAlong specHom)
open VersalFamily (sp AV)

theorem sp_comp {R S U : Type} [CommRing R] [CommRing S] [CommRing U] (f : R →+* S) (h : S →+* U) : sp h ≫ sp f = sp (h.comp f) :=
  (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom h)).symm

theorem specMap_ringHom_id₁₀ {R : Type} [CommRing R] : sp (RingHom.id R) = 𝟙 _ := Spec.map_id _

theorem lieTr_unique {K k : Type} [Field K] [Field k] {B : AV K} {τ : K →+* k} {φ : B.X ⟶ B.X} (hφ : IsMonHom φ) {g : ℕ}
    (hg : SmoothOfRelativeDimension g B.X.hom) {t t' : k} (h : LieTr B τ φ t) (h' : LieTr B τ φ t') : t = t' := by
  obtain ⟨𝔇⟩ := MainClauses.AbelianCuspForms.lie_free K B.X g hg
  obtain ⟨d, hd, -⟩ := (MainClauses.AbelianCuspForms.lie_add K B.X _ 𝔇).2 φ hφ
  obtain ⟨D, rfl⟩ := toLin'.surjective d
  exact (h g 𝔇 D hd).symm.trans (h' g 𝔇 D hd)

variable {K S : Type} [Field K] [CommRing S] (𝒴 : AbelianScheme S) (ψ : S →+* AlgebraicClosure K) {n : ℕ}
  (C : Coord 2 n (specAlongRingHom ψ ⟶ 𝒴.X))

theorem exists_galois (K₁ : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K K₁] (hψ : ∀ x, ψ x ∈ K₁) {N : ℕ}
    (β : Matrix (Fin n) (Fin N) ℚ_[2]) (β' : Matrix (Fin N) (Fin n) ℚ_[2]) (h : β * β' = 1) (h' : β' * β = 1) :
    ∃ ρ : K₁.fixingSubgroup →ₜ* GL (Fin N) ℚ_[2], ∀ δ x, (C.p (.ofAdd ((β * (ρ δ).val * β') *ᵥ x))).left =
      sp (δ.1 : AlgebraicClosure K →+* AlgebraicClosure K) ≫ (C.p (.ofAdd x)).left := by
  let act (δ : K₁.fixingSubgroup) := pointsAlong 𝒴.X ψ (δ.1 : AlgebraicClosure K →+* AlgebraicClosure K) ψ
    (RingHom.ext fun x => δ.2 ⟨_, hψ x⟩)
  have ha (δ y) : (act δ y).left = sp (δ.1 : AlgebraicClosure K →+* AlgebraicClosure K) ≫ y.left := rfl
  obtain ⟨ρ, hρ⟩ := exists_rep C act (fun y => Over.OverMorphism.ext (by
      rw [ha]
      exact (congrArg (· ≫ y.left) specMap_ringHom_id₁₀).trans (Category.id_comp _)))
    (fun σ τ y => Over.OverMorphism.ext (by
      rw [ha, ha, ha]
      exact (congrArg (· ≫ y.left) (sp_comp (τ.1 : AlgebraicClosure K →+* AlgebraicClosure K)
        (σ.1 : AlgebraicClosure K →+* AlgebraicClosure K)).symm).trans (Category.assoc _ _ _)))
    (fun y => by
      let ψ₁ : S →+* K₁ := ψ.codRestrict K₁ hψ
      obtain ⟨B, pr, hB, -⟩ := MainClauses.AbelianCuspForms.base_change.1 S K₁ ψ₁ 𝒴.X
      obtain ⟨y₁, hy⟩ := hB.exists_up (specAlongRingHom (algebraMap K₁ (AlgebraicClosure K))) y.left 
        ((Over.w y).trans (sp_comp ψ₁ (algebraMap K₁ (AlgebraicClosure K))).symm)
      have : LocallyOfFiniteType (sp (algebraMap K K₁)) :=
        (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 (RingHom.finiteType_algebraMap.2 inferInstance)
      let X : Over (Spec (.of K)) := .mk (B.X.hom ≫ sp (algebraMap K K₁))
      have : LocallyOfFiniteType X.hom := inferInstanceAs (LocallyOfFiniteType (B.X.hom ≫ sp (algebraMap K K₁)))
      let y₂ : specAlong (algebraMap K (AlgebraicClosure K)) ⟶ X := Over.homMk y₁.left
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sp (algebraMap K K₁)) (Over.w y₁)).trans (sp_comp _ _)))
      filter_upwards [(continuous_subtype_val.tendsto (1 : K₁.fixingSubgroup)).eventually (MainClauses.AbelianCuspForms.TateLatticeCoordinates.stabiliser_nhds X y₂)] with δ hδ
      have e : sp (δ.1 : AlgebraicClosure K →+* AlgebraicClosure K) ≫ y₁.left = y₁.left :=
        congrArg (fun z : specAlong (algebraMap K (AlgebraicClosure K)) ⟶ X => z.left) hδ
      refine Over.OverMorphism.ext ?_
      rw [ha, ← hy]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pr) e)) β β' h h'
  exact ⟨ρ, fun δ x => congrArg (fun z : specAlongRingHom ψ ⟶ 𝒴.X => z.left) (hρ δ x)⟩

theorem exists_fibre (K' : IntermediateField K (AlgebraicClosure K)) (hψ : ∀ x, ψ x ∈ K') (iso : AlgebraicClosure K ≃ₐ[K'] AlgebraicClosure K') :
    ∃ (B : AV K') (pr : B.X.left ⟶ 𝒴.X.left) (S' : Coord 2 n B.BarPt), IsBaseChange (ψ.codRestrict K' hψ) 𝒴.X B.X pr ∧
      ∀ x, (S'.p x).left ≫ pr = sp (iso : AlgebraicClosure K →+* AlgebraicClosure K') ≫ (C.p x).left := by
  let ψ' : S →+* K' := ψ.codRestrict K' hψ
  obtain ⟨B, pr, hB, -⟩ := MainClauses.AbelianCuspForms.base_change.1 S K' ψ' 𝒴.X
  obtain ⟨e, he⟩ := (MainClauses.AbelianCuspForms.base_hom _ _ ψ' _ _ _ _ pr pr hB hB).1 _ (algebraMap K' (AlgebraicClosure K'))
  let a := pointsAlong 𝒴.X ψ (iso : AlgebraicClosure K →+* AlgebraicClosure K') ((algebraMap K' _).comp ψ')
    (RingHom.ext fun x => iso.commutes (ψ' x))
  let b := pointsAlong 𝒴.X ((algebraMap K' _).comp ψ') (iso.symm : AlgebraicClosure K' →+* AlgebraicClosure K) ψ
    (RingHom.ext fun x => iso.symm.commutes (ψ' x))
  have ab (y) : a (b y) = y := Over.OverMorphism.ext (by
    change sp _ ≫ sp _ ≫ y.left = y.left
    rw [← Category.assoc, sp_comp, show (iso : AlgebraicClosure K →+* AlgebraicClosure K').comp
      (iso.symm : AlgebraicClosure K' →+* AlgebraicClosure K) = RingHom.id _ from RingHom.ext iso.apply_symm_apply, specMap_ringHom_id₁₀]
    exact Category.id_comp _)
  have ba (y) : b (a y) = y := Over.OverMorphism.ext (by
    change sp _ ≫ sp _ ≫ y.left = y.left
    rw [← Category.assoc, sp_comp, show (iso.symm : AlgebraicClosure K' →+* AlgebraicClosure K).comp
      (iso : AlgebraicClosure K →+* AlgebraicClosure K') = RingHom.id _ from RingHom.ext iso.symm_apply_apply, specMap_ringHom_id₁₀]
    exact Category.id_comp _)
  obtain ⟨S', hS⟩ := exists_comap C (b.comp e.toMonoidHom) ((Function.LeftInverse.injective ab).comp e.injective)
    fun x => ⟨e.symm (a (C.p x)), (congrArg b (e.apply_symm_apply _)).trans (ba _)⟩
  refine ⟨B, pr, S', hB, fun x => (he _).symm.trans ?_⟩
  exact congrArg (fun z : specAlongRingHom ((algebraMap K' (AlgebraicClosure K')).comp ψ') ⟶ 𝒴.X => z.left)
    ((ab _).symm.trans (congrArg a (hS x)))

end AbelianMotives.ClassicalResults₂.HalfTwist₂.Desc
