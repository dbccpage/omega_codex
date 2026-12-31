import Gln.Reciprocity.RegularWeight.Statements.WeightChange.DegreeShifting
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.TranslationRepresentation
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.ScalarComposite
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup BlockMatrix₃ GlobalLiftingData BlockLocalCondition OPt)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor
namespace C
def GalStepE : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m l : ℕ) [Fact l.Prime] (E : Cf l)
  (D : GlobalLiftingData l E m) (R' : Rep m (Ol l)) (𝒯 : TorsionLocalCondition l (Fin m)) (C₀ : BlockLocalCondition l m) (J : LvJ L m) (S : Finset (Pl L)) (q s d N₁ dL : ℕ)
  (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (Γ : MvPolynomial (Option (Fin dL × Fin m)) ℤ) (ℓ : ℕ → ℕ)
  (θ' : IxS m S → OE E) (ε' : ℝ → ℝ) (Kf : ℕ → ℝ → ℕ → ℕ) (b : ℕ → ℕ)
  (Q : ℕ → TaylorWilesPrimes q) (Y : ∀ n, TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S))
  (𝔍 : ∀ n, Fin (s + 1) → Ideal (Y n).T₁) (Iw : Set (Pl L)) (Cw : ℕ → Set (Pl L)) (U : Ultrafilter ℕ) (δ₀ : ℝ)
  (Dn : ℕ → Set G) (ix : ∀ n, G → (Y n).PP) (ixc : ∀ n, G → ℕ → (Y n).PP) (iy : ∀ n, Fin dL × Fin m → (Y n).I)
  (g : ∀ n, MvPolynomial (Y n).I (OE E)),
  (∀ n, g n = aeval (fun o : Option (Fin dL × Fin m) => o.elim (ℓ n : MvPolynomial (Y n).I (OE E)) fun z => X (iy n z)) Γ) →
  D.Ok → ¬ D.pol → D.L = L → D.F = kp L → (∀ g ∈ Gal L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val) →
  TrT 𝒯 → LimitClosureCondition (bothBlocksCondition 𝒯) C₀ False D.F D.L (fun g => D.a g) →
  (∀ y : Pt D.R₀, y ∈ V D.R₀ D.J ↔ ∀ P : D.T, (l : Zb) ∈ P.1 → C₀ D.L P.1 fun g => (D.ρ (Sum.inl P) g).map y) →
  (U : Filter ℕ) ≤ atTop → Tendsto b atTop atTop →
  (∀ n, (Q n).Ok l n D.F D.L D.T ∧ TwOf (Y n) (Q n) Iw ∧ ChangeOfWeight.DegreeShiftingOneLevel W θ' D.T 𝒯 R' N₁ ε' Kf (Cw n) (b n) (Q n) (Y n) (g n) (𝔍 n) ∧
    ∀ i, l ^ n ∣ Ideal.absNorm ((Y n).w i).asIdeal - 1 ∧ IsFrob L ((Q n).P i) ((Q n).φ i) ∧
      δ₀ ≤ ‖(gen R' ((Q n).φ i)).val.charpoly.discr‖) →
  (∀ n, ∀ γ ∈ Dn n, (∃ i, γ = ((Q n).φ i)⁻¹ ∧ (∀ k : Fin m, k.val = 0 → ix n γ = X (Sum.inr (i, k))) ∧
    (∀ k : Fin m, ixc n γ (m - (k.val + 1)) = (-1) ^ (k.val + 1) * X (Sum.inr (i, k))) ∧ ixc n γ m = 1 ∧ ∀ j > m, ixc n γ j = 0) ∨
    ∃ (w : Pl L) (P : Ideal Zb) (a : Fin m → (Y n).I), w ∈ Cw n ∧ TameTaylorWilesSystems.Ov w P ∧ IsFrob L P γ⁻¹ ∧
    (∀ k, ((Y n).inj (a k)).1.1 = w ∧ ((Y n).inj (a k)).2 = k) ∧ (∀ k : Fin m, k.val = 0 → ix n γ = X (Sum.inl (a k))) ∧
    (∀ k : Fin m, ixc n γ (m - (k.val + 1)) =
      (-1) ^ (k.val + 1) * (Ideal.absNorm w.asIdeal : (Y n).PP) ^ ((k.val + 1) * k.val / 2) * X (Sum.inl (a k))) ∧
    ixc n γ m = 1 ∧ ∀ i > m, ixc n γ i = 0) →
  (∀ n, Nonempty (Y n).I) →
  ∀ (ε : ℝ) (K₀ : ℕ), 0 < ε → ε < 1 → ε ≤ ‖(l : Ql l)‖ ^ K₀ → ‖(l : Ql l)‖ ^ K₀ < δ₀ → 0 ≤ ε' ε →
  ∀ z : (∀ n, (Y n).PP) →+* Ql l, (∀ o : OE E, z (constantLevelPolyPiHom Y (MvPowerSeries.C o)) = o) →
    (∀ f, (∀ᶠ n in (U : Filter ℕ), f n = 0) → z f = 0) →
    (∀ a : ∀ n, (Y n).I, ∀ᶠ n in (U : Filter ℕ), ((Y n).inj (a n)).1.1 ∈ Cw n →
      ‖z (fun n => X (Sum.inl (a n))) - θ' ((Y n).inj (a n))‖ ≤ ε' ε) →
    (∀ v, ∀ᶠ n in (U : Filter ℕ), ‖z (fun n => X (Sum.inr v)) - θ' ((Y n).sph v)‖ ≤ ε' ε) →
    (∀ i, ‖z (constantLevelPolyPiHom Y (etaVariable E i))‖ ≤ ε' ε) → z (fun n => (Y n).up (g n)) ≠ 0 → ∀ i, TorPt Y U (fun n => 𝔍 n i) z →
      ∃ y : PolarisedDeformation.Pt D.R₀, ChangeOfWeight.GalPtY D U (fun _ : Fin 1 => 1) Q Dn ε (fun i _ => z (constantLevelPolyPiHom Y (etaVariable E i)))
        (fun γ => z fun n => ix n (γ n)) (fun γ i => z fun n => ixc n (γ n) i) y
end C
end NormFunctor
end
end
section

open NormFunctor (GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi fixedVectors₂ hkG diamondElementPi piQ permElementPi HyperspecialFactorData TaylorWilesLocalData₂ WQ ratioNormIdeal diamondEliminationIdeal)
open Classicality NormFunctor.DoubleCosetFunctionSum CategoryTheory
open scoped Classical

noncomputable section
namespace NormFunctor.NormSubfunctorInclusion
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z]
  [MulAction Γ Z] {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}
  {O : Type} [CommRing O] [Algebra O A] {h : ℕ} {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}
  {ℰ : PrimeToPFunctor A Γ U (𝒬.R J)}

def EliminationQuotient (hE : IsElim 𝒞 ℰ (l ^ ·) (𝒬.δ J) (𝒬.P J η c)) : PrimeToPFunctor A Γ U (𝒬.R J) where
  s := ℰ.s
  I := ℰ.I
  κ := ℰ.κ
  lim := ℰ.lim
  F n := 𝒞.F n ⋙ idealQuotientRepFunctor (diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n))
  add n := hE.F n ▸ ℰ.add n
  smul n := hE.F n ▸ ℰ.smul n
  exact n := hE.F n ▸ ℰ.exact n

theorem isElim_eliminationQuotient (hE : IsElim 𝒞 ℰ (l ^ ·) (𝒬.δ J) (𝒬.P J η c)) : IsElim 𝒞 (EliminationQuotient hE) (l ^ ·) (𝒬.δ J) (𝒬.P J η c) :=
  ⟨hE.s, hE.I, hE.κ, fun _ => rfl, hE.ct⟩

section gen
variable {A' R' Γ' ι' W' : Type} [CommRing A'] [CommRing R'] [Group Γ'] [Group W'] [Fintype W'] [MulAction W' ι']
  [MulSemiringAction W' R'] {a' : A' →+* R'} {M' : ℕ} {δ' : ι' → R'ˣ} (L : IwahoriLevelFunctor A' R' Γ' ι' W' a' M' δ') (P' : ι' → R')
  (hN' : ratioNormIdeal M' δ' ≤ diamondEliminationIdeal δ' P')

theorem D_add : (L.D P' hN').Additive := by
  have := L.add
  refine ⟨fun {X Y f g} => Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => Subtype.ext ?_))⟩
  obtain ⟨v, hv⟩ := v
  induction v using Submodule.Quotient.induction_on with
  | H x =>
    show Submodule.Quotient.mk ((L.C.map (f + g)).hom x) =
      Submodule.Quotient.mk ((L.C.map f).hom x) + Submodule.Quotient.mk ((L.C.map g).hom x)
    rw [Functor.map_add]; rfl
end gen

section
variable [Fact l.Prime] [SMulCommClass Γ ℋ Z] (hC : IsC 𝒬 J Γ Z 𝒞 e) (hg : HeckeValueSums.Good 𝒬 J)
  (hN : ∀ n, ratioNormIdeal (l ^ n) (𝒬.δ J n) ≤ diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n))
  (hW : ∀ n (w : NormFunctor.WQ q m) i, w • 𝒬.P J η c n i = 𝒬.P J η c n (w • i))

abbrev levelWithWeylOperators (n : ℕ) : IwahoriLevelFunctor A (𝒬.R J n) Γ (PlaceRankIndex q m) (NormFunctor.WQ q m) (𝒬.o J n) (l ^ n) (𝒬.δ J n) := WeylValueOnFunctions.lev hC n hg

def eliminationWeylOperator (hE : IsElim 𝒞 ℰ (l ^ ·) (𝒬.δ J) (𝒬.P J η c)) (n : ℕ) (σ : NormFunctor.WQ q m) (X : ModuleCat.{0} A) :
    (((EliminationQuotient hE).F n).obj X).V →+ (((EliminationQuotient hE).F n).obj X).V :=
  QuotientAddGroup.map _ _ ((levelWithWeylOperators hC hg n).s σ X) fun x hx => LevelReductionModuloInvariant.weyl_action_mem_elm (levelWithWeylOperators hC hg n) _ (hN n) (hW n) σ X x hx

theorem eliminationWeylOperator_mk (hE : IsElim 𝒞 ℰ (l ^ ·) (𝒬.δ J) (𝒬.P J η c)) (n : ℕ) (σ : NormFunctor.WQ q m) (X : ModuleCat.{0} A)
    (x : ((𝒞.F n).obj X).V) :
    eliminationWeylOperator hC hg hN hW hE n σ X (Submodule.Quotient.mk x) = Submodule.Quotient.mk ((levelWithWeylOperators hC hg n).s σ X x) := rfl

abbrev normFunctorAtLevel (n : ℕ) : ModuleCat.{0} A ⥤ Rep.{0} (𝒬.WeylInvariantLevelRing J n) Γ := (levelWithWeylOperators hC hg n).D (𝒬.P J η c n) (hN n)

def NormEx (n : ℕ) : Prop := ∀ (M N L : Type) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup L]
  [Module A L] (φ : M →ₗ[A] N) (ψ : N →ₗ[A] L), Finite N → (J ^ Λ.κ n • ⊤ : Submodule A N) = ⊥ → Function.Injective φ →
  Function.Surjective ψ → Function.Exact φ ψ → Function.Injective (fm (normFunctorAtLevel hC hg hN n) φ) ∧
    Function.Surjective (fm (normFunctorAtLevel hC hg hN n) ψ) ∧ Function.Exact (fm (normFunctorAtLevel hC hg hN n) φ) (fm (normFunctorAtLevel hC hg hN n) ψ)

def NormFunctorSystem (hex : ∀ n, NormEx hC hg hN n) : PrimeToPFunctor A Γ U (𝒬.WeylInvariantLevelRing J) where
  s n := (levelWithWeylOperators hC hg n).toInvariantRing
  I := J
  κ := Λ.κ
  lim := Λ.lim
  F n := normFunctorAtLevel hC hg hN n
  add n := D_add _ _ _
  smul n M _ _ x v := by
    apply Subtype.ext
    obtain ⟨v, hv⟩ := v
    induction v using Submodule.Quotient.induction_on with
    | H y =>
      have := 𝒞.smul n M x y
      rw [hC.s n] at this
      exact congrArg Submodule.Quotient.mk this
  exact n M N L _ _ _ _ _ _ φ ψ hN hJ := hex n M N L φ ψ hN hJ

def normInclusionElimination (hE : IsElim 𝒞 ℰ (l ^ ·) (𝒬.δ J) (𝒬.P J η c)) (hex : ∀ n, NormEx hC hg hN n) (n : ℕ) (X : ModuleCat.{0} A) :
    (((NormFunctorSystem hC hg hN hex).F n).obj X).V →+ (((EliminationQuotient hE).F n).obj X).V :=
  AddMonoidHom.mk' (fun v => v.1) fun _ _ => rfl

theorem isNorm (hE : IsElim 𝒞 ℰ (l ^ ·) (𝒬.δ J) (𝒬.P J η c)) (hex : ∀ n, NormEx hC hg hN n) :
    IsNorm (EliminationQuotient hE) (NormFunctorSystem hC hg hN hex) (eliminationWeylOperator hC hg hN hW hE) (normInclusionElimination hC hg hN hE hex) where
  hs n x := by
    show 𝒬.o J n x = ℰ.s n x
    rw [hE.s, hC.s n]
  I := by show J = ℰ.I; rw [hE.I, hC.I]
  κ := by show Λ.κ = ℰ.κ; rw [hE.κ, hC.κ]
  s_nat n w X Y f v := by
    induction v using Submodule.Quotient.induction_on with
    | H x => exact congrArg Submodule.Quotient.mk ((levelWithWeylOperators hC hg n).s_nat w f x)
  s_rho n w X γ v := by
    induction v using Submodule.Quotient.induction_on with
    | H x => exact congrArg Submodule.Quotient.mk ((levelWithWeylOperators hC hg n).s_rho w X γ x)
  s_smul n w X r v := by
    induction v using Submodule.Quotient.induction_on with
    | H x =>
      exact (Submodule.Quotient.eq _).2 (Submodule.smul_mono (hN n) le_rfl ((levelWithWeylOperators hC hg n).s_smul w X r x))
  s_one n X v := by
    induction v using Submodule.Quotient.induction_on with
    | H x => exact congrArg Submodule.Quotient.mk ((levelWithWeylOperators hC hg n).s_one X x)
  s_mul n w w' X v := by
    induction v using Submodule.Quotient.induction_on with
    | H x => exact (Submodule.Quotient.eq _).2 (Submodule.smul_mono (hN n) le_rfl ((levelWithWeylOperators hC hg n).s_mul w w' X x))
  inj n X := Subtype.val_injective
  rng n X v := by
    constructor
    · rintro ⟨⟨_, ⟨y, rfl⟩⟩, rfl⟩
      refine ⟨Submodule.Quotient.mk y, ?_⟩
      have := map_sum (Submodule.mkQ (diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V))
        (fun w => (levelWithWeylOperators hC hg n).s w X y) Finset.univ
      rw [← (levelWithWeylOperators hC hg n).nrm_apply] at this
      exact this.symm
    · rintro ⟨x, rfl⟩
      induction x using Submodule.Quotient.induction_on with
      | H y =>
        refine ⟨⟨Submodule.Quotient.mk ((levelWithWeylOperators hC hg n).nrm X y), ⟨y, rfl⟩⟩, ?_⟩
        have := map_sum (Submodule.mkQ (diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V))
          (fun w => (levelWithWeylOperators hC hg n).s w X y) Finset.univ
        exact (congrArg (Submodule.mkQ _) ((levelWithWeylOperators hC hg n).nrm_apply X y)).trans this
  nat n X Y f v := rfl
  rho n X γ v := rfl
  lin n X r v := rfl
end

end NormFunctor.NormSubfunctorInclusion

end
end
