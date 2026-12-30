import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Statement
import Gln.Functoriality.SmallRank.Statements.GaloisRepresentations.Polarisable

open scoped NumberField Polynomial Matrix Pointwise
open Polynomial NumberField IsDedekindDomain DworkFamily.St

noncomputable section
namespace RegularReciprocity.St

section Bst
variable {p : ℕ} [Fact p.Prime]
variable (p) in
abbrev SemistablePeriodRing : Type := Polynomial (Bcris p)
def IsLog (e : Fl p) (y : Acris p) : Prop :=
  ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ s : AinfDividedPowerEnvelope p,
    (N.factorial : AinfInvertP p) * s = algebraMap (Ainf p) _
      (∑ n ∈ Finset.range N, (-1) ^ n * ((N.factorial / (n + 1) : ℕ) : Ainf p) * (teichmullerAinf e - 1) ^ (n + 1)) ∧
    AdicCompletion.evalₐ (Ideal.span {(p : AinfDividedPowerEnvelope p)}) k y = Ideal.Quotient.mk _ s
def logTeichmuller (e : Fl p) : Acris p := Classical.epsilon (IsLog e)
variable (p) in
def pb : Fl p := Classical.epsilon fun x => x.untilt = p
def kummerCocycleTilt (g : Γ p) : Fl p := Classical.epsilon fun e => σF g (pb p) = e * pb p
def σS (g : Γ p) : SemistablePeriodRing p →ₐ[ℤ_[p]] SemistablePeriodRing p :=
  Polynomial.eval₂AlgHom ((IsScalarTower.toAlgHom ℤ_[p] (Bcris p) (SemistablePeriodRing p)).comp (σB g))
    (Polynomial.X + Polynomial.C (algebraMap (Acris p) _ (logTeichmuller (kummerCocycleTilt g)))) fun _ => Commute.all _ _
def IsSemistableRep {n : ℕ} (H : Subgroup (Γ p)) (ρ : LocalGaloisMatrixFunction p n) : Prop := IsContinuousRepOnOpenSubgroup H ρ ∧ Adm σS H ρ
end Bst

inductive Kind | pcr | pst | dR
def IsTotallyRealOrCM (F : Fld) [NumberField F] : Prop := IsTotallyReal F ∨ IsCMField F
def IsComplexConjugationElement (c : AbsGaloisRat) : Prop := ∃ φ : Qb →+* ℂ, ∀ z, φ (c z) = star (φ z)
variable {p n : ℕ} [Fact p.Prime]
def Stab (F : Fld) (ρ : Rep p n) (V : Submodule (Ql p) (Fin n → Ql p)) : Prop :=
  ∀ g ∈ Gal F, ∀ v ∈ V, (ρ g).val *ᵥ v ∈ V
def Irr (F : Fld) (ρ : Rep p n) : Prop := ∀ V, Stab F ρ V → V = ⊥ ∨ V = ⊤
def IrrInf (F : Fld) (ρ : Rep p n) : Prop := ∀ V : Submodule (Ql p) (Fin n → Ql p),
  (∀ g ∈ Gal F, eps p g = 1 → ∀ v ∈ V, (ρ g).val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤
def IsSemisimpleOver (F : Fld) (ρ : Rep p n) : Prop := ∀ V, Stab F ρ V → ∃ W, Stab F ρ W ∧ IsCompl V W
def UnrAt (F : Fld) (P : Ideal Zb) (ρ : Rep p n) : Prop := ∀ g ∈ Ine P ⊓ Gal F, ρ g = 1
def IsUnramifiedAlmostEverywhere (F : Fld) (ρ : Rep p n) : Prop := ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → UnrAt F P ρ
def LocAt (k : Kind) (F : Fld) (P : Ideal Zb) (ρ : Rep p n) : Prop :=
  match k with
  | .pcr => ∃ F' : Fld, F ≤ F' ∧ FiniteDimensional ℚ F' ∧ ∀ j, Ind j P → IsCrystallineRep (localGaloisSubgroup j F' P) (pullbackToLocalGalois j ρ)
  | .pst => ∃ F' : Fld, F ≤ F' ∧ FiniteDimensional ℚ F' ∧ ∀ j, Ind j P → IsSemistableRep (localGaloisSubgroup j F' P) (pullbackToLocalGalois j ρ)
  | .dR => True
structure RegGeom (k : Kind) (F : Fld) (μ : (Qb →+* Ql p) → Multiset ℤ) (ρ : Rep p n) : Prop where
  rep : IsRep F ρ
  unr : IsUnramifiedAlmostEverywhere F ρ
  loc : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → LocAt k F P ρ ∧
    ∀ j, Ind j P → IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) ∧ HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) 1 (μ j)
  reg : ∀ j, (μ j).Nodup ∧ (μ j).card = n
def PolAny (F : Fld) (ρ : Rep p n) : Prop := ∃ χ : AbsGaloisRat → Ql p, ∀ c, IsComplexConjugationElement c → (∀ g ∈ Gal F, χ (c * g * c) = χ g) ∧ ∃ X : GL (Fin n) (Ql p),
  ∀ g ∈ Gal F, (ρ g).valᵀ * X.val * (ρ (c * g * c)).val = χ g • X.val
def Pol (F : Fld) (ρ : Rep p n) : Prop := ∃ χ : AbsGaloisRat → Ql p, ∀ c, IsComplexConjugationElement c → ∃ X : GL (Fin n) (Ql p), X.valᵀ = X.val ∧
  ∀ g ∈ Gal F, (ρ g).valᵀ * X.val * (ρ (c * g * c)).val = χ g • X.val
def Iso (F : Fld) (ρ ρ' : Rep p n) : Prop := ∃ X : GL (Fin n) (Ql p), ∀ g ∈ Gal F, ρ' g = X * ρ g * X⁻¹

section match_
variable {F : Fld} [NumberField F]
def heckePoly (k : ℤ) (v : RamanujanSelberg.Pl F) (a : Multiset ℂ) : ℂ[X] :=
  (a.map fun z => X - C ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ k * z)).prod
def MatchAt (ι : Ql p ≃+* ℂ) (e : ℤ) (ρ : Rep p n) (P : Ideal Zb) (v : RamanujanSelberg.Pl F) (a : Multiset ℂ) : Prop :=
  ∀ f, IsFrob F P f → (ρ f⁻¹).val.charpoly = (heckePoly ((n : ℤ) - 1 - e) v a).map ι.symm.toRingHom
def AttachedAlmostEverywhere (ι : Ql p ≃+* ℂ) (φ : RamanujanSelberg.G F n → ℂ) (e : ℤ) (ρ : Rep p n) : Prop :=
  ∃ B : Finset ℕ, ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl F), P.IsMaximal → Off B P → v.asIdeal = P.under (𝓞 F) →
    ∃ a, RamanujanSelberg.Sat v φ a ∧ MatchAt ι e ρ P v a
def AttachedWhereFormUnramified (ι : Ql p ≃+* ℂ) (φ : RamanujanSelberg.G F n → ℂ) (e : ℤ) (ρ : Rep p n) : Prop :=
  ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl F) (a : Multiset ℂ), P.IsMaximal → (p : Zb) ∉ P → v.asIdeal = P.under (𝓞 F) →
    RamanujanSelberg.Sat v φ a → UnrAt F P ρ ∧ MatchAt ι e ρ P v a
def AttachedAtConjUnramified (ι : Ql p ≃+* ℂ) (φ : RamanujanSelberg.G F n → ℂ) (e : ℤ) (ρ : Rep p n) : Prop :=
  ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl F) (a : Multiset ℂ), P.IsMaximal → (p : Zb) ∉ P → v.asIdeal = P.under (𝓞 F) →
    RamanujanSelberg.Sat v φ a → (∀ c, IsComplexConjugationElement c → ∀ v' : RamanujanSelberg.Pl F, v'.asIdeal = (c • P).under (𝓞 F) → ∃ a', RamanujanSelberg.Sat v' φ a') →
    UnrAt F P ρ ∧ MatchAt ι e ρ P v a
def AttachedWhereRepUnramified (ι : Ql p ≃+* ℂ) (φ : RamanujanSelberg.G F n → ℂ) (e : ℤ) (ρ : Rep p n) : Prop :=
  ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl F), P.IsMaximal → (p : Zb) ∉ P → v.asIdeal = P.under (𝓞 F) → UnrAt F P ρ →
    ∃ a, RamanujanSelberg.Sat v φ a ∧ MatchAt ι e ρ P v a
def Wt (ι : Ql p ≃+* ℂ) (φ : RamanujanSelberg.G F n → ℂ) (e : ℤ) (μ : (Qb →+* Ql p) → Multiset ℤ) : Prop :=
  ∀ j : Qb →+* Ql p, RamanujanSelberg.HasInfinitesimalCharacter (ι.toRingHom.comp (j.comp (algebraMap F Qb))) φ
    ((μ j).map fun m : ℤ => ((n : ℂ) - 1 - e) / 2 - m)
def HasSatakeAlmostEverywhere (φ : RamanujanSelberg.G F n → ℂ) : Prop := ∀ᶠ v in Filter.cofinite, ∃ a, RamanujanSelberg.Sat v φ a
def IsPotentiallySpherical (q : ℕ) (φ : RamanujanSelberg.G F n → ℂ) : Prop := ∃ (L : Fld) (_ : NumberField L) (S : RamanujanSelberg.RealIsobaricSum L), IsCMField L ∧ F ≤ L ∧
  S.Unitary ∧ S.rank = n ∧
  (∃ B : Finset ℕ, ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl F) (w : RamanujanSelberg.Pl L) (f : ℕ), P.IsMaximal → Off B P →
    v.asIdeal = P.under (𝓞 F) → w.asIdeal = P.under (𝓞 L) → qN L P = qN F P ^ f →
    ∃ a, RamanujanSelberg.Sat v φ a ∧ S.HasIsobaricSatakeParameters w (a.map (· ^ f))) ∧
  ∀ w : RamanujanSelberg.Pl L, (q : 𝓞 L) ∈ w.asIdeal → ∃ a, S.HasIsobaricSatakeParameters w a
variable (F) in
def Aut (ι : Ql p ≃+* ℂ) (μ : (Qb →+* Ql p) → Multiset ℤ) (ρ : Rep p n) : Prop :=
  ∃ (φ : RamanujanSelberg.G F n → ℂ) (e : ℤ), RamanujanSelberg.IsCuspForm φ ∧ Wt ι φ e μ ∧ AttachedAlmostEverywhere ι φ e ρ
variable (F) in
def AutLev (ι : Ql p ≃+* ℂ) (μ : (Qb →+* Ql p) → Multiset ℤ) (ρ : Rep p n) : Prop :=
  ∃ (φ : RamanujanSelberg.G F n → ℂ) (e : ℤ), RamanujanSelberg.IsCuspForm φ ∧ Wt ι φ e μ ∧ AttachedWhereRepUnramified ι φ e ρ
end match_

def FontaineMazurLanglandsOn (k : Kind) (B : ∀ (F : Fld) [NumberField F], Prop)
    (C : ∀ (p n : ℕ) [Fact p.Prime], Fld → Rep p n → Prop) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (μ : (Qb →+* Ql p) → Multiset ℤ) (ρ : Rep p n),
    B F → 0 < n → RegGeom k F μ ρ → C p n F ρ → Aut F ι μ ρ
def FontaineMazurCyclotomicIrred (k : Kind) : Prop := FontaineMazurLanglandsOn k (fun F _ => IsTotallyRealOrCM F) fun _ _ _ F ρ => IrrInf F ρ ∧ Pol F ρ
def FontaineMazurOddRank (k : Kind) : Prop := FontaineMazurLanglandsOn k (fun F _ => IsTotallyRealOrCM F) fun _ n _ F ρ => Odd n ∧ Irr F ρ ∧ PolAny F ρ
def FontaineMazurRankTwo (k : Kind) : Prop := FontaineMazurLanglandsOn k (fun F _ => IsTotallyRealOrCM F) fun _ n _ F ρ => n = 2 ∧ Irr F ρ ∧ Pol F ρ
def FontaineMazurPolarised (k : Kind) : Prop := FontaineMazurLanglandsOn k (fun F _ => IsTotallyRealOrCM F) fun _ _ _ F ρ => Irr F ρ ∧ Pol F ρ
def FontaineMazurCyclotomicPotCrystalline : Prop := FontaineMazurCyclotomicIrred .pcr
def FontaineMazurOddRankPotCrystalline : Prop := FontaineMazurOddRank .pcr
def FontaineMazurRankTwoPotCrystalline : Prop := FontaineMazurRankTwo .pcr
def L1 : Prop := FontaineMazurCyclotomicPotCrystalline ∧ FontaineMazurOddRankPotCrystalline ∧ FontaineMazurRankTwoPotCrystalline
def FontaineMazurPotSemistableCases : Prop := FontaineMazurCyclotomicIrred .pst ∧ FontaineMazurOddRank .pst ∧ FontaineMazurRankTwo .pst
def FontaineMazurDeRhamCases : Prop := FontaineMazurCyclotomicIrred .dR ∧ FontaineMazurOddRank .dR ∧ FontaineMazurRankTwo .dR
def FontaineMazurIrreducible (k : Kind) : Prop := FontaineMazurLanglandsOn k (fun F _ => IsTotallyRealOrCM F) fun _ _ _ F ρ => Irr F ρ
def IsPureWeight (ι : Ql p ≃+* ℂ) (μ : (Qb →+* Ql p) → Multiset ℤ) : Prop :=
  ∃ w : ℤ, ∀ j j' : Qb →+* Ql p, (∀ x, ι (j' x) = star (ι (j x))) → μ j' = (μ j).map (w - ·)
def RealCyc (p : ℕ) [Fact p.Prime] (F : Fld) : Prop := ∀ c, IsComplexConjugationElement c → ∃ h : AbsGaloisRat, eps p h = 1 ∧ ∀ x ∈ F, h x = c x
def SymMon (F : Fld) (ρ : Rep p n) : Prop := ∀ c, IsComplexConjugationElement c → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P →
  ∃ L : Fld, F ≤ L ∧ FiniteDimensional ℚ L ∧ ∃ X : GL (Fin n) (Ql p), ∀ g ∈ Ine P ⊓ Gal L, ρ (c * g * c) = X * ρ g * X⁻¹
def FontaineMazurPureWeights (k : Kind) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (μ : (Qb →+* Ql p) → Multiset ℤ) (ρ : Rep p n),
    IsTotallyRealOrCM F → 0 < n → RegGeom k F μ ρ → IrrInf F ρ → IsPureWeight ι μ → RealCyc p F → Aut F ι μ ρ
def FontaineMazurSymmetricMonodromy : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (μ : (Qb →+* Ql p) → Multiset ℤ) (ρ : Rep p n),
    IsTotallyRealOrCM F → 0 < n → RegGeom .pcr F μ ρ → IrrInf F ρ → IsPureWeight ι μ → SymMon F ρ → Aut F ι μ ρ
def FontaineMazurExactUnramified (k : Kind) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (μ : (Qb →+* Ql p) → Multiset ℤ) (ρ : Rep p n),
    IsTotallyRealOrCM F → 0 < n → RegGeom k F μ ρ → Irr F ρ → AutLev F ι μ ρ
def ForAllRegularAlgebraic (Q : ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F], (Ql p ≃+* ℂ) → RamanujanSelberg.Form F → ℤ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (f : RamanujanSelberg.Form F) (e : ℤ),
    IsTotallyRealOrCM F → UnitaryTraceFormula.RegAlgTw f e → HasSatakeAlmostEverywhere f.φ → Q p F ι f e
def GaloisRepresentationExists : Prop := ForAllRegularAlgebraic fun p _ F _ ι f e => ∃ ρ : Rep p f.n, IsRep F ρ ∧ IsSemisimpleOver F ρ ∧ AttachedWhereFormUnramified ι f.φ e ρ
def GaloisRepExistsConjUnramified : Prop := ForAllRegularAlgebraic fun p _ F _ ι f e => ∃ ρ : Rep p f.n, IsRep F ρ ∧ IsSemisimpleOver F ρ ∧ AttachedAtConjUnramified ι f.φ e ρ
def GaloisRepExistsAlmostEverywhere : Prop := ForAllRegularAlgebraic fun p _ F _ ι f e => ∃ ρ : Rep p f.n, IsRep F ρ ∧ IsSemisimpleOver F ρ ∧ IsUnramifiedAlmostEverywhere F ρ ∧ AttachedAlmostEverywhere ι f.φ e ρ
def GaloisRepresentationIrreducible : Prop := ForAllRegularAlgebraic fun p _ F _ ι f e => ∀ ρ : Rep p f.n, IsRep F ρ → IsSemisimpleOver F ρ → AttachedAlmostEverywhere ι f.φ e ρ → Irr F ρ
def GaloisRepresentationGeometric (k : Kind) : Prop := ForAllRegularAlgebraic fun p _ F _ ι f e => ∀ ρ : Rep p f.n, IsRep F ρ → IsSemisimpleOver F ρ → AttachedAlmostEverywhere ι f.φ e ρ →
  ∃ μ, RegGeom k F μ ρ ∧ Wt ι f.φ e μ
def GaloisRepresentationCrystalline : Prop := ForAllRegularAlgebraic fun p _ F _ ι f e => (∀ v : RamanujanSelberg.Pl F, (p : 𝓞 F) ∈ v.asIdeal → ∃ a, RamanujanSelberg.Sat v f.φ a) →
  ∀ ρ : Rep p f.n, IsRep F ρ → IsSemisimpleOver F ρ → AttachedAlmostEverywhere ι f.φ e ρ →
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ j, Ind j P → IsCrystallineRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ)
def GaloisRepresentationUnique : Prop := ∀ (p n : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (φ : RamanujanSelberg.G F n → ℂ) (e : ℤ)
  (ρ ρ' : Rep p n), RamanujanSelberg.IsCuspForm φ → IsRep F ρ → IsRep F ρ' → IsSemisimpleOver F ρ → IsSemisimpleOver F ρ' → AttachedAlmostEverywhere ι φ e ρ → AttachedAlmostEverywhere ι φ e ρ' → Iso F ρ ρ'
def StrongMultiplicityOneForAttached : Prop := ∀ (p n : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (φ φ' : RamanujanSelberg.G F n → ℂ)
  (e e' : ℤ) (ρ : Rep p n), 0 < n → RamanujanSelberg.IsCuspForm φ → RamanujanSelberg.IsCuspForm φ' → AttachedAlmostEverywhere ι φ e ρ → AttachedAlmostEverywhere ι φ' e' ρ →
  e = e' ∧ (∀ v a a', RamanujanSelberg.Sat v φ a → RamanujanSelberg.Sat v φ' a' → a = a') ∧ ∀ τ l l', RamanujanSelberg.HasInfinitesimalCharacter τ φ l → RamanujanSelberg.HasInfinitesimalCharacter τ φ' l' → l = l'
def RegularGlobalReciprocity (k : Kind) : Prop := FontaineMazurIrreducible k ∧ ForAllRegularAlgebraic fun p _ F _ ι f e =>
  ∃ ρ : Rep p f.n, IsRep F ρ ∧ Irr F ρ ∧ IsUnramifiedAlmostEverywhere F ρ ∧ AttachedAlmostEverywhere ι f.φ e ρ
def ReciprocityAtAllUnramified (k : Kind) : Prop := FontaineMazurIrreducible k ∧ ForAllRegularAlgebraic fun p _ F _ ι f e =>
  ∃ ρ : Rep p f.n, IsRep F ρ ∧ Irr F ρ ∧ AttachedWhereFormUnramified ι f.φ e ρ
def ReciprocityBijection (k : Kind) : Prop := FontaineMazurIrreducible k ∧ (ForAllRegularAlgebraic fun p _ F _ ι f e =>
  ∃ (ρ : Rep p f.n) (μ : (Qb →+* Ql p) → Multiset ℤ), RegGeom k F μ ρ ∧ Irr F ρ ∧ Wt ι f.φ e μ ∧ AttachedAlmostEverywhere ι f.φ e ρ) ∧
  GaloisRepresentationUnique ∧ StrongMultiplicityOneForAttached
def AutomorphyPotCrystalline : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (μ : (Qb →+* Ql p) → Multiset ℤ) (ρ : Rep p n),
    IsTotallyRealOrCM F → 0 < n → RegGeom .pcr F μ ρ → Irr F ρ →
    ∃ (φ : RamanujanSelberg.G F n → ℂ) (e : ℤ), RamanujanSelberg.IsCuspForm φ ∧ Wt ι φ e μ ∧ AttachedAlmostEverywhere ι φ e ρ ∧ IsPotentiallySpherical p φ
def PotCrystallineBijection : Prop := AutomorphyPotCrystalline ∧ (ForAllRegularAlgebraic fun p _ F _ ι f e => IsPotentiallySpherical p f.φ →
  ∃ (ρ : Rep p f.n) (μ : (Qb →+* Ql p) → Multiset ℤ), RegGeom .pcr F μ ρ ∧ Irr F ρ ∧ Wt ι f.φ e μ ∧ AttachedAlmostEverywhere ι f.φ e ρ) ∧
  GaloisRepresentationUnique ∧ StrongMultiplicityOneForAttached
def PureHodgeTateWeights (k : Kind) : Prop := ∀ (p n : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ)
  (μ : (Qb →+* Ql p) → Multiset ℤ) (ρ : Rep p n), IsTotallyRealOrCM F → 0 < n → RegGeom k F μ ρ → Irr F ρ →
  ∃ w : ℤ, ∀ j j' : Qb →+* Ql p, (∀ x : F, ι (j' (x : Qb)) = star (ι (j (x : Qb)))) → μ j' = (μ j).map (w - ·)
def OddAuto (k : Kind) : Prop := ∀ (p n : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  (μ : (Qb →+* Ql p) → Multiset ℤ) (ρ : Rep p n), IsTotallyRealOrCM F → RegGeom k F μ ρ → Irr F ρ → PolAny F ρ → Pol F ρ

end RegularReciprocity.St
