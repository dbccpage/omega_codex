import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PrincipalSeriesShape
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.CommonEigenfunctional
import Gln.Reciprocity.RegularWeight.PadicGroups.ProPIwahori.Invariants
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.SphericalEigenvalues
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.GoodPlaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.FreeModule
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.CosetRepresentatives
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LocalFactor
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.GeneralizedEigenvectorStatements
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements

def fI {l : ℕ} [Fact l.Prime] {m : ℕ} (E : Cf l) (F : Fld) (I : Type) {q : ℕ} (P : Fin q → Ideal Zb) (i : Fin q) :
    DefiniteSystemTruncation.THk E I q m :=
  DefiniteSystemTruncation.xiI (DefiniteSystemTruncation.residueCardinality F (P i)) i * DefiniteSystemTruncation.clearedEigenvalueDiscriminant (DefiniteSystemTruncation.residueCardinality F (P i)) i * ∏ k : Fin m, DefiniteSystemTruncation.uI (i, k)

namespace T
def LocNil : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ)
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'), HeckeModuleLevelHypotheses 𝒜 Q n → ∀ act : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m →ₐ[OE E] Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n),
  Real 𝒜 Q n act → ∀ x, Irr (Gal D.L) (gen (𝒜.A.r x)) →
  ∀ (χ : PlacesAwayFromTaylorWiles D Q ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) → Ql l), ∀ v ∈ ConstituentAtLevel 𝒜 Q n x,
  (∀ s, ∃ k : ℕ, (((act (MvPolynomial.X s)).baseChange (Ql l) - χ s • 1) ^ k) v = 0) →
  ∀ i : Fin q, MvPolynomial.aeval χ (fI (m := m) E D.F (PlacesAwayFromTaylorWiles D Q) Q.P i) = 0 →
  (act (fI (m := m) E D.F (PlacesAwayFromTaylorWiles D Q) Q.P i ^ m.factorial)).baseChange (Ql l) v = 0
def LocSemi : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ)
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'), HeckeModuleLevelHypotheses 𝒜 Q n → ∀ act : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m →ₐ[OE E] Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n),
  Real 𝒜 Q n act → ∀ x, Irr (Gal D.L) (gen (𝒜.A.r x)) →
  ∀ (χ : PlacesAwayFromTaylorWiles D Q ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) → Ql l), ∀ v ∈ ConstituentAtLevel 𝒜 Q n x,
  (∀ s, ∃ k : ℕ, (((act (MvPolynomial.X s)).baseChange (Ql l) - χ s • 1) ^ k) v = 0) →
  ∀ i : Fin q, MvPolynomial.aeval χ (fI (m := m) E D.F (PlacesAwayFromTaylorWiles D Q) Q.P i) ≠ 0 → ∀ k : Fin m,
  (act (MvPolynomial.X (Sum.inr (Sum.inl (i, k))))).baseChange (Ql l) v = χ (Sum.inr (Sum.inl (i, k))) • v ∧
  (act (MvPolynomial.X (Sum.inr (Sum.inr (i, k))))).baseChange (Ql l) v = χ (Sum.inr (Sum.inr (i, k))) • v
end T

section loc
variable {K : Fld} [NumberField K] {w : TameTaylorWilesSystems.Pl K} {m : ℕ}

def opL (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) w)) (M : ℕ) (ϖ u : (TameTaylorWilesSystems.Fv w)ˣ) : Fin m ⊕ Fin m → Module.End ℂ ρ.Y :=
  Sum.elim (fun k => ρ.π (NormFunctor.diagonalUnitAt u k))
    (fun k => TameTaylorWilesSystems.hkR ρ.π (NormFunctor.IwahoriPowerSubgroup w m M) (NormFunctor.IwahoriPowerSubgroup w m M) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m (k.val + 1))))

def JointGeneralisedEigenspace (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) w)) (M : ℕ) (ϖ u : (TameTaylorWilesSystems.Fv w)ˣ) (ψ : Fin m ⊕ Fin m → ℂ) : Submodule ℂ ρ.Y :=
  TameTaylorWilesSystems.Iso ρ.π (NormFunctor.IwahoriPowerSubgroup w m M) 1 ⊓ ⨅ s, (opL ρ M ϖ u s).maxGenEigenspace (ψ s)

def upL (ψ : Fin m ⊕ Fin m → ℂ) (s : Fin m) : ℂ :=
  if h : s.val = 0 then 1 else ψ (Sum.inr ⟨s.val - 1, by omega⟩)
end loc

def gv {I : Type} {q m : ℕ} (i : Fin q) : Fin m ⊕ Fin m → I ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) :=
  fun s => Sum.inr (Sum.elim (fun k => Sum.inl (i, k)) (fun k => Sum.inr (i, k)) s)

namespace T
def LocalOperatorsPreserveCommute : Prop := ∀ (K : Fld) [NumberField K] (w : TameTaylorWilesSystems.Pl K) (m : ℕ) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) w)) (M : ℕ)
  (ϖ u : (TameTaylorWilesSystems.Fv w)ˣ), ρ.Good → NormFunctor.TaylorWilesLocalData₂ M ϖ u →
  (∀ s, ∀ y ∈ TameTaylorWilesSystems.Iso ρ.π (NormFunctor.IwahoriPowerSubgroup w m M) 1, opL ρ M ϖ u s y ∈ TameTaylorWilesSystems.Iso ρ.π (NormFunctor.IwahoriPowerSubgroup w m M) 1) ∧
  ∀ s t, ∀ y ∈ TameTaylorWilesSystems.Iso ρ.π (NormFunctor.IwahoriPowerSubgroup w m M) 1, opL ρ M ϖ u s (opL ρ M ϖ u t y) = opL ρ M ϖ u t (opL ρ M ϖ u s y)
def LocalGenEigenspaceDimLeFactorial : Prop := ∀ (K : Fld) [NumberField K] (w : TameTaylorWilesSystems.Pl K) (m : ℕ) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) w)) (M : ℕ)
  (ϖ u : (TameTaylorWilesSystems.Fv w)ˣ), ρ.Good → NormFunctor.TaylorWilesLocalData₂ M ϖ u → ∀ ψ, Module.rank ℂ (JointGeneralisedEigenspace ρ M ϖ u ψ) ≤ m.factorial
def LocalRegularGenEigenspaceLine : Prop := ∀ (K : Fld) [NumberField K] (w : TameTaylorWilesSystems.Pl K) (m : ℕ) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) w)) (M : ℕ)
  (ϖ u : (TameTaylorWilesSystems.Fv w)ˣ), ρ.Good → NormFunctor.TaylorWilesLocalData₂ M ϖ u → ∀ ψ : Fin m ⊕ Fin m → ℂ, (∀ k, ψ (Sum.inr k) ≠ 0) →
  (∀ s s' : Fin m, s ≠ s' → (Ideal.absNorm w.asIdeal : ℂ) ^ s.val * ψ (Sum.inr s) * upL ψ s' -
    (Ideal.absNorm w.asIdeal : ℂ) ^ s'.val * ψ (Sum.inr s') * upL ψ s ≠ 0) →
  (∀ s s' : Fin m, s ≠ s' → (Ideal.absNorm w.asIdeal : ℂ) ^ (s.val + 1) * ψ (Sum.inr s) * upL ψ s' -
    (Ideal.absNorm w.asIdeal : ℂ) ^ s'.val * ψ (Sum.inr s') * upL ψ s ≠ 0) →
  ∀ y ∈ JointGeneralisedEigenspace ρ M ϖ u ψ, ∀ s, opL ρ M ϖ u s y = ψ s • y
def Red : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ)
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'), HeckeModuleLevelHypotheses 𝒜 Q n → ∀ act : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m →ₐ[OE E] Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n),
  Real 𝒜 Q n act → ∀ x, Irr (Gal D.L) (gen (𝒜.A.r x)) →
  ∀ (χ : PlacesAwayFromTaylorWiles D Q ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) → Ql l), ∀ v ∈ ConstituentAtLevel 𝒜 Q n x,
  (∀ s, ∃ k : ℕ, (((act (MvPolynomial.X s)).baseChange (Ql l) - χ s • 1) ^ k) v = 0) → ∀ i : Fin q,
  NormFunctor.TaylorWilesLocalData₂ (l ^ n) (pQ (D := D) Q i) (uQ (D := D) Q i) ∧
  Ideal.absNorm (taylorWilesPlace (D := D) Q i).asIdeal = DefiniteSystemTruncation.residueCardinality D.F (Q.P i) ∧
  ∃ ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) (taylorWilesPlace (D := D) Q i)), ρ.Good ∧
  ∃ (N : ℕ) (Φ : Fin N → (ρ.Y →ₛₗ[ι.symm.toRingHom] (Ql l ⊗[OE E] TaylorWilesIntegralForms 𝒜 Q n))) (y : Fin N → ρ.Y),
    (∀ j, y j ∈ JointGeneralisedEigenspace ρ (l ^ n) (pQ (D := D) Q i) (uQ (D := D) Q i) (fun s => ι (χ (gv (I := PlacesAwayFromTaylorWiles D Q) i s)))) ∧
    v = ∑ j, Φ j (y j) ∧
    ∀ j, ∀ y' ∈ TameTaylorWilesSystems.Iso ρ.π (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q i) m (l ^ n)) 1, ∀ s,
      Φ j (opL ρ (l ^ n) (pQ (D := D) Q i) (uQ (D := D) Q i) s y') =
        (act (MvPolynomial.X (gv (I := PlacesAwayFromTaylorWiles D Q) i s))).baseChange (Ql l) (Φ j y')
end T
end FramedDeformation.GeneralizedEigenvectorStatements
end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.GeLSt
open FramedDeformation.GeneralizedEigenvectorStatements FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements

namespace T
def UOperatorsCommute₂ : Prop := ∀ (K : Fld) [NumberField K] (w : TameTaylorWilesSystems.Pl K) (m : ℕ) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) w)) (M : ℕ)
  (ϖ u : (TameTaylorWilesSystems.Fv w)ˣ), NormFunctor.TaylorWilesLocalData₂ M ϖ u → ∀ j k : Fin m, ∀ y ∈ TameTaylorWilesSystems.Iso ρ.π (NormFunctor.IwahoriPowerSubgroup w m M) 1,
  opL ρ M ϖ u (Sum.inr j) (opL ρ M ϖ u (Sum.inr k) y) = opL ρ M ϖ u (Sum.inr k) (opL ρ M ϖ u (Sum.inr j) y)
def DiamondEigenspaceDim : Prop := ∀ (K : Fld) [NumberField K] (w : TameTaylorWilesSystems.Pl K) (m : ℕ) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) w)) (M : ℕ)
  (ϖ u : (TameTaylorWilesSystems.Fv w)ˣ), ρ.Good → NormFunctor.TaylorWilesLocalData₂ M ϖ u → ∀ φ : Fin m → ℂ,
  Module.rank ℂ ↥(TameTaylorWilesSystems.Iso ρ.π (NormFunctor.IwahoriPowerSubgroup w m M) 1 ⊓ ⨅ k, LinearMap.ker (ρ.π (NormFunctor.diagonalUnitAt u k) - φ k • 1) :
    Submodule ℂ ρ.Y) ≤ m.factorial
def UOperatorGenEigenspaceLine : Prop := ∀ (K : Fld) [NumberField K] (w : TameTaylorWilesSystems.Pl K) (m : ℕ) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) w)) (M : ℕ)
  (ϖ u : (TameTaylorWilesSystems.Fv w)ˣ), ρ.Good → NormFunctor.TaylorWilesLocalData₂ M ϖ u → ∀ ψ : Fin m ⊕ Fin m → ℂ, (∀ k, ψ (Sum.inr k) ≠ 0) →
  (∀ s s' : Fin m, s ≠ s' → (Ideal.absNorm w.asIdeal : ℂ) ^ s.val * ψ (Sum.inr s) * upL ψ s' -
    (Ideal.absNorm w.asIdeal : ℂ) ^ s'.val * ψ (Sum.inr s') * upL ψ s ≠ 0) →
  (∀ s s' : Fin m, s ≠ s' → (Ideal.absNorm w.asIdeal : ℂ) ^ (s.val + 1) * ψ (Sum.inr s) * upL ψ s' -
    (Ideal.absNorm w.asIdeal : ℂ) ^ s'.val * ψ (Sum.inr s') * upL ψ s ≠ 0) →
  Module.rank ℂ (JointGeneralisedEigenspace ρ M ϖ u ψ) ≤ 1
end T
end FramedDeformation.GeLSt
end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.GlLSt
open FramedDeformation.GeneralizedEigenvectorStatements

section loc
variable {K : Fld} [NumberField K] {w : TameTaylorWilesSystems.Pl K} {m : ℕ}
def IwahoriHeckeGenEigenspace (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) w)) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (χ : Fin m → TameTaylorWilesSystems.Fv w → ℂ) (φ : Fin m → ℂ) :
    Submodule ℂ ρ.Y :=
  TameTaylorWilesSystems.Iso ρ.π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.chB w (fun i => i.val) χ) ⊓
    ⨅ k : Fin m, (TameTaylorWilesSystems.hkR ρ.π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.chB w (fun i => i.val) χ)
      (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m (k.val + 1)))).maxGenEigenspace (φ k)
end loc

namespace T
def IwahoriReduction : Prop := ∀ (K : Fld) [NumberField K] (w : TameTaylorWilesSystems.Pl K) (m : ℕ) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) w)) (M : ℕ)
  (ϖ u : (TameTaylorWilesSystems.Fv w)ˣ), ρ.Good → NormFunctor.TaylorWilesLocalData₂ M ϖ u → ∀ ψ : Fin m ⊕ Fin m → ℂ,
  ∃ χ : Fin m → TameTaylorWilesSystems.Fv w → ℂ, (∀ j, TameTaylorWilesSystems.IsTameChar w (χ j)) ∧
    JointGeneralisedEigenspace ρ M ϖ u ψ ≤ IwahoriHeckeGenEigenspace ρ ϖ χ (fun k => ψ (Sum.inr k))
def JacInj : Prop := ∀ (K : Fld) [NumberField K] (w : TameTaylorWilesSystems.Pl K) (m : ℕ) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) w))
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (χ : Fin m → TameTaylorWilesSystems.Fv w → ℂ) (φ : Fin m → ℂ), ρ.Good → TameTaylorWilesSystems.Unif ϖ → (∀ j, TameTaylorWilesSystems.IsTameChar w (χ j)) →
  (∀ k, φ k ≠ 0) → IwahoriHeckeGenEigenspace ρ ϖ χ φ ⊓ SymplecticTransfer.LB.cv ρ.π (TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ w m) = ⊥
def JacMult : Prop := ∀ (K : Fld) [NumberField K] (w : TameTaylorWilesSystems.Pl K) (m : ℕ) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) w))
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (χ : Fin m → TameTaylorWilesSystems.Fv w → ℂ) (ψ : Fin m ⊕ Fin m → ℂ), ρ.Good → TameTaylorWilesSystems.Unif ϖ →
  (∀ j, TameTaylorWilesSystems.IsTameChar w (χ j)) → (∀ k, ψ (Sum.inr k) ≠ 0) →
  (∀ s s' : Fin m, s ≠ s' → (Ideal.absNorm w.asIdeal : ℂ) ^ s.val * ψ (Sum.inr s) * upL ψ s' -
    (Ideal.absNorm w.asIdeal : ℂ) ^ s'.val * ψ (Sum.inr s') * upL ψ s ≠ 0) →
  (∀ s s' : Fin m, s ≠ s' → (Ideal.absNorm w.asIdeal : ℂ) ^ (s.val + 1) * ψ (Sum.inr s) * upL ψ s' -
    (Ideal.absNorm w.asIdeal : ℂ) ^ s'.val * ψ (Sum.inr s') * upL ψ s ≠ 0) →
  Module.rank ℂ ↥((IwahoriHeckeGenEigenspace ρ ϖ χ (fun k => ψ (Sum.inr k))).map (SymplecticTransfer.LB.cv ρ.π (TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ w m)).mkQ) ≤ 1
end T
end FramedDeformation.GlLSt
end
end
section

open scoped Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.JacquetModuleStatements

section loc
variable {K : Type} [Field K] [NumberField K] {w : HeightOneSpectrum (𝓞 K)} {m : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V]

abbrev UnipotentJacquetModule (π : Representation ℂ (TameTaylorWilesSystems.Gv w m) V) : Type := V ⧸ SymplecticTransfer.LB.cv π (TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ w m)

def tq (π : Representation ℂ (TameTaylorWilesSystems.Gv w m) V) (d : Fin m → (TameTaylorWilesSystems.Fv w)ˣ) : Module.End ℂ (UnipotentJacquetModule π) :=
  (SymplecticTransfer.LB.cv π (TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ w m)).mapQ _ (π (TameTaylorWilesSystems.ParahoricBlocks.dgU d)) (fun _ hz => TameTaylorWilesSystems.ParahoricBlocks.localDiagonal_apply_mem_coinvariantKernel d hz)

def tk (π : Representation ℂ (TameTaylorWilesSystems.Gv w m) V) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (k : Fin m) : Module.End ℂ (UnipotentJacquetModule π) :=
  (SymplecticTransfer.LB.cv π (TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ w m)).mapQ _ (π (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m (k.val + 1))))
    (fun _ hz => TameTaylorWilesSystems.ParahoricBlocks.dia_apply_mem_cv ϖ _ hz)

def JacquetWeightSpace (π : Representation ℂ (TameTaylorWilesSystems.Gv w m) V) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (χ : Fin m → TameTaylorWilesSystems.Fv w → ℂ) (lam : Fin m → ℂ) :
    Submodule ℂ (UnipotentJacquetModule π) :=
  (⨅ (d : Fin m → (TameTaylorWilesSystems.Fv w)ˣ) (_ : ∀ i, Valued.v (d i : TameTaylorWilesSystems.Fv w) = 1),
      LinearMap.ker (tq π d - (∏ i, χ i (d i)) • 1)) ⊓
    ⨅ k : Fin m, (tk π ϖ k).maxGenEigenspace (lam k)

def lam (w : HeightOneSpectrum (𝓞 K)) (φ : Fin m → ℂ) (k : Fin m) : ℂ :=
  φ k * ((Ideal.absNorm w.asIdeal : ℂ) ^ ((k.val + 1) * (m - (k.val + 1))))⁻¹

def predValue (φ : Fin m → ℂ) (s : Fin m) : ℂ := if h : s.val = 0 then 1 else φ ⟨s.val - 1, by omega⟩
end loc

namespace T
def UOperatorJacquetImage : Prop := ∀ (K : Fld) [NumberField K] (w : TameTaylorWilesSystems.Pl K) (m : ℕ) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) w))
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (χ : Fin m → TameTaylorWilesSystems.Fv w → ℂ) (φ : Fin m → ℂ), TameTaylorWilesSystems.Unif ϖ → (∀ j, TameTaylorWilesSystems.IsTameChar w (χ j)) →
  (FramedDeformation.GlLSt.IwahoriHeckeGenEigenspace ρ ϖ χ φ).map (SymplecticTransfer.LB.cv ρ.π (TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ w m)).mkQ ≤ JacquetWeightSpace ρ.π ϖ χ (lam w φ)
def JacquetMultiplicityLeOne : Prop := ∀ (K : Fld) [NumberField K] (w : TameTaylorWilesSystems.Pl K) (m : ℕ) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) w))
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (χ : Fin m → TameTaylorWilesSystems.Fv w → ℂ) (φ : Fin m → ℂ), ρ.Good → TameTaylorWilesSystems.Unif ϖ →
  (∀ j, TameTaylorWilesSystems.IsTameChar w (χ j)) → (∀ k, φ k ≠ 0) →
  (∀ s s' : Fin m, s ≠ s' → (Ideal.absNorm w.asIdeal : ℂ) ^ s.val * φ s * predValue φ s' -
    (Ideal.absNorm w.asIdeal : ℂ) ^ s'.val * φ s' * predValue φ s ≠ 0) →
  Module.rank ℂ (JacquetWeightSpace ρ.π ϖ χ (lam w φ)) ≤ 1
end T
end FramedDeformation.JacquetModuleStatements
end
end
section

open scoped Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.JacquetTriangularityStatements

def LexGt {m : ℕ} (s' s : Equiv.Perm (Fin m)) : Prop := ∃ r, (∀ r', r < r' → s' r' = s r') ∧ s r < s' r

def ex {m : ℕ} (s : Equiv.Perm (Fin m)) (k : Fin m) : ℕ :=
  (Finset.univ.filter fun p : Fin m × Fin m => p.1 ≤ k ∧ k < p.2 ∧ s.symm p.1 < s.symm p.2).card

def permEigenvalue {m : ℕ} (ξ : Fin m → ℂ) (q : ℂ) (s : Equiv.Perm (Fin m)) (k : Fin m) : ℂ :=
  (∏ i ∈ Finset.univ.filter (· ≤ k), ξ (s.symm i)) * q ^ ex s k

namespace T
def UnipotentPermMatrixLemma : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : AdelicSymplecticBasics.Pl F) (m : ℕ) (s s' : Equiv.Perm (Fin m))
  (ϖ : (AdelicSymplecticBasics.Fv F v)ˣ) (N : Matrix (Fin m) (Fin m) (AdelicSymplecticBasics.Fv F v)) (b j : AutomorphicComparison.GLv (Fin m) v),
  ‖(ϖ : AdelicSymplecticBasics.Fv F v)‖ < 1 → (∀ a c, N a c = 0 ∨ ‖N a c‖ = 1) → (∀ a c, N a c ≠ 0 → a < c ∧ s.symm c < s.symm a) →
  N ≠ 0 → AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b → j ∈ AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v (AutomorphicTensorProduct.ParahoricSubgroups.m0 m) →
  (AutomorphicTensorProduct.ParahoricSubgroups.pw v s).val * (1 + (ϖ⁻¹ : AdelicSymplecticBasics.Fv F v) • N) = (b * AutomorphicTensorProduct.ParahoricSubgroups.pw v s' * j).val →
  ∃ r, (∀ r', r < r' → s' r' = s r') ∧ s r < s' r
def PermEigenvalueInjective : Prop := ∀ (m : ℕ) (ξ : Fin m → ℂ) (q : ℂ) (s s' : Equiv.Perm (Fin m)), q ≠ 0 → (∀ a, ξ a ≠ 0) →
  permEigenvalue ξ q s = permEigenvalue ξ q s' →
  (∀ i j : Fin m, i ≠ j → q ^ i.val * permEigenvalue ξ q s i * FramedDeformation.JacquetModuleStatements.predValue (permEigenvalue ξ q s) j -
    q ^ j.val * permEigenvalue ξ q s j * FramedDeformation.JacquetModuleStatements.predValue (permEigenvalue ξ q s) i ≠ 0) → s = s'
def HeckeOperatorTriangularity : Prop := ∀ (K : Fld) [NumberField K] (w : TameTaylorWilesSystems.Pl K) (m : ℕ) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) w))
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (χ : Fin m → TameTaylorWilesSystems.Fv w → ℂ) (ql : ρ.Y →ₗ[ℂ] ℂ) (c : AutomorphicComparison.GLv (Fin m) w → ℂ)
  (s : Equiv.Perm (Fin m)) (y : ρ.Y), ρ.Good → TameTaylorWilesSystems.Unif ϖ → (∀ j, TameTaylorWilesSystems.IsTameChar w (χ j)) → ql ≠ 0 →
  (∀ b, AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b → ∀ y, ql (ρ.π b y) = c b * ql y) →
  y ∈ TameTaylorWilesSystems.Iso ρ.π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.chB w (fun i => i.val) χ) →
  (∀ s', LexGt s' s → ql (ρ.π (AutomorphicTensorProduct.ParahoricSubgroups.pw w s') y) = 0) → ∀ k : Fin m,
  let U := TameTaylorWilesSystems.hkR ρ.π (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.chB w (fun i => i.val) χ) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m (k.val + 1)))
  (∀ s', LexGt s' s → ql (ρ.π (AutomorphicTensorProduct.ParahoricSubgroups.pw w s') (U y)) = 0) ∧
  ql (ρ.π (AutomorphicTensorProduct.ParahoricSubgroups.pw w s) (U y)) = permEigenvalue (fun a => c (TameTaylorWilesSystems.diagonalPowerOnSet ϖ {a})) (Ideal.absNorm w.asIdeal : ℂ) s k *
    ql (ρ.π (AutomorphicTensorProduct.ParahoricSubgroups.pw w s) y)
end T
end FramedDeformation.JacquetTriangularityStatements
end
end
section

open scoped Classical NumberField
open IsDedekindDomain Matrix
open AutomorphicComparison (Rp GLv)

noncomputable section
namespace FramedDeformation.UpperTriangularConjugation
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}

theorem upperTriangular_mul {b b' : GLv (Fin n) v} (hb : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b) (hb' : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b') : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ (b * b') := fun a c e => by
  rw [Units.val_mul, mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases h : l < a
  · rw [hb a l h, zero_mul]
  · rw [hb' l c (by omega), mul_zero]

theorem conj_apply (s : Equiv.Perm (Fin n)) (g : GLv (Fin n) v) (a b : Fin n) :
    (AutomorphicTensorProduct.ParahoricSubgroups.pw v s * g * (AutomorphicTensorProduct.ParahoricSubgroups.pw v s)⁻¹).val a b = g.val (s a) (s b) := by
  rw [AutomorphicTensorProduct.ParahoricSubgroups.mul_permMatrix_inv_apply₂, AutomorphicTensorProduct.ParahoricSubgroups.permMatrix_mul_apply₅]

section c
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] {π : Representation ℂ (GLv (Fin n) v) Y}
  {ql : Y →ₗ[ℂ] ℂ} {c : GLv (Fin n) v → ℂ}

theorem ex_ne (q0 : ql ≠ 0) : ∃ y, ql y ≠ 0 := by
  by_contra h
  push_neg at h
  exact q0 (LinearMap.ext h)

theorem c_mul (q0 : ql ≠ 0) (hq : ∀ b, AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b → ∀ y, ql (π b y) = c b * ql y) {b b' : GLv (Fin n) v}
    (hb : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b) (hb' : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b') : c (b * b') = c b * c b' := by
  obtain ⟨y, hy⟩ := ex_ne q0
  have e := hq (b * b') (upperTriangular_mul hb hb') y
  rw [map_mul, Module.End.mul_apply, hq b hb, hq b' hb', ← mul_assoc] at e
  exact (mul_right_cancel₀ hy e).symm

theorem c_one (q0 : ql ≠ 0) (hq : ∀ b, AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b → ∀ y, ql (π b y) = c b * ql y) : c 1 = 1 := by
  obtain ⟨y, hy⟩ := ex_ne q0
  have e := hq 1 (fun a b h => by simp [Matrix.one_apply_ne (ne_of_gt h)]) y
  rw [map_one, Module.End.one_apply] at e
  exact (mul_eq_right₀ hy).1 e.symm

theorem c_sq (q0 : ql ≠ 0) (hq : ∀ b, AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b → ∀ y, ql (π b y) = c b * ql y) {d u : GLv (Fin n) v}
    (hd : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ d) (hd' : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ d⁻¹) (hu : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ u) (hu' : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ u⁻¹) (e : d * u * d⁻¹ = u * u) :
    c u = 1 := by
  have h1 : c d * c d⁻¹ = 1 := by rw [← c_mul q0 hq hd hd', mul_inv_cancel, c_one q0 hq]
  have h2 : c u * c u⁻¹ = 1 := by rw [← c_mul q0 hq hu hu', mul_inv_cancel, c_one q0 hq]
  have h3 : c d * c u * c d⁻¹ = c u * c u := by
    rw [← c_mul q0 hq hd hu, ← c_mul q0 hq (upperTriangular_mul hd hu) hd', e, c_mul q0 hq hu hu]
  have h4 : c u * c u = c u := by
    rw [← h3, mul_right_comm, h1, one_mul]
  have hu0 : c u ≠ 0 := fun h => by rw [h, zero_mul] at h2; exact zero_ne_one h2
  exact (mul_eq_left₀ hu0).1 h4
end c

theorem mem_iwahori_of_mem_parahoric_m0 (g : GLv (Fin n) v) (hg : g ∈ AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v (AutomorphicTensorProduct.ParahoricSubgroups.m0 n)) : g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v n := by
  rw [TameTaylorWilesSystems.DoubleCosetRepresentatives₅.memIw TameTaylorWilesSystems.finIdx]
  obtain ⟨h1, h2⟩ := AutomorphicTensorProduct.ParahoricSubgroups.mem_parahoricSubgroup₂.1 hg
  obtain ⟨i1, i2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 (show g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) from h1)
  refine ⟨fun i j => ⟨?_, ?_⟩, fun i j h => ?_⟩
  · exact (Valued.toNormedField.norm_le_one_iff).1 (i1 i j)
  · exact (Valued.toNormedField.norm_le_one_iff).1 (i2 i j)
  · exact (Valued.toNormedField.norm_lt_one_iff).1 (h2 i j (by simp [AutomorphicTensorProduct.ParahoricSubgroups.m0]; exact h))

end FramedDeformation.UpperTriangularConjugation
end
end
section

open scoped Classical NumberField
open IsDedekindDomain

noncomputable section
namespace FramedDeformation.CosetMatrixSupport
open TameTaylorWilesSystems TameTaylorWilesSystems.ParahoricBlocks TameTaylorWilesSystems.IwahoriCharacters TameTaylorWilesSystems.IntegralUnitriangular₂ TameTaylorWilesSystems.DoubleCosetRepresentatives₅
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

def blockEntriesIncreasing (s : Equiv.Perm (Fin a)) (j : ℕ) (c : Matrix (Fin a) (Fin a) (Fv v)) : Matrix (Fin a) (Fin a) (Fv v) :=
  fun i k => if s.symm i < s.symm k then upperRightBlock₅ j c i k else 0
def cmi (s : Equiv.Perm (Fin a)) (j : ℕ) (c : Matrix (Fin a) (Fin a) (Fv v)) : Matrix (Fin a) (Fin a) (Fv v) :=
  fun i k => if s.symm k < s.symm i ∧ Valued.v (upperRightBlock₅ j c i k) = 1 then upperRightBlock₅ j c i k else 0
def blockNonUnitEntriesDecreasing (s : Equiv.Perm (Fin a)) (j : ℕ) (c : Matrix (Fin a) (Fin a) (Fv v)) : Matrix (Fin a) (Fin a) (Fv v) :=
  fun i k => if s.symm k < s.symm i ∧ Valued.v (upperRightBlock₅ j c i k) ≠ 1 then upperRightBlock₅ j c i k else 0

theorem blk_split (s : Equiv.Perm (Fin a)) (j : ℕ) (c : Matrix (Fin a) (Fin a) (Fv v)) :
    upperRightBlock₅ j c = blockEntriesIncreasing s j c + cmi s j c + blockNonUnitEntriesDecreasing s j c := by
  refine Matrix.ext fun i k => ?_
  simp only [Matrix.add_apply, blockEntriesIncreasing, cmi, blockNonUnitEntriesDecreasing]
  by_cases e : i = k
  · subst e
    have : upperRightBlock₅ j c i i = 0 := by simp only [upperRightBlock₅]; rw [if_neg (by omega)]
    simp [this]
  · have ne : s.symm i ≠ s.symm k := fun h => e (s.symm.injective h)
    rcases lt_or_gt_of_ne ne with h | h
    · simp [h, not_lt.2 h.le]
    · by_cases hv : Valued.v (upperRightBlock₅ j c i k) = 1
      · simp [h, not_lt.2 h.le, hv]
      · simp [h, not_lt.2 h.le, hv]

theorem upperRightBlock_eq_self_of_support {j : ℕ} {X : Matrix (Fin a) (Fin a) (Fv v)} (h : ∀ i k, X i k ≠ 0 → i.val < j ∧ j ≤ k.val) :
    upperRightBlock₅ j X = X := by
  refine Matrix.ext fun i k => ?_
  simp only [upperRightBlock₅]
  split_ifs with e
  · rfl
  · by_contra hne; exact e (h i k (Ne.symm hne))

theorem blk_supp {j : ℕ} (c : Matrix (Fin a) (Fin a) (Fv v)) {i k : Fin a} (h : upperRightBlock₅ j c i k ≠ 0) :
    i.val < j ∧ j ≤ k.val := by
  by_contra e
  simp only [upperRightBlock₅, if_neg e] at h
  exact h rfl

theorem lt_of_smul_cpl_ne_zero (s : Equiv.Perm (Fin a)) {j : ℕ} (c : Matrix (Fin a) (Fin a) (Fv v)) (x : Fv v) {i k : Fin a}
    (h : (x • blockEntriesIncreasing s j c) i k ≠ 0) : (i.val < j ∧ j ≤ k.val) ∧ s.symm i < s.symm k := by
  simp only [Matrix.smul_apply, smul_eq_mul, blockEntriesIncreasing] at h
  split_ifs at h with e
  · exact ⟨blk_supp c (right_ne_zero_of_mul h), e⟩
  · simp at h

theorem support_smul_block_inversion (s : Equiv.Perm (Fin a)) {j : ℕ} (c : Matrix (Fin a) (Fin a) (Fv v)) (x : Fv v) {i k : Fin a}
    (h : (x • cmi s j c) i k ≠ 0) : (i.val < j ∧ j ≤ k.val) ∧ s.symm k < s.symm i := by
  simp only [Matrix.smul_apply, smul_eq_mul, cmi] at h
  split_ifs at h with e
  · exact ⟨blk_supp c (right_ne_zero_of_mul h), e.1⟩
  · simp at h

theorem support_smul_blockNonUnitEntriesDecreasing (s : Equiv.Perm (Fin a)) {j : ℕ} (c : Matrix (Fin a) (Fin a) (Fv v)) (x : Fv v) {i k : Fin a}
    (h : (x • blockNonUnitEntriesDecreasing s j c) i k ≠ 0) : i.val < j ∧ j ≤ k.val := by
  simp only [Matrix.smul_apply, smul_eq_mul, blockNonUnitEntriesDecreasing] at h
  split_ifs at h with e
  · exact blk_supp c (right_ne_zero_of_mul h)
  · simp at h

theorem mm_blkP_eq (j : ℕ) (c : Matrix (Fin a) (Fin a) (Fv v)) : mm j (upperRightBlock₅ j c) = mm j c :=
  Units.ext (by rw [blockUnipotent_val₃, blockUnipotent_val₃, upperRightBlock_eq_self_of_support (fun i k h => blk_supp c h)])

end FramedDeformation.CosetMatrixSupport
end
end
section

open scoped Classical NumberField
open IsDedekindDomain

noncomputable section
namespace FramedDeformation.CosetBlockConjugation
open TameTaylorWilesSystems TameTaylorWilesSystems.ParahoricBlocks TameTaylorWilesSystems.IwahoriCharacters TameTaylorWilesSystems.IntegralUnitriangular₂ TameTaylorWilesSystems.DoubleCosetRepresentatives₅ FramedDeformation.CosetMatrixSupport
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

theorem mm_mul_dia_eq_dia_mul_mm (ϖ : (Fv v)ˣ) (j : ℕ) (X : Matrix (Fin a) (Fin a) (Fv v)) :
    mm j X * uniformiserDiagonal₂ ϖ (nj a j) = uniformiserDiagonal₂ ϖ (nj a j) * mm j (((ϖ⁻¹ : (Fv v)ˣ) : Fv v) • X) := by
  rw [← conj_uniformiserDiagonal_blockUnipotent]; group

theorem mm_smul_blkP_eq (j : ℕ) (x : Fv v) (c : Matrix (Fin a) (Fin a) (Fv v)) :
    mm j (x • upperRightBlock₅ j c) = mm j (x • c) := Units.ext (by
  rw [blockUnipotent_val₃, blockUnipotent_val₃]
  congr 1
  refine Matrix.ext fun i k => ?_
  simp only [upperRightBlock₅, Matrix.smul_apply]
  split_ifs <;> rfl)

theorem mm_smul_eq_cpl_mul_cmi_mul_crs (s : Equiv.Perm (Fin a)) (j : ℕ) (x : Fv v) (c : Matrix (Fin a) (Fin a) (Fv v)) :
    mm j (x • c) = mm j (x • blockEntriesIncreasing s j c) * mm j (x • cmi s j c) * mm j (x • blockNonUnitEntriesDecreasing s j c) := by
  rw [blockUnipotent_mul₂, blockUnipotent_mul₂, ← smul_add, ← smul_add, ← blk_split, mm_smul_blkP_eq]

theorem fac (s : Equiv.Perm (Fin a)) (ϖ : (Fv v)ˣ) (j : ℕ) (c : Matrix (Fin a) (Fin a) (Fv v)) :
    AutomorphicTensorProduct.ParahoricSubgroups.pw v s * mm j c * uniformiserDiagonal₂ ϖ (nj a j) =
      (AutomorphicTensorProduct.ParahoricSubgroups.pw v s * uniformiserDiagonal₂ ϖ (nj a j) * (AutomorphicTensorProduct.ParahoricSubgroups.pw v s)⁻¹) *
      (AutomorphicTensorProduct.ParahoricSubgroups.pw v s * mm j (((ϖ⁻¹ : (Fv v)ˣ) : Fv v) • blockEntriesIncreasing s j c) * (AutomorphicTensorProduct.ParahoricSubgroups.pw v s)⁻¹) *
      AutomorphicTensorProduct.ParahoricSubgroups.pw v s * mm j (((ϖ⁻¹ : (Fv v)ˣ) : Fv v) • cmi s j c) *
      mm j (((ϖ⁻¹ : (Fv v)ˣ) : Fv v) • blockNonUnitEntriesDecreasing s j c) := by
  rw [mul_assoc (AutomorphicTensorProduct.ParahoricSubgroups.pw v s), mm_mul_dia_eq_dia_mul_mm, mm_smul_eq_cpl_mul_cmi_mul_crs s j]
  group

theorem upperTriangular_perm_conj_diagonal (s : Equiv.Perm (Fin a)) {g : Gv v a} (hg : ∀ i k, i ≠ k → g.val i k = 0) :
    AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ (AutomorphicTensorProduct.ParahoricSubgroups.pw v s * g * (AutomorphicTensorProduct.ParahoricSubgroups.pw v s)⁻¹) := fun i k h => by
  rw [FramedDeformation.UpperTriangularConjugation.conj_apply]
  exact hg _ _ (fun e => (ne_of_gt h) (s.injective e))

theorem ut_pw_conj_mm (s : Equiv.Perm (Fin a)) (j : ℕ) {X : Matrix (Fin a) (Fin a) (Fv v)}
    (hX : ∀ i k, X i k ≠ 0 → s.symm i < s.symm k) : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ (AutomorphicTensorProduct.ParahoricSubgroups.pw v s * mm j X * (AutomorphicTensorProduct.ParahoricSubgroups.pw v s)⁻¹) :=
  fun i k h => by
  rw [FramedDeformation.UpperTriangularConjugation.conj_apply, blockUnipotent_val₃, Matrix.add_apply, Matrix.one_apply_ne (fun e => (ne_of_gt h) (s.injective e)),
    zero_add]
  by_contra hne
  have h1 : X (s i) (s k) ≠ 0 := by
    simp only [upperRightBlock₅] at hne
    split_ifs at hne
    · exact hne
    · exact absurd rfl hne
  have := hX _ _ h1
  simp only [Equiv.symm_apply_apply] at this
  exact absurd h (not_lt.2 this.le)


def d2 (j : ℕ) : Fin a → (Fv v)ˣ := fun i => if i.val < j then Units.mk0 2 two_ne_zero else 1

theorem dgU_d2_mm (j : ℕ) (X : Matrix (Fin a) (Fin a) (Fv v)) :
    dgU (d2 (v := v) j) * mm j X * (dgU (d2 j))⁻¹ = mm j ((2 : Fv v) • X) := Units.ext (by
  rw [Units.val_mul, Units.val_mul, localDiagonal_val, localDiagonal_inv_val, blockUnipotent_val₃, blockUnipotent_val₃]
  refine Matrix.ext fun i k => ?_
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply, upperRightBlock₅, Matrix.smul_apply, smul_eq_mul]
  by_cases e : i = k
  · subst e
    have : ¬ (i.val < j ∧ j ≤ i.val) := by omega
    simp only [if_neg this, Matrix.one_apply_eq, add_zero, mul_one]
    rw [Units.val_inv_eq_inv_val]
    exact mul_inv_cancel₀ (Units.ne_zero _)
  · simp only [Matrix.one_apply_ne e, zero_add]
    by_cases h : i.val < j ∧ j ≤ k.val
    · simp only [if_pos h, d2, if_pos h.1, if_neg (show ¬ k.val < j by omega), inv_one, Units.val_one, mul_one,
        Units.val_mk0]
    · simp only [if_neg h, mul_zero, zero_mul])

theorem inv_perm_conj (s : Equiv.Perm (Fin a)) (g : Gv v a) :
    (AutomorphicTensorProduct.ParahoricSubgroups.pw v s * g * (AutomorphicTensorProduct.ParahoricSubgroups.pw v s)⁻¹)⁻¹ = AutomorphicTensorProduct.ParahoricSubgroups.pw v s * g⁻¹ * (AutomorphicTensorProduct.ParahoricSubgroups.pw v s)⁻¹ := by group

theorem c_u {Y : Type} [AddCommGroup Y] [Module ℂ Y] {π : Representation ℂ (Gv v a) Y} {ql : Y →ₗ[ℂ] ℂ}
    {c : Gv v a → ℂ} (q0 : ql ≠ 0) (hq : ∀ b, AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b → ∀ y, ql (π b y) = c b * ql y)
    (s : Equiv.Perm (Fin a)) (j : ℕ) {X : Matrix (Fin a) (Fin a) (Fv v)}
    (hX : ∀ i k, X i k ≠ 0 → s.symm i < s.symm k) : c (AutomorphicTensorProduct.ParahoricSubgroups.pw v s * mm j X * (AutomorphicTensorProduct.ParahoricSubgroups.pw v s)⁻¹) = 1 := by
  have hD : ∀ i k, i ≠ k → (dgU (d2 (v := v) (a := a) j)).val i k = 0 := fun i k e => by
    rw [localDiagonal_val, Matrix.diagonal_apply_ne _ e]
  have hD' : ∀ i k, i ≠ k → ((dgU (d2 (v := v) (a := a) j))⁻¹).val i k = 0 := fun i k e => by
    rw [localDiagonal_inv_val, Matrix.diagonal_apply_ne _ e]
  refine FramedDeformation.UpperTriangularConjugation.c_sq q0 hq (d := AutomorphicTensorProduct.ParahoricSubgroups.pw v s * dgU (d2 j) * (AutomorphicTensorProduct.ParahoricSubgroups.pw v s)⁻¹) (upperTriangular_perm_conj_diagonal s hD)
    (by rw [inv_perm_conj]; exact upperTriangular_perm_conj_diagonal s hD') (ut_pw_conj_mm s j hX)
    (by rw [inv_perm_conj, blockUnipotent_inv₃]; exact ut_pw_conj_mm s j (fun i k h => hX i k (by simpa using h))) ?_
  have e1 : mm j ((2 : Fv v) • X) = mm j X * mm j X := by rw [blockUnipotent_mul₂, two_smul]
  calc _ = AutomorphicTensorProduct.ParahoricSubgroups.pw v s * (dgU (d2 j) * mm j X * (dgU (d2 j))⁻¹) * (AutomorphicTensorProduct.ParahoricSubgroups.pw v s)⁻¹ := by group
    _ = _ := by rw [dgU_d2_mm, e1]; group

end FramedDeformation.CosetBlockConjugation
end
end
section

open scoped Classical NumberField
open IsDedekindDomain

noncomputable section
namespace FramedDeformation.UniformizerCosetTerm
open TameTaylorWilesSystems TameTaylorWilesSystems.ParahoricBlocks TameTaylorWilesSystems.IwahoriCharacters TameTaylorWilesSystems.IntegralUnitriangular₂ TameTaylorWilesSystems.DoubleCosetRepresentatives₅ FramedDeformation.CosetMatrixSupport FramedDeformation.CosetBlockConjugation
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

theorem norm_unif {ϖ : (Fv v)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) : ‖(ϖ : Fv v)‖ < 1 := by
  rw [Valued.toNormedField.norm_lt_one_iff]
  show Valued.v (ϖ : Fv v) < 1
  rw [hϖ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

theorem norm_one {x : Fv v} (h : Valued.v x = 1) : ‖x‖ = 1 := by
  refine le_antisymm ((Valued.toNormedField.norm_le_one_iff).2 (le_of_eq h)) (not_lt.1 fun h' => ?_)
  have := (Valued.toNormedField.norm_lt_one_iff).1 h'
  exact absurd h (ne_of_lt this)

theorem integral_inv_uniformizer_smul_nonUnitEntries {ϖ : (Fv v)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) (s : Equiv.Perm (Fin a)) (j : ℕ) {c : Matrix (Fin a) (Fin a) (Fv v)}
    (hc : IsIntegralMatrix₄ c) : IsIntegralMatrix₄ (((ϖ⁻¹ : (Fv v)ˣ) : Fv v) • blockNonUnitEntriesDecreasing s j c) := fun i k => by
  simp only [Matrix.smul_apply, smul_eq_mul, blockNonUnitEntriesDecreasing]
  split_ifs with h
  · have h1 : Valued.v (upperRightBlock₅ j c i k) ≤ 1 := by
      simp only [upperRightBlock₅]
      split_ifs
      · exact hc i k
      · rw [map_zero]; exact zero_le
    exact le_of_unif hϖ (lt_of_le_of_ne h1 h.2)
  · rw [mul_zero, map_zero]; exact zero_le


theorem five {Y : Type} [AddCommGroup Y] [Module ℂ Y] {π : Representation ℂ (Gv v a) Y}
    {ql : Y →ₗ[ℂ] ℂ} {c : Gv v a → ℂ} (hq : ∀ b, AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b → ∀ y, ql (π b y) = c b * ql y)
    {A B P M R : Gv v a} (hA : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ A) (hB : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ B) (y : Y) :
    ql (π (A * B * P * M * R) y) = c A * (c B * ql (π (P * M) (π R y))) := by
  rw [show A * B * P * M * R = A * (B * ((P * M) * R)) by group, map_mul, Module.End.mul_apply, hq _ hA, map_mul,
    Module.End.mul_apply, hq _ hB, map_mul, Module.End.mul_apply]

theorem term (hB : FramedDeformation.JacquetTriangularityStatements.T.UnipotentPermMatrixLemma) {Y : Type} [AddCommGroup Y] [Module ℂ Y] {π : Representation ℂ (Gv v a) Y}
    {ql : Y →ₗ[ℂ] ℂ} {c : Gv v a → ℂ} (q0 : ql ≠ 0) (hq : ∀ b, AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b → ∀ y, ql (π b y) = c b * ql y)
    {χ : Fin a → Fv v → ℂ} (hχ : ∀ j, IsTameChar v (χ j)) {ϖ : (Fv v)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) {y : Y}
    (hy : y ∈ Iso π (IwahoriSubgroup₃ v a) (ps v χ)) (s : Equiv.Perm (Fin a))
    (H : ∀ s'', FramedDeformation.JacquetTriangularityStatements.LexGt s'' s → ql (π (AutomorphicTensorProduct.ParahoricSubgroups.pw v s'') y) = 0) (j : ℕ)
    {c₀ : Matrix (Fin a) (Fin a) (Fv v)} (hc : IsIntegralMatrix₄ c₀) :
    ql (π (AutomorphicTensorProduct.ParahoricSubgroups.pw v s * mm j c₀ * uniformiserDiagonal₂ ϖ (nj a j)) y) = if cmi s j c₀ = 0 then
      c (AutomorphicTensorProduct.ParahoricSubgroups.pw v s * uniformiserDiagonal₂ ϖ (nj a j) * (AutomorphicTensorProduct.ParahoricSubgroups.pw v s)⁻¹) * ql (π (AutomorphicTensorProduct.ParahoricSubgroups.pw v s) y) else 0 := by
  have hF := TameTaylorWilesSystems.finIdx
  have hR : π (mm j (((ϖ⁻¹ : (Fv v)ˣ) : Fv v) • blockNonUnitEntriesDecreasing s j c₀)) y = y := by
    have hm : mm j (((ϖ⁻¹ : (Fv v)ˣ) : Fv v) • blockNonUnitEntriesDecreasing s j c₀) ∈ (IntegralUnitriangularGroup : Subgroup (Gv v a)) :=
      Mj_le_Nn j ⟨_, integral_inv_uniformizer_smul_nonUnitEntries hϖ s j hc, rfl⟩
    have h1 : ps v χ (mm j (((ϖ⁻¹ : (Fv v)ˣ) : Fv v) • blockNonUnitEntriesDecreasing s j c₀)) = 1 := blockChar_eq_one_of_unitriangular hχ hm.1
    rw [((mem_Iso π).1 hy) _ (Nn_le hF hm), h1, one_smul]
  have hA : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ (AutomorphicTensorProduct.ParahoricSubgroups.pw v s * uniformiserDiagonal₂ ϖ (nj a j) * (AutomorphicTensorProduct.ParahoricSubgroups.pw v s)⁻¹) :=
    upperTriangular_perm_conj_diagonal s (fun i k e => by rw [uniformiserDiagonal_eq, localDiagonal_val, Matrix.diagonal_apply_ne _ e])
  have hBu := ut_pw_conj_mm s j (X := ((ϖ⁻¹ : (Fv v)ˣ) : Fv v) • blockEntriesIncreasing s j c₀) (fun i k h => (lt_of_smul_cpl_ne_zero s c₀ _ h).2)
  have cB := c_u q0 hq s j (X := ((ϖ⁻¹ : (Fv v)ˣ) : Fv v) • blockEntriesIncreasing s j c₀) (fun i k h => (lt_of_smul_cpl_ne_zero s c₀ _ h).2)
  rw [fac s ϖ j c₀, five hq hA hBu, hR, cB, one_mul]
  split_ifs with h0
  · rw [h0, smul_zero, blockUnipotent_zero₄, mul_one]
  · obtain ⟨p, hp, s'', jj, hjj, e⟩ := AutomorphicTensorProduct.ParahoricSubgroups.borel_weyl_iwahori_decomposition (AutomorphicTensorProduct.ParahoricSubgroups.pw v s * mm j (((ϖ⁻¹ : (Fv v)ˣ) : Fv v) • cmi s j c₀))
    have hpu : AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ p := fun a' c' e' => hp a' c' (by simpa [AutomorphicTensorProduct.ParahoricSubgroups.m0] using e')
    have hlex : FramedDeformation.JacquetTriangularityStatements.LexGt s'' s := hB K v a s s'' ϖ (cmi s j c₀) p jj (norm_unif hϖ) ?_ ?_ h0 hpu hjj ?_
    · rw [e, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
        ((mem_Iso π).1 hy) _ (FramedDeformation.UpperTriangularConjugation.mem_iwahori_of_mem_parahoric_m0 jj hjj), map_smul, map_smul, map_smul, hq _ hpu, H s'' hlex]
      simp
    · intro a' c'
      simp only [cmi]
      split_ifs with h
      · exact Or.inr (norm_one h.2)
      · exact Or.inl rfl
    · intro a' c' h
      obtain ⟨⟨h1, h2⟩, h3⟩ := support_smul_block_inversion s c₀ 1 (by simpa using h)
      exact ⟨Fin.lt_def.2 (by omega), h3⟩
    · rw [← e, Units.val_mul, blockUnipotent_val₃, upperRightBlock_eq_self_of_support (fun i k h => (support_smul_block_inversion s c₀ _ h).1), Units.val_inv_eq_inv_val]

end FramedDeformation.UniformizerCosetTerm
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing

noncomputable section
namespace FramedDeformation.IwahoriCosetRepresentatives
open TameTaylorWilesSystems TameTaylorWilesSystems.ParahoricBlocks TameTaylorWilesSystems.IwahoriCharacters TameTaylorWilesSystems.IntegralUnitriangular₂ TameTaylorWilesSystems.DoubleCosetRepresentatives₅
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

theorem reps_th {ϖ : (Fv v)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) {j : ℕ} (hj : j ≤ a) :
    ∃ X : Finset (Gv v a), Reps (IwahoriSubgroup₃ v a) (diagonalPowerOnSet ϖ (firstS a j)) X ∧ (∀ x ∈ X, x ∈ (IntegralBlockRadical j : Subgroup (Gv v a))) ∧
      Function.Bijective (fun (x : X) (p : ↥(firstS a j ×ˢ (firstS a j)ᶜ)) =>
        rs (x.1.val p.1.1 p.1.2)) := by
  have hF := TameTaylorWilesSystems.finIdx
  obtain ⟨X, hX, hM⟩ := reps_exist (I := IwahoriSubgroup₃ v a) (N := IntegralBlockRadical j) (t := diagonalPowerOnSet ϖ (firstS a j))
    (fun x hx => Nn_le hF (Mj_le_Nn j hx)) (hF K v a (fun i => i.val) (fun i => i.val) _).1
    fun u hu => hfac hF hϖ j hu
  refine ⟨X, hX, hM, ?_⟩
  let S := ↥(firstS a j ×ˢ (firstS a j)ᶜ)
  have memS : ∀ p : Fin a × Fin a, p ∈ firstS a j ×ˢ (firstS a j)ᶜ ↔ p.1.val < j ∧ j ≤ p.2.val := fun p => by
    simp [firstS_mem]
  let k := ResidueField (v.adicCompletionIntegers K)
  let Θ : X → (S → k) := fun x p => rs (x.1.val p.1.1 p.1.2)
  have hΘ : Function.Bijective Θ := by
    constructor
    · rintro ⟨x, hx⟩ ⟨x', hx'⟩ e
      obtain ⟨c, hc, rfl⟩ := hM x hx
      obtain ⟨c', hc', rfl⟩ := hM x' hx'
      have hI : mm j c' ∈ IwahoriSubgroup₃ v a := Nn_le hF (Mj_le_Nn j (hM _ hx'))
      have d : ∀ i k : Fin a, i.val < j → j ≤ k.val → Valued.v (c i k - c' i k) < 1 := fun i k hi hk => by
        have := congrFun e ⟨(i, k), (memS _).2 ⟨hi, hk⟩⟩
        simp only [Θ, blockUnipotent_apply _ hi hk] at this
        exact (residueMap_eq_iff_valuation_sub_lt_one (hc i k) (hc' i k)).1 this
      have e1 : (uniformiserDiagonal₂ ϖ (nj a j))⁻¹ * ((mm j c)⁻¹ * mm j c') * uniformiserDiagonal₂ ϖ (nj a j) ∈ IwahoriSubgroup₃ v a := by
        rw [blockUnipotent_inv₃, blockUnipotent_mul₂, conj_uniformiserDiagonal_blockUnipotent]
        refine Nn_le hF (Mj_le_Nn j (blockUnipotent_mem_integralBlockRadical fun i k hi hk => ?_))
        have := le_of_unif hϖ (d i k hi hk)
        rw [← Valuation.map_neg] at this
        simpa [neg_sub, sub_eq_neg_add, mul_add, mul_neg] using this
      have e2 : (uniformiserDiagonal₂ ϖ (nj a j))⁻¹ * ((mm j c')⁻¹ * mm j c') * uniformiserDiagonal₂ ϖ (nj a j) ∈ IwahoriSubgroup₃ v a := by
        simp
      exact Subtype.ext ((hX.2 _ hI).unique ⟨hx, e1⟩ ⟨hx', e2⟩)
    · intro f
      have hl : ∀ p, ∃ r : v.adicCompletionIntegers K, residue _ r = f p := fun p => residue_surjective (f p)
      choose r hr using hl
      let c : Matrix (Fin a) (Fin a) (Fv v) := fun i k =>
        if h : (i, k) ∈ firstS a j ×ˢ (firstS a j)ᶜ then (r ⟨(i, k), h⟩ : Fv v) else 0
      have hc : IsIntegralMatrix₄ c := fun i k => by
        simp only [c]
        split_ifs with h
        · exact (r ⟨(i, k), h⟩).2
        · rw [map_zero]; exact zero_le
      have hu : mm j c ∈ IwahoriSubgroup₃ v a := Nn_le hF (Mj_le_Nn j ⟨c, hc, rfl⟩)
      obtain ⟨x, ⟨hx, hx2⟩, -⟩ := hX.2 _ hu
      obtain ⟨c', hc', rfl⟩ := hM x hx
      refine ⟨⟨_, hx⟩, funext fun p => ?_⟩
      obtain ⟨⟨i, k⟩, hp⟩ := p
      obtain ⟨hi, hk⟩ := (memS _).1 hp
      have h2 : mm j (((ϖ⁻¹ : (Fv v)ˣ) : Fv v) • (-c' + c)) ∈ IwahoriSubgroup₃ v a := by
        rw [← conj_uniformiserDiagonal_blockUnipotent, ← blockUnipotent_mul₂, ← blockUnipotent_inv₃]; exact hx2
      have h3 := (((memIw hF).1 h2).1 i k).1
      rw [blockUnipotent_apply _ hi hk] at h3
      have h4 : Valued.v (c i k - c' i k) < 1 := lt_of_unif hϖ (by
        simpa [sub_eq_neg_add] using h3)
      have h5 := (residueMap_eq_iff_valuation_sub_lt_one (hc i k) (hc' i k)).2 h4
      simp only [Θ, blockUnipotent_apply _ hi hk]
      rw [← h5, ← hr]
      simp only [c]
      rw [dif_pos hp, residueMap_coe_integers₂]
  exact hΘ

end FramedDeformation.IwahoriCosetRepresentatives
end
end
section

open scoped Classical NumberField
open IsDedekindDomain

noncomputable section
namespace FramedDeformation.DiagonalConjugationCharacter
open TameTaylorWilesSystems TameTaylorWilesSystems.ParahoricBlocks TameTaylorWilesSystems.IwahoriCharacters TameTaylorWilesSystems.IntegralUnitriangular₂ TameTaylorWilesSystems.DoubleCosetRepresentatives₅
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

theorem lex_trans {m : ℕ} {s s' s'' : Equiv.Perm (Fin m)} (h1 : FramedDeformation.JacquetTriangularityStatements.LexGt s'' s')
    (h2 : FramedDeformation.JacquetTriangularityStatements.LexGt s' s) : FramedDeformation.JacquetTriangularityStatements.LexGt s'' s := by
  obtain ⟨r1, e1, l1⟩ := h1
  obtain ⟨r2, e2, l2⟩ := h2
  rcases lt_trichotomy r1 r2 with h | h | h
  · exact ⟨r2, fun r' hr => (e1 r' (h.trans hr)).trans (e2 r' hr), (e1 r2 h) ▸ l2⟩
  · subst h; exact ⟨r1, fun r' hr => (e1 r' hr).trans (e2 r' hr), l2.trans l1⟩
  · exact ⟨r1, fun r' hr => (e1 r' hr).trans (e2 r' (h.trans hr)), (e2 r1 h) ▸ l1⟩

theorem cnt {X S k : Type} [Fintype X] [Fintype S] [Fintype k] [Zero k] {Θ : X → S → k}
    (hΘ : Function.Bijective Θ) (M : S → Prop) :
    Fintype.card {x : X // ∀ p, M p → Θ x p = 0} = Fintype.card k ^ Fintype.card {p : S // ¬ M p} := by
  rw [Fintype.card_congr ((Equiv.ofBijective Θ hΘ).subtypeEquiv (p := fun x => ∀ p, M p → Θ x p = 0)
    (q := fun f => ∀ p, M p → f p = 0) (fun x => Iff.rfl))]
  rw [Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun p (z : k) => M p → z = 0)), Fintype.card_pi]
  have : ∀ p, Fintype.card {z : k // M p → z = 0} = if M p then 1 else Fintype.card k := fun p => by
    by_cases h : M p
    · simp only [h, if_true, true_implies]; exact Fintype.card_unique
    · simp only [h, if_false, false_implies]; exact Fintype.card_subtype_true
  simp only [this]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, Fintype.card_subtype]

theorem perm_conj_diagonal_zpow (s : Equiv.Perm (Fin a)) (ϖ : (Fv v)ˣ) (n : Fin a → ℤ) :
    AutomorphicTensorProduct.ParahoricSubgroups.pw v s * uniformiserDiagonal₂ ϖ n * (AutomorphicTensorProduct.ParahoricSubgroups.pw v s)⁻¹ = uniformiserDiagonal₂ ϖ (fun i => n (s i)) := Units.ext (by
  refine Matrix.ext fun i k => ?_
  rw [FramedDeformation.UpperTriangularConjugation.conj_apply]
  show Matrix.diagonal _ (s i) (s k) = Matrix.diagonal _ i k
  by_cases e : i = k
  · subst e; simp
  · rw [Matrix.diagonal_apply_ne _ (fun h => e (s.injective h)), Matrix.diagonal_apply_ne _ e])

theorem map_diagonalPowerOnSet_eq_prod_singleton {Y : Type} [AddCommGroup Y] [Module ℂ Y] {π : Representation ℂ (Gv v a) Y} {ql : Y →ₗ[ℂ] ℂ}
    {c : Gv v a → ℂ} (q0 : ql ≠ 0) (hq : ∀ b, AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b → ∀ y, ql (π b y) = c b * ql y) (ϖ : (Fv v)ˣ)
    (T : Finset (Fin a)) : c (diagonalPowerOnSet ϖ T) = ∏ i ∈ T, c (diagonalPowerOnSet ϖ {i}) := by
  have ut : ∀ T' : Finset (Fin a), AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ (diagonalPowerOnSet ϖ T') := fun T' i k h => by
    show Matrix.diagonal _ i k = 0
    rw [Matrix.diagonal_apply_ne _ (ne_of_gt h)]
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, ← FramedDeformation.UpperTriangularConjugation.c_one q0 hq]
    congr 1
  | insert i T hi ih =>
    rw [Finset.prod_insert hi, ← ih, ← FramedDeformation.UpperTriangularConjugation.c_mul q0 hq (ut _) (ut _)]
    congr 1
    rw [diagonalPowerOnSet, diagonalPowerOnSet, diagonalPowerOnSet, ← dia_add_eq_mul]
    congr 1
    funext l
    by_cases h1 : l = i
    · subst h1; simp [hi]
    · simp [h1]

end FramedDeformation.DiagonalConjugationCharacter
end
end
section

open scoped Classical NumberField
open IsDedekindDomain IsLocalRing

noncomputable section
namespace FramedDeformation.CosetCardinality
open TameTaylorWilesSystems TameTaylorWilesSystems.ParahoricBlocks TameTaylorWilesSystems.IwahoriCharacters TameTaylorWilesSystems.IntegralUnitriangular₂ TameTaylorWilesSystems.DoubleCosetRepresentatives₅ FramedDeformation.CosetMatrixSupport
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

theorem rs_eq_zero_iff_valued_lt_one {x : Fv v} (hx : Valued.v x ≤ 1) : rs x = 0 ↔ Valued.v x < 1 := by
  have h0 : rs (0 : Fv v) = 0 := by
    have := residueMap_coe_integers₂ (v := v) (0 : v.adicCompletionIntegers K)
    simpa using this
  rw [← h0, residueMap_eq_iff_valuation_sub_lt_one hx (by rw [map_zero]; exact zero_le), sub_zero]

theorem cosetInversionPart_zero {s : Equiv.Perm (Fin a)} {j : ℕ} {c : Matrix (Fin a) (Fin a) (Fv v)} (hc : IsIntegralMatrix₄ c) :
    cmi s j c = 0 ↔ ∀ i l : Fin a, i.val < j → j ≤ l.val → s.symm l < s.symm i → rs ((mm j c).val i l) = 0 := by
  constructor
  · intro h i l hi hl hs
    rw [blockUnipotent_apply _ hi hl, rs_eq_zero_iff_valued_lt_one (hc i l)]
    have e := congrFun (congrFun h i) l
    simp only [cmi, Matrix.zero_apply, upperRightBlock₅, if_pos (And.intro hi hl)] at e
    refine lt_of_le_of_ne (hc i l) fun h1 => ?_
    rw [if_pos ⟨hs, h1⟩] at e
    rw [e, map_zero] at h1
    exact zero_ne_one h1
  · intro h
    refine Matrix.ext fun i l => ?_
    simp only [cmi, Matrix.zero_apply]
    split_ifs with e
    · exfalso
      by_cases hb : i.val < j ∧ j ≤ l.val
      · have := h i l hb.1 hb.2 e.1
        rw [blockUnipotent_apply _ hb.1 hb.2, rs_eq_zero_iff_valued_lt_one (hc i l)] at this
        simp only [upperRightBlock₅, if_pos hb] at e
        exact absurd e.2 (ne_of_lt this)
      · simp only [upperRightBlock₅, if_neg hb, map_zero] at e
        exact zero_ne_one e.2
    · rfl


theorem card_plus (s : Equiv.Perm (Fin a)) (k : Fin a) :
    Fintype.card {p : ↥(firstS a (k.val + 1) ×ˢ (firstS a (k.val + 1))ᶜ) // ¬ (s.symm p.1.2 < s.symm p.1.1)} =
      FramedDeformation.JacquetTriangularityStatements.ex s k := by
  rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun p : Fin a × Fin a => p ∈ firstS a (k.val + 1) ×ˢ (firstS a (k.val + 1))ᶜ)
    (fun p => ¬ (s.symm p.2 < s.symm p.1))), Fintype.card_subtype, FramedDeformation.JacquetTriangularityStatements.ex]
  congr 1
  ext ⟨i, l⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_compl, firstS_mem,
    Fin.le_def, Fin.lt_def, not_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨by omega, by omega, lt_of_le_of_ne h3 fun e => ?_⟩
    have := s.symm.injective (Fin.ext_iff.2 e)
    subst this; omega
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by omega, by omega⟩, le_of_lt h3⟩

end FramedDeformation.CosetCardinality
end
end
section

open scoped Classical NumberField
open IsDedekindDomain IsLocalRing

noncomputable section
namespace FramedDeformation.HeckeOperatorEvaluation
open TameTaylorWilesSystems TameTaylorWilesSystems.ParahoricBlocks TameTaylorWilesSystems.IwahoriCharacters TameTaylorWilesSystems.IntegralUnitriangular₂ TameTaylorWilesSystems.DoubleCosetRepresentatives₅ FramedDeformation.CosetMatrixSupport
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

theorem evU (hB : FramedDeformation.JacquetTriangularityStatements.T.UnipotentPermMatrixLemma) {Y : Type} [AddCommGroup Y] [Module ℂ Y] {π : Representation ℂ (Gv v a) Y}
    {ql : Y →ₗ[ℂ] ℂ} {c : Gv v a → ℂ} (q0 : ql ≠ 0) (hq : ∀ b, AutomorphicRepresentationsGL.Lc.IsUpperTriangular₂ b → ∀ y, ql (π b y) = c b * ql y)
    {χ : Fin a → Fv v → ℂ} (hχ : ∀ j, IsTameChar v (χ j)) {ϖ : (Fv v)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) {y : Y}
    (hy : y ∈ Iso π (IwahoriSubgroup₃ v a) (ps v χ)) (s : Equiv.Perm (Fin a))
    (H : ∀ s'', FramedDeformation.JacquetTriangularityStatements.LexGt s'' s → ql (π (AutomorphicTensorProduct.ParahoricSubgroups.pw v s'') y) = 0) (k : Fin a) :
    ql (π (AutomorphicTensorProduct.ParahoricSubgroups.pw v s) (hkR π (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) (ps v χ) (diagonalPowerOnSet ϖ (firstS a (k.val + 1))) y)) =
      c (AutomorphicTensorProduct.ParahoricSubgroups.pw v s * uniformiserDiagonal₂ ϖ (nj a (k.val + 1)) * (AutomorphicTensorProduct.ParahoricSubgroups.pw v s)⁻¹) *
        ((Ideal.absNorm v.asIdeal : ℂ) ^ FramedDeformation.JacquetTriangularityStatements.ex s k) * ql (π (AutomorphicTensorProduct.ParahoricSubgroups.pw v s) y) := by
  have hF := TameTaylorWilesSystems.finIdx
  obtain ⟨X, hX, hM, hΘ⟩ := FramedDeformation.IwahoriCosetRepresentatives.reps_th hϖ (show k.val + 1 ≤ a from k.2)
  have hX' : Reps (IwahoriSubgroup₃ v a) (uniformiserDiagonal₂ ϖ (nj a (k.val + 1))) X := hX
  set C := c (AutomorphicTensorProduct.ParahoricSubgroups.pw v s * uniformiserDiagonal₂ ϖ (nj a (k.val + 1)) * (AutomorphicTensorProduct.ParahoricSubgroups.pw v s)⁻¹) * ql (π (AutomorphicTensorProduct.ParahoricSubgroups.pw v s) y) with hC
  let Gd : Gv v a → Prop := fun x => ∀ i l : Fin a, i.val < k.val + 1 → k.val + 1 ≤ l.val → s.symm l < s.symm i →
    rs (x.val i l) = 0
  have ht : ∀ x ∈ X, ql (π (AutomorphicTensorProduct.ParahoricSubgroups.pw v s) (ps v χ x⁻¹ • π (x * uniformiserDiagonal₂ ϖ (nj a (k.val + 1))) y)) =
      if Gd x then C else 0 := fun x hx => by
    obtain ⟨c₀, hc, rfl⟩ := hM x hx
    have h1 : ps v χ (mm (k.val + 1) c₀)⁻¹ = 1 := blockChar_eq_one_of_unitriangular hχ (inv_mem (Mj_le_Nn _ (hM _ hx))).1
    rw [h1, one_smul, ← Module.End.mul_apply, ← map_mul, ← mul_assoc,
      FramedDeformation.UniformizerCosetTerm.term hB q0 hq hχ hϖ hy s H (k.val + 1) hc]
    by_cases e : cmi s (k.val + 1) c₀ = 0
    · rw [if_pos e, if_pos ((FramedDeformation.CosetCardinality.cosetInversionPart_zero hc).1 e)]
    · rw [if_neg e, if_neg (fun h => e ((FramedDeformation.CosetCardinality.cosetInversionPart_zero hc).2 h))]
  rw [show diagonalPowerOnSet ϖ (firstS a (k.val + 1)) = uniformiserDiagonal₂ ϖ (nj a (k.val + 1)) from rfl,
    heckeOp_eq_sum_reps π (chI (v := v) hF hχ) (chT hF hχ ϖ _) hX' hy, map_sum, map_sum, Finset.sum_congr rfl ht,
    ← Finset.sum_coe_sort X, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    ← Fintype.card_subtype]
  have hfin : Finite (ResidueField (v.adicCompletionIntegers K)) := Nat.finite_of_card_ne_zero (by
    rw [AutomorphyLiftingStatement.card_res]; exact fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))
  let _ := Fintype.ofFinite (ResidueField (v.adicCompletionIntegers K))
  have e1 := FramedDeformation.DiagonalConjugationCharacter.cnt hΘ (fun p => s.symm p.1.2 < s.symm p.1.1)
  have e2 : Fintype.card {x : X // Gd x.1} =
      Fintype.card {x : X // ∀ p : ↥(firstS a (k.val + 1) ×ˢ (firstS a (k.val + 1))ᶜ),
        s.symm p.1.2 < s.symm p.1.1 → rs (x.1.val p.1.1 p.1.2) = 0} := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    constructor
    · intro h p hp
      have hm := Finset.mem_product.1 p.2
      exact h _ _ ((firstS_mem _).1 hm.1) (not_lt.1 fun h' => (Finset.mem_compl.1 hm.2) ((firstS_mem _).2 h')) hp
    · intro h i l hi hl hp
      exact h ⟨(i, l), Finset.mem_product.2 ⟨(firstS_mem _).2 hi,
        Finset.mem_compl.2 fun h' => absurd ((firstS_mem l).1 h') (not_lt.2 hl)⟩⟩ hp
  have e3 : Fintype.card {x : X // ∀ p : ↥(firstS a (k.val + 1) ×ˢ (firstS a (k.val + 1))ᶜ),
      s.symm p.1.2 < s.symm p.1.1 → rs (x.1.val p.1.1 p.1.2) = 0} =
      Nat.card (ResidueField (v.adicCompletionIntegers K)) ^ FramedDeformation.JacquetTriangularityStatements.ex s k := by
    rw [← FramedDeformation.CosetCardinality.card_plus s k, Nat.card_eq_fintype_card]; convert e1
  rw [e2, e3, AutomorphyLiftingStatement.card_res, nsmul_eq_mul, hC]
  push_cast
  ring

end FramedDeformation.HeckeOperatorEvaluation
end
end
section

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

theorem FramedDeformation.JacquetTriangularityStatements.triU_of (hB : FramedDeformation.JacquetTriangularityStatements.T.UnipotentPermMatrixLemma) : FramedDeformation.JacquetTriangularityStatements.T.HeckeOperatorTriangularity := by
  intro K _ w m ρ ϖ χ ql c s y _ hϖ hχ q0 hq hy H k
  refine ⟨fun s' hs' => ?_, ?_⟩
  · rw [FramedDeformation.HeckeOperatorEvaluation.evU hB q0 hq hχ hϖ hy s' (fun s'' h => H s'' (FramedDeformation.DiagonalConjugationCharacter.lex_trans h hs')) k, H s' hs', mul_zero]
  · rw [FramedDeformation.HeckeOperatorEvaluation.evU hB q0 hq hχ hϖ hy s H k, FramedDeformation.JacquetTriangularityStatements.permEigenvalue]
    congr 2
    rw [FramedDeformation.DiagonalConjugationCharacter.perm_conj_diagonal_zpow]
    have e : TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ (fun i => TameTaylorWilesSystems.ParahoricBlocks.nj m (k.val + 1) (s i)) =
        TameTaylorWilesSystems.diagonalPowerOnSet ϖ ((Finset.univ.filter (· ≤ k)).image s.symm) := by
      unfold TameTaylorWilesSystems.diagonalPowerOnSet
      congr 1
      funext i
      simp only [TameTaylorWilesSystems.ParahoricBlocks.nj]
      by_cases h : (s i).val < k.val + 1
      · have hm : i ∈ (Finset.univ.filter (· ≤ k)).image s.symm :=
          Finset.mem_image.2 ⟨s i, Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.le_def.2 (by omega)⟩, by simp⟩
        rw [if_pos ((TameTaylorWilesSystems.ParahoricBlocks.firstS_mem _).2 h), if_pos hm]
      · rw [if_neg (fun h' => h ((TameTaylorWilesSystems.ParahoricBlocks.firstS_mem _).1 h')), if_neg]
        intro hm
        obtain ⟨x, hx, e⟩ := Finset.mem_image.1 hm
        have hx' := Fin.le_def.1 (Finset.mem_filter.1 hx).2
        rw [← e, Equiv.apply_symm_apply] at h
        omega
    rw [e, FramedDeformation.DiagonalConjugationCharacter.map_diagonalPowerOnSet_eq_prod_singleton q0 hq, Finset.prod_image (fun x _ y _ h => s.symm.injective h)]

end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section

namespace FramedDeformation.TorusOperatorCompatibility
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (n : ℕ)

def tQ : 𝒜.Γ → Matrix 𝒜.ι₀ 𝒜.ι₀ (Ql l) := fun g => (𝒜.τ g).map ((↑) : OE E → Ql l)

theorem repOn_coefficientType : TameTaylorWilesSystems.RepOn 𝒜.U (tQ 𝒜) := by
  refine ⟨?_, fun a ha b hb => ?_⟩
  · show (𝒜.τ 1).map _ = 1
    rw [𝒜.A.rep.1]; exact Matrix.map_one _ rfl rfl
  · show (𝒜.τ (a * b)).map _ = (𝒜.τ a).map _ * (𝒜.τ b).map _
    rw [𝒜.A.rep.2 a ha b hb]
    exact Matrix.map_mul (f := (algebraMap (OE E) (Ql l)))

theorem coefficientType_mul_local (w : TameTaylorWilesSystems.Pl D.L) (hw : TameTaylorWilesSystems.Gd D.F D.T w) (g : 𝒜.Γ) (h : TameTaylorWilesSystems.Gv w m) :
    tQ 𝒜 (g * 𝒜.Fc.i w h) = tQ 𝒜 g := by
  show (𝒜.τ _).map _ = (𝒜.τ _).map _
  rw [𝒜.A.inv w hw g h]

def Opw (i : Fin q) : Fin m ⊕ Fin m → Module.End (Ql l) (𝒜.Γ → 𝒜.ι₀ → Ql l) :=
  Sum.elim (fun k => 𝒜.Fc.tr (taylorWilesPlace (D := D) Q i) (Ql l) 𝒜.ι₀ (NormFunctor.diagonalUnitAt (uQ (D := D) Q i) k))
    (fun k => TameTaylorWilesSystems.hkR (𝒜.Fc.tr (taylorWilesPlace (D := D) Q i) (Ql l) 𝒜.ι₀) (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q i) m (l ^ n))
      (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q i) m (l ^ n)) 1 (TameTaylorWilesSystems.diagonalPowerOnSet (pQ (D := D) Q i) (TameTaylorWilesSystems.firstS m (k.val + 1))))

theorem extendCoefficients_heckeOperator {w : TameTaylorWilesSystems.Pl D.L} (K1 : Subgroup (TameTaylorWilesSystems.Gv w m)) (d : TameTaylorWilesSystems.Gv w m)
    [Finite (K1 ⧸ TameTaylorWilesSystems.cap K1 K1 d)] (f : 𝒜.Γ → 𝒜.ι₀ → OE E) :
    FramedDeformation.TWLevelCoefficients.cfF 𝒜 (TameTaylorWilesSystems.hkR (𝒜.Fc.tr w (OE E) 𝒜.ι₀) K1 K1 1 d f) =
      TameTaylorWilesSystems.hkR (𝒜.Fc.tr w (Ql l) 𝒜.ι₀) K1 K1 1 d (FramedDeformation.TWLevelCoefficients.cfF 𝒜 f) := by
  have := Fintype.ofFinite (K1 ⧸ TameTaylorWilesSystems.cap K1 K1 d)
  rw [TameTaylorWilesSystems.hkR, TameTaylorWilesSystems.hkR, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply,
    LinearMap.sum_apply]
  funext x j
  simp only [FramedDeformation.TWLevelCoefficients.cfF, Finset.sum_apply, map_sum, Pi.one_apply, one_smul]
  rfl

theorem kap_op (hy : HeckeModuleLevelHypotheses 𝒜 Q n) (act : DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m →ₐ[OE E] Module.End (OE E) (TaylorWilesIntegralForms 𝒜 Q n))
    (hR : Real 𝒜 Q n act) (i : Fin q) (s : Fin m ⊕ Fin m) (w : Ql l ⊗[OE E] TaylorWilesIntegralForms 𝒜 Q n) :
    kap 𝒜 Q n ((act (MvPolynomial.X (FramedDeformation.GeneralizedEigenvectorStatements.gv (I := PlacesAwayFromTaylorWiles D Q) i s))).baseChange (Ql l) w) =
      Opw 𝒜 Q n i s (kap 𝒜 Q n w) := by
  refine FramedDeformation.TWLevelCoefficients.baseChangeMap_baseChange_eq 𝒜 Q n _ _ (fun v => ?_) w
  rw [hR]
  rcases s with k | k
  · rfl
  · show FramedDeformation.TWLevelCoefficients.cfF 𝒜 (TameTaylorWilesSystems.hk _ _ 𝒜.τ _ (v : 𝒜.Γ → 𝒜.ι₀ → OE E)) = _
    rw [FramedDeformation.TWHeckeOperatorsApart.q_eq hy.1 hy.2.2.2.2.2.1 𝒜 (l ^ n) 𝒜.A.rep 𝒜.A.inv v.2]
    have := FramedDeformation.IwahoriPowerDiagonalHecke.finite_iwahoriPowerSubgroup_quotient_cap (M := l ^ n) (TameTaylorWilesSystems.diagonalPowerOnSet (pQ (D := D) Q i) (TameTaylorWilesSystems.firstS m (k.val + 1)))
    exact extendCoefficients_heckeOperator 𝒜 _ _ _

theorem phi_op (i : Fin q) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) (taylorWilesPlace (D := D) Q i)))
    (φ : ρ.Y →ₛₗ[ι.symm.toRingHom] (𝒜.Γ → 𝒜.ι₀ → Ql l))
    (hφ : ∀ h y, φ (ρ.π h y) = 𝒜.Fc.tr (taylorWilesPlace (D := D) Q i) (Ql l) 𝒜.ι₀ h (φ y)) (s : Fin m ⊕ Fin m) (y : ρ.Y) :
    φ (FramedDeformation.GeneralizedEigenvectorStatements.opL ρ (l ^ n) (pQ (D := D) Q i) (uQ (D := D) Q i) s y) = Opw 𝒜 Q n i s (φ y) := by
  rcases s with k | k
  · exact hφ _ y
  · have := FramedDeformation.IwahoriPowerDiagonalHecke.finite_iwahoriPowerSubgroup_quotient_cap (M := l ^ n) (TameTaylorWilesSystems.diagonalPowerOnSet (pQ (D := D) Q i) (TameTaylorWilesSystems.firstS m (k.val + 1)))
    exact TameTaylorWilesSystems.S1.map_doubleCoset_hecke ι ρ.π _ φ hφ _ _ 1 1 (fun _ => by simp) _ y

end FramedDeformation.TorusOperatorCompatibility
end
end
section

noncomputable section
namespace FramedDeformation.GeRSt
namespace T

def Proj : Prop := ∀ (k : Type) [Field k] (e : ℂ ≃+* k) (H Y M : Type) [Group H] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup M] [Module k M] (ρ : Representation ℂ H Y) (σ : Representation k H M),
  (∀ W : Submodule ℂ Y, (∀ h, ∀ y ∈ W, ρ h y ∈ W) → W = ⊥ ∨ W = ⊤) →
  ∀ (N : ℕ) (φ : Fin N → (Y →ₛₗ[e.toRingHom] M)), (∀ j h y, φ j (ρ h y) = σ h (φ j y)) →
  ∀ V : Submodule k M, (∀ h, ∀ z ∈ V, σ h z ∈ V) → V ≤ Submodule.span k (⋃ j, Set.range (φ j)) →
  ∃ p : M →ₗ[k] M, (∀ z ∈ V, p z = z) ∧ (∀ j y, p (φ j y) ∈ V) ∧
    ∀ j h y, p (σ h (φ j y)) = σ h (p (φ j y))

def CommutingGeneralisedEigenspaces : Prop := ∀ (k : Type) [Field k] (e : ℂ ≃+* k) (S Y M : Type) [Finite S] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup M] [Module k M] (T : S → Module.End ℂ Y) (A : S → Module.End k M) (Z : Submodule ℂ Y),
  FiniteDimensional ℂ Z → (∀ s t, A s * A t = A t * A s) → (∀ s, ∀ z ∈ Z, T s z ∈ Z) → (∀ s t, ∀ z ∈ Z, T s (T t z) = T t (T s z)) →
  ∀ (N : ℕ) (Φ : Fin N → (Y →ₛₗ[e.toRingHom] M)), (∀ j s, ∀ z ∈ Z, Φ j (T s z) = A s (Φ j z)) →
  ∀ (χ : S → k) (v : M) (z : Fin N → Y), (∀ j, z j ∈ Z) → v = ∑ j, Φ j (z j) →
  (∀ s, ∃ n : ℕ, ((A s - χ s • 1) ^ n) v = 0) →
  ∃ z' : Fin N → Y, (∀ j, z' j ∈ Z ∧ ∀ s, z' j ∈ (T s).maxGenEigenspace (e.symm (χ s))) ∧
    v = ∑ j, Φ j (z' j)

end T
end FramedDeformation.GeRSt
end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section

namespace FramedDeformation.IwahoriReductionProof
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements FramedDeformation.TorusOperatorCompatibility

theorem exp_lt : WithZero.exp (-((1 : ℕ) : ℤ)) < 1 := by
  rw [Nat.cast_one, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

theorem red_of (hP : FramedDeformation.GeRSt.T.Proj) (hE : FramedDeformation.GeRSt.T.CommutingGeneralisedEigenspaces) (hL : FramedDeformation.GeneralizedEigenvectorStatements.T.LocalOperatorsPreserveCommute) : FramedDeformation.GeneralizedEigenvectorStatements.T.Red := by
  intro l _ E m D _ C iw ι wt R' q Q n 𝒜 hy act hR x hx χ v hv hgen i
  obtain ⟨-, hw, hnorm, -⟩ := FramedDeformation.IwahoriEigenformStatements.place_holds l E m D C iw ι wt R' q Q n 𝒜 hy i
  have hTw := FramedDeformation.LevelCoinductionStatements.twEx_holds l E m D C iw ι wt R' q Q n 𝒜 hy.1 hy.2.2.2.2.2.1 hy.2.2.2.2.2.2 i
  refine ⟨hTw, Nat.cast_injective hnorm, ?_⟩
  have hρ : ((𝒜.A.π x).loc (taylorWilesPlace (D := D) Q i)).Good := BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good _ _
  refine ⟨_, hρ, ?_⟩
  obtain ⟨hinj, hrange⟩ := FramedDeformation.TameSemisimpleStatements.kap_holds l E m D C iw ι wt R' q Q n 𝒜 hy
  have hL1 := FramedDeformation.TWLevelLocalFactors.localLevelFactor_taylorWilesPlace hy.1 hy.2.2.2.2.2.1 𝒜 (l ^ n) i
  have hrQ : TameTaylorWilesSystems.RepOn (KlQ 𝒜 Q (l ^ n)) (tQ 𝒜) := FramedDeformation.TWLevelLocalFactors.repK (repOn_coefficientType 𝒜)
  have hiQ := coefficientType_mul_local 𝒜 (taylorWilesPlace (D := D) Q i) hw
  have hfF : kap 𝒜 Q n v ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ (KlQ 𝒜 Q (l ^ n)) (tQ 𝒜) := FramedDeformation.TWLevelCoefficients.kap_mem 𝒜 Q n v
  have hfI := FramedDeformation.LocalFactorTranslation.form_mem_isotypic_localLevel hL1 hrQ hiQ hfF
  have hKc : TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ (taylorWilesPlace (D := D) Q i) m 1 ≤ NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q i) m (l ^ n) :=
    (Subgroup.closure_le _).2 fun g hg => NormFunctor.HeckeFixedSubmoduleBasics.mem_iwahoriPowerSubgroup_of_congr_one fun a b => lt_of_le_of_lt (hg.2 a b) exp_lt
  obtain ⟨N, φ, y, hφ, hyI, hsum⟩ := TameTaylorWilesSystems.S1.loc_vec ι _ hρ (𝒜.Fc.tr (taylorWilesPlace (D := D) Q i) (Ql l) 𝒜.ι₀)
    (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q i) m (l ^ n)) FramedDeformation.IwahoriPowerDiagonalHecke.iwahoriPowerSubgroup_le_maximalCompact₂ hKc (fun _ => 1) rfl
    (fun _ _ _ _ => (mul_one 1).symm) (fun _ _ => rfl) (𝒜.A.V x) (𝒜.A.loc x _ hx hw) hv hfI
  have hyZ : ∀ j, y j ∈ TameTaylorWilesSystems.Iso ((𝒜.A.π x).loc (taylorWilesPlace (D := D) Q i)).π (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q i) m (l ^ n)) 1 :=
    fun j => by have := hyI j; simp only [map_one] at this; exact this
  set Vf : Submodule (Ql l) (𝒜.Γ → 𝒜.ι₀ → Ql l) := Submodule.span (Ql l) (Set.range fun h => (𝒜.Fc.tr (taylorWilesPlace (D := D) Q i) (Ql l) 𝒜.ι₀) h (kap 𝒜 Q n v))
    with hVf
  have hVs : ∀ h, ∀ z ∈ Vf, (𝒜.Fc.tr (taylorWilesPlace (D := D) Q i) (Ql l) 𝒜.ι₀) h z ∈ Vf := by
    intro h z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨h', rfl⟩ := hz
      exact Submodule.subset_span ⟨h * h', by simp only [map_mul, Module.End.mul_apply]⟩
    | zero => rw [map_zero]; exact Vf.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact Vf.add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact Vf.smul_mem c ha
  have hVle : Vf ≤ Submodule.span (Ql l) (⋃ j, Set.range (φ j)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨h, rfl⟩
    simp only
    rw [hsum, map_sum]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.subset_span (Set.mem_iUnion.2 ⟨j, ⟨((𝒜.A.π x).loc (taylorWilesPlace (D := D) Q i)).π h (y j), (hφ j).2 h (y j)⟩⟩)
  obtain ⟨p, hp1, hp2, hp3⟩ := hP (Ql l) ι.symm _ _ _ ((𝒜.A.π x).loc (taylorWilesPlace (D := D) Q i)).π (𝒜.Fc.tr (taylorWilesPlace (D := D) Q i) (Ql l) 𝒜.ι₀) hρ.2.2 N φ (fun j => (hφ j).2) Vf hVs hVle
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (kap 𝒜 Q n) (LinearMap.ker_eq_bot.2 hinj)
  have heq : ∀ j h y', p.comp (φ j) (((𝒜.A.π x).loc (taylorWilesPlace (D := D) Q i)).π h y') = (𝒜.Fc.tr (taylorWilesPlace (D := D) Q i) (Ql l) 𝒜.ι₀) h (p.comp (φ j) y') := fun j h y' => by
    simp only [LinearMap.comp_apply]; rw [(hφ j).2]; exact hp3 j h y'
  have hKer : Vf ≤ FramedDeformation.LocalFactorTranslation.KernelLevelForms 𝒜.Δ (KlQ 𝒜 Q (l ^ n)) (𝒜.Fc.p (taylorWilesPlace (D := D) Q i)) (tQ 𝒜) :=
    Submodule.span_le.2 (by
      rintro _ ⟨h, rfl⟩
      exact FramedDeformation.LocalFactorTranslation.translate_mem_kernelLevelForms hL1 hrQ hiQ (FramedDeformation.LocalFactorTranslation.form_mem_kerC hL1 hrQ hiQ hfF) h)
  have hZ : ∀ j, ∀ y' ∈ TameTaylorWilesSystems.Iso ((𝒜.A.π x).loc (taylorWilesPlace (D := D) Q i)).π (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q i) m (l ^ n)) 1, p (φ j y') ∈ LinearMap.range (kap 𝒜 Q n) := by
    intro j y' hy'
    rw [hrange]
    refine FramedDeformation.LocalFactorTranslation.mem_forms_of_kernelLevelForms_of_isotypic hL1 hrQ hiQ (hKer (hp2 j y')) (TameTaylorWilesSystems.S1.mem_Iso.2 fun u hu => ?_)
    have e1 := heq j u y'
    rw [TameTaylorWilesSystems.S1.mem_Iso.1 hy' u hu] at e1
    simp only [Pi.one_apply, one_smul, LinearMap.comp_apply] at e1 ⊢
    exact e1.symm
  have hkΦ : ∀ j, ∀ y' ∈ TameTaylorWilesSystems.Iso ((𝒜.A.π x).loc (taylorWilesPlace (D := D) Q i)).π (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q i) m (l ^ n)) 1, kap 𝒜 Q n (g (p (φ j y'))) = p (φ j y') := by
    intro j y' hy'
    obtain ⟨u, hu⟩ := hZ j y' hy'
    rw [← hu]
    exact congrArg _ (LinearMap.congr_fun hg u)
  have hLF := hL D.L (taylorWilesPlace (D := D) Q i) m ((𝒜.A.π x).loc (taylorWilesPlace (D := D) Q i)) (l ^ n) (pQ (D := D) Q i) (uQ (D := D) Q i) hρ hTw
  have hint : ∀ j s, ∀ y' ∈ TameTaylorWilesSystems.Iso ((𝒜.A.π x).loc (taylorWilesPlace (D := D) Q i)).π (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q i) m (l ^ n)) 1,
      g.comp (p.comp (φ j)) (FramedDeformation.GeneralizedEigenvectorStatements.opL ((𝒜.A.π x).loc (taylorWilesPlace (D := D) Q i)) (l ^ n) (pQ (D := D) Q i) (uQ (D := D) Q i) s y') =
        (act (MvPolynomial.X (FramedDeformation.GeneralizedEigenvectorStatements.gv (I := PlacesAwayFromTaylorWiles D Q) i s))).baseChange (Ql l) (g.comp (p.comp (φ j)) y') := by
    intro j s y' hy'
    apply hinj
    simp only [LinearMap.comp_apply]
    rw [hkΦ j _ (hLF.1 s y' hy'), kap_op 𝒜 Q n hy act hR i s, hkΦ j y' hy']
    exact phi_op 𝒜 Q n i ((𝒜.A.π x).loc (taylorWilesPlace (D := D) Q i)) (p.comp (φ j)) (heq j) s y'
  have hadm := LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL (taylorWilesPlace (D := D) Q i) ((𝒜.A.π x).loc (taylorWilesPlace (D := D) Q i)).π hρ.1 hρ.2
  obtain ⟨W0, hW0, hW0'⟩ := hadm.2 (SymplecticTransfer.PrincipalCongruenceSubgroupGL (taylorWilesPlace (D := D) Q i) (Fin m) 1) TameTaylorWilesSystems.S1.isOpen_principalCongruenceGL_one
  have hZfd : FiniteDimensional ℂ (TameTaylorWilesSystems.Iso ((𝒜.A.π x).loc (taylorWilesPlace (D := D) Q i)).π (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q i) m (l ^ n)) 1) := by
    have hle : TameTaylorWilesSystems.Iso ((𝒜.A.π x).loc (taylorWilesPlace (D := D) Q i)).π (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q i) m (l ^ n)) 1 ≤ W0 := fun z hz => hW0' z fun j hj => by
      have e1 := TameTaylorWilesSystems.S1.mem_Iso.1 hz j (hKc (TameTaylorWilesSystems.S1.principalCongruenceGL_one_le hj))
      simpa using e1
    exact Submodule.finiteDimensional_of_le hle
  have hA : ∀ s t, (act (MvPolynomial.X (FramedDeformation.GeneralizedEigenvectorStatements.gv (I := PlacesAwayFromTaylorWiles D Q) i s))).baseChange (Ql l) *
      (act (MvPolynomial.X (FramedDeformation.GeneralizedEigenvectorStatements.gv (I := PlacesAwayFromTaylorWiles D Q) i t))).baseChange (Ql l) =
      (act (MvPolynomial.X (FramedDeformation.GeneralizedEigenvectorStatements.gv (I := PlacesAwayFromTaylorWiles D Q) i t))).baseChange (Ql l) *
      (act (MvPolynomial.X (FramedDeformation.GeneralizedEigenvectorStatements.gv (I := PlacesAwayFromTaylorWiles D Q) i s))).baseChange (Ql l) := by
    intro s t
    rw [← LinearMap.baseChange_mul, ← LinearMap.baseChange_mul, ← map_mul, ← map_mul, mul_comm]
  have hvs : v = ∑ j, g.comp (p.comp (φ j)) (y j) := by
    apply hinj
    rw [map_sum]
    simp only [LinearMap.comp_apply]
    rw [Finset.sum_congr rfl fun j _ => hkΦ j (y j) (hyZ j), ← map_sum, ← hsum,
      hp1 _ (Submodule.subset_span ⟨1, by simp⟩)]
  obtain ⟨z', hz', hv'⟩ := hE (Ql l) ι.symm (Fin m ⊕ Fin m) ((𝒜.A.π x).loc (taylorWilesPlace (D := D) Q i)).Y (Ql l ⊗[OE E] TaylorWilesIntegralForms 𝒜 Q n)
    (FramedDeformation.GeneralizedEigenvectorStatements.opL ((𝒜.A.π x).loc (taylorWilesPlace (D := D) Q i)) (l ^ n) (pQ (D := D) Q i) (uQ (D := D) Q i))
    (fun s => (act (MvPolynomial.X (FramedDeformation.GeneralizedEigenvectorStatements.gv (I := PlacesAwayFromTaylorWiles D Q) i s))).baseChange (Ql l))
    (TameTaylorWilesSystems.Iso ((𝒜.A.π x).loc (taylorWilesPlace (D := D) Q i)).π (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q i) m (l ^ n)) 1) hZfd hA hLF.1 hLF.2 N (fun j => g.comp (p.comp (φ j))) hint
    (fun s => χ (FramedDeformation.GeneralizedEigenvectorStatements.gv (I := PlacesAwayFromTaylorWiles D Q) i s)) v y hyZ hvs (fun s => hgen _)
  refine ⟨N, fun j => g.comp (p.comp (φ j)), z', fun j => ⟨(hz' j).1, ?_⟩, hv', fun j y' hy' s => hint j s y' hy'⟩
  refine Submodule.mem_iInf _ |>.2 fun s => ?_
  simpa using (hz' j).2 s

end FramedDeformation.IwahoriReductionProof
end
end
section

noncomputable section
namespace FramedDeformation.StabiliserProjection

variable {k : Type} [Field k] {e : ℂ ≃+* k} {H Y M : Type} [Group H] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup M] [Module k M]

def img (φ : Y →ₛₗ[e.toRingHom] M) : Submodule k M where
  carrier := Set.range φ
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add φ a b⟩
  zero_mem' := ⟨0, map_zero φ⟩
  smul_mem' := by
    rintro c _ ⟨a, rfl⟩
    refine ⟨e.symm c • a, ?_⟩
    rw [φ.map_smulₛₗ]
    simp

theorem mem_img (φ : Y →ₛₗ[e.toRingHom] M) {z : M} : z ∈ img φ ↔ ∃ y, φ y = z := Iff.rfl

theorem stab_sup (σ : Representation k H M) {A B : Submodule k M}
    (hA : ∀ h, ∀ z ∈ A, σ h z ∈ A) (hB : ∀ h, ∀ z ∈ B, σ h z ∈ B) :
    ∀ h, ∀ z ∈ A ⊔ B, σ h z ∈ A ⊔ B := by
  intro h z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
  rw [map_add]
  exact Submodule.add_mem_sup (hA h a ha) (hB h b hb)

theorem stab_range (ρ : Representation ℂ H Y) (σ : Representation k H M)
    (φ : Y →ₛₗ[e.toRingHom] M) (hφ : ∀ h y, φ (ρ h y) = σ h (φ y)) :
    ∀ h, ∀ z ∈ img φ, σ h z ∈ img φ := by
  intro h z hz
  obtain ⟨y, rfl⟩ := (mem_img φ).1 hz
  exact (mem_img φ).2 ⟨ρ h y, hφ h y⟩

theorem simple_meet (ρ : Representation ℂ H Y) (σ : Representation k H M)
    (hirr : ∀ W : Submodule ℂ Y, (∀ h, ∀ y ∈ W, ρ h y ∈ W) → W = ⊥ ∨ W = ⊤)
    (φ : Y →ₛₗ[e.toRingHom] M) (hφ : ∀ h y, φ (ρ h y) = σ h (φ y))
    (W : Submodule k M) (hW : ∀ h, ∀ z ∈ W, σ h z ∈ W) :
    img φ ≤ W ∨ Disjoint W (img φ) := by
  rcases hirr (W.comap φ) (fun h y hy => by
      rw [Submodule.mem_comap] at hy ⊢
      rw [hφ]
      exact hW h _ hy) with h0 | h1
  · right
    rw [Submodule.disjoint_def]
    intro z hzW hz
    obtain ⟨y, rfl⟩ := (mem_img φ).1 hz
    have hy : y ∈ W.comap φ := hzW
    rw [h0] at hy
    rw [(Submodule.mem_bot ℂ).1 hy, map_zero]
  · left
    intro z hz
    obtain ⟨y, rfl⟩ := (mem_img φ).1 hz
    have hy : y ∈ W.comap φ := by rw [h1]; trivial
    exact hy

theorem greedy (ρ : Representation ℂ H Y) (σ : Representation k H M)
    (hirr : ∀ W : Submodule ℂ Y, (∀ h, ∀ y ∈ W, ρ h y ∈ W) → W = ⊥ ∨ W = ⊤)
    {N : ℕ} (φ : Fin N → (Y →ₛₗ[e.toRingHom] M)) (hφ : ∀ j h y, φ j (ρ h y) = σ h (φ j y))
    (V : Submodule k M) (hV : ∀ h, ∀ z ∈ V, σ h z ∈ V) (s : Finset (Fin N)) :
    ∃ C : Submodule k M, (∀ h, ∀ z ∈ C, σ h z ∈ C) ∧ Disjoint V C ∧
      ∀ j ∈ s, img (φ j) ≤ V ⊔ C := by
  classical
  refine Finset.induction_on s ?_ ?_
  · refine ⟨⊥, fun h z hz => ?_, disjoint_bot_right, fun j hj => absurd hj (Finset.notMem_empty j)⟩
    rw [(Submodule.mem_bot k).1 hz, map_zero]
    exact zero_mem _
  · intro j s _ ih
    obtain ⟨C, hC, hd, hs⟩ := ih
    rcases simple_meet ρ σ hirr (φ j) (hφ j) (V ⊔ C) (stab_sup σ hV hC) with h1 | h2
    · refine ⟨C, hC, hd, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h1
      · exact hs i hi
    · refine ⟨C ⊔ img (φ j), stab_sup σ hC (stab_range ρ σ (φ j) (hφ j)),
        hd.disjoint_sup_right_of_disjoint_sup_left h2, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact le_sup_right.trans (sup_le_sup_left le_sup_right _)
      · exact (hs i hi).trans (sup_le_sup_left le_sup_left _)

end FramedDeformation.StabiliserProjection
end
end
section

noncomputable section
namespace FramedDeformation.PrjMain

variable {k : Type} [Field k] {H M : Type} [Group H] [AddCommGroup M] [Module k M]

theorem proj_of_compl (σ : Representation k H M) (V C : Submodule k M)
    (hV : ∀ h, ∀ z ∈ V, σ h z ∈ V) (hC : ∀ h, ∀ z ∈ C, σ h z ∈ C) (hd : Disjoint V C) :
    ∃ p : M →ₗ[k] M, (∀ z ∈ V, p z = z) ∧ (∀ z, p z ∈ V) ∧
      ∀ h, ∀ x ∈ V ⊔ C, p (σ h x) = σ h (p x) := by
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (V ⊔ C)
  have hc : IsCompl V (C ⊔ D) :=
    ⟨hd.disjoint_sup_right_of_disjoint_sup_left hD.1, by
      rw [codisjoint_iff, ← sup_assoc]
      exact hD.2.eq_top⟩
  have hvc : ∀ v ∈ V, ∀ c ∈ C, (Submodule.projectionOnto V (C ⊔ D) hc (v + c) : M) = v := by
    intro v hv c hcm
    rw [map_add, Submodule.projectionOnto_apply_of_mem_left hc hv,
      Submodule.projectionOnto_apply_of_mem_right hc (Submodule.mem_sup_left hcm), add_zero]
  refine ⟨V.subtype ∘ₗ Submodule.projectionOnto V (C ⊔ D) hc, fun z hz => ?_, fun z => ?_,
    fun h x hx => ?_⟩
  · simpa using hvc z hz 0 (zero_mem C)
  · exact (Submodule.projectionOnto V (C ⊔ D) hc z).2
  · obtain ⟨v, hv, c, hcm, rfl⟩ := Submodule.mem_sup.1 hx
    simp only [LinearMap.comp_apply, Submodule.coe_subtype]
    rw [hvc v hv c hcm, map_add, hvc _ (hV h v hv) _ (hC h c hcm)]

end FramedDeformation.PrjMain

theorem FramedDeformation.GeRSt.proj_holds : FramedDeformation.GeRSt.T.Proj := by
  intro k _ e H Y M _ _ _ _ _ ρ σ hirr N φ hφ V hV _
  obtain ⟨C, hC, hd, hs⟩ := FramedDeformation.StabiliserProjection.greedy ρ σ hirr φ hφ V hV Finset.univ
  obtain ⟨p, hpV, hpin, hpc⟩ := FramedDeformation.PrjMain.proj_of_compl σ V C hV hC hd
  have hmem : ∀ j y, φ j y ∈ V ⊔ C := fun j y => hs j (Finset.mem_univ j) ⟨y, rfl⟩
  exact ⟨p, hpV, fun j y => hpin _, fun j h y => hpc h _ (hmem j y)⟩

end
end
section

open scoped Classical
open Polynomial

noncomputable section
namespace FramedDeformation.FiniteOrderGenEigenspace

section alg
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem aeval_sub (T : Module.End ℂ V) (c : ℂ) : aeval T (X - C c) = T - c • 1 := by
  simp [Algebra.algebraMap_eq_smul_one]

theorem kill_mul (T : Module.End ℂ V) (p a : ℂ[X]) (y : V) (h : aeval T p y = 0) : aeval T (a * p) y = 0 := by
  rw [map_mul, Module.End.mul_apply, h, map_zero]

theorem gen_eig_fin (T : Module.End ℂ V) {M : ℕ} (hM : 0 < M) (c : ℂ) (y : V) (h1 : (T ^ M) y = y)
    (h2 : ∃ n : ℕ, ((T - c • 1) ^ n) y = 0) : T y = c • y := by
  obtain ⟨n, hn⟩ := h2
  set f : ℂ[X] := X ^ M - 1 with hf
  have hfy : aeval T f y = 0 := by simp [hf, h1]
  have hpy : aeval T ((X - C c) ^ n) y = 0 := by rw [map_pow, aeval_sub]; exact hn
  suffices hs : aeval T (X - C c) y = 0 by
    rw [aeval_sub] at hs; rw [LinearMap.sub_apply, sub_eq_zero] at hs; simpa using hs
  by_cases hc : f.eval c = 0
  · have hc0 : c ≠ 0 := by
      rintro rfl; simp [hf, zero_pow hM.ne'] at hc
    have hd : f.derivative.eval c ≠ 0 := by
      simp only [hf, derivative_sub, derivative_one, sub_zero, derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X]
      exact mul_ne_zero (by exact_mod_cast hM.ne') (pow_ne_zero _ hc0)
    have hco := (isCoprime_of_is_root_of_eval_derivative_ne_zero f c hd).pow_left (m := n)
    obtain ⟨a, b, hab⟩ := hco
    have hdec : f = (X - C c) * (f /ₘ (X - C c)) := by
      have := modByMonic_add_div f (X - C c)
      rw [modByMonic_X_sub_C_eq_C_eval, hc, C_0, zero_add] at this
      exact this.symm
    have key : X - C c = a * (X - C c) * (X - C c) ^ n + b * f := by
      calc X - C c = (X - C c) * (a * (X - C c) ^ n + b * (f /ₘ (X - C c))) := by rw [hab, mul_one]
        _ = a * (X - C c) * (X - C c) ^ n + b * ((X - C c) * (f /ₘ (X - C c))) := by ring
        _ = _ := by rw [← hdec]
    rw [key, map_add, LinearMap.add_apply, kill_mul T _ _ y hpy, kill_mul T _ _ y hfy, add_zero]
  · have hco : IsCoprime (X - C c) f := by
      refine (irreducible_X_sub_C c).coprime_iff_not_dvd.2 fun hd => hc ?_
      exact (dvd_iff_isRoot).1 hd
    obtain ⟨a, b, hab⟩ := hco.pow_left (m := n)
    have hy : y = 0 := by
      have := congrArg (fun p => aeval T p y) hab
      simp only [map_add, LinearMap.add_apply, map_one, Module.End.one_apply] at this
      rw [kill_mul T _ _ y hpy, kill_mul T _ _ y hfy, add_zero] at this
      exact this.symm
    rw [hy, map_zero]
end alg
end FramedDeformation.FiniteOrderGenEigenspace
end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.DiamondCommutation₂
open FramedDeformation.GeneralizedEigenvectorStatements FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements

section loc
variable {K : Fld} [NumberField K] {w : TameTaylorWilesSystems.Pl K} {m : ℕ}

theorem hk_eq {Y : Type} [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ (TameTaylorWilesSystems.Gv w m) Y)
    (U : Subgroup (TameTaylorWilesSystems.Gv w m)) (g : TameTaylorWilesSystems.Gv w m) : TameTaylorWilesSystems.hkR ρ U U 1 g = NormFunctor.hkG ρ U U g := by
  simp [NormFunctor.hkG, TameTaylorWilesSystems.hkR]

theorem diagonalPower_comm (a b : (TameTaylorWilesSystems.Fv w)ˣ) (n n' : Fin m → ℤ) :
    TameTaylorWilesSystems.uniformiserDiagonal₂ a n * TameTaylorWilesSystems.uniformiserDiagonal₂ b n' = TameTaylorWilesSystems.uniformiserDiagonal₂ b n' * TameTaylorWilesSystems.uniformiserDiagonal₂ a n :=
  Units.ext (by simp [TameTaylorWilesSystems.uniformiserDiagonal₂, Matrix.diagonal_mul_diagonal, mul_comm])

theorem diagonalPowerOnSet_mul_comm (a b : (TameTaylorWilesSystems.Fv w)ˣ) (S S' : Finset (Fin m)) :
    TameTaylorWilesSystems.diagonalPowerOnSet a S * TameTaylorWilesSystems.diagonalPowerOnSet b S' = TameTaylorWilesSystems.diagonalPowerOnSet b S' * TameTaylorWilesSystems.diagonalPowerOnSet a S := diagonalPower_comm _ _ _ _

variable (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) w)) {M : ℕ} {ϖ u : (TameTaylorWilesSystems.Fv w)ˣ}

theorem opL_mem (hT : NormFunctor.TaylorWilesLocalData₂ M ϖ u) (s : Fin m ⊕ Fin m) {y : ρ.Y} (hy : y ∈ TameTaylorWilesSystems.Iso ρ.π (NormFunctor.IwahoriPowerSubgroup w m M) 1) :
    opL ρ M ϖ u s y ∈ TameTaylorWilesSystems.Iso ρ.π (NormFunctor.IwahoriPowerSubgroup w m M) 1 := by
  rw [NormFunctor.IwahoriNormalityHecke.iso_eq] at hy ⊢
  cases s with
  | inl k => exact NormFunctor.IwahoriNormalityHecke.iwahori_apply_mem_fixed_iwahoriPowerSubgroup ρ.π (NormFunctor.IwahoriNormalityHecke.diagonalUnitAt_mem_iwahori hT.unit k) hy
  | inr k =>
    show TameTaylorWilesSystems.hkR ρ.π _ _ 1 _ y ∈ _
    rw [hk_eq]
    have := NormFunctor.IwahoriNormalityHecke.fin_k (v := w) (m := m) (M := M) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m (k.val + 1)))
    exact NormFunctor.PowerSubgroupFixedVectors.heckeOperator_apply_mem_fixed ρ.π hy

theorem opL_inl_inr_comm (hT : NormFunctor.TaylorWilesLocalData₂ M ϖ u) (k j : Fin m) {y : ρ.Y} (hy : y ∈ TameTaylorWilesSystems.Iso ρ.π (NormFunctor.IwahoriPowerSubgroup w m M) 1) :
    opL ρ M ϖ u (Sum.inl k) (opL ρ M ϖ u (Sum.inr j) y) = opL ρ M ϖ u (Sum.inr j) (opL ρ M ϖ u (Sum.inl k) y) := by
  rw [NormFunctor.IwahoriNormalityHecke.iso_eq] at hy
  show ρ.π _ (TameTaylorWilesSystems.hkR ρ.π _ _ 1 _ y) = TameTaylorWilesSystems.hkR ρ.π _ _ 1 _ (ρ.π _ y)
  rw [hk_eq, ← NormFunctor.IwahoriNormalityHecke.heckeOperator_iwahoriPower_mul_left ρ.π (NormFunctor.IwahoriNormalityHecke.diagonalUnitAt_mem_iwahori hT.unit k) _ hy,
    ← NormFunctor.IwahoriNormalityHecke.heckeOperator_iwahoriPower_mul_right ρ.π (NormFunctor.IwahoriNormalityHecke.diagonalUnitAt_mem_iwahori hT.unit k) _ hy]
  have e : NormFunctor.diagonalUnitAt u k * TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m (j.val + 1)) = TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m (j.val + 1)) * NormFunctor.diagonalUnitAt u k :=
    diagonalPowerOnSet_mul_comm _ _ _ _
  rw [e]

theorem opL_inl_inl_comm (k j : Fin m) (y : ρ.Y) :
    opL ρ M ϖ u (Sum.inl k) (opL ρ M ϖ u (Sum.inl j) y) = opL ρ M ϖ u (Sum.inl j) (opL ρ M ϖ u (Sum.inl k) y) := by
  show ρ.π _ (ρ.π _ y) = ρ.π _ (ρ.π _ y)
  rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
  congr 2
  exact diagonalPowerOnSet_mul_comm _ _ _ _
end loc

theorem lFin (hU : FramedDeformation.GeLSt.T.UOperatorsCommute₂) : FramedDeformation.GeneralizedEigenvectorStatements.T.LocalOperatorsPreserveCommute := by
  intro K _ w m ρ M ϖ u _ hT
  refine ⟨fun s y hy => opL_mem ρ hT s hy, fun s t y hy => ?_⟩
  cases s with
  | inl k =>
    cases t with
    | inl j => exact opL_inl_inl_comm ρ k j y
    | inr j => exact opL_inl_inr_comm ρ hT k j hy
  | inr k =>
    cases t with
    | inl j => exact (opL_inl_inr_comm ρ hT j k hy).symm
    | inr j => exact hU K w m ρ M ϖ u hT k j y hy
end FramedDeformation.DiamondCommutation₂
end
end
section

open scoped Matrix Classical NumberField

noncomputable section

theorem FramedDeformation.uComm_holds : FramedDeformation.GeLSt.T.UOperatorsCommute₂ := by
  intro K _ w m ρ M ϖ u hT j k y hy
  show TameTaylorWilesSystems.hkR _ _ _ 1 _ (TameTaylorWilesSystems.hkR _ _ _ 1 _ y) = TameTaylorWilesSystems.hkR _ _ _ 1 _ (TameTaylorWilesSystems.hkR _ _ _ 1 _ y)
  simp only [FramedDeformation.LocalFactorTranslation.heckeOp_trivial_char_eq_doubleCosetOp]
  exact FramedDeformation.IwahoriPowerDiagonalHecke.u_comm _ hT.unif (j.val + 1) (k.val + 1) ((FramedDeformation.LocalFactorTranslation.iso_fix _ _).1 hy)

end
end
section

theorem FramedDeformation.triB_holds : FramedDeformation.JacquetTriangularityStatements.T.UnipotentPermMatrixLemma := by
  intro F _ _ v m s s' ϖ N b j hϖ hN1 hN2 hN0 hb hj hE
  exact FramedDeformation.IwahoriLexTriangularity.tri_core hϖ hN1 hN2 hN0 hb hj hE

end
