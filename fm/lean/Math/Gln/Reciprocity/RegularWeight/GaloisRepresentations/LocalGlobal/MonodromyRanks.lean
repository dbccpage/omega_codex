import Gln.Functoriality.SmallRank.Statements.SymmetricPowerDeduction.LocalParameters
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LocalParameters
section

namespace PhiModuleTheory.N
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc
variable {l : SymmetricPowerDeduction.Loc}

def rkP (l : SymmetricPowerDeduction.Loc) (k : ℕ) (φ : l.Par) : ℕ := (φ.map fun a => l.dim (l.cu a.1) * (l.len a.1 - k)).sum

def SegInj (l : SymmetricPowerDeduction.Loc) : Prop := ∀ a b : l.Irr, l.cu a = l.cu b → l.len a = l.len b → a = b

def MonodromyRankComparison : Prop := ∀ (l : SymmetricPowerDeduction.Loc) (φ ψ : l.Par), l.Laws → SegInj l → (∀ a, 0 < l.dim (l.cu a)) →
  sup φ = sup ψ → Unlinked ψ → (∀ k, rkP l k φ ≤ rkP l k ψ) ∧ ((∀ k, rkP l k φ = rkP l k ψ) → φ = ψ)
end PhiModuleTheory.N
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory

namespace PhiModuleTheory.N
noncomputable section
variable {l n : ℕ} [Fact l.Prime]

def HasNoCyclotomicTwistIntertwiner (x : Pt) (r : G → Mat n (Ql l)) : Prop :=
  ∀ T : Mat n (Ql l), (∀ g ∈ x.D, T * r g = eps l g • (r g * T)) → T = 0

variable (l n) in
def MonodromyRankFromParameter : Prop := ∀ (x : Pt) (ι : Ql l ≃+* ℂ) (r : G → Mat n (Ql l)) (k : ℕ), (∃ V, IsAttachedWeilDeligne x.k x.P r V) →
  Module.finrank (Ql l) (LinearMap.range ((wd x.k x.P r).N ^ k).mulVecLin) = rkP (locOf x) k (wdPar x ι r)
variable (l n) in
def MonEq : Prop := ∀ (x : Pt) (ι : Ql l ≃+* ℂ) (r r' : G → Mat n (Ql l)) (U : Subgroup G) (X : GL (Fin n) (Ql l)),
  (∃ V, IsAttachedWeilDeligne x.k x.P r V) → (∃ V, IsAttachedWeilDeligne x.k x.P r' V) → IsOpen (U : Set G) →
  (∀ g ∈ U, g ∈ LocalInertiaGroup x.k x.P → r' g = X.val * r g * X⁻¹.val) →
  ∀ k, rkP (locOf x) k (wdPar x ι r) = rkP (locOf x) k (wdPar x ι r')
variable (l n) in
def GenericImpliesUnlinked₂ : Prop := ∀ (x : Pt) (ι : Ql l ≃+* ℂ) (r : G → Mat n (Ql l)), (l : Zb) ∉ x.P → ContinuousOn r x.D →
  (∃ V, IsAttachedWeilDeligne x.k x.P r V) →
  (∀ a ∈ x.D, ∀ b ∈ x.D, r (a * b) = r a * r b) → HasNoCyclotomicTwistIntertwiner x r → SymmetricPowerDeduction.Loc.Unlinked (wdPar x ι r)
variable (l n) in
def SGs : Prop := ∀ (x : Pt) (ι : Ql l ≃+* ℂ) (r : G → Mat n (Ql l)) (c : ℝ), (l : Zb) ∉ x.P → ContinuousOn r x.D →
  (∃ V, IsAttachedWeilDeligne x.k x.P r V) →
  (∀ a ∈ x.D, ∀ b ∈ x.D, r (a * b) = r a * r b) → (∀ g ∈ x.D, IsUnit (r g)) →
  SymmetricPowerDeduction.Loc.Small (SymmetricPowerDeduction.Loc.shift c (wdPar x ι r)) → HasNoCyclotomicTwistIntertwiner x r
end
end PhiModuleTheory.N
end
