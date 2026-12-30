import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.GroupCohomologyStatement
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Defs
import Gln.Functoriality.SmallRank.Statements.VanishingBelowMiddleDegree.Statement
open NumberField
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open MiddleDegreeVanishing (HasImagQuadraticSplitAtTwo KillsBelow Reps SplitsCompletelyIn)
open IwahoriModel.VH (UUa rationalToAdelicUnitary₂ IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level dbl)
def genericHeckeElement₂ {T : Type} [CommRing T] (ℓ : ℕ) (t : ℕ → T) : T :=
  (∏ i ∈ Finset.Icc 1 (2 * Rank.r), ((ℓ : T) ^ i - 1)) * MvPolynomial.aeval t (UnitarySimilitudeShimura.CC.Pres (2 * Rank.r) ℓ)
def DeepAt {F : Type} [Field F] [NumberField F] (p : ℕ) (J' J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) : Prop :=
  ∀ w, J' w ≤ J w ∧ ((p : 𝓞 F) ∉ w.asIdeal → J' w = J w) ∧ (∀ a ∈ J w, ∀ x ∈ J' w, a * x * a⁻¹ ∈ J' w) ∧
    ∃ e : ℕ, (J' w).relIndex (J w) = p ^ e
def Van : Prop := ∀ d : ℕ, ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], HasImagQuadraticSplitAtTwo F → UnitaryLift.Unr F →
  Fintype.card (InfinitePlace F) = d → (1 < Rank.r ∨ 1 < d) → ∀ (p : ℕ), p.Prime →
  ∀ (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))), IsLev J →
  ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → SplitsCompletelyIn F ℓ →
  ∀ (k : ℕ) (J' : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))), IsLev J' → DeepAt p J' J →
  ∀ (ι : Type) [Fintype ι] (w : ι → Pl F) (j : ∀ v, GL (Fin (2 * Rank.r)) (Fv F (w v)) →* UUa F), Reps ℓ w →
  (∀ v, IsLocalUnitaryEmbedding (w v) (j v)) → ∀ (T : Type) [CommRing T] [Algebra (ZMod (p ^ k)) T]
  (a : (Level.triv (ZMod (p ^ k)) (unitaryProductLevel₂ J')).Act T) (t : ι → ℕ → T), (∀ v, t v 0 = 1) →
  (∀ v i, 1 ≤ i → i ≤ 2 * Rank.r → ∃ δ, IwahoriModel.IsUniformiserDiagonal (w v) i δ ∧
    a.op (t v i) - dbl (ZMod (p ^ k)) (j v) (SymplecticTransfer.IntegralGLSubgroup (w v) (Fin (2 * Rank.r))) δ ∈
      (Level.triv (ZMod (p ^ k)) (unitaryProductLevel₂ J')).ideal) →
  KillsBelow a (ZMod (p ^ k)) (rationalToAdelicUnitary₂ F) ((∏ v, genericHeckeElement₂ ℓ (t v)) ^ N) (Rank.r ^ 2 * d)
end UnitaryVanishing
