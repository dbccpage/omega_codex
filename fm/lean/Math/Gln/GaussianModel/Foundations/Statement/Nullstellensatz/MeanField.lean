import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.Constants
import Gln.GaussianModel.Foundations.Flag.Main

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Equiv Filter Topology Set
open scoped BigOperators

variable {K L : Lin} [Sited K] [Sited L]

structure Spins where
  Q : Type
  [countable : Countable Q]
  site : ℕ × Q ↪ Site

attribute [instance] Spins.countable

namespace Spins
variable (P : Spins)

def sites (A : Set ℕ) : Set Site := P.site '' (Prod.fst ⁻¹' A)

def move (π : Perm ℕ) : Perm Site := Perm.viaEmbedding (π.prodCongr (.refl P.Q)) P.site

abbrev copy (n : ℕ) : Emb L L := perm (P.move (swap 0 n))

abbrev shuffle {m : ℕ} (π : Perm (Fin m)) : Emb L L := perm (P.move (π.viaEmbedding Fin.valEmbedding))

def power (X : L.Sub Unit) (d : ℕ) : L.Sub Unit := (Finset.range d).inf fun n => P.copy n X

def hilbert (Z : ℕ → K.Sub Unit) (m : ℕ) : K.Sub Unit :=
  (Finset.Icc 1 m).inf fun d => Finset.univ.inf fun π : Perm (Fin m) => P.shuffle π (Z d)

def Solves (Z : ℕ → K.Sub Unit) (j : SitedFieldEmbedding K L) (X : L.Sub Unit) : Prop := On (P.sites {0}) X ∧ ∀ d ≥ 1, P.power X d ≤ j (Z d)

end Spins

def MaximalRankOfSolutions : Prop := ∀ (K : Lin) [Tensor K] [Complete K], Rich K → ∀ (P : Spins) (Z : ℕ → K.Sub Unit),
  (∀ d ≥ 1, On (P.sites (Iio d)) (Z d)) → ∃ (E : Extension K) (X : E.Ω.Sub Unit), E.IsFlat ∧ P.Solves Z E.j X ∧
    Tendsto (fun m : ℕ => rk (P.hilbert Z m) ^ (m : ℝ)⁻¹) atTop (𝓝 (rk X)) ∧
    ∀ (E' : Extension K) (X' : E'.Ω.Sub Unit), P.Solves Z E'.j X' → rk X' ≤ rk X

abbrev RankOneConstantFlag (L : Lin) [Ranked L] := Flag (L.Sub Unit)

abbrev img {K L : Lin} [Ranked K] [Ranked L] {ι : Type} [Finite ι] (φ : Emb K L) (y : Flag (K.Sub ι)) : Flag (L.Sub ι) := y.map (.ofEmb φ)

structure IsState (S : Set Site) (ρ : RankOneConstantFlag L) : Prop where
  «on» : ∀ t, On S (ρ t)
  bounded : ∃ b, ρ.LawSupportedIn (Icc 0 b)
  mean : ρ.mean = 1

def entropy {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (ρ : Flag α) : ℝ := ∫ x, Real.negMulLog x ∂ρ.law

def times {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (y z : Flag α) : Flag α :=
  Classical.epsilon (IsLeast {w : Flag α | ∀ a ≥ 0, ∀ b ≥ 0, y a ⊓ z b ≤ w (a * b)})

namespace Spins
variable (P : Spins)

def statePower (ρ : RankOneConstantFlag L) : ℕ → RankOneConstantFlag L
  | 0 => .const 1
  | d + 1 => times (statePower ρ d) (img (P.copy d) ρ)

structure IsTest (d : ℕ) (C : RankOneConstantFlag K) : Prop where
  «on» : ∀ t, On (P.sites (Ici d))ᶜ (C t)
  bounded : ∃ a b, C.LawSupportedIn (Icc a b)

def Φ (d : ℕ) (C ρ : RankOneConstantFlag L) : ℝ := entropy ρ + Flag.pair (P.statePower ρ d) C

def Φs (m : ℕ) (C σ : RankOneConstantFlag L) : ℝ := entropy σ + m * 𝔼 π : Perm (Fin m), Flag.pair σ (img (P.shuffle π) C)

def freeEnergy (C : RankOneConstantFlag K) (m : ℕ) : ℝ := sSup (P.Φs m C '' {σ | IsState (P.sites (Iio m)) σ}) / m

def Maximises (d : ℕ) (C : RankOneConstantFlag K) (j : SitedFieldEmbedding K L) (ρ : RankOneConstantFlag L) : Prop := IsState (P.sites {0}) ρ ∧
  ∀ (E : Extension K) (ρ' : RankOneConstantFlag E.Ω), IsState (P.sites {0}) ρ' → P.Φ d (img E.j.toEmb C) ρ' ≤ P.Φ d (img j.toEmb C) ρ

end Spins

def FlatVariationalPrinciple : Prop := ∀ (K : Lin) [Tensor K] [Complete K], Rich K → ∀ (P : Spins) (d : ℕ) (C : RankOneConstantFlag K) (a β : ℝ),
  P.IsTest d C → C.LawSupportedIn (Icc a (a + β)) → ∃ (E : Extension K) (ρ : RankOneConstantFlag E.Ω), E.IsFlat ∧ P.Maximises d C E.j ρ ∧
    ρ.LawSupportedIn (Icc 0 (Real.exp (d * β))) ∧ Tendsto (P.freeEnergy C) atTop (𝓝 (P.Φ d (img E.j.toEmb C) ρ))

end GaussianFoundations.Nullstellensatz
