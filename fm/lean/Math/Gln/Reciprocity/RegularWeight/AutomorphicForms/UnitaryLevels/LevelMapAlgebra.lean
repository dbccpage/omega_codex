import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.RestrictionAndNorms
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open NormFunctor (IwahoriPowerSubgroupPi piQ diamondElementPi)
open Classicality Classicality.SectionRestrictionMapDefs Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
def RcLev : Prop := ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 =>
  ∀ n, ∀ k ∈ (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)),
    ∃ k' ∈ (𝒬t.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)), k'.1 = (𝒢.sA k).1
def LeviSectionDiamond : Prop := ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 =>
  ∀ n (i : Fin q) (a : Fin Rank.r),
    (𝒢.sA ((𝒬₂.D n).j (diamondElementPi (Λ₂.u n) (Fin.castAdd q i, a)))).1 = ((𝒬t.D n).j (diamondElementPi (Λ.u n) (i, posB _ false a))).1 ∧
    (𝒢.sA ((𝒬₂.D n).j (diamondElementPi (Λ₂.u n) (Fin.natAdd q i, a.rev)))).1 = ((𝒬t.D n).j (diamondElementPi (Λ.u n) (i, posB _ true a)))⁻¹.1
def LeviProjectionRational : Prop := ∀ [Rank] (L : Fld) [NumberField L] [IsCMField L] (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r)
  (π : siegel L →* GLq L Rank.r), WeightedShifting.IsSiegelProjection prA → WeightedShifting.IsSiegelProjection π → ∀ γ, prA (siegelRationalToAdelic L γ) = rationalToAdelicGL₅ L Rank.r (π γ)
def RcTr : Prop := ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 =>
  ∀ (A : Type) [CommRing A] (J : Ideal A) (ρ : ∀ n, 𝒬t.R J n →+* 𝒬₂.R J n), IsRho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J ρ →
    ∀ n (i : Fin q) (k : ℕ), k ≤ 2 * Rank.r →
      (∏ a ∈ TameTaylorWilesSystems.firstS Rank.r Rank.r, (𝒬₂.t J n (Fin.natAdd q i, a) : 𝒬₂.R J n)) *
          ρ n (∏ a ∈ TameTaylorWilesSystems.firstS (2 * Rank.r) k, (𝒬t.t J n (i, a) : 𝒬t.R J n)) =
        (∏ a ∈ TameTaylorWilesSystems.firstS Rank.r (min k Rank.r), (𝒬₂.t J n (Fin.castAdd q i, a) : 𝒬₂.R J n)) *
          ∏ a ∈ TameTaylorWilesSystems.firstS Rank.r (2 * Rank.r - max k Rank.r), (𝒬₂.t J n (Fin.natAdd q i, a) : 𝒬₂.R J n)
end IntegralDuality
end
end
section

open Matrix
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open IwahoriModel.VH (siegel)
open Classicality Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace ProductSplitReverse

theorem prod_split {M : Type} [CommMonoid M] (m k : ℕ) (F : Fin (2 * m) → M) :
    ∏ a ∈ TameTaylorWilesSystems.firstS (2 * m) k, F a =
      (∏ a ∈ TameTaylorWilesSystems.firstS m (min k m), F (posB m false a)) * ∏ a ∈ TameTaylorWilesSystems.firstS m (k - m), F (posB m true a) := by
  let e : Fin m ⊕ Fin m ≃ Fin (2 * m) := finSumFinEquiv.trans (finCongr (two_mul m).symm)
  simp only [TameTaylorWilesSystems.firstS, Finset.prod_filter]
  rw [← Fintype.prod_equiv e (fun s => if (e s).val < k then F (e s) else 1) _ (fun _ => rfl),
    Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun a _ => ?_
    have h1 : e (Sum.inl a) = posB m false a := by
      apply Fin.ext; simp [e, posB]
    rw [h1]
    have h2 : (posB m false a).val = a.val := by simp [posB]
    rw [h2]
    have := a.2
    split_ifs <;> first | rfl | omega
  · refine Finset.prod_congr rfl fun a _ => ?_
    have h1 : e (Sum.inr a) = posB m true a := by
      apply Fin.ext; simp [e, posB, add_comm]
    rw [h1]
    have h2 : (posB m true a).val = m + a.val := by simp [posB]
    rw [h2]
    have := a.2
    split_ifs <;> first | rfl | omega

theorem prod_rev {M : Type} [CommMonoid M] (m k : ℕ) (hk : k ≤ 2 * m) (f : Fin m → M) :
    ∏ a ∈ TameTaylorWilesSystems.firstS m m, f a =
      (∏ a ∈ TameTaylorWilesSystems.firstS m (k - m), f a.rev) * ∏ a ∈ TameTaylorWilesSystems.firstS m (2 * m - max k m), f a := by
  simp only [TameTaylorWilesSystems.firstS, Finset.prod_filter]
  rw [← Fintype.prod_equiv Fin.revPerm (fun a => if a.rev.val < k - m then f a else 1)
    (fun a => if a.val < k - m then f a.rev else 1) (fun a => by simp), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp only [Fin.val_rev]
  have := a.2
  rw [Nat.max_def]
  split_ifs <;> first | omega | simp

end ProductSplitReverse

theorem leviProjectionRational₂ : LeviProjectionRational := by
  intro _ L _ _ prA π isSiegelProjectionA hπ γ
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  rw [isSiegelProjectionA]
  show ((UnitaryLift.mat γ.1).map (algebraMap L (AutomorphicRepresentationsGL.FiniteAdeles₄ L))) (.inl i) (.inl j) = _
  rw [Matrix.map_apply, ← hπ γ i j]
  rfl

theorem rcTr : RcTr := by
  intro _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 _ _ _ _ _ _ _ _ A _ J ρ hρ n i k hk
  rw [map_prod, ProductSplitReverse.prod_split, ProductSplitReverse.prod_rev Rank.r k hk]
  have hf : ∀ a ∈ TameTaylorWilesSystems.firstS Rank.r (min k Rank.r), ρ n (𝒬t.t J n (i, posB _ false a) : 𝒬t.R J n) =
      (𝒬₂.t J n (Fin.castAdd q i, a) : 𝒬₂.R J n) := fun a _ => (hρ.fst n i a).2
  rw [Finset.prod_congr rfl hf]
  have h1 : (∏ a ∈ TameTaylorWilesSystems.firstS Rank.r (k - Rank.r), (𝒬₂.t J n (Fin.natAdd q i, a.rev) : 𝒬₂.R J n)) *
      ∏ a ∈ TameTaylorWilesSystems.firstS Rank.r (k - Rank.r), ρ n (𝒬t.t J n (i, posB _ true a) : 𝒬t.R J n) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun a _ => ?_
    rw [mul_comm]; exact (hρ.snd n i a).2
  linear_combination ((∏ a ∈ TameTaylorWilesSystems.firstS Rank.r (2 * Rank.r - max k Rank.r), (𝒬₂.t J n (Fin.natAdd q i, a) : 𝒬₂.R J n)) *
    ∏ a ∈ TameTaylorWilesSystems.firstS Rank.r (min k Rank.r), (𝒬₂.t J n (Fin.castAdd q i, a) : 𝒬₂.R J n)) * h1

end IntegralDuality

end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open NormFunctor (IwahoriPowerSubgroupPi piQ diamondElementPi)
open Classicality Classicality.SectionRestrictionMapDefs Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
def RcU : Prop := ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 =>
  ∀ (n : ℕ) (i : Fin q) (k : ℕ) (V : Type) [AddCommGroup V] (f : OpenSiegelOrbit (hU l S Jt) → V) (Y : Multiset (hU l S Jt))
    (Yc YA YB : Multiset (GLa L Rank.r)), 1 ≤ k → k ≤ 2 * Rank.r → (∀ v : V, Ideal.absNorm (Λ.w n i).asIdeal • v = v) →
    (∀ x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), 𝒢.prA x = 1 → ∀ z, f (x • z) = f z) →
    (∀ h ∈ (𝒬t.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)), ∀ z, f (h • z) = f z) →
    (𝒬t.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)) (piQ (Λ.π n) i (TameTaylorWilesSystems.firstS (2 * Rank.r) k)) Y →
    (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)) (piQ (Λ₂.π n) (Fin.natAdd q i) (TameTaylorWilesSystems.firstS Rank.r Rank.r)) Yc →
    (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)) (piQ (Λ₂.π n) (Fin.castAdd q i) (TameTaylorWilesSystems.firstS Rank.r (min k Rank.r))) YA →
    (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)) (piQ (Λ₂.π n) (Fin.natAdd q i) (TameTaylorWilesSystems.firstS Rank.r (2 * Rank.r - max k Rank.r))) YB →
    ∀ g : GLa L Rank.r, (Yc.map fun h' => (Y.map fun h => f (h⁻¹ • siegelSectionPoint 𝒢.sA (hU l S Jt) (g * h'))).sum).sum =
      (YA.map fun h₁ => (YB.map fun h₂ => f (siegelSectionPoint 𝒢.sA (hU l S Jt) (g * h₁ * h₂))).sum).sum
def RcSat : Prop := ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 =>
  ∀ (n : ℕ) (i : 𝒬t.I n) (X₁ X₂ : ℕ → Multiset (GLa L Rank.r)) (V : Type) [AddCommGroup V] (f : OpenSiegelOrbit (hU l S Jt) → V),
    (∀ a ≤ Rank.r, (a = 0 ∧ X₁ a = {1}) ∨ ∃ j, ix₂ n j = ((twistedPlaceIndex n i).1, a, true) ∧ X₁ a = 𝒬₂.X n j) →
    (∀ a ≤ Rank.r, (a = 0 ∧ X₂ a = {1}) ∨ ∃ j, ix₂ n j = (cP (twistedPlaceIndex n i).1, a, false) ∧ X₂ a = 𝒬₂.X n j) →
    (∀ x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), 𝒢.prA x = 1 → ∀ z, f (x • z) = f z) →
    (∀ h ∈ (𝒬t.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)), ∀ z, f (h • z) = f z) →
    ∀ g : GLa L Rank.r, ((𝒬t.X n i).map fun h => f (h⁻¹ • siegelSectionPoint 𝒢.sA (hU l S Jt) g)).sum =
      ∑ a ∈ Finset.range (Rank.r + 1), ∑ b ∈ Finset.range (Rank.r + 1), if a + b = (twistedPlaceIndex n i).2 then
        Ideal.absNorm (twistedPlaceIndex n i).1.asIdeal ^ (a * (Rank.r - b)) •
          ((X₁ a).map fun h₁ => ((X₂ b).map fun h₂ => f (siegelSectionPoint 𝒢.sA (hU l S Jt) (g * h₁ * h₂))).sum).sum else 0
end IntegralDuality
end
end
