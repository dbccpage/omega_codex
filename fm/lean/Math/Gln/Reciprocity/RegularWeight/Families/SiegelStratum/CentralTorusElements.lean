import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.TwistedDatum
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.KonigLemma
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TorusElementCommutation
section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)

theorem tor_mul {N : ℕ} (a b : L.V → Fin N → ℤ) (h : ∀ v i, a v i + b v i = 0) : L.tor a * L.tor b = 1 := by
  funext v
  apply Units.ext
  show Matrix.diagonal (fun i => ((L.ϖ v ^ a v i : (L.K v)ˣ) : L.K v)) *
    Matrix.diagonal (fun i => ((L.ϖ v ^ b v i : (L.K v)ˣ) : L.K v)) = 1
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i
  rw [← Units.val_mul, ← zpow_add, h, zpow_zero, Units.val_one]

theorem tor_comm {N : ℕ} (a : L.V → Fin N → ℤ) (h : ∀ v i j, a v i = a v j) (g : L.G N) : Commute (L.tor a) g := by
  show L.tor a * g = g * L.tor a
  funext v
  apply Units.ext
  show Matrix.diagonal (fun i => ((L.ϖ v ^ a v i : (L.K v)ˣ) : L.K v)) * (g v).val =
    (g v).val * Matrix.diagonal (fun i => ((L.ϖ v ^ a v i : (L.K v)ˣ) : L.K v))
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, h v i j, mul_comm]
end

theorem torusExponent_last {V : Type} {m : ℕ} (v w : V × Bool) (i : Fin m) :
    exG (.inr (.inl (v, Fin.last m)) : IxG V m) w i = if w = v then 1 else 0 := by
  simp [exG, i.isLt]

theorem torusExponent_inv {V : Type} {m : ℕ} (v w : V × Bool) (i : Fin m) :
    exG (.inr (.inr v) : IxG V m) w i = if w = v then -1 else 0 := rfl

theorem torusExponent_last_add_inv {V : Type} {m : ℕ} (v w : V × Bool) (i : Fin m) :
    exG (.inr (.inl (v, Fin.last m)) : IxG V m) w i + exG (.inr (.inr v) : IxG V m) w i = 0 := by
  rw [torusExponent_last, torusExponent_inv]; split_ifs <;> simp

theorem algebraMap_powerSeries_eq_C₂ {l : ℕ} [Fact l.Prime] (E : Cf l) (z : ℤ_[l]) :
    algebraMap ℤ_[l] (PS E 2) z = MvPowerSeries.C (algebraMap ℤ_[l] (OE E) z) := by
  rw [MvPowerSeries.algebraMap_apply]
end TorusElementCommutation
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TorusCentralAction
open MvPolynomial

def centralMonomialExponent {V : Type} (m : ℕ) (o : V → Bool) (v : V × Bool) : ℕ :=
  if o v.1 then (if v.2 then m - 1 else m) else if v.2 then 2 * m - 1 else 0
def inverseCentralMonomial {V : Type} [Fintype V] (m : ℕ) (o : V → Bool) : IxG V m →₀ ℕ :=
  ∑ v : V × Bool, Finsupp.single (.inr (.inr v)) (centralMonomialExponent m o v)

theorem centralMonomial_eq_sum_single {V : Type} [Fintype V] (m : ℕ) (o : V → Bool) :
    centralExponent m o = ∑ v : V × Bool, Finsupp.single (.inr (.inl (v, Fin.last m)) : IxG V m) (centralMonomialExponent m o v) := rfl

theorem mono_prod {R σ ι : Type} [CommRing R] (s : Finset ι) (a b : ι → σ) (k : ι → ℕ) :
    (monomial (∑ i ∈ s, Finsupp.single (a i) (k i)) 1 * monomial (∑ i ∈ s, Finsupp.single (b i) (k i)) 1 : MvPolynomial σ R) =
      ∏ i ∈ s, (X (a i) * X (b i)) ^ k i := by
  rw [monomial_mul, ← Finset.sum_add_distrib, one_mul, monomial_sum_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_pow, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]

section
variable {p : ℕ} [Fact p.Prime] {O E' : Type} [CommRing O] [Field E'] [Algebra O E'] [Algebra ℚ_[p] E'] (Lc : LocalDataAtPrime p O E')
  {A R Γ : Type} [CommRing A] [CommRing R] [Group Γ] {m : ℕ}

theorem centralMonomial_mul_inverse_smul (P : HeckeMonoidDatum Γ (Lc.dbl.G m) (IxG Lc.V m)) (tg : ∀ a, (P.t a : Lc.dbl.G m) = Lc.dbl.tor (exG a))
    (Fn : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (N : FiniteCoefficientModule A P.Δ) (o : Lc.V → Bool) (x : Ind P Fn N) :
    (monomial (centralExponent m o) 1 * monomial (inverseCentralMonomial m o) 1 : MvPolynomial (IxG Lc.V m) R) • x = x := by
  rw [centralMonomial_eq_sum_single, inverseCentralMonomial, mono_prod]
  refine CentralActionProducts.prod_act P Fn N Finset.univ (fun v => .inr (.inl (v, Fin.last m))) (fun v => .inr (.inr v)) (centralMonomialExponent m o)
    (fun v _ f => CentralActionProducts.inducedHecke_inducedHecke_of_mul_eq_one P Fn N _ _ ?_ ?_ ?_ f) x
  · intro k _; rw [tg]; exact TorusElementCommutation.tor_comm _ _ (fun w i j => by rw [TorusElementCommutation.torusExponent_last, TorusElementCommutation.torusExponent_last]) k
  · intro k _; rw [tg]; exact TorusElementCommutation.tor_comm _ _ (fun w i j => by rw [TorusElementCommutation.torusExponent_inv, TorusElementCommutation.torusExponent_inv]) k
  · rw [tg, tg]; exact TorusElementCommutation.tor_mul _ _ _ (TorusElementCommutation.torusExponent_last_add_inv v)
end

theorem eval2Hom_monomial_X_sub_C {A R σ' σ : Type} [CommRing A] [CommRing R] (s : A →+* R) (m : σ' → σ →₀ ℕ) (ε : σ' → A) (a' : σ')
    (a : σ) (c : σ →₀ ℕ) (hm : m a' = Finsupp.single a 1 + c) (y : A) :
    eval₂Hom C (fun b => monomial (m b) (s (ε b))) (X a' - C (s (ε a' * y))) =
      C (s (ε a')) * (X a * monomial c 1 - C (s y)) := by
  rw [map_sub, eval₂Hom_X', eval₂Hom_C, hm, map_mul, C_mul, mul_sub]
  congr 1
  rw [X, monomial_mul, C_mul_monomial, one_mul, mul_one]
end TorusCentralAction
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TorusExponentStrictAntitone

theorem diag_of {p : ℕ} [Fact p.Prime] {O E' : Type} [CommRing O] [Field E'] [Algebra O E'] [Algebra ℚ_[p] E']
    (Lc : LocalDataAtPrime p O E') {N : ℕ} {ϖ : O}
    (hliw : ∀ (C : ℕ) (β η : Lc.Emb → Fin N → ℤ) (𝔞 : MonoidActionMatrices (PowerSeries O) (Lc.IwahoriDominantMonoid N) (Lc.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C),
      LocalDataAtPrime.Pts β η 𝔞 → ∀ (a : Lc.V → Fin N → ℤ) (h : Lc.tor a ∈ Lc.IwahoriDominantMonoid N), (∀ v, StrictAnti (a v)) →
        (∀ j l, j ≠ l → 𝔞.a ⟨_, h⟩ j l = 0) ∧ ∀ j, PowerSeries.C ϖ ^ LocalDataAtPrime.deg j ∣ 𝔞.a ⟨_, h⟩ j j)
    (Δ : Submonoid (Lc.G N)) (hΔ : Δ = Lc.IwahoriDominantMonoid N) {C : ℕ} {β η : Lc.Emb → Fin N → ℤ}
    (𝔞 : MonoidActionMatrices (PowerSeries O) Δ (Lc.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) (hp : LocalDataAtPrime.Pts β η 𝔞) (t : Δ)
    (a : Lc.V → Fin N → ℤ) (ht : (t : Lc.G N) = Lc.tor a) (hanti : ∀ v, StrictAnti (a v)) :
    (∀ j l, j ≠ l → 𝔞.a t j l = 0) ∧ ∀ j, PowerSeries.C ϖ ^ LocalDataAtPrime.deg j ∣ 𝔞.a t j j := by
  subst hΔ
  obtain ⟨t, htm⟩ := t
  simp only at ht
  subst ht
  exact hliw C β η 𝔞 hp a htm hanti

theorem torusExponent_strictAnti {V : Type} {m : ℕ} (v : V × Bool) : StrictAnti (exG (.inl () : IxG V m) v) := by
  intro i j hij
  have : i.val < j.val := hij
  simp only [exG]
  split_ifs <;> omega

theorem good {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} (hirr : Irreducible ϖ)
    (cpl : IsAdicComplete (maximalIdeal O) O) (fin : Finite (ResidueField O)) :
    CompleteLocalCoefficient O ((PowerSeries.constantCoeff : PowerSeries O →+* O) (PowerSeries.C ϖ)) := by
  rw [PowerSeries.constantCoeff_C]
  exact ⟨inferInstance, cpl, fin, (mem_maximalIdeal _).2 hirr.not_isUnit, mem_nonZeroDivisors_of_ne_zero hirr.ne_zero⟩
end TorusExponentStrictAntitone
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CentralHeckeScalar
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} [IsLocalRing (PS E 2)] {o : F.Lc.V → Bool}

theorem familyScalar_eq_mul_one_add_X (Φ : PowerSeriesCellFamily Z o) : Φ.uB = algebraMap ℤ_[l] (PS E 2) (Φ.ε (.inl ())) *
    (MvPowerSeries.C ((F.ϖ ^ Z.h * Z.u₀) * Φ.c₀) * (1 + MvPowerSeries.X 1)) := by
  rw [TorusElementCommutation.algebraMap_powerSeries_eq_C₂, ← mul_assoc, ← map_mul]
  unfold PowerSeriesCellFamily.uB PowerSeriesCellFamily.ut
  congr 2
  push_cast
  ring

theorem rho_theta (Φ : PowerSeriesCellFamily Z o) :
    (fun n => Φ.ρw n (Φ.θP n)) = Φ.𝒳₂.al (IxG F.Lc.V Rank.r) (MvPowerSeries.C (algebraMap ℤ_[l] (OE E) (Φ.ε (.inl ())))) *
      ((fun _ => MvPolynomial.X (.inl ())) * piPolynomialInclusion (fun n => F.𝒬₂.WeylInvariantLevelRing F.I n) (IxG F.Lc.V Rank.r) (PS E 2)
        (fun _ => MvPolynomial.monomial (centralExponent Rank.r o) 1) -
        Φ.𝒳₂.al (IxG F.Lc.V Rank.r) (MvPowerSeries.C ((F.ϖ ^ Z.h * Z.u₀) * Φ.c₀) * (1 + MvPowerSeries.X 1))) := by
  funext n
  rw [← TorusElementCommutation.algebraMap_powerSeries_eq_C₂]
  simp only [Pi.mul_apply, Pi.sub_apply, PrimeToPFunctor.al, piPolynomialInclusion, RingHom.pi_apply, RingHom.comp_apply, Pi.evalRingHom_apply,
    MvPolynomial.map_monomial, map_one, PowerSeriesCellFamily.θP, PrimeToPFunctor.th]
  rw [familyScalar_eq_mul_one_add_X]
  exact TorusCentralAction.eval2Hom_monomial_X_sub_C (Φ.𝒳₂.s n) (monomialImages F.v₀ o) (fun a => algebraMap ℤ_[l] (PS E 2) (Φ.ε a)) (.inl ()) (.inl ())
    (centralExponent Rank.r o) rfl _
end CentralHeckeScalar
end Classicality
end
end
