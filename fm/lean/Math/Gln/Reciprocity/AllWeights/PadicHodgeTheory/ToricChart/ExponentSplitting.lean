import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TorusCohomology.KoszulComplex
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.ToricChart.DiagonalOperators
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TopClass.AlternatingForms
import Gln.Functoriality.SmallRank.PadicHodgeTheory.ToricTower.Main

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

variable {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {d : ℕ} {R : Type} [CommRing R] [Algebra R₀ R] (T : Fin d → R)

def toSq (n : ℕ) : (IntegralBaseChange ι R ⧸ Ideal.span {(p : IntegralBaseChange ι R) ^ n}) →ₗ[IntegralBaseChange ι R] (ToricTowerModPow.sm ι T n).N :=
  (Ideal.quotientMapₐ (Ideal.span {(p : ToricTowerRing ι T) ^ n}) (Algebra.ofId (IntegralBaseChange ι R) (ToricTowerRing ι T)) (by simp [Ideal.span_le])).toLinearMap

theorem TorusSplit.exists_dvd (a : Fin d → FractionalExponent p) (e : a ≠ K.CubeChainAlternatingForms.a0) :
    ∃ j, chi (Pi.single j 1) (FractionalExponent.m a) - 1 ∣ (p : PadicComplexIntegers₃ p) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 e
  refine ⟨j, (ToricTowerCochains.den (FractionalExponent.m a) j 0 fun m hm => hj ?_).trans K.CubeChainAlternatingForms.zeta_dvd⟩
  have h1 : ((a j).1 : ℚ) = m := by
    rw [pow_zero, mul_one] at hm
    exact hm
  have h2 : (m : ℚ) < 1 := h1 ▸ (a j).2
  have h3 : m = 0 := Nat.lt_one_iff.1 (by exact_mod_cast h2)
  exact Subtype.ext (Subtype.ext (h1.trans (by rw [h3]; rfl)))

theorem nonempty_splitting (h : Chart R₀ T) (n : ℕ) : Nonempty (Splitting (ToricTowerModPow.sm ι T n) (toSq ι T n) (p : IntegralBaseChange ι R)) := by
  obtain ⟨b, hb⟩ := (L.ac ι T h).2.1.bas
  have h0 : b K.CubeChainAlternatingForms.a0 = 1 := by rw [hb, K.CubeChainAlternatingForms.m_a0, map_one]
  obtain ⟨u, hu, hs⟩ := TorusSplit.exists_diagonal b K.CubeChainAlternatingForms.a0 h0 (fun j => (ToricTowerRing.act ι T (Pi.single j 1)).toLinearMap)
    (fun j a => IntegralBaseChange.o ι R (chi (Pi.single j 1) (FractionalExponent.m a))) (fun j a => K.CubeChainAlternatingForms.act_b b hb _ a) (p : IntegralBaseChange ι R) fun a e =>
      (TorusSplit.exists_dvd a e).imp fun j hj => by
        have := map_dvd (IntegralBaseChange.o ι R) hj
        rwa [map_sub, map_one, map_natCast] at this
  choose v hv using fun j => TorusSplit.exists_mod p n (u j)
  obtain ⟨π, hπ⟩ := TorusSplit.exists_mod p n (b.coord K.CubeChainAlternatingForms.a0)
  have hi : ∀ x, toSq ι T n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk (Ideal.span {(p : ToricTowerRing ι T) ^ n}) (algebraMap _ _ x) :=
    fun _ => rfl
  have hρ : ∀ g x, (ToricTowerModPow.sm ι T n).ρ g (Ideal.Quotient.mk (Ideal.span {(p : ToricTowerRing ι T) ^ n}) x) =
      Ideal.Quotient.mk (Ideal.span {(p : ToricTowerRing ι T) ^ n}) (ToricTowerRing.act ι T g.toAdd x) := fun _ _ => rfl
  have hD : ∀ j x, (ToricTowerModPow.sm ι T n).D j (Ideal.Quotient.mk (Ideal.span {(p : ToricTowerRing ι T) ^ n}) x) =
      Ideal.Quotient.mk (Ideal.span {(p : ToricTowerRing ι T) ^ n}) (ToricTowerRing.act ι T (Pi.single j 1) x - x) := fun _ _ => rfl
  refine ⟨⟨π, v, fun x => ?_, fun g x => ?_, fun g x => ?_, fun j l => LinearMap.ext fun x => ?_, fun x => ?_⟩⟩ <;>
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  · exact (hπ _).trans (congrArg _ (K.CubeChainAlternatingForms.coord_alg b hb y))
  · exact (hρ g _).trans (congrArg _ ((ToricTowerRing.act ι T g.toAdd).commutes y))
  · exact (hπ _).trans ((congrArg _ (K.CubeChainAlternatingForms.coord_act b hb g.toAdd y)).trans (hπ y).symm)
  · refine (congrArg (v j) (hD l y)).trans ((hv j _).trans (Eq.trans ?_
      ((congrArg ((ToricTowerModPow.sm ι T n).D l) (hv j y)).trans (hD l _)).symm))
    exact congrArg _ ((map_sub (u j) _ _).trans (congrArg (· - u j y) (hu j l y)))
  · have e := congrArg (Ideal.Quotient.mkₐ (IntegralBaseChange ι R) (Ideal.span {(p : ToricTowerRing ι T) ^ n})) (hs y)
    rw [map_sum, map_smul, map_sub] at e
    refine (Finset.sum_congr rfl fun j _ => (congrArg ((ToricTowerModPow.sm ι T n).D j) (hv j y)).trans (hD j _)).trans (e.trans ?_)
    exact congrArg (fun z : ToricTowerModPow ι T n => (p : IntegralBaseChange ι R) • (Ideal.Quotient.mk _ y - z)) ((congrArg (toSq ι T n) (hπ y)).trans (hi _)).symm

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
