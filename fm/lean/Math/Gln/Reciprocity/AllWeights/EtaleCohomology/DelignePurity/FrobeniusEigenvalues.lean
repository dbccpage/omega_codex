import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.PairingEigenvalues
import Gln.Reciprocity.AllWeights.Schemes.Bertini.Hyperplane
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.WeakLefschetz
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.Kunneth
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.GaloisAction
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Theorems
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.SmoothProjectiveBaseChange

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Limits Filter CharactersWithLocalConditions UnitarySimilitudeShimura

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z : Scheme.{0}} {d : ℕ}

variable (ι : ℚ_[ℓ] →+* ℂ) {R R' K : Type} [CommRing R] [CommRing R'] [Field K] {f : X ⟶ Spec (.of R)} {φ : R →+* Qb} {g : G}


variable (f φ g) in
def etale (i : ℕ) : Multiset ℂ := eigenvalues ι ((EtaleCohomologyTheory.W ℓ).gal f φ i g⁻¹)

theorem gal_pow (fixes : ∀ r, g (φ r) = φ r) (n i : ℕ) : (EtaleCohomologyTheory.W ℓ).gal f φ i (g ^ n) = (EtaleCohomologyTheory.W ℓ).gal f φ i g ^ n :=
  FrobeniusEtaleAction.gal_power (EtaleCohomologyTheory.weilCoh ℓ) fixes n i

theorem exists_gal_conj {f' : Y ⟶ Spec (.of R')} {p : Y ⟶ X} {ψ : R →+* R'} (square : IsPullback p f' f (spectrumMap₂ ψ)) (φ' : R' →+* Qb) (i : ℕ) :
    ∃ e : (EtaleCohomologyTheory.W ℓ).H (bc f (φ'.comp ψ)) i ≃ₗ[ℚ_[ℓ]] (EtaleCohomologyTheory.W ℓ).H (bc f' φ') i, ∀ g : G, (∀ r, g (φ' r) = φ' r) →
      (EtaleCohomologyTheory.W ℓ).gal f' φ' i g = e.conj ((EtaleCohomologyTheory.W ℓ).gal f (φ'.comp ψ) i g) :=
  FrobeniusEtaleAction.exists_conj (EtaleCohomologyTheory.weilCoh ℓ) square φ' i

theorem etale_card (g' : G) (i : ℕ) : (etale ι f φ g i).card = (etale ι f φ g' i).card :=
  (card_eigenvalues ι _).trans (card_eigenvalues ι _).symm

theorem etale_zero (i : ℕ) : 0 ∉ etale ι f φ g i :=
  zero_notMem_eigenvalues ι (FrobeniusEtaleAction.isUnit_gal (EtaleCohomologyTheory.weilCoh ℓ) i)

theorem etale_pow (fixes : ∀ r, g (φ r) = φ r) (n i : ℕ) : etale ι f φ (g ^ n) i = (etale ι f φ g i).map (· ^ n) :=
  FrobeniusEtaleAction.power (EtaleCohomologyTheory.weilCoh ℓ) ι fixes n i

theorem etale_base {f' : Y ⟶ Spec (.of R')} {p : Y ⟶ X} {ψ : R →+* R'} (square : IsPullback p f' f (spectrumMap₂ ψ)) {φ' : R' →+* Qb}
    (fixes : ∀ r, g (φ' r) = φ' r) (i : ℕ) : etale ι f' φ' g i = etale ι f (φ'.comp ψ) g i :=
  FrobeniusEtaleAction.base (EtaleCohomologyTheory.weilCoh ℓ) ι square (FrobeniusEtaleAction.fixes_inv fixes) i

theorem etale_above (h : IsVariety d f) {i : ℕ} (lt : 2 * d < i) : etale ι f φ g i = 0 :=
  FrobeniusEtaleAction.above (EtaleCohomologyTheory.weilCoh ℓ) ι h lt

theorem etale_lefschetz {c : Y ⟶ X} (h : IsVariety (d + 1) f) (h' : IsVariety d (c ≫ f)) (hc : IsAmpleSection c)
    (fixes : ∀ r, g (φ r) = φ r) :
    (∀ i < d, etale ι f φ g i = etale ι (c ≫ f) φ g i) ∧ etale ι f φ g d ≤ etale ι (c ≫ f) φ g d :=
  FrobeniusEtaleAction.lefschetz (EtaleCohomologyTheory.weilCoh ℓ) ι h h' hc (FrobeniusEtaleAction.fixes_inv fixes)

theorem etale_kunneth (h : IsVariety d f) (h' : IsVariety (2 * d) (pullback.fst f f ≫ f)) (fixes : ∀ r, g (φ r) = φ r) (i : ℕ) :
    ∀ α ∈ etale ι f φ g i, α ^ 2 ∈ etale ι (pullback.fst f f ≫ f) φ g (2 * i) :=
  FrobeniusEtaleAction.kunneth (EtaleCohomologyTheory.weilCoh ℓ) ι h h' (FrobeniusEtaleAction.fixes_inv fixes) i

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
