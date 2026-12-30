import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.FrobeniusEigenvalues
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.FrobeniusDatum
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.FrobeniusFixedPoints
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.TraceDualityLocalRing
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceExtension
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceExtension
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.SmoothProjectiveBaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Limits Filter CharactersWithLocalConditions UnitarySimilitudeShimura

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z : Scheme.{0}} {d : ℕ}

variable (ι : ℚ_[ℓ] →+* ℂ) {R R' K : Type} [CommRing R] [CommRing R'] [Field K] {f : X ⟶ Spec (.of R)} {φ : R →+* Qb} {g : G}

open TraceFormulaDuality

theorem etale_trace (h : IsVariety d f) {res : R →+* K} (δ : IsDatum ℓ φ res g) : ∀ᶠ n in atTop, Counts d f res (etale ι f φ g) n := by
  obtain ⟨k, _, w, v, ψ, res', j, card, -, frob, rfl, rfl, δ'⟩ := exists_over δ
  have square := IsPullback.of_hasPullback f (spectrumMap₂ ψ)
  have fixes : ∀ r, g⁻¹ (LocalizedIntegers.toQ w r) = LocalizedIntegers.toQ w r := fun r => (AlgEquiv.symm_apply_eq g).2 (δ'.fixes r).symm
  have sp := (h.baseChange square).sp
  have := EtaleCohomologyTheory.Van.trait_OP v.P
  filter_upwards [trace_local v (EtaleCohomologyTheory.weilCoh ℓ) sp (EtaleCohomologyTheory.Van.exists_red v sp) δ'.away frob] with n hn K' _ e card'
  obtain ⟨j', -, δ''⟩ := δ'.pow e card'
  have := δ''.finite
  have count := card_fixed_of_eq (f := pullback.snd f (spectrumMap₂ ψ)) _ _ (toRes_eq v δ'') (card'.trans (congrArg (· ^ n) card.symm))
  have base : Nat.card (Points (pullback.snd f (spectrumMap₂ ψ)) (e.comp res')) = Nat.card (Points f (e.comp (res'.comp ψ))) :=
    card_points_baseChange square (e.comp res')
  have key := congrArg ι hn
  rw [map_natCast, map_sum] at key
  rw [← base, ← count]
  refine key.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_mul, map_pow, map_neg, map_one, ← etale_base ι square δ'.fixes i, etale, ← eigenvalues_pow, sum_eigenvalues, gal_pow fixes]

theorem etale_dual (h : IsVariety d f) {res : R →+* K} (δ : IsDatum ℓ φ res g) (i j : ℕ) (sum : i + j = 2 * d) :
    etale ι f φ g j = (etale ι f φ g i).map ((Nat.card K : ℂ) ^ d / ·) := by
  obtain ⟨k, _, w, v, ψ, res', j, -, card, frob, rfl, rfl, δ'⟩ := exists_over δ
  have square := IsPullback.of_hasPullback f (spectrumMap₂ ψ)
  have := δ'.finite
  rw [← etale_base ι square δ'.fixes, ← etale_base ι square δ'.fixes]
  have sp := (h.baseChange square).sp
  exact dual_local ι v (EtaleCohomologyTheory.weilCoh ℓ) sp (fun a b => (EtaleCohomologyTheory.etIn ℓ).dual k w _ d a b sp) δ'.away frob card Nat.card_pos.ne' _ _ sum

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
