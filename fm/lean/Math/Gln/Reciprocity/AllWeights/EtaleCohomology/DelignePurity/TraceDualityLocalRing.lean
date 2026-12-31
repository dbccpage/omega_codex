import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.PairingEigenvalues
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.FrobeniusDatum
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.FrobeniusFixedPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.SmoothProjectiveBaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Limits Filter CharactersWithLocalConditions UnitarySimilitudeShimura

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{0}} {d : ℕ}

variable (ι : ℚ_[ℓ] →+* ℂ) {R K : Type} [CommRing R] [Field K] {f : X ⟶ Spec (.of R)} {φ : R →+* Qb} {g : G}

namespace TraceFormulaDuality

section Local

variable {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) (f : X ⟶ Sp (LocalizedIntegers w))

def identity : IntegralCorrespondence f where
  C := X
  g := f
  c₁ := 𝟙 X
  c₂ := 𝟙 X
  h₁ := Category.id_comp f
  h₂ := Category.id_comp f
  fin := inferInstance
  fe := by
    rw [ShimuraTowerCohomology.bcMap_id]
    exact ⟨inferInstance, inferInstance⟩

variable {f} {W : Coh ℓ}

theorem op_identity (hW : WeilCoh W) (h : SP d f) (i : ℕ) : W.op (identity f) i = 1 := by
  have sp : SP d (pullback.snd f (spectrumMap₂ (LocalizedIntegers.toQ w))) := ShimuraTowerCohomology.smoothProjective_baseChange _ h
  have key := hW.tr_pull _ (𝟙 (bc f (LocalizedIntegers.toQ w))) d 1 sp ⟨inferInstance, inferInstance⟩ (fun p _ => by simp) i
  change W.tr (bcMap (LocalizedIntegers.toQ w) (𝟙 X) (Category.id_comp f)) i ∘ₗ
    W.pull (bcMap (LocalizedIntegers.toQ w) (𝟙 X) (Category.id_comp f)) i = 1
  rw [ShimuraTowerCohomology.bcMap_id, key, Nat.cast_one, one_smul]
  rfl

open scoped Classical in
theorem cnt_identity (h : IsProj f) {x : Pts f (LocalizedIntegers.toQ w)} {z : Pts f v.toRes} (red : v.Red x z) (T : Pts f v.toRes → Prop) :
    (identity f).cnt v x T = if T z then 1 else 0 := by
  have same : ∀ y : Pts f (LocalizedIntegers.toQ w), y.map (𝟙 X) (Category.id_comp f) = y := fun y => Subtype.ext (Category.comp_id _)
  have key : ∀ y : Pts f (LocalizedIntegers.toQ w),
      (y.map (𝟙 X) (Category.id_comp f) = x ∧ ∃ z', v.Red (y.map (𝟙 X) (Category.id_comp f)) z' ∧ T z') ↔ (y = x ∧ T z) := by
    intro y
    rw [same]
    constructor
    · rintro ⟨rfl, z', h1, h2⟩
      exact ⟨rfl, ShimuraTowerCohomology.red_unique v h h1 red ▸ h2⟩
    · rintro ⟨rfl, h2⟩
      exact ⟨rfl, z, red, h2⟩
  refine (Nat.card_congr (Equiv.subtypeEquivRight key)).trans ?_
  by_cases hz : T z
  · simp [hz]
  · simp [hz]

theorem trace_local [FiniteDimensional ℚ k] (hW : WeilCoh W) (h : SP d f) (lifts : ∀ z : Pts f v.toRes, ∃ x, v.Red x z)
    (away : (ℓ : Zb) ∉ v.P) (frob : IsFrob k v.P g) : ∀ᶠ n in atTop,
    ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * LinearMap.trace ℚ_[ℓ] _ (W.gal f (LocalizedIntegers.toQ w) i (g⁻¹ ^ n)) =
      (Nat.card {z : Pts f v.toRes // v.Fr n z z} : ℚ_[ℓ]) := by
  classical
  choose s hs using lifts
  filter_upwards [hW.lefschetzWeights k w v f d (identity f) s g h away frob hs] with n hn
  obtain ⟨finite, eq⟩ := hn
  simp only [op_identity hW h, one_mul] at eq
  simp only [fun z => cnt_identity v h.2 (hs z)] at eq finite
  have finite' : {z : Pts f v.toRes | v.Fr n z z}.Finite := by simpa using finite
  rw [eq, finsum_eq_sum_of_support_subset (s := finite'.toFinset) _ (fun z hz => by simpa using hz),
    Finset.sum_congr rfl (g := fun _ => 1) (fun z hz => by simpa using hz), Finset.sum_const, nsmul_eq_mul, mul_one]
  exact congrArg _ (Nat.card_eq_card_finite_toFinset finite').symm

theorem dual_local (hW : WeilCoh W) (h : SP d f)
    (pairing : ∀ i j, i + j = d + d → ∃ b : W.H (bc f (LocalizedIntegers.toQ w)) i →ₗ[ℚ_[ℓ]] W.H (bc f (LocalizedIntegers.toQ w)) j →ₗ[ℚ_[ℓ]] ℚ_[ℓ],
      (∀ x, (∀ y, b x y = 0) → x = 0) ∧ ∀ g ∈ Gal k, ∀ x y, AutomorphyLiftingStatement.eps ℓ g ^ d * algebraMap ℚ_[ℓ] (AutomorphyLiftingStatement.Ql ℓ)
        (b (W.gal f (LocalizedIntegers.toQ w) i g x) (W.gal f (LocalizedIntegers.toQ w) j g y)) = algebraMap _ _ (b x y))
    (away : (ℓ : Zb) ∉ v.P) (frob : IsFrob k v.P g) {q : ℕ}
    (card : GaloisComparison.qq k v.P = q) (ne : q ≠ 0) (i j : ℕ) (sum : i + j = 2 * d) :
    eigenvalues ι (W.gal f (LocalizedIntegers.toQ w) j g⁻¹) = (eigenvalues ι (W.gal f (LocalizedIntegers.toQ w) i g⁻¹)).map ((q : ℂ) ^ d / ·) := by
  have sp : SP d (pullback.snd f (spectrumMap₂ (LocalizedIntegers.toQ w))) := ShimuraTowerCohomology.smoothProjective_baseChange _ h
  have finite := (hW.fin _ d sp).1
  have le : ∀ i j, i + j = 2 * d → Module.finrank ℚ_[ℓ] (W.H (bc f (LocalizedIntegers.toQ w)) i) ≤
      Module.finrank ℚ_[ℓ] (W.H (bc f (LocalizedIntegers.toQ w)) j) := by
    intro i j sum
    obtain ⟨b, left, -⟩ := pairing i j (by omega)
    have := finite j
    have inj : Function.Injective b := (injective_iff_map_eq_zero b).2 fun x hx => left x fun y => by rw [hx]; rfl
    exact (LinearMap.finrank_le_finrank_of_injective inj).trans Subspace.dual_finrank_eq.le
  obtain ⟨b, left, twist⟩ := pairing i j (by omega)
  have := finite i
  have := finite j
  have unit : (q : AutomorphyLiftingStatement.Ql ℓ) * AutomorphyLiftingStatement.eps ℓ g⁻¹ = 1 := by
    rw [← card, ← LocalLiftingRing.B.eps_frob v.max away frob, ← LocalLiftingRing.B.eps_mul, mul_inv_cancel, LocalLiftingRing.B.eps_one]
  have key := eigenvalues_dual ι (u := W.gal f (LocalizedIntegers.toQ w) i g⁻¹) (w := W.gal f (LocalizedIntegers.toQ w) j g⁻¹) b left
    (le_antisymm (le i j sum) (le j i (by omega))) (c := (q : ℚ_[ℓ]) ^ d) (pow_ne_zero _ (Nat.cast_ne_zero.2 ne)) fun x y => by
      apply (algebraMap ℚ_[ℓ] (AutomorphyLiftingStatement.Ql ℓ)).injective
      rw [map_mul, map_pow, map_natCast, ← twist g⁻¹ (inv_mem frob.1) x y, ← mul_assoc, ← mul_pow, unit, one_pow, one_mul]
  rw [map_pow, map_natCast] at key
  exact key

theorem toQ_algebraMap (a : 𝓞 k) : LocalizedIntegers.toQ w (algebraMap (𝓞 k) _ a) = ((a : k) : Qb) := by
  rw [LocalizedIntegers.toQ, LocalizedIntegers.toK, RingHom.comp_apply, IsLocalization.lift_eq]
  rfl

def toResidue (P : Ideal Zb) [P.IsPrime] : Zb ⧸ P →+* primeResidueField P :=
  Ideal.Quotient.lift P ((IsLocalRing.residue (ClosureValuationRing P)).comp (algebraMap Zb (ClosureValuationRing P))) fun a ha =>
    (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalization.AtPrime.to_map_mem_maximal_iff (ClosureValuationRing P) P a).2 ha)

theorem toRes_eq {res : LocalizedIntegers w →+* K} {j : K →+* Zb ⧸ v.P} (δ : IsDatumAt ℓ (LocalizedIntegers.toQ w) res g v.P j) :
    ((toResidue v.P).comp j).comp res = v.toRes := by
  refine IsLocalization.ringHom_ext w.asIdeal.primeCompl (RingHom.ext fun c => ?_)
  obtain ⟨a, b, hb, h1, h2⟩ := δ.reduces (algebraMap (𝓞 k) _ c)
  have h3 : algebraMap (𝓞 k) Zb c * b = a := by
    rw [toQ_algebraMap] at h1
    exact Subtype.ext h1
  rw [← h3, map_mul] at h2
  have h4 := mul_right_cancel₀ (fun h => hb (Ideal.Quotient.eq_zero_iff_mem.1 h)) h2
  simp only [RingHom.comp_apply]
  rw [h4, UnitarySimilitudeShimura.Over.toRes, UnitarySimilitudeShimura.Over.toO, RingHom.comp_apply, Localization.localRingHom_to_map]
  rfl

end Local

theorem exists_over {res : R →+* K} (δ : IsDatum ℓ φ res g) :
    ∃ (k : Fld) (_ : FiniteDimensional ℚ k) (w : HeightOneSpectrum (𝓞 k)) (v : UnitarySimilitudeShimura.Over k w) (ψ : R →+* LocalizedIntegers w) (res' : LocalizedIntegers w →+* K)
      (j : K →+* Zb ⧸ v.P), Nat.card (𝓞 k ⧸ w.asIdeal) = Nat.card K ∧ GaloisComparison.qq k v.P = Nat.card K ∧ IsFrob k v.P g ∧
      (LocalizedIntegers.toQ w).comp ψ = φ ∧ res'.comp ψ = res ∧ IsDatumAt ℓ (LocalizedIntegers.toQ w) res' g v.P j := by
  obtain ⟨P, j, δ⟩ := δ
  obtain ⟨k, number, w, ψ, φ', res', lies, card, fixes, hφ, hres, value, -, δ'⟩ := δ.exists_local
  obtain rfl : φ' = LocalizedIntegers.toQ w :=
    IsLocalization.ringHom_ext w.asIdeal.primeCompl (RingHom.ext fun c => (value c).trans (toQ_algebraMap c).symm)
  have card' : Nat.card (𝓞 k ⧸ P.under (𝓞 k)) = Nat.card K := by
    rw [← card, lies]
  refine ⟨k, number.to_finiteDimensional, w, ⟨P, δ.max, lies⟩, ψ, res', j, card, card', ⟨?_, fun x => ?_⟩, hφ, hres, δ'⟩
  · exact (IntermediateField.mem_fixingSubgroup_iff k g).2 fixes
  · change g • x - x ^ Nat.card (𝓞 k ⧸ P.under (𝓞 k)) ∈ P
    rw [card']
    exact δ.frobenius x

theorem card_fixed_of_eq [Finite K] {κ : Type} [Field κ] (ρ : R →+* K) (j : K →+* κ) {t : R →+* κ} (eq : j.comp ρ = t) {m : ℕ}
    (card : Nat.card K = m) :
    Nat.card {x : Pts f t // ∃ σ : κ →+* κ, (∀ a, σ a = a ^ m) ∧ x.1 = spectrumMap₂ σ ≫ x.1} = Nat.card (Points f ρ) := by
  subst eq card
  exact card_fixed ρ j

end TraceFormulaDuality

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
