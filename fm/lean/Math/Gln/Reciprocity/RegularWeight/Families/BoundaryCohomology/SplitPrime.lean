import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.CharacterStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.SplitQuadraticField
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.FixedPointsInvolution
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb Zb Ine Dec GalOver)
open AutomorphyLiftingStatement (Ql Ol)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.ReSt
def InertiaClosure (L : Fld) [NumberField L] (W : Finset (Pl L)) : Subgroup G :=
  Subgroup.closure {h | ∃ w ∈ W, ∃ P, TameTaylorWilesSystems.Ov w P ∧ h ∈ Ine P ⊓ Gal L}
def Pick : Prop := ∀ (L : Fld) [NumberField L] (N : Fld) (g : G) (T : Finset ℕ) (S' : Finset (Pl L)),
  FiniteDimensional ℚ N → GalOver ⊥ N → L ≤ N → (∀ σ : G, σ * g * σ⁻¹ ∈ Gal L) →
  ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∉ T ∧ MiddleDegreeVanishing.SplitsCompletelyIn L ℓ ∧ (∀ w ∈ S', (ℓ : 𝓞 L) ∉ w.asIdeal) ∧
    ∀ (w : Pl L) (φ : G), (ℓ : 𝓞 L) ∈ w.asIdeal → Classicality.FrAt w φ → ∃ σ : G, (σ * g * σ⁻¹)⁻¹ * φ ∈ Gal N
def XEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] [IsCMField L] (l₂ : ℕ) (θ : G → (Ol l)ˣ) (q₂ : Pl L)
  (Q₂ : Ideal Zb) (g₀ cx : G) (r : ℕ),
  l₂.Prime → AutomorphicRepresentationsGL.IsCx cx → cP q₂ ≠ q₂ → TameTaylorWilesSystems.Ov q₂ Q₂ → r.Prime → (r : 𝓞 L) ∈ q₂.asIdeal → MiddleDegreeVanishing.SplitsCompletelyIn L r →
  (∀ P : Ideal Zb, P.IsMaximal → (r : Zb) ∈ P → Ine P ≤ Gal L) →
  AutomorphyLiftingStatement.IsHom (Gal L) θ → (∀ g ∈ Gal L, θ g ^ l₂ = 1) →
  (∀ (w : Pl L) P, w ≠ q₂ → TameTaylorWilesSystems.Ov w P → ∀ g ∈ Ine P ⊓ Gal L, θ g = 1) → (∃ g ∈ Ine Q₂ ⊓ Gal L, θ g ≠ 1) →
  (∀ σ : G, σ * g₀ * σ⁻¹ ∈ Gal L) →
  ∃ (x : G) (W : Finset (Pl L)), (∀ w ∈ W, (r : 𝓞 L) ∈ w.asIdeal) ∧ (∀ σ : G, σ * x * σ⁻¹ ∈ InertiaClosure L W) ∧
    ∀ σ : G, θ (σ * g₀ * x * σ⁻¹) * θ (cx * (σ * g₀ * x * σ⁻¹) * cx⁻¹) ≠ 1
def CharacterUnramifiedAwayFromEll : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] (χ : G → (Ol l)ˣ) (r : ℕ) (w : Pl L) (P : Ideal Zb),
  AutomorphyLiftingStatement.IsHom (Gal ⊥) χ →
  (∀ (w : Pl L) φ, w ∉ UnitaryTraceFormula.ovP L l → Classicality.FrAt w φ → ((χ φ⁻¹ : (Ol l)ˣ) : Ol l) = Ideal.absNorm w.asIdeal) →
  r.Prime → r ≠ l → (r : 𝓞 L) ∈ w.asIdeal → TameTaylorWilesSystems.Ov w P → ∀ h ∈ Ine P ⊓ Gal L, χ h = 1
def PlaceNotOverOtherPrime : Prop := ∀ (L : Fld) [NumberField L] (l r : ℕ) (w : Pl L), l.Prime → r.Prime → r ≠ l → (r : 𝓞 L) ∈ w.asIdeal →
  w ∉ UnitaryTraceFormula.ovP L l
def FrobEx : Prop := ∀ (L : Fld) [NumberField L] (w : Pl L), ∃ φ, Classicality.FrAt w φ
def ContFin : Prop := ∀ (l : ℕ) [Fact l.Prime] (χ : G → (Ol l)ˣ), AutomorphyLiftingStatement.IsHom (Gal ⊥) χ →
  ContinuousOn (fun g => (((χ g : (Ol l)ˣ) : Ol l) : Ql l)) (Gal ⊥) → ∀ K : ℕ, ∃ M : Fld, FiniteDimensional ℚ M ∧
    ∀ h ∈ Gal M, ‖(((χ h : (Ol l)ˣ) : Ol l) : Ql l) - 1‖ ≤ ‖(l : Ql l)‖ ^ K
def NormEx : Prop := ∀ M : Fld, FiniteDimensional ℚ M → ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver ⊥ N ∧ M ≤ N
def CosetFin : Prop := ∀ (L : Fld) [NumberField L], ∃ R : Finset G, ∀ σ : G, ∃ s ∈ R, ∃ t ∈ Gal L, σ = t * s
def ComplexConjNormalizesGalois : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (cx : G), AutomorphicRepresentationsGL.IsCx cx → ∀ g ∈ Gal L, cx * g * cx⁻¹ ∈ Gal L
def PlacesOverSplitPrimeInCM : Prop := ∀ (L E₀ : Fld) [NumberField L] [IsCMField L] (ℓ : ℕ) (w : Pl L), UnitarySimilitudeShimura.Base L E₀ → ℓ.Prime →
  MiddleDegreeVanishing.SplitsCompletelyIn L ℓ → (ℓ : 𝓞 L) ∈ w.asIdeal → cP w ≠ w ∧ UnitarySimilitudeShimura.SplitE E₀ w ∧ Ideal.absNorm w.asIdeal = ℓ
def SeqLim : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] (U : Ultrafilter ℕ) (Sn : ℕ → Set (Pl L)) (N : ℕ)
  (r : (ℕ → G) → GL (Fin N) (Ql l)) (W : Finset (Pl L)), (U : Filter ℕ) ≤ cofinite → Classicality.IsInternalSequenceRep L U Sn r → (∀ w ∈ W, ∀ᶠ n in (U : Filter ℕ), w ∉ Sn n) →
  ∃ M : ℕ → Fld, (∀ n, FiniteDimensional ℚ (M n)) ∧
    (∀ a b : ℕ → G, Classicality.IsGaloisSequence L a → Classicality.IsGaloisSequence L b → (∀ᶠ n in (U : Filter ℕ), (a n)⁻¹ * b n ∈ Gal (M n)) → r a = r b) ∧
    ∀ a h : ℕ → G, Classicality.IsGaloisSequence L a → (∀ n, h n ∈ InertiaClosure L W) → r (a * h) = r a
def EigSmul : Prop := ∀ (K : Type) [Field K] (m : ℕ) (c : K) (A : Matrix (Fin m) (Fin m) K), c ≠ 0 →
  Classicality.eig (c • A) = (Classicality.eig A).map (c * ·)
def EigConj : Prop := ∀ (K : Type) [Field K] (m : ℕ) (P : GL (Fin m) K) (A : Matrix (Fin m) (Fin m) K),
  Classicality.eig (P.val * A * (P⁻¹).val) = Classicality.eig A
def PowNear : Prop := ∀ (l : ℕ) [Fact l.Prime] (m N₀ : ℕ) (A B : Matrix (Fin m) (Fin m) (Ql l)), (∀ i j, ‖A i j‖ ≤ 1) →
  (∀ i j, ‖A i j - B i j‖ < 1) → (∀ b ∈ Classicality.eig B, ‖b ^ N₀ - 1‖ < 1) → ∀ a ∈ Classicality.eig A, ‖a ^ N₀ - 1‖ < 1
def Cross : Prop := ∀ (l : ℕ) [Fact l.Prime] (l₂ N₀ : ℕ) (z a b u : Ql l) (k : ℤ), l₂.Prime → l₂ ≠ l → N₀.Coprime l₂ →
  z ^ l₂ = 1 → z ≠ 1 → ‖a ^ N₀ - 1‖ < 1 → ‖b ^ N₀ - 1‖ < 1 → ‖u ^ N₀ - 1‖ < 1 → u ≠ 0 → z * a * b ≠ u ^ k
def PowNotDvdSqSubOneOfCongr : Prop := ∀ (l : ℕ) [Fact l.Prime] (c ℓ : ℕ) (v : Ql l), 0 < ℓ → ‖(l : Ql l)‖ ^ (c + 1) < ‖v ^ 2 - 1‖ → ‖v‖ ≤ 1 →
  ‖v - ℓ‖ ≤ ‖(l : Ql l)‖ ^ (c + 1) → ¬ l ^ (c + 1) ∣ ℓ ^ 2 - 1
def IntegerNormLeOne : Prop := ∀ (l : ℕ) [Fact l.Prime] (x : Ol l), ‖(x : Ql l)‖ ≤ 1
def PrimeNormMemIoo : Prop := ∀ (l : ℕ) [Fact l.Prime], 0 < ‖(l : Ql l)‖ ∧ ‖(l : Ql l)‖ < 1
def PrimeUnder : Prop := ∀ (L : Fld) [NumberField L] (w : Pl L), ∃ r : ℕ, r.Prime ∧ (r : 𝓞 L) ∈ w.asIdeal
end FramedDeformation.ReSt
end
end
section
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain HeightOneSpectrum
noncomputable section
namespace FramedDeformation
namespace PlacesOverSplitPrime

theorem no_sq {L : Fld} [NumberField L] (w : AdelicSymplecticBasics.Pl L) {l : ℕ}
    (hv : Valued.v ((l : ℕ) : AdelicSymplecticBasics.Fv L w) = WithZero.exp (-1 : ℤ)) (x m : 𝓞 L) (hx : x ∈ w.asIdeal)
    (hm : m ∉ w.asIdeal) (h : x ^ 2 = l * m) : False := by
  have h1 : w.intValuation (l : 𝓞 L) = WithZero.exp (-1 : ℤ) := by
    rw [← valuation_of_algebraMap (K := L), ← valuedAdicCompletion_eq_valuation]; simpa using hv
  have h2 : w.intValuation (x ^ 2) ≤ WithZero.exp (-((2 : ℕ) : ℤ)) :=
    (intValuation_le_pow_iff_mem _ _ _).2 (Ideal.pow_mem_pow hx 2)
  rw [h, map_mul, h1, intValuation_eq_one_iff.2 hm, mul_one, WithZero.exp_le_exp] at h2
  omega

theorem int_mem_w {L : Fld} [NumberField L] (w : AdelicSymplecticBasics.Pl L) {l : ℕ} (hp : l.Prime)
    (hw : (l : 𝓞 L) ∈ w.asIdeal) (n : ℤ) : (n : 𝓞 L) ∈ w.asIdeal ↔ (l : ℤ) ∣ n := by
  obtain ⟨P, hP, hu⟩ := WeilDeligneTheory.exists_over L w
  have hpP : (l : Zb) ∈ P := (nat_mem_under L P l).1 (by rw [hu]; exact hw)
  rw [← int_mem hp hP hpP n, ← hu]; simp [Ideal.under, Ideal.mem_comap]

theorem sq8 {q : ℕ} (h : q % 2 = 1) : q ^ 2 % 8 = 1 := by
  have : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
  rcases this with e | e | e | e <;> simp [Nat.pow_mod, e]

theorem q_ex {l : ℕ} (hp : l.Prime) (h2 : l ≠ 2) (a : ℤ) (ha : ¬ (l : ℤ) ∣ a) :
    ∃ q : ℕ, q % 2 = 1 ∧ (l : ℤ) ∣ (q : ℤ) * a - 1 := by
  obtain ⟨u, v, e⟩ := ((Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd).2 ha
  have e2 := Int.emod_add_mul_ediv v l
  have r0 : 0 ≤ v % l := Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero)
  have lo : l % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two h2)
  by_cases hodd : (v % l) % 2 = 1
  · refine ⟨(v % l).toNat, by omega, ⟨-u - (v / l) * a, ?_⟩⟩
    rw [Int.toNat_of_nonneg r0]; linear_combination e + a * e2
  · refine ⟨(v % l + l).toNat, by omega, ⟨-u - (v / l) * a + a, ?_⟩⟩
    rw [Int.toNat_of_nonneg (by omega)]; linear_combination e + a * e2

theorem splitE_mono {k : Fld} [NumberField k] [IsCMField k] {E E' : Fld} (h : E ≤ E') {w : AdelicSymplecticBasics.Pl k}
    (hs : UnitarySimilitudeShimura.SplitE E w) : UnitarySimilitudeShimura.SplitE E' w := by
  obtain ⟨x, a, b, c⟩ := hs; exact ⟨x, a, h b, c⟩

theorem main_split {L E₀ : Fld} [NumberField L] [IsCMField L] (hle : E₀ ≤ L) {l : ℕ} (hp : l.Prime)
    (w : AdelicSymplecticBasics.Pl L) (hw : (l : 𝓞 L) ∈ w.asIdeal) (hc : Nat.card (𝓞 L ⧸ w.asIdeal) = l)
    (hv : Valued.v ((l : ℕ) : AdelicSymplecticBasics.Fv L w) = WithZero.exp (-1 : ℤ)) :
    ∀ d : ℕ, d % 8 = 7 → ∀ δ : Qb, δ ∈ E₀ → δ ^ 2 = -(d : Qb) → UnitarySimilitudeShimura.SplitE E₀ w := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro hd8 δ hδE hδ
  have hi : IsIntegral ℤ δ := UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.int_of 0 d (by push_cast; linear_combination hδ)
  obtain ⟨x, hx⟩ := exists_alg (k := L) (UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.mkZ δ hi) (hle hδE)
  have hxδ : ((x : L) : Qb) = δ := by rw [← coe_alg, hx]; rfl
  have inj : ∀ y z : 𝓞 L, ((y : L) : Qb) = ((z : L) : Qb) → y = z := fun y z h =>
    RingOfIntegers.ext (Subtype.ext h)
  have hx2 : x ^ 2 = -(d : 𝓞 L) := inj _ _ (by push_cast; rw [hxδ, hδ])
  obtain ⟨a, ha⟩ := ModularityOverCMFields.LocallySupportedAdeles.int_rep hp hc x
  have hm := int_mem_w w hp hw
  have hsum : ((d + a ^ 2 : ℤ) : 𝓞 L) ∈ w.asIdeal := by
    have e : ((d + a ^ 2 : ℤ) : 𝓞 L) = -((x - a) * (x + a)) := by push_cast; linear_combination hx2
    rw [e]; exact w.asIdeal.neg_mem (w.asIdeal.mul_mem_right _ ha)
  have hda := (hm _).1 hsum
  have lpos : (0 : ℤ) < l := by exact_mod_cast hp.pos
  by_cases hld : (l : ℤ) ∣ d
  · have h2 : l ≠ 2 := by rintro rfl; push_cast at hld; omega
    have lo : l % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two h2)
    have hla : (l : ℤ) ∣ a :=
      (Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow ((dvd_add_right hld).1 hda)
    have hxw : x ∈ w.asIdeal := by
      have := w.asIdeal.add_mem ha ((hm a).2 hla); simpa using this
    obtain ⟨m, hmd⟩ := hld
    by_cases hlm : (l : ℤ) ∣ m
    · obtain ⟨k, hk⟩ := hlm
      have hk0 : 0 ≤ k := by
        by_contra hneg
        have : (d : ℤ) < 0 := by rw [hmd, hk]; exact mul_neg_of_pos_of_neg lpos (mul_neg_of_pos_of_neg lpos (by omega))
        omega
      have hdk : d = l ^ 2 * k.toNat := by
        have : (d : ℤ) = (l : ℤ) ^ 2 * (k.toNat : ℤ) := by rw [Int.toNat_of_nonneg hk0, hmd, hk]; ring
        exact_mod_cast this
      have hl2 : 1 < l ^ 2 := by nlinarith [hp.two_le]
      have hk8 : k.toNat % 8 = 7 := by
        have := Nat.mul_mod (l ^ 2) k.toNat 8
        rw [sq8 lo, one_mul, Nat.mod_mod, ← hdk, hd8] at this; omega
      have hlt : k.toNat < d := by
        rw [hdk]; have : 0 < k.toNat := by omega
        nlinarith
      have hlq : (l : Qb) ≠ 0 := by exact_mod_cast hp.ne_zero
      refine ih k.toNat hlt hk8 (δ / l) (div_mem hδE (IntermediateField.natCast_mem E₀ l)) ?_
      rw [div_pow, hδ, hdk]; push_cast; field_simp
    · exfalso
      refine no_sq w hv x (-(m : 𝓞 L)) hxw (fun h => hlm ?_) ?_
      · have := (hm (-m)).1 (by push_cast; exact h); simpa using this
      · rw [hx2]
        have : ((d : ℤ) : 𝓞 L) = ((l * m : ℤ) : 𝓞 L) := by rw [hmd]
        push_cast at this; rw [this]; ring
  · obtain ⟨q, hq2, hq⟩ : ∃ q : ℕ, q % 2 = 1 ∧ (l : ℤ) ∣ (q : ℤ) ^ 2 * d + 1 := by
      by_cases h2 : l = 2
      · subst h2; exact ⟨1, rfl, by norm_num; omega⟩
      · have hla : ¬ (l : ℤ) ∣ a := fun h => hld (by
          have := dvd_sub hda (dvd_pow h two_ne_zero); simpa using this)
        obtain ⟨q, hq2, hqa⟩ := q_ex hp h2 a hla
        refine ⟨q, hq2, ?_⟩
        have e : (q : ℤ) ^ 2 * d + 1 = q ^ 2 * (d + a ^ 2) - (q * a - 1) * (q * a + 1) := by ring
        rw [e]; exact dvd_sub (Dvd.dvd.mul_left hda _) (Dvd.dvd.mul_right hqa _)
    have h8 : 8 ∣ q ^ 2 * d + 1 := by
      have := Nat.mul_mod (q ^ 2) d 8
      rw [sq8 hq2, one_mul, Nat.mod_mod, hd8] at this; omega
    have hrd : l ∣ q ^ 2 * d + 1 := Int.natCast_dvd_natCast.1 (by push_cast; exact hq)
    have hδ' : ((q : Qb) * δ) ^ 2 = -((q ^ 2 * d : ℕ) : Qb) := by push_cast; rw [mul_pow, hδ]; ring
    have d0 : 0 < q ^ 2 * d := Nat.mul_pos (pow_pos (by omega) 2) (by omega)
    have hadj : IntermediateField.adjoin ℚ {(q : Qb) * δ} ≤ E₀ :=
      IntermediateField.adjoin_simple_le_iff.2 (mul_mem (IntermediateField.natCast_mem E₀ q) hδE)
    exact splitE_mono hadj (UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.splitE hp h8 hrd hδ' d0 (hadj.trans hle) w hw)

theorem placesOverSplitPrimeInCM_main : FramedDeformation.ReSt.PlacesOverSplitPrimeInCM := by
  intro L E₀ _ _ l w hB hp hsc hw
  obtain ⟨hc, hv⟩ := hsc w hw
  obtain ⟨d, δ, hd8, hδE, hδ⟩ := hB.two
  have hs := main_split hB.le hp w hw hc hv d hd8 δ hδE hδ
  refine ⟨fun e => ?_, hs, ?_⟩
  · obtain ⟨x, hx, -, hx'⟩ := hs
    exact hx' (by rw [show conjPlace L w = w from e]; exact hx)
  · rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact hc

end PlacesOverSplitPrime
end FramedDeformation
end
end
