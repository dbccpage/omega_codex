import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.CyclotomicSquareCharacter
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.PointAtConstants
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.FullSymmetricFunctions
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.UniformizerSmallness
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.Statements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.FirstHeckeOperator
section

noncomputable section
namespace Classicality
theorem GenericElementValue.genVal_holds (hU : BoundaryPointStatements.PointFactorsThroughUltrafilter) (hZ : GenericElementEnumeration.ZetaLim) : GenericElementValue.GenVal :=
  GenericElementEnumeration.genVal_of FrobeniusEnumeration.enum_holds (LocalEigenvalueNonvanishing.locNz_of hU hZ FrobeniusComplexConjugation.frConj_holds HeckeValuesAtPlace.heckeValueEqSatakeEsymmOf_holds
    ResultantNonvanishing.resNz_holds UniversalHeckeEvaluation.genNVal_holds)
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField Finset
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld G Gal)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open UnitaryLift (cP)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace SatakeSymmetricFunctions
open T UnitTorsionStatements SatakeSubmultiset GenericElementEnumeration
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} {𝒢 : PointGaloisData Z} {o : F.Lc.V → Bool}

def vWRingHom (z' : ConePolynomialRing F →+* Ql l) : (∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n) →+* Ql l := z'.comp (PointAgreement.constantPolynomialHom F)
theorem vW_eq_vWRingHom (z' : ConePolynomialRing F →+* Ql l) (y : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n) : vW z' y = vWRingHom z' y := rfl

theorem vWh_rho (Φ : PowerSeriesCellFamily Z o) (z' : ConePolynomialRing F →+* Ql l) (h₁ : ∀ b, z' (Φ.ρ₀ b) = Φ.pointOnThirdRing b) (y : ∀ n, F.𝒬t.WeylInvariantLevelRing F.I n) :
    vWRingHom z' (fun n => Z.ρW n (y n)) = Z.ζ (fun n => MvPolynomial.C (Z.ρW n (y n))) := by
  change z' (PointAgreement.constantPolynomialHom F fun n => Z.ρW n (y n)) = _
  rw [← PointAgreement.rho0_constantPolynomialHomTilde, h₁]
  change Φ.pointOnSecondRing (Φ.ρ₀ (PointAgreement.constantPolynomialHomTilde F y)) = _
  rw [PointAgreement.rho0_constantPolynomialHomTilde, PointAgreement.zP_psi2_eq_zeta_C]

theorem ne_taylorWiles_place_and_conj {n : ℕ} {v : Pl L} (hv : v ∈ 𝒢.W n) (a : Fin q) : v ≠ F.Λ.w n a ∧ v ≠ cP (F.Λ.w n a) := by
  have h1 : v ∉ F.PlacesWithAuxiliary n := hv.1
  unfold UnitaryHeckeFrame.PlacesWithAuxiliary WeightedShifting.addTaylorWilesPlaces at h1
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists] at h1
  exact ⟨fun e => h1.1.2 a e.symm, fun e => h1.2 a e.symm⟩

theorem hecke_sum_eq_esymm_satake_roots (hF : F.Ok) (hZ : Z.Ok) (h𝒢 : 𝒢.Ok)
    (hU' : ∀ b : ∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n), (∀ᶠ n in (U : Filter ℕ), b n = 0) → Z.ζ b = 0)
    (Φ : PowerSeriesCellFamily Z o) (z' : ConePolynomialRing F →+* Ql l) (h₁ : ∀ b, z' (Φ.ρ₀ b) = Φ.pointOnThirdRing b)
    (hL : ∀ (i : ∀ n, F.𝒬₂.I n) (y : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n),
      (∀ n, (∃ j, F.ix₂ n j = F.ix₂ n (i n) ∧ y n = F.𝒬₂.tW F.I n (MvPolynomial.X j)) ∨ ((F.ix₂ n (i n)).2.1 = 0 ∧ y n = 1)) →
      vW z' y = valueAtOperators z' i)
    (w : ℕ → Pl L) (φ : ℕ → G) (hW : ∀ n, w n ∈ 𝒢.W n) (hWc : ∀ n, cP (w n) ∈ 𝒢.W n) (hφ : ∀ n, FrAt (w n) (φ n))
    (hc : ∀ n, FrAt (cP (w n)) (𝒢.cx * φ n * 𝒢.cx⁻¹))
    (hχ : (𝒢.χU (fun n => (𝒢.cx * φ n * 𝒢.cx⁻¹)⁻¹) : Ql l) = limitCharacterInvFrobenius 𝒢 φ)
    (hlam : Z.ζ (fun n => ((Ideal.absNorm (w n).asIdeal : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) = limitCharacterInvFrobenius 𝒢 φ)
    (iA iB : ℕ → ∀ n, F.𝒬₂.I n) (hiA : ∀ a ≤ Rank.r, ∀ n, F.ix₂ n (iA a n) = (w n, a, true))
    (hiB : ∀ b ≤ Rank.r, ∀ n, F.ix₂ n (iB b n) = (cP (w n), b, false)) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 2 * Rank.r) :
    limitCharacterInvFrobenius 𝒢 φ ^ (k * (k - 1) / 2) * ∑ a ∈ range (Rank.r + 1), ∑ b ∈ range (Rank.r + 1),
      (if a + b = k then limitCharacterInvFrobenius 𝒢 φ ^ (a * (Rank.r - b)) * valueAtOperators z' (iA a) * valueAtOperators z' (iB b) else 0) =
      (rootsM 𝒢 φ).esymm k := by
  choose it hit using fun n => hF.existsIndex n (w n) k (HeckeLiftAtPlace.notMem_and_conj_ne_and_ne_taylorWiles_place hF (hW n)).1 (HeckeLiftAtPlace.notMem_and_conj_ne_and_ne_taylorWiles_place hF (hW n)).2.1
    (fun a => ne_taylorWiles_place_and_conj (hW n) a) hk
  choose xs ys hxy hρ using fun n => hZ.rho.op n (it n)
  have hxy' : ∀ n a, a ≤ Rank.r → IsHeckeOperatorElement F.𝒬₂ F.ix₂ F.I n (w n) a true (xs n a) ∧
      IsHeckeOperatorElement F.𝒬₂ F.ix₂ F.I n (cP (w n)) a false (ys n a) := fun n a ha => by
    have := hxy n a ha
    rwa [hit n] at this
  choose XW hXW using fun n a => HeckeLiftAtPlace.exists_invariant_heckeOperator hF (hW n) a true (xs n a) fun ha => (hxy' n a ha).1
  choose YW hYW using fun n a => HeckeLiftAtPlace.exists_invariant_heckeOperator hF (hWc n) a false (ys n a) fun ha => (hxy' n a ha).2
  have hkey : ∀ n, Z.ρW n (F.𝒬t.tW F.I n (MvPolynomial.X (it n))) = ∑ a ∈ range (Rank.r + 1), ∑ b ∈ range (Rank.r + 1),
      if a + b = k then ((Ideal.absNorm (w n).asIdeal : ℕ) : F.𝒬₂.WeylInvariantLevelRing F.I n) ^ (a * (Rank.r - b)) * XW n a * YW n b
      else 0 := fun n => by
    apply Subtype.val_injective
    change InvariantRing.val _ _ _ = InvariantRing.val _ _ _
    rw [hZ.rhoW n]
    change Z.ρ n (F.𝒬t.op F.I n (it n)) = _
    rw [hρ n, hit n, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have ha' : a ≤ Rank.r := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have hb' : b ≤ Rank.r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
    split_ifs
    · rw [map_mul, map_mul, map_pow, map_natCast, (hXW n a ha').1, (hYW n b hb').1]
    · rw [map_zero]
  have hA : ∀ a ≤ Rank.r, vWRingHom z' (fun n => XW n a) = valueAtOperators z' (iA a) := fun a ha => by
    rw [← vW_eq_vWRingHom]
    refine hL (iA a) _ fun n => ?_
    obtain ⟨-, j, hj, h⟩ := hXW n a ha
    rcases h with h | ⟨h0, h⟩
    · exact Or.inl ⟨j, by rw [hj, hiA a ha n], h⟩
    · exact Or.inr ⟨by rw [hiA a ha n]; exact h0, h⟩
  have hB : ∀ b ≤ Rank.r, vWRingHom z' (fun n => YW n b) = valueAtOperators z' (iB b) := fun b hb => by
    rw [← vW_eq_vWRingHom]
    refine hL (iB b) _ fun n => ?_
    obtain ⟨-, j, hj, h⟩ := hYW n b hb
    rcases h with h | ⟨h0, h⟩
    · exact Or.inl ⟨j, by rw [hj, hiB b hb n], h⟩
    · exact Or.inr ⟨by rw [hiB b hb n]; exact h0, h⟩
  have hN : vWRingHom z' (fun n => ((Ideal.absNorm (w n).asIdeal : ℕ) : F.𝒬₂.WeylInvariantLevelRing F.I n)) = limitCharacterInvFrobenius 𝒢 φ := by
    have e : (fun n => ((Ideal.absNorm (w n).asIdeal : ℕ) : F.𝒬₂.WeylInvariantLevelRing F.I n)) =
        fun n => Z.ρW n ((Ideal.absNorm (w n).asIdeal : ℕ) : F.𝒬t.WeylInvariantLevelRing F.I n) := funext fun n => (map_natCast _ _).symm
    rw [e, vWh_rho Φ z' h₁]
    simp only [map_natCast]
    exact hlam
  have e2 : (fun n => Z.ρW n (F.𝒬t.tW F.I n (MvPolynomial.X (it n)))) = ∑ a ∈ range (Rank.r + 1),
      ∑ b ∈ range (Rank.r + 1), if a + b = k then
        (fun n => ((Ideal.absNorm (w n).asIdeal : ℕ) : F.𝒬₂.WeylInvariantLevelRing F.I n)) ^ (a * (Rank.r - b)) *
          (fun n => XW n a) * (fun n => YW n b) else 0 := funext fun n => by
    simp only [hkey n, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · simp only [Pi.mul_apply, Pi.pow_apply]
    · rw [Pi.zero_apply]
  have hz : vWRingHom z' (fun n => Z.ρW n (F.𝒬t.tW F.I n (MvPolynomial.X (it n)))) = ∑ a ∈ range (Rank.r + 1),
      ∑ b ∈ range (Rank.r + 1), (if a + b = k then limitCharacterInvFrobenius 𝒢 φ ^ (a * (Rank.r - b)) * valueAtOperators z' (iA a) * valueAtOperators z' (iB b) else 0) := by
    rw [e2, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have ha' : a ≤ Rank.r := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have hb' : b ≤ Rank.r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
    split_ifs
    · rw [map_mul, map_mul, map_pow, hN, hA a ha', hB b hb']
    · rw [map_zero]
  have htv : Z.ζ (fun n => MvPolynomial.C (Z.ρW n (F.𝒬t.tW F.I n (MvPolynomial.X (it n))))) = ∑ a ∈ range (Rank.r + 1),
      ∑ b ∈ range (Rank.r + 1), if a + b = k then
      limitCharacterInvFrobenius 𝒢 φ ^ (a * (Rank.r - b)) * Z.ζ (fun n => MvPolynomial.C (XW n a)) * Z.ζ (fun n => MvPolynomial.C (YW n b))
      else 0 := by
    have e : (fun n => MvPolynomial.C (Z.ρW n (F.𝒬t.tW F.I n (MvPolynomial.X (it n))))) = ∑ a ∈ range (Rank.r + 1),
        ∑ b ∈ range (Rank.r + 1), if a + b = k then
          (fun n => ((Ideal.absNorm (w n).asIdeal : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) ^ (a * (Rank.r - b)) *
            (fun n => MvPolynomial.C (XW n a)) * (fun n => MvPolynomial.C (YW n b)) else 0 := funext fun n => by
      simp only [hkey n, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · simp only [map_mul, map_pow, map_natCast, Pi.mul_apply, Pi.pow_apply]
      · rw [map_zero, Pi.zero_apply]
    rw [e, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · rw [map_mul, map_mul, map_pow, hlam]
    · rw [map_zero]
  have hX : ∀ a ≤ Rank.r, limitCharacterInvFrobenius 𝒢 φ ^ (a * (a - 1) / 2) * Z.ζ (fun n => MvPolynomial.C (XW n a)) =
      (eig (𝒢.ρ fun n => (φ n)⁻¹).val).esymm a := by
    intro a ha
    choose j hj using fun n => ((hXW n a) ha).2
    have hk' := h𝒢.hk w φ a true j fun n => ⟨hW n, hφ n, (hj n).1⟩
    simp only [↓reduceIte, Multiset.map_id'] at hk'
    rcases Nat.eq_zero_or_pos a with rfl | ha1
    · have h1 : Z.ζ (fun n => F.tG n (MvPolynomial.X (j n))) = 1 := by simpa [Multiset.esymm] using hk'
      have h2 := HeckeLiftAtPlace.zeta_or hU' (fun n => MvPolynomial.C (XW n 0)) (fun n => F.tG n (MvPolynomial.X (j n)))
        (fun n => by
          rcases (hj n).2 with h | ⟨-, h⟩
          · left; rw [h]; rfl
          · right; rw [h, map_one]) h1
      simp [h2, Multiset.esymm]
    · have e : (fun n => MvPolynomial.C (XW n a)) = fun n => F.tG n (MvPolynomial.X (j n)) := funext fun n => by
        rcases (hj n).2 with h | ⟨h0, -⟩
        · rw [h]; rfl
        · omega
      rw [e]
      exact hk'
  have eG : ∀ n, (𝒢.cx * φ n * 𝒢.cx⁻¹)⁻¹ = 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹ := fun n => by group
  have hχ' : (𝒢.χU (fun n => 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹) : Ql l) = limitCharacterInvFrobenius 𝒢 φ := by simpa only [eG] using hχ
  have hY : ∀ b ≤ Rank.r, limitCharacterInvFrobenius 𝒢 φ ^ (b * (b - 1) / 2) * Z.ζ (fun n => MvPolynomial.C (YW n b)) =
      ((eig (𝒢.ρ fun n => 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹).val).map fun y => limitCharacterInvFrobenius 𝒢 φ ^ (Rank.r - 1) / y).esymm b := by
    intro b hb
    choose j hj using fun n => ((hYW n b) hb).2
    have hk' := h𝒢.hk (fun n => cP (w n)) (fun n => 𝒢.cx * φ n * 𝒢.cx⁻¹) b false j fun n => ⟨hWc n, hc n, (hj n).1⟩
    simp only [eG, Bool.false_eq_true, ↓reduceIte, hχ'] at hk'
    rcases Nat.eq_zero_or_pos b with rfl | hb1
    · have h1 : Z.ζ (fun n => F.tG n (MvPolynomial.X (j n))) = 1 := by simpa [Multiset.esymm] using hk'
      have h2 := HeckeLiftAtPlace.zeta_or hU' (fun n => MvPolynomial.C (YW n 0)) (fun n => F.tG n (MvPolynomial.X (j n)))
        (fun n => by
          rcases (hj n).2 with h | ⟨-, h⟩
          · left; rw [h]; rfl
          · right; rw [h, map_one]) h1
      simp [h2, Multiset.esymm]
    · have e : (fun n => MvPolynomial.C (YW n b)) = fun n => F.tG n (MvPolynomial.X (j n)) := funext fun n => by
        rcases (hj n).2 with h | ⟨h0, -⟩
        · rw [h]; rfl
        · omega
      rw [e]
      exact hk'
  rw [← vWh_rho Φ z' h₁, hz] at htv
  rw [htv]
  exact SatakeEsymmCombination.comb Rank.r (limitCharacterInvFrobenius 𝒢 φ) _ _ (LocalEigenvalueNonvanishing.eig_card _) (by rw [Multiset.card_map, LocalEigenvalueNonvanishing.eig_card]) _ _ hX hY k
end SatakeSymmetricFunctions
end Classicality
end
end
section

open Finset Polynomial

noncomputable section
namespace Classicality
namespace SatakePolynomial
variable {K : Type} [Field K]

def poly (r : ℕ) (s : ℕ → K) : K[X] := ∑ a ∈ range (r + 1), monomial (r - a) (s a)

theorem coeff_poly (r : ℕ) (s : ℕ → K) {a : ℕ} (ha : a ≤ r) : (poly r s).coeff (r - a) = s a := by
  rw [poly, finsetSum_coeff, Finset.sum_eq_single a]
  · rw [coeff_monomial, if_pos rfl]
  · intro b hb hba
    rw [coeff_monomial, if_neg]
    have := Finset.mem_range.1 hb
    omega
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le ha)) h

theorem natDegree_poly_le (r : ℕ) (s : ℕ → K) : (poly r s).natDegree ≤ r :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_monomial_le _).trans (Nat.sub_le _ _)

theorem natDegree_poly (r : ℕ) (s : ℕ → K) (h0 : s 0 = 1) : (poly r s).natDegree = r := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_poly_le r s) ?_
  have := coeff_poly r s (Nat.zero_le r)
  rw [Nat.sub_zero] at this
  rw [this, h0]
  exact one_ne_zero

theorem monic_poly (r : ℕ) (s : ℕ → K) (h0 : s 0 = 1) : (poly r s).Monic := by
  refine monic_of_natDegree_le_of_coeff_eq_one r (natDegree_poly_le r s) ?_
  have := coeff_poly r s (Nat.zero_le r)
  rw [Nat.sub_zero] at this
  rw [this, h0]

variable [IsAlgClosed K]

theorem card_roots_poly (r : ℕ) (s : ℕ → K) (h0 : s 0 = 1) : Multiset.card (poly r s).roots = r := by
  rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_poly r s h0]

theorem esymm_poly (r : ℕ) (s : ℕ → K) (h0 : s 0 = 1) {a : ℕ} (ha : a ≤ r) :
    (poly r s).roots.esymm a = (-1) ^ a * s a := by
  have hd := natDegree_poly r s h0
  have e := coeff_eq_esymm_roots_of_card (p := poly r s) (IsAlgClosed.card_roots_eq_natDegree) (k := r - a) (by omega)
  rw [coeff_poly r s ha, (monic_poly r s h0).leadingCoeff, hd, one_mul, show r - (r - a) = a by omega] at e
  rw [e, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

omit [IsAlgClosed K] in
theorem eq_of_esymm (s t : Multiset K) {N : ℕ} (hs : Multiset.card s = N) (ht : Multiset.card t = N)
    (h : ∀ k ≤ N, s.esymm k = t.esymm k) : s = t := by
  have hp : (s.map fun a => X - C a).prod = (t.map fun a => X - C a).prod := by
    ext m
    by_cases hm : m ≤ N
    · rw [Multiset.prod_X_sub_C_coeff s (hs ▸ hm), Multiset.prod_X_sub_C_coeff t (ht ▸ hm), hs, ht, h _ (Nat.sub_le _ _)]
    · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt]
      · rw [natDegree_multiset_prod_X_sub_C_eq_card, ht]; omega
      · rw [natDegree_multiset_prod_X_sub_C_eq_card, hs]; omega
  rw [← roots_multiset_prod_X_sub_C s, hp, roots_multiset_prod_X_sub_C]

omit [IsAlgClosed K] in
theorem prod_eq_esymm (s : Multiset K) : s.prod = s.esymm (Multiset.card s) := by
  simp [Multiset.esymm, Multiset.powersetCard_self]

theorem sat_roots (r : ℕ) (c : K) (hc : c ≠ 0) (A B : ℕ → K) (hA : A 0 = 1) (hB : B 0 = 1) (M : Multiset K)
    (hM : Multiset.card M = 2 * r)
    (h : ∀ k, 1 ≤ k → k ≤ 2 * r → M.esymm k = c ^ (k * (k - 1) / 2) * ∑ a ∈ range (r + 1), ∑ b ∈ range (r + 1),
      (if a + b = k then c ^ (a * (r - b)) * A a * B b else 0)) :
    ∃ ρ : Multiset K, Multiset.card ρ = r ∧ ρ.prod = c ^ (r * (r - 1) / 2) * c ^ (r * r) * A r ∧ ρ ≤ M := by
  let sA : ℕ → K := fun a => (-1) ^ a * (c ^ (a * (a - 1) / 2) * c ^ (a * r) * A a)
  let sB : ℕ → K := fun b => (-1) ^ b * (c ^ (b * (b - 1) / 2) * B b)
  have hA0 : sA 0 = 1 := by simp [sA, hA]
  have hB0 : sB 0 = 1 := by simp [sB, hB]
  have cρ := card_roots_poly r sA hA0
  have cσ := card_roots_poly r sB hB0
  have eρ : ∀ a ≤ r, (poly r sA).roots.esymm a = c ^ (a * (a - 1) / 2) * c ^ (a * r) * A a := fun a ha => by
    rw [esymm_poly r sA hA0 ha]
    simp only [sA]
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have eσ : ∀ b ≤ r, (poly r sB).roots.esymm b = c ^ (b * (b - 1) / 2) * B b := fun b hb => by
    rw [esymm_poly r sB hB0 hb]
    simp only [sB]
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have hα : Multiset.card ((poly r sA).roots.map fun x => (c ^ r)⁻¹ * x) = r := by
    rw [Multiset.card_map, cρ]
  have eα : ∀ a ≤ r, c ^ (a * (a - 1) / 2) * A a = ((poly r sA).roots.map fun x => (c ^ r)⁻¹ * x).esymm a := fun a ha => by
    rw [SatakeEsymmCombination.esymm_map_mul, eρ a ha, inv_pow, ← pow_mul, mul_comm r a]
    have hne : c ^ (a * r) ≠ 0 := pow_ne_zero _ hc
    field_simp
  have hαρ : (((poly r sA).roots.map fun x => (c ^ r)⁻¹ * x).map fun x => c ^ r * x) = (poly r sA).roots := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (poly r sA).roots]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp only [Function.comp, id]
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero r hc), one_mul]
  have hk : ∀ k ≤ 2 * r, ((poly r sA).roots + (poly r sB).roots).esymm k = M.esymm k := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp [Multiset.esymm, Multiset.powersetCard_zero_left]
    rw [h k hk1 hk, SatakeEsymmCombination.comb r c _ _ hα cσ A B eα (fun b hb => (eσ b hb).symm) k, hαρ]
  have hsum : (poly r sA).roots + (poly r sB).roots = M :=
    eq_of_esymm _ _ (by rw [Multiset.card_add, cρ, cσ]; ring) hM hk
  refine ⟨(poly r sA).roots, cρ, ?_, ?_⟩
  · rw [prod_eq_esymm, cρ, eρ r le_rfl]
  · rw [← hsum]
    exact Multiset.le_add_right _ _
omit [IsAlgClosed K] in
theorem multiset_prod_map_const_mul (c : K) (s : Multiset K) : (s.map fun x => c * x).prod = c ^ Multiset.card s * s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.card_cons, Multiset.prod_cons, pow_succ]
    ring
end SatakePolynomial
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField Finset
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld G Gal)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open UnitaryLift (cP)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace SatakeLabels
open T UnitTorsionStatements SatakeSubmultiset GenericElementEnumeration
theorem satSubOfR_holds : SatSubOfR := by
  intro hU hL hW _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ j z' hO w φ i hw
  have hU' := hU l E L q U F Z hF hZ hB 𝒢 h𝒢
  have hL' := hL l E L q U F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ j z' hO
  have hWc : ∀ n, cP (w n) ∈ 𝒢.W n := fun n => hW l E L q U F Z hF hZ hB 𝒢 h𝒢 n (w n) (hw n).1
  have hc : ∀ n, FrAt (cP (w n)) (𝒢.cx * φ n * 𝒢.cx⁻¹) := fun n =>
    FrobeniusComplexConjugation.frConj_holds L 𝒢.cx h𝒢.base.2.2.2 (w n) (φ n) (hw n).2.1
  have t1 : Tendsto (fun n => ((Ideal.absNorm (w n).asIdeal : ℕ) : Ql l)) (U : Filter ℕ) (nhds (limitCharacterInvFrobenius 𝒢 φ)) := by
    have hG : IsGaloisSequence L fun n => (φ n)⁻¹ := fun n => inv_mem (HeckeLiftAtPlace.frob_gal (hw n).2.1)
    refine (h𝒢.chU _ hG).congr fun n => ?_
    have e := h𝒢.chi.2.2 (w n) (φ n) (HeckeLiftAtPlace.notMem_and_conj_ne_and_ne_taylorWiles_place hF (hw n).1).2.2.1 (hw n).2.1
    rw [e]
    rfl
  have t2 : Tendsto (fun n => ((Ideal.absNorm (w n).asIdeal : ℕ) : Ql l)) (U : Filter ℕ)
      (nhds (𝒢.χU fun n => (𝒢.cx * φ n * 𝒢.cx⁻¹)⁻¹ : Ql l)) := by
    have hG : IsGaloisSequence L fun n => (𝒢.cx * φ n * 𝒢.cx⁻¹)⁻¹ := fun n => inv_mem (HeckeLiftAtPlace.frob_gal (hc n))
    refine (h𝒢.chU _ hG).congr fun n => ?_
    have e := h𝒢.chi.2.2 (cP (w n)) _ (HeckeLiftAtPlace.notMem_and_conj_ne_and_ne_taylorWiles_place hF (hWc n)).2.2.1 (hc n)
    rw [e, AutomorphicCohomology.SatakeValueAtFirstHecke.absNorm_conjugatePlace₄]
    rfl
  have hχ := tendsto_nhds_unique t2 t1
  have hlam : Z.ζ (fun n => ((Ideal.absNorm (w n).asIdeal : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) =
      limitCharacterInvFrobenius 𝒢 φ := by
    refine CentralScalarLimit.zetaLim_of hZ hU' _ _ fun K => ?_
    have hp : (0 : ℝ) < ‖(l : Ql l)‖ ^ K :=
      pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) K
    exact (Metric.tendsto_nhds.1 t1 _ hp).mono fun n h => by rw [← dist_eq_norm]; exact h.le
  have exA : ∀ (a : ℕ) n, ∃ j, a ≤ Rank.r → F.ix₂ n j = (w n, a, true) := fun a n => by
    have hs := HeckeLiftAtPlace.notMem_and_conj_ne_and_ne_taylorWiles_place hF (hw n).1
    obtain ⟨j0, -⟩ := hF.all₂ n (w n) 0 true hs.1 hs.2.1 hs.2.2.2 (Nat.zero_le _)
    by_cases ha : a ≤ Rank.r
    · obtain ⟨j, hj⟩ := hF.all₂ n (w n) a true hs.1 hs.2.1 hs.2.2.2 ha
      exact ⟨j, fun _ => hj⟩
    · exact ⟨j0, fun h => absurd h ha⟩
  have exB : ∀ (b : ℕ) n, ∃ j, b ≤ Rank.r → F.ix₂ n j = (cP (w n), b, false) := fun b n => by
    have hs := HeckeLiftAtPlace.notMem_and_conj_ne_and_ne_taylorWiles_place hF (hWc n)
    obtain ⟨j0, -⟩ := hF.all₂ n (cP (w n)) 0 false hs.1 hs.2.1 hs.2.2.2 (Nat.zero_le _)
    by_cases hb : b ≤ Rank.r
    · obtain ⟨j, hj⟩ := hF.all₂ n (cP (w n)) b false hs.1 hs.2.1 hs.2.2.2 hb
      exact ⟨j, fun _ => hj⟩
    · exact ⟨j0, fun h => absurd h hb⟩
  choose iA hiA using exA
  choose iB hiB using exB
  have hone : vW z' (fun _ => 1) = 1 := by
    show z' (fun n => MvPolynomial.C (TensorExtensionRing.inl _ _ _ (1 : F.𝒬₂.WeylInvariantLevelRing F.I n))) = 1
    simp only [map_one]
    exact z'.map_one
  have hA0 : valueAtOperators z' (iA 0) = 1 := by
    rw [← hL' (iA 0) (fun _ => 1) fun n => Or.inr ⟨by rw [hiA 0 n (Nat.zero_le _)], rfl⟩, hone]
  have hB0 : valueAtOperators z' (iB 0) = 1 := by
    rw [← hL' (iB 0) (fun _ => 1) fun n => Or.inr ⟨by rw [hiB 0 n (Nat.zero_le _)], rfl⟩, hone]
  have hAr : valueAtOperators z' (iA Rank.r) = valueAtOperators z' i :=
    hL' i (fun n => F.𝒬₂.tW F.I n (MvPolynomial.X (iA Rank.r n))) fun n =>
      Or.inl ⟨iA Rank.r n, by rw [hiA _ n le_rfl, (hw n).2.2], rfl⟩
  have hM : Multiset.card (rootsM 𝒢 φ) = 2 * Rank.r := by
    unfold rootsM
    rw [Multiset.card_add, Multiset.card_map, Multiset.card_map, LocalEigenvalueNonvanishing.eig_card, LocalEigenvalueNonvanishing.eig_card]
    ring
  have h0 : limitCharacterInvFrobenius 𝒢 φ ≠ 0 := Units.ne_zero _
  obtain ⟨ρ, hcard, hprod, hle⟩ := SatakePolynomial.sat_roots Rank.r (limitCharacterInvFrobenius 𝒢 φ) h0 (fun a => valueAtOperators z' (iA a))
    (fun b => valueAtOperators z' (iB b)) hA0 hB0 (rootsM 𝒢 φ) hM fun k hk1 hk =>
      (SatakeSymmetricFunctions.hecke_sum_eq_esymm_satake_roots hF hZ h𝒢 hU' Φ z' hO.1 hL' w φ (fun n => (hw n).1) hWc (fun n => (hw n).2.1) hc hχ hlam iA iB
        (fun a ha n => hiA a n ha) (fun b hb n => hiB b n hb) k hk1 hk).symm
  have hr : Rank.r ≠ 0 := by have := hF.two; omega
  have hpr : limitCharacterInvFrobenius 𝒢 φ ^ Rank.r ≠ 0 := pow_ne_zero _ h0
  refine ⟨ρ.map fun x => (limitCharacterInvFrobenius 𝒢 φ ^ Rank.r)⁻¹ * x, by rw [Multiset.card_map, hcard], ?_, ?_⟩
  · rw [SatakePolynomial.multiset_prod_map_const_mul, hcard, hprod, ← hAr, inv_pow, ← pow_mul]
    show _ = limitCharacterInvFrobenius 𝒢 φ ^ (Rank.r * (Rank.r - 1) / 2) * _
    have : limitCharacterInvFrobenius 𝒢 φ ^ (Rank.r * Rank.r) ≠ 0 := pow_ne_zero _ h0
    field_simp
  · refine le_of_le_of_eq (Multiset.map_le_map hle) ?_
    unfold rootsM
    rw [Multiset.map_add, Multiset.map_map, Multiset.map_map]
    congr 1
    · conv_rhs => rw [← Multiset.map_id (eig (𝒢.ρ fun n => (φ n)⁻¹).val)]
      refine Multiset.map_congr rfl fun x _ => ?_
      simp only [Function.comp, id]
      rw [← mul_assoc, inv_mul_cancel₀ hpr, one_mul]
    · refine Multiset.map_congr rfl fun y _ => ?_
      simp only [Function.comp]
      have h1 : limitCharacterInvFrobenius 𝒢 φ ^ (Rank.r - 1) ≠ 0 := pow_ne_zero _ h0
      show (limitCharacterInvFrobenius 𝒢 φ ^ Rank.r)⁻¹ * (limitCharacterInvFrobenius 𝒢 φ ^ (Rank.r - 1) / y) = (limitCharacterInvFrobenius 𝒢 φ * y)⁻¹
      rw [← pow_sub_one_mul hr, div_eq_mul_inv, mul_inv, mul_inv,
        show ∀ p x u : Ql l, p⁻¹ * x * (p * u) = x * u * (p⁻¹ * p) from fun p x u => by ring, inv_mul_cancel₀ h1, mul_one]
end SatakeLabels
end Classicality
end
end
section

noncomputable section
namespace Classicality
namespace SatakeSubmultiset
theorem satSub_of (hU : BoundaryPointStatements.PointFactorsThroughUltrafilter) (hL : SatakeLabels.SatakeOperatorLabels) : SatSub :=
  SatakeLabels.satSubOfR_holds hU hL RC.wConj_holds
theorem satSubOf_of (hL : SatakeLabels.SatakeOperatorLabels) : SatSubOf := fun hU => satSub_of hU hL
end SatakeSubmultiset
end Classicality
end
end
