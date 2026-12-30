import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.Statements
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.Statement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GeneralLinearStatements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.ScalarComposite
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.WeylOperatorsOnQuotients
section

open Polynomial

noncomputable section
namespace Classicality
namespace ReversedPolynomial

variable {R : Type} [CommRing R]

def reversedPoly (r : ℕ) (a : ℕ → R) : R[X] := ∑ m ∈ Finset.range (r + 1), C (a (r - m)) * X ^ m

theorem reversedPoly_coeff (r : ℕ) (a : ℕ → R) (m : ℕ) :
    (reversedPoly r a).coeff m = if m ≤ r then a (r - m) else 0 := by
  unfold reversedPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem reversedPoly_natDegree_le (r : ℕ) (a : ℕ → R) : (reversedPoly r a).natDegree ≤ r := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [reversedPoly_coeff, if_neg (by exact_mod_cast (not_le.2 hm))]

theorem reversedPoly_monic [Nontrivial R] (r : ℕ) (a : ℕ → R) (h0 : a 0 = 1) : (reversedPoly r a).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one r (reversedPoly_natDegree_le r a)
  rw [reversedPoly_coeff, if_pos le_rfl, Nat.sub_self, h0]

theorem reversedPoly_map {S : Type} [CommRing S] (f : R →+* S) (r : ℕ) (a : ℕ → R) :
    (reversedPoly r a).map f = reversedPoly r (fun k => f (a k)) := by
  simp [reversedPoly, Polynomial.map_sum]

theorem reversedPoly_natDegree_eq [Nontrivial R] (r : ℕ) (a : ℕ → R) (h0 : a 0 = 1) : (reversedPoly r a).natDegree = r :=
  le_antisymm (reversedPoly_natDegree_le r a) (le_natDegree_of_ne_zero (by rw [reversedPoly_coeff, if_pos le_rfl, Nat.sub_self, h0]; exact one_ne_zero))

omit [CommRing R] in
theorem fin_enum (s : Multiset R) (n : ℕ) (hs : Multiset.card s = n) : ∃ t : Fin n → R, Finset.univ.val.map t = s := by
  subst hs
  induction s using Quotient.inductionOn with
  | h L =>
    refine ⟨fun j => L.get (Fin.cast (by simp) j), ?_⟩
    rw [Fin.univ_val_map]
    congr 1
    apply List.ext_getElem (by simp)
    intro n h1 h2
    simp

end ReversedPolynomial
end Classicality
end
end
section

open Polynomial
open AutomorphyLiftingStatement (Ql Ol)

noncomputable section
namespace Classicality
namespace EsymmOfRoots

open ReversedPolynomial

variable {l : ℕ} [Fact l.Prime]

theorem exists_roots_esymm_eq (r : ℕ) (a : ℕ → Ql l) (h0 : a 0 = 1) (hz : ∀ k, r < k → a k = 0) :
    ∃ t : Fin r → Ql l, (∀ j, (reversedPoly r a).IsRoot (-t j)) ∧ ∀ k, NormFunctor.elementarySymmetricValue t k = a k := by
  have hm := reversedPoly_monic r a h0
  have hd := reversedPoly_natDegree_eq r a h0
  have hc : Multiset.card (reversedPoly r a).roots = r := by rw [IsAlgClosed.card_roots_eq_natDegree, hd]
  set s := (reversedPoly r a).roots.map Neg.neg with hsdef
  have hs : Multiset.card s = r := by rw [hsdef, Multiset.card_map, hc]
  have hprod : (s.map fun x => X + C x).prod = reversedPoly r a := by
    rw [hsdef, Multiset.map_map]
    have e : ((fun x => X + C x) ∘ Neg.neg : Ql l → (Ql l)[X]) = fun x => X - C x := by
      funext x; simp [sub_eq_add_neg]
    rw [e]
    exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by rw [hc, hd])
  have hes : ∀ k, s.esymm k = a k := by
    intro k
    by_cases hk : k ≤ r
    · have h1 := Multiset.prod_X_add_C_coeff s (k := r - k) (by rw [hs]; omega)
      rw [hprod, hs, Nat.sub_sub_self hk, reversedPoly_coeff, if_pos (Nat.sub_le _ _), Nat.sub_sub_self hk] at h1
      exact h1.symm
    · unfold Multiset.esymm
      rw [Multiset.powersetCard_eq_empty _ (by rw [hs]; omega), hz k (by omega)]
      simp
  obtain ⟨t, ht⟩ := fin_enum s r hs
  refine ⟨t, fun j => ?_, fun k => ?_⟩
  · have hj : t j ∈ s := by rw [← ht]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ j)
    rw [hsdef, Multiset.mem_map] at hj
    obtain ⟨x, hx, hxe⟩ := hj
    rw [← hxe, neg_neg]
    exact (mem_roots hm.ne_zero).1 hx
  · unfold NormFunctor.elementarySymmetricValue
    rw [← Finset.esymm_map_val, ht, hes]

end EsymmOfRoots
end Classicality
end
end
section

open Polynomial
open AutomorphyLiftingStatement (Ql Ol)

noncomputable section
namespace Classicality
namespace IntegralUnitRoots

open ReversedPolynomial

variable {l : ℕ} [Fact l.Prime]

theorem root_reversedPoly_mem_integers (r : ℕ) (a : ℕ → Ql l) (h0 : a 0 = 1) (hO : ∀ k, a k ∈ Ol l) (y : Ql l)
    (hy : (reversedPoly r a).IsRoot (-y)) : y ∈ Ol l := by
  set b : ℕ → Ol l := fun k => ⟨a k, hO k⟩ with hb
  have hmap : (reversedPoly r b).map (algebraMap (Ol l) (Ql l)) = reversedPoly r a := by
    rw [reversedPoly_map]; rfl
  have hb0 : b 0 = 1 := Subtype.ext h0
  have hi : IsIntegral (Ol l) (-y) := ⟨reversedPoly r b, reversedPoly_monic r b hb0, by rw [eval₂_eq_eval_map, hmap]; exact hy⟩
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  have hz' : -y ∈ Ol l := by rw [← hz]; exact z.2
  simpa using neg_mem hz'

theorem esymm_top_eq_prod_padic {r : ℕ} (t : Fin r → Ql l) : NormFunctor.elementarySymmetricValue t r = ∏ j, t j := by
  unfold NormFunctor.elementarySymmetricValue
  have h := Finset.powersetCard_self (Finset.univ : Finset (Fin r))
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [h, Finset.sum_singleton]

theorem unit_part {r : ℕ} (t : Fin r → Ql l) (ar : Ql l) (hmem : ∀ j, t j ∈ Ol l) (hprod : ∏ j, t j = ar)
    (har : ar ≠ 0) (hinv : ar⁻¹ ∈ Ol l) (j : Fin r) : t j ≠ 0 ∧ (t j)⁻¹ ∈ Ol l := by
  have h1 := Finset.mul_prod_erase Finset.univ t (Finset.mem_univ j)
  rw [hprod] at h1
  have hne : t j ≠ 0 := by
    intro e; rw [e, zero_mul] at h1; exact har h1.symm
  refine ⟨hne, ?_⟩
  have h2 : (t j)⁻¹ = ar⁻¹ * ∏ i ∈ Finset.univ.erase j, t i := by
    apply inv_eq_of_mul_eq_one_right
    rw [mul_left_comm, h1, inv_mul_cancel₀ har]
  rw [h2]
  exact mul_mem hinv (prod_mem fun i _ => hmem i)

end IntegralUnitRoots
end Classicality
end
end
section

noncomputable section
namespace Classicality
namespace EsymmBoundaryValues

variable {R : Type} [CommRing R]

theorem esymm_zero_eq_one {m : ℕ} (t : Fin m → R) : NormFunctor.elementarySymmetricValue t 0 = 1 := by
  simp [NormFunctor.elementarySymmetricValue]

theorem esymm_eq_zero_of_lt {m : ℕ} (t : Fin m → R) (k : ℕ) (h : m < k) : NormFunctor.elementarySymmetricValue t k = 0 := by
  unfold NormFunctor.elementarySymmetricValue
  rw [Finset.powersetCard_eq_empty.2 (by simpa using h), Finset.sum_empty]

theorem esymm_card_eq_prod {m : ℕ} (t : Fin m → R) : NormFunctor.elementarySymmetricValue t m = ∏ j, t j := by
  unfold NormFunctor.elementarySymmetricValue
  have h := Finset.powersetCard_self (Finset.univ : Finset (Fin m))
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [h, Finset.sum_singleton]

theorem inv_inj (W : Type) [Group W] [MulSemiringAction W R] : Function.Injective (InvariantRing.val R W) :=
  fun _ _ h => Subtype.ext h

theorem inv_fixed (W : Type) [Group W] [MulSemiringAction W R] (u : Rˣ) (hx : (u : R) ∈ FixedPoints.subring R W) :
    ((u⁻¹ : Rˣ) : R) ∈ FixedPoints.subring R W := by
  intro w
  have h1 : w • (u : R) = u := hx w
  have h2 : w • ((u⁻¹ : Rˣ) : R) * (u : R) = 1 := by
    rw [← h1, ← smul_mul', Units.inv_mul, smul_one]
  calc w • ((u⁻¹ : Rˣ) : R) = w • ((u⁻¹ : Rˣ) : R) * ((u : R) * ((u⁻¹ : Rˣ) : R)) := by rw [Units.mul_inv, mul_one]
    _ = ((u⁻¹ : Rˣ) : R) := by rw [← mul_assoc, h2, one_mul]

end EsymmBoundaryValues
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)}
def shJ {V : Type} (j : ℤ) (e : V × Bool) : ℤ := if e.2 then j else -j
structure CharacterDeterminantTwist (X : GLmLevelInput l E L Λ 𝒬) (𝒢 : GaloisInput X) (Θ : ThD l L Rank.r) (J : LvJ L Rank.r) (S : Finset (Pl L)) (j : ℤ) (S' : Finset (Pl L))
    (J' : LvJ L Rank.r) (χ : GLa L Rank.r →* (OE E)ˣ) (χp : X.Lc.dbl.G Rank.r →* (OE E)ˣ) (θ₀ θ₁ : Fin q → (OE E)ˣ) : Prop where
  sub : S ⊆ S' ∧ (∀ w ∈ S', cP w ≠ w ∧ cP w ∈ S' ∧ UnitarySimilitudeShimura.SplitE 𝒢.E₀ w) ∧ (∀ n i, Λ.w n i ∉ S') ∧ Θ.q₂ ∈ S'
  lev : IsHyperspecialOutsideLevel l J' S' ∧ (∀ w, J' w ≤ J w) ∧ (∀ w ∈ UnitaryTraceFormula.ovP L l, J' w = J w) ∧ J' (cP Θ.q₂) = SymplecticTransfer.IntegralGLSubgroup _ (Fin Rank.r)
  deep : ∃ w₀ ∈ S', w₀ ∉ UnitaryTraceFormula.ovP L l ∧ ∃ p₀ : ℕ, p₀.Prime ∧ (p₀ : 𝓞 L) ∈ w₀.asIdeal ∧ ∀ w ∈ ({w₀, cP w₀} : Set (Pl L)), ∀ g ∈ J' w, ∀ i j,
    Valued.v (g.val i j - (1 : Matrix _ _ (Fv L w)) i j) ≤ Valued.v ((p₀ : Fv L w) ^ 2)
  twd : TwistingCharacterData X J' χ χp (shJ j) θ₀ θ₁
  opT : ∀ (w : Pl L) φ k b, w ∉ S' → FrAt w φ → k ≤ Rank.r → (((χ (heckeLocalElement (w, k, b)) : (OE E)ˣ) : OE E) : Ql l) =
    ((((Θ.θ φ⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) * (Ideal.absNorm w.asIdeal : Ql l) ^ j) ^ (if b then (k : ℤ) else -k)
  opU : ∀ v (k : Fin (Rank.r + 1)), (((χp (X.PG.t (.inr (.inl ((v, false), k)))) : (OE E)ˣ) : OE E) : Ql l) =
    ((Ideal.absNorm (X.pv v).asIdeal : Ql l) / ∏ e ∈ Finset.univ.filter (X.Lc.pl · = v), piE X.Lc e) ^ (j * k.val)
  atQ : ∀ n i φ, FrAt (Λ.w n i) φ → (((θ₀ i : (OE E)ˣ) : OE E) : Ql l) = ((Θ.θ φ⁻¹ : (Ol l)ˣ) : Ol l) ∧
    (((θ₁ i : (OE E)ˣ) : OE E) : Ql l) = ((Θ.θ (𝒢.cx * φ⁻¹ * 𝒢.cx⁻¹) : (Ol l)ˣ) : Ol l)
end
namespace T
def DirEx : Prop := ∀ m > 0, ∃ s : Fin (2 * m) → ℤ, StrictMono s ∧
  (∀ n : Fin (2 * m) → ℕ, ∑ i, n i = 2 * m → ∑ i, (n i : ℤ) * s i = ∑ i, s i → n = 1) ∧
  ∀ I : Finset (Fin (2 * m)), I.card = m → ∑ i ∈ I, s i ≠ ∑ i ∈ Iᶜ, s i
def EmbEx : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) [IsDiscreteValuationRing (OE E)] (L : Fld) [NumberField L] [IsCMField L]
  (Lc : LocalDataAtPrime l (OE E) E) (pv : Lc.V → Pl L) κ (v₀ : Lc.V) (V₀ : UnitarySimilitudeShimura.Over L (pv v₀)) (j : Qb →+* Ql l), FiniteDimensional ℚ_[l] E →
  IsLoc Lc pv κ → PadicHodge.Ind j V₀.P → ∃ f em T, UnitarySimilitudeShimura.qw (pv v₀) = l ^ f ∧ PlaceEmbeddingRepresentatives κ v₀ j em T
def OpRel : Prop := ∀ (l q : ℕ) [Fact l.Prime], ForallGLmLevelData l q fun {_} E L _ _ U _ Λ 𝒬 X J S ix => ∀ (w : ℕ → Pl L) (k : ℕ) (i i' i'' : ∀ n, 𝒬.I n),
  (∀ b, (∀ n, ix n (i n) = (w n, 0, b)) → X.vT i = 1) ∧
  ((∀ n, ix n (i n) = (w n, k, false) ∧ ix n (i' n) = (w n, Rank.r, true) ∧ ix n (i'' n) = (w n, Rank.r - k, true)) → X.vT i * X.vT i' = X.vT i'') ∧
  ∀ b : ∀ n, MvPolynomial (IxG X.Lc.V Rank.r) (𝒬.WeylInvariantLevelRing X.I n), (∀ᶠ n in (U : Filter ℕ), b n = 0) → X.ζ b = 0
def TwEx : Prop := ∀ (l q : ℕ) [Fact l.Prime], ForallGLmLevelData l q fun {_} E L _ _ U _ Λ 𝒬 X J S ix => ∀ (𝒢 : GaloisInput X) (Θ : ThD l L Rank.r) N₀ M ix₀ (j : ℤ),
  3 ≤ Fintype.card X.Lc.V → (∀ z : Ol l, z ^ Θ.l₂ = 1 → (z : Ql l) ∈ E) →
  (∀ n i (r : ℕ), r.Prime → (r : 𝓞 L) ∈ Θ.q₂.asIdeal → (r : 𝓞 L) ∉ (Λ.w n i).asIdeal) → Θ.Ok S N₀ M 𝒢.E₀ 𝒢.cx → 𝒢.Ok S ix₀ Θ N₀ →
  ∃ S' J' χ χp θ₀ θ₁, CharacterDeterminantTwist X 𝒢 Θ J S j S' J' χ χp θ₀ θ₁
def GTr : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E E' : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  (Λ : AuxiliaryLocalData L l q U) (𝒬 𝒬' : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (X : GLmLevelInput l E L Λ 𝒬) (X' : GLmLevelInput l E' L Λ 𝒬') ix ix' eV eE τ τc (𝒢 : GaloisInput X)
  (S : Finset (Pl L)) Θ N₀, (∀ n i, (ix' n i).2.1 ≤ Rank.r) → IsLevelInputExtension X X' ix ix' eV eE → HasAllSplitOperators X' ix' S τ τc → 𝒢.Ok S ix Θ N₀ →
  ∃ 𝒢' : GaloisInput X', 𝒢'.Ok S ix' Θ N₀ ∧ 𝒢'.E₀ = 𝒢.E₀ ∧ 𝒢'.cx = 𝒢.cx ∧ (𝒢'.Out → 𝒢.Out)
def GalEx : Prop := ∀ (l q : ℕ) [Fact l.Prime], ForallGLmLevelData l q fun {_} E L _ _ U _ Λ 𝒬 X J S ix => ∀ (𝒢 : GaloisInput X) (Θ : ThD l L Rank.r) N₀ M (j : ℤ)
  τ τc S' J' χ χp θ₀ θ₁ Jt Λ₂ 𝒬t 𝒬₂ twistedPlaceIndex ix₂ Pt (Z : TwistedFamilyData (X.fr S' J' Jt Λ₂ 𝒬t 𝒬₂ twistedPlaceIndex ix₂ Pt)) η' f em T, (U : Filter ℕ) ≤ cofinite →
  (∀ i (w : Pl L), ∀ᶠ n in (U : Filter ℕ), Λ.w n i ≠ w) → HasAllSplitOperators X ix S τ τc →
  (∀ z, ‖(((τ z : (OE E)ˣ) : OE E) : Ql l) ^ N₀ - 1‖ < 1 ∧ ‖(((τc z : (OE E)ˣ) : OE E) : Ql l) ^ N₀ - 1‖ < 1) →
  Θ.Ok S N₀ M 𝒢.E₀ 𝒢.cx → 𝒢.Ok S ix Θ N₀ → CharacterDeterminantTwist X 𝒢 Θ J S j S' J' χ χp θ₀ θ₁ → (X.fr S' J' Jt Λ₂ 𝒬t 𝒬₂ twistedPlaceIndex ix₂ Pt).Ok → Z.Ok →
  TwRel X ix Z χ χp (shJ j) (blockRootsAtQ τ τc θ₀ θ₁) η' θ₀ → UnitarySimilitudeShimura.qw (X.pv X.v₀) = l ^ f → PlaceEmbeddingRepresentatives X.κ X.v₀ 𝒢.j em T →
  ∃ 𝒢₂ : PointGaloisData Z, 𝒢₂.Ok ∧ 𝒢₂.V₀ = 𝒢.V₀ ∧ 𝒢₂.j = 𝒢.j ∧ 𝒢₂.f = f ∧ 𝒢₂.em = em ∧ 𝒢₂.T = T ∧
    ∀ g ∈ AutomorphyLiftingStatement.loc L 𝒢.V₀.P, 𝒢₂.r₀ (fun _ => g) = 𝒢.rj j g
def GalExOf : Prop := EllEx → OpRel → GalEx
def A2PerOf : Prop := ZInBig → ExistsFrame → A2Core → TwEx → DirEx → EmbEx → GTr → GalEx → SiegelStratumConclusion
end T
end Classicality
end
end
section

open MvPolynomial CategoryTheory
set_option linter.unusedVariables false

noncomputable section
namespace Classicality
namespace PackageIsomorphism
open KernelOperatorDoubleCoset KernelInducedMap IntertwiningClosure KernelHeckeCompat LaurentIntertwiner QuotientClassMap KernelMapOnQuotients InducedMapEquivariance InducedMapNaturality SubalgebraGeneration IdentityKernelOperator₂
variable {O A Γ F ℋ Z : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] [Field F] [NumberField F] [Group ℋ]
  [MulAction ℋ Z] [MulAction Γ Z] {l q m h h' : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {𝒬 : GlobalLevelData Λ m ℋ} {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {η' : Fin h' → A} {c' : ℕ → PlaceRankIndex q m → Fin h' → LaurentRingAtQ O q m}
theorem exists_levelIso_of_same_relations (Pk : CochainPackage 𝒬 J Γ Z η c) (Pk' : CochainPackage 𝒬 J Γ Z η' c') (hm : 0 < m) (hP : 𝒬.P J η c = 𝒬.P J η' c') :
    ∃ (τ : ∀ n X, ((Pk.𝒟.F n).obj X).V →+ ((Pk'.𝒟.F n).obj X).V) (τ' : ∀ n X, ((Pk'.𝒟.F n).obj X).V →+ ((Pk.𝒟.F n).obj X).V),
      SemilinearNatMap Pk.𝒟 Pk'.𝒟 (fun n r r' => r' = r) τ ∧ SemilinearNatMap Pk'.𝒟 Pk.𝒟 (fun n r r' => r' = r) τ' ∧
      (∀ n X v, τ' n X (τ n X v) = v) ∧ ∀ n X v, τ n X (τ' n X v) = v := by
  have hk := isEquivariantKernel_id (Γ := Γ) (Z := Z) 𝒬
  have hop := kerOp_id (Z := Z) 𝒬
  have hP1 : ∀ n z, IsIntertwined (tC Pk.hC Pk'.hC hk) n (𝒬.P J η c n z) (𝒬.P J η' c' n z) := fun n z => by
    rw [show 𝒬.P J η' c' n z = 𝒬.P J η c n z by rw [hP]]; exact isIntertwined_kernelMap_self Pk.hC Pk'.hC hk hop n _
  have hP2 : ∀ n z, IsIntertwined (tC Pk'.hC Pk.hC hk) n (𝒬.P J η' c' n z) (𝒬.P J η c n z) := fun n z => by
    rw [show 𝒬.P J η c n z = 𝒬.P J η' c' n z by rw [hP]]; exact isIntertwined_kernelMap_self Pk'.hC Pk.hC hk hop n _
  have c1 : ∀ n X x, tC Pk'.hC Pk.hC hk n X (tC Pk.hC Pk'.hC hk n X x) = x := fun n X x =>
    kernelMap_eq_of_eq_kernelSum Pk'.hC Pk.hC hk n X _ _ (by rw [kernelSum_singleton, kernelMap_eq_kernelSum, kernelSum_singleton])
  have c2 : ∀ n X x, tC Pk.hC Pk'.hC hk n X (tC Pk'.hC Pk.hC hk n X x) = x := fun n X x =>
    kernelMap_eq_of_eq_kernelSum Pk.hC Pk'.hC hk n X _ _ (by rw [kernelSum_singleton, kernelMap_eq_kernelSum, kernelSum_singleton])
  refine ⟨tD Pk Pk' hk hP1, tD Pk' Pk hk hP2, ⟨(normKernelMap_natural Pk Pk' hk hP1).nat, (normKernelMap_natural Pk Pk' hk hP1).rho, fun n X r r' v hr => ?_⟩,
    ⟨(normKernelMap_natural Pk' Pk hk hP2).nat, (normKernelMap_natural Pk' Pk hk hP2).rho, fun n X r r' v hr => ?_⟩, fun n X v => ?_, fun n X v => ?_⟩
  · subst hr; exact isIntertwined_normKernelMap Pk Pk' hk hP1 n _ _ (isIntertwined_kernelMap_self Pk.hC Pk'.hC hk hop n _) X v
  · subst hr; exact isIntertwined_normKernelMap Pk' Pk hk hP2 n _ _ (isIntertwined_kernelMap_self Pk'.hC Pk.hC hk hop n _) X v
  · refine Pk.hD.inj n X ?_
    rw [inclusion_normKernelMap, inclusion_normKernelMap]
    obtain ⟨x, hx⟩ := IntegralDuality.CosetRepresentativeAction.exists_clsE_eq Pk.hE n X (Pk.i n X v)
    rw [← hx, quotKernelMap_elimClass, quotKernelMap_elimClass, c1]
  · refine Pk'.hD.inj n X ?_
    rw [inclusion_normKernelMap, inclusion_normKernelMap]
    obtain ⟨x, hx⟩ := IntegralDuality.CosetRepresentativeAction.exists_clsE_eq Pk'.hE n X (Pk'.i n X v)
    rw [← hx, quotKernelMap_elimClass, quotKernelMap_elimClass, c2]
end PackageIsomorphism

open PackageIsomorphism in
theorem sameP_closed : T.PackagesWithSameRelations := by
  intro O A Γ F ℋ Z _ _ _ _ _ _ _ _ _ l q m h U Λ 𝒬 J η c Pk h' η' c' Pk' hm hP 𝒢 σ Y _ _ P 𝒜 ℬ M θ j b
  obtain ⟨τ, τ', h1, h2, hc, hc'⟩ := exists_levelIso_of_same_relations Pk Pk' hm hP
  have e1 : ∀ (b₀ : ∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing J n)), cR σ (1 : ∀ n, 𝒬.WeylInvariantLevelRing J n) * b₀ = b₀ :=
    fun b₀ => funext fun n => by show C 1 * b₀ n = b₀ n; rw [map_one, one_mul]
  have rel : ∀ x : ∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing J n), CoeffwiseRelated σ (fun n r r' => r' = r) x x := fun x n d => rfl
  constructor
  · intro hb
    have := sNatK_holds A Γ 𝒢 σ Y U (𝒬.WeylInvariantLevelRing J) Pk'.𝒟 P 𝒜 ℬ (𝒬.WeylInvariantLevelRing J) Pk.𝒟 (fun n r r' => r' = r) τ' τ 1 M
      [(θ, θ)] b b j h2 ⟨h1.nat, h1.rho, fun n X r' r v hr => h1.lin n X r' r v hr.symm⟩
      (fun n X v => by rw [Pi.one_apply, one_smul, hc']) (fun x hx => by
        rw [List.mem_singleton] at hx; subst hx; exact rel θ) (rel b) hb
    rw [e1] at this
    exact this
  · intro hb
    have := sNatK_holds A Γ 𝒢 σ Y U (𝒬.WeylInvariantLevelRing J) Pk.𝒟 P 𝒜 ℬ (𝒬.WeylInvariantLevelRing J) Pk'.𝒟 (fun n r r' => r' = r) τ τ' 1 M
      [(θ, θ)] b b j h1 ⟨h2.nat, h2.rho, fun n X r' r v hr => h2.lin n X r' r v hr.symm⟩
      (fun n X v => by rw [Pi.one_apply, one_smul, hc]) (fun x hx => by
        rw [List.mem_singleton] at hx; subst hx; exact rel θ) (rel b) hb
    rw [e1] at this
    exact this
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CoefficientFieldEnlargement
open UnitPolynomialStatements
theorem slow_max {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {n₁ n₂ : ℕ → ℕ}
    (h : T.Slow Λ fun k => max (n₁ k) (n₂ k)) : T.Slow Λ n₁ ∧ T.Slow Λ n₂ :=
  ⟨fun n => (h n).imp id fun e => le_trans (le_max_left _ _) e, fun n => (h n).imp id fun e => le_trans (le_max_right _ _) e⟩
theorem coeffIntegers_mono {l : ℕ} [Fact l.Prime] {E₂ E₃ : Cf l} (h : E₂ ≤ E₃) : OE E₂ ≤ OE E₃ := fun x hx =>
  Subring.mem_inf.2 ⟨h (Subring.mem_inf.1 hx).1, (Subring.mem_inf.1 hx).2⟩
theorem zInBig (hM : ExtendOperators) (hS : ExtendScalarsOfLevelInput) (hR : ZRoots) (hT : ZRelTr) : T.ZInBig := by
  intro l q _
  obtain ⟨n₁, h₁⟩ := hM l q
  obtain ⟨n₂, h₂⟩ := hS l q
  refine ⟨fun k => max (n₁ k) (n₂ k), ?_⟩
  intro _ E L _ _ U _ Λ 𝒬 X J S ix hsl hr hok hgl hgood hS1 hS2 hS3 E₁ hE₁
  obtain ⟨sl1, sl2⟩ := slow_max hsl
  obtain ⟨E0, 𝒬', ix', X', eV, eE, A, Cc, hE0, hok', hint, hgl', hix', hrel, hall, polarization_condition, hve, hvc⟩ :=
    h₁ E L U Λ 𝒬 X J S ix sl1 hr hok hgl hgood hS1 hS2 hS3
  obtain ⟨E2, hE02, hE2, τ, hτ⟩ := hR l E0 Rank.r (Fin q ⊕ Fin q) (Sum.elim A Cc) hE0
    (by rintro (i | i); exacts [(polarization_condition i).1, (polarization_condition i).2])
  have := hE₁
  have := hE2
  obtain ⟨E', hdvr, X'', eV', eE', h1, h2, hfullLevelValid, hint'', hrel'⟩ :=
    h₂ E L U Λ 𝒬' X' J S ix' sl2 hr hok' hgl' hgood hS1 hS2 hix' E0 (E₁ ⊔ E2) hE0 inferInstance hint
  have hsub : OE E2 ≤ OE E' := coeffIntegers_mono (le_trans le_sup_right h1)
  let τ' : PlaceRankIndex q Rank.r → (OE E')ˣ := fun z => Units.map (Subring.inclusion hsub).toMonoidHom (τ (Sum.inl z.1) z.2)
  let τc' : PlaceRankIndex q Rank.r → (OE E')ˣ := fun z => Units.map (Subring.inclusion hsub).toMonoidHom (τ (Sum.inr z.1) z.2)
  refine ⟨E', hdvr, 𝒬', ix', X'', eV'.trans eV, eE'.trans eE, τ', τc', le_trans le_sup_left h1, hfullLevelValid, hint'', hgl', hix',
    hT l E E E' L q U Λ 𝒬 𝒬' X X' X'' ix ix' eV eE eV' eE' hrel hrel', ⟨hall, ?_, ?_⟩⟩
  · intro i k
    have e : NormFunctor.elementarySymmetricValue (fun a => ((τ' (i, a) : OE E') : Ql l)) k = A i k := hτ (Sum.inl i) k
    rw [e]
    exact hrel'.vE i k (A i k) (hve i k)
  · intro i k j hk hj
    rw [hrel'.vT j j (fun _ => rfl), hvc i k j hk hj]
    exact (hτ (Sum.inr i) k).symm
end CoefficientFieldEnlargement
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace IndexMapTransitivity
open UnitPolynomialStatements
theorem indexMapOfEquiv_trans {V V' V'' : Type} {m : ℕ} (e : V' ≃ V) (e' : V'' ≃ V') (a : IxG V'' m) :
    indexMapOfEquiv e (indexMapOfEquiv e' a) = indexMapOfEquiv (e'.trans e) a := by
  rcases a with a | a | a <;> rfl
theorem zRelTr : ZRelTr := by
  intro _ l _ E E₂ E₃ L _ _ q U Λ 𝒬 𝒬' X X₂ X₃ ix ix' eV eE eV' eE' r1 r2
  refine ⟨le_trans r1.le r2.le, ?_, fun v => (r2.d v).trans (r1.d _), ?_, fun e => (r1.pl _).trans (congrArg eV (r2.pl e)),
    fun e x => (r2.emb e x).trans (r1.emb _ x), fun e => (r2.pi e).trans (r1.pi _), fun e b => (r2.β e b).trans (r1.β _ b),
    fun i => (r2.η i).trans (r1.η i), r2.u.trans r1.u, ?_, fun i i' h => (r2.vT i' i' fun _ => rfl).trans (r1.vT i i' h),
    fun i k a h => r2.vE i k a (r1.vE i k a h)⟩
  · intro v
    obtain ⟨h1, k1⟩ := r1.pv (eV' v)
    obtain ⟨h2, k2⟩ := r2.pv v
    refine ⟨h2.trans h1, k1.trans ?_⟩
    rw [k2]
    apply eq_of_heq
    exact (eqRec_heq _ _).trans ((eqRec_heq _ _).trans (eqRec_heq _ _).symm)
  · show eV (eV' X₃.v₀) = X.v₀
    rw [r2.v0, r1.v0]
  · intro a
    rw [r2.vU a, r1.vU, indexMapOfEquiv_trans]
end IndexMapTransitivity
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace EsymmValueStatements
def ZMoreX : Prop := ∀ (l q : ℕ) [Fact l.Prime], T.ForallGLmLevelData l q fun {_} E L _ _ U _ Λ 𝒬 X J S ix =>
  ∃ (E0 : Cf l) (𝒬' : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (ix' : ∀ n, 𝒬'.I n → Pl L × ℕ × Bool) (X' : GLmLevelInput l E L Λ 𝒬') (eV : _) (eE : _)
    (Cc : Fin q → ℕ → Ql l), FiniteDimensional ℚ_[l] E0 ∧ X'.Ok J ∧ (∀ b, X'.ζ b ∈ OE E0) ∧ GeneralLinearGlobalData 𝒬' J ix' ∧
    (∀ n i, (ix' n i).1 ∉ S ∧ cP (ix' n i).1 ≠ (ix' n i).1) ∧ IsLevelInputExtension X X' ix ix' eV eE ∧
    (∀ n w k b, w ∉ S → cP w ≠ w → (∀ a, w ≠ Λ.w n a) → k ≤ Rank.r → ∃ i, ix' n i = (w, k, b)) ∧
    (∀ i, UnitPolynomialStatements.IsUnitPolyCoeffSeq E0 Rank.r (Cc i)) ∧
    ∀ i k (j : ∀ n, 𝒬'.I n), 0 < k → (∀ n, ix' n (j n) = (cP (Λ.w n i), k, true)) → X'.vT j = Cc i k
def EsymmPointValues : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E E0 : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (X : GLmLevelInput l E L Λ 𝒬), (∀ b, X.ζ b ∈ OE E0) →
  ∃ A : Fin q → ℕ → Ql l, (∀ i, UnitPolynomialStatements.IsUnitPolyCoeffSeq E0 Rank.r (A i)) ∧ ∀ i k, X.IsElementarySymmetricValue i k (A i k)

theorem zMore_of (hX : ZMoreX) (hA : EsymmPointValues) : UnitPolynomialStatements.ExtendOperators := by
  intro l q _
  obtain ⟨n₀, h⟩ := hX l q
  refine ⟨n₀, ?_⟩
  intro _ E L _ _ U _ Λ 𝒬 X J S ix h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨E0, 𝒬', ix', X', eV, eE, Cc, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h E L U Λ 𝒬 X J S ix h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨A, hA1, hA2⟩ := hA l E E0 L q U Λ 𝒬' X' a3
  exact ⟨E0, 𝒬', ix', X', eV, eE, A, Cc, a1, a2, a3, a4, a5, a6, a7, fun i => ⟨hA1 i, a8 i⟩, hA2, a9⟩

end EsymmValueStatements
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace Classicality
namespace EsymmValueBoundaryCases

open EsymmBoundaryValues

variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)}


theorem esymmValue_of_isEsymm (X : GLmLevelInput l E L Λ 𝒬) (i : Fin q) (k : ℕ) (y₀ : ∀ n, 𝒬.WeylInvariantLevelRing X.I n) (h₀ : ∀ n, 𝒬.IsElementarySymmetricInvariant X.I n i k (y₀ n)) :
    X.IsElementarySymmetricValue i k (X.ζ fun n => C (y₀ n)) := by
  intro y hy
  have e : y = y₀ := funext fun n => by
    apply inv_inj (NormFunctor.WQ q Rank.r)
    have a1 : InvariantRing.val _ _ (y n) = _ := hy n
    have a2 : InvariantRing.val _ _ (y₀ n) = _ := h₀ n
    rw [a1, a2]
  rw [e]

theorem e_zero (X : GLmLevelInput l E L Λ 𝒬) (i : Fin q) (y : ∀ n, 𝒬.WeylInvariantLevelRing X.I n) (hy : ∀ n, 𝒬.IsElementarySymmetricInvariant X.I n i 0 (y n)) :
    (X.ζ fun n => C (y n)) = 1 := by
  have h1 : ∀ n, y n = 1 := fun n => by
    apply inv_inj (NormFunctor.WQ q Rank.r)
    have a1 : InvariantRing.val _ _ (y n) = _ := hy n
    rw [a1, esymm_zero_eq_one, map_one]
  have h2 : (fun n => C (y n)) = (1 : ∀ n, MvPolynomial (IxG X.Lc.V Rank.r) (𝒬.WeylInvariantLevelRing X.I n)) := funext fun n => by
    rw [h1 n, map_one]; rfl
  rw [h2, map_one]

theorem e_big (X : GLmLevelInput l E L Λ 𝒬) (i : Fin q) (k : ℕ) (hk : Rank.r < k) (y : ∀ n, 𝒬.WeylInvariantLevelRing X.I n)
    (hy : ∀ n, 𝒬.IsElementarySymmetricInvariant X.I n i k (y n)) : (X.ζ fun n => C (y n)) = 0 := by
  have h1 : ∀ n, y n = 0 := fun n => by
    apply inv_inj (NormFunctor.WQ q Rank.r)
    have a1 : InvariantRing.val _ _ (y n) = _ := hy n
    rw [a1, esymm_eq_zero_of_lt _ k hk, map_zero]
  have h2 : (fun n => C (y n)) = (0 : ∀ n, MvPolynomial (IxG X.Lc.V Rank.r) (𝒬.WeylInvariantLevelRing X.I n)) := funext fun n => by
    rw [h1 n, map_zero]; rfl
  rw [h2, map_zero]

end EsymmValueBoundaryCases
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace Classicality
namespace EsymmValueTopDegree

open EsymmBoundaryValues EsymmValueBoundaryCases

variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)}

theorem e_top (X : GLmLevelInput l E L Λ 𝒬) (E0 : Cf l) (hζ : ∀ b, X.ζ b ∈ OE E0) (i : Fin q) (y : ∀ n, 𝒬.WeylInvariantLevelRing X.I n)
    (hy : ∀ n, 𝒬.IsElementarySymmetricInvariant X.I n i Rank.r (y n)) : ∃ u : (OE E0)ˣ, ((u : OE E0) : Ql l) = X.ζ fun n => C (y n) := by
  let u : ∀ n, (𝒬.R X.I n)ˣ := fun n => ∏ a, 𝒬.t X.I n (i, a)
  have hv : ∀ n, InvariantRing.val _ _ (y n) = (u n : 𝒬.R X.I n) := fun n => by
    have a1 : InvariantRing.val _ _ (y n) = _ := hy n
    rw [a1, esymm_card_eq_prod, Units.coe_prod]
  let z : ∀ n, 𝒬.WeylInvariantLevelRing X.I n := fun n => (⟨(((u n)⁻¹ : (𝒬.R X.I n)ˣ) : 𝒬.R X.I n), inv_fixed (NormFunctor.WQ q Rank.r) (u n)
    (by rw [← hv n]; exact (y n).2)⟩ : FixedPoints.subring (𝒬.R X.I n) (NormFunctor.WQ q Rank.r))
  have hyz : ∀ n, y n * z n = 1 := fun n => by
    apply inv_inj (NormFunctor.WQ q Rank.r)
    rw [map_mul, map_one, hv n]
    exact Units.mul_inv (u n)
  have hm : (X.ζ fun n => C (y n)) * (X.ζ fun n => C (z n)) = 1 := by
    rw [← map_mul]
    have e : ((fun n => C (y n)) * (fun n => C (z n)) : ∀ n, MvPolynomial (IxG X.Lc.V Rank.r) (𝒬.WeylInvariantLevelRing X.I n)) = 1 :=
      funext fun n => by rw [Pi.mul_apply, ← map_mul, hyz n, map_one]; rfl
    rw [e, map_one]
  exact ⟨⟨⟨_, hζ _⟩, ⟨_, hζ _⟩, Subtype.ext hm, Subtype.ext (by rw [mul_comm]; exact hm)⟩, rfl⟩

end EsymmValueTopDegree

open EsymmValueBoundaryCases EsymmValueTopDegree in
theorem esymmPointValues_holds : EsymmValueStatements.EsymmPointValues := by
  intro _ l _ E E0 L _ _ q U Λ 𝒬 X hζ
  let P : Fin q → ℕ → Prop := fun i k => ∃ y : ∀ n, 𝒬.WeylInvariantLevelRing X.I n, ∀ n, 𝒬.IsElementarySymmetricInvariant X.I n i k (y n)
  refine ⟨fun i k => if h : P i k then X.ζ (fun n => C (h.choose n)) else (if k = 0 ∨ k = Rank.r then 1 else 0),
    fun i => ⟨?_, ?_, ?_, ?_⟩, fun i k => ?_⟩
  · dsimp only
    by_cases h : P i 0
    · rw [dif_pos h]; exact e_zero X i _ h.choose_spec
    · rw [dif_neg h, if_pos (Or.inl rfl)]
  · intro k hk
    dsimp only
    by_cases h : P i k
    · rw [dif_pos h]; exact e_big X i k hk _ h.choose_spec
    · rw [dif_neg h, if_neg (by omega)]
  · intro k
    dsimp only
    by_cases h : P i k
    · rw [dif_pos h]; exact hζ _
    · rw [dif_neg h]
      split_ifs
      · exact (OE E0).one_mem
      · exact (OE E0).zero_mem
  · dsimp only
    by_cases h : P i Rank.r
    · rw [dif_pos h]; exact e_top X E0 hζ i _ h.choose_spec
    · rw [dif_neg h, if_pos (Or.inr rfl)]; exact ⟨1, rfl⟩
  · dsimp only
    by_cases h : P i k
    · rw [dif_pos h]; exact esymmValue_of_isEsymm X i k _ h.choose_spec
    · intro y hy; exact absurd ⟨y, hy⟩ h

end Classicality
end
end
section

open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)

noncomputable section
namespace Classicality
namespace IntegerRingMembership

open ReversedPolynomial EsymmOfRoots IntegralUnitRoots

theorem mem_integers_of_mem_coeffIntegers {l : ℕ} [Fact l.Prime] {E : Cf l} {x : Ql l} (h : x ∈ OE E) : x ∈ Ol l := by
  unfold LocalLiftingRing.OE at h
  exact (Subring.mem_inf.1 h).2

theorem mem_coeffIntegers_of_mem {l : ℕ} [Fact l.Prime] {E : Cf l} {x : Ql l} (h1 : x ∈ E) (h2 : x ∈ Ol l) : x ∈ OE E := by
  unfold LocalLiftingRing.OE
  exact Subring.mem_inf.2 ⟨h1, h2⟩

theorem one_pol {l : ℕ} [Fact l.Prime] (E0 : Cf l) (r : ℕ) (a : ℕ → Ql l) (h : UnitPolynomialStatements.IsUnitPolyCoeffSeq E0 r a) :
    ∃ t : Fin r → Ql l, (∀ j, t j ∈ Ol l ∧ t j ≠ 0 ∧ (t j)⁻¹ ∈ Ol l) ∧ ∀ k, NormFunctor.elementarySymmetricValue t k = a k := by
  obtain ⟨h0, hz, hO, u, hu⟩ := h
  have hO' : ∀ k, a k ∈ Ol l := fun k => mem_integers_of_mem_coeffIntegers (hO k)
  obtain ⟨t, hroot, hesy⟩ := exists_roots_esymm_eq r a h0 hz
  have hmem : ∀ j, t j ∈ Ol l := fun j => root_reversedPoly_mem_integers r a h0 hO' (t j) (hroot j)
  have hui : ((((u⁻¹ : (OE E0)ˣ) : OE E0)) : Ql l) * a r = 1 := by
    rw [← hu]
    exact congrArg Subtype.val u.inv_mul
  have har : a r ≠ 0 := by
    intro e; rw [e, mul_zero] at hui; exact zero_ne_one hui
  have hinv : (a r)⁻¹ ∈ Ol l := by
    rw [inv_eq_of_mul_eq_one_left hui]
    exact mem_integers_of_mem_coeffIntegers (((u⁻¹ : (OE E0)ˣ) : OE E0)).2
  have hprod : ∏ j, t j = a r := by rw [← esymm_top_eq_prod_padic, hesy]
  exact ⟨t, fun j => ⟨hmem j, unit_part t (a r) hmem hprod har hinv j⟩, hesy⟩

end IntegerRingMembership

open IntegerRingMembership in
theorem zRoots_holds : UnitPolynomialStatements.ZRoots := by
  intro l _ E0 r ι _ a hfin hU
  choose t ht hesy using fun i => one_pol E0 r (a i) (hU i)
  set S : Set (Ql l) := Set.range (fun p : ι × Fin r => t p.1 p.2) with hS
  let E2 : Cf l := E0 ⊔ IntermediateField.adjoin ℚ_[l] S
  have hA : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] S) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hmemE : ∀ i x, t i x ∈ E2 := fun i x =>
    (le_sup_right : IntermediateField.adjoin ℚ_[l] S ≤ E2) (IntermediateField.subset_adjoin _ _ ⟨(i, x), rfl⟩)
  refine ⟨E2, le_sup_left, IntermediateField.finiteDimensional_sup _ _, fun i x =>
    ⟨⟨t i x, mem_coeffIntegers_of_mem (hmemE i x) (ht i x).1⟩, ⟨(t i x)⁻¹, mem_coeffIntegers_of_mem (inv_mem (hmemE i x)) (ht i x).2.2⟩,
      Subtype.ext (mul_inv_cancel₀ (ht i x).2.1), Subtype.ext (inv_mul_cancel₀ (ht i x).2.1)⟩, fun i k => ?_⟩
  exact hesy i k

theorem zMore_holds (hX : EsymmValueStatements.ZMoreX) : UnitPolynomialStatements.ExtendOperators := EsymmValueStatements.zMore_of hX esymmPointValues_holds

end Classicality
end
end
