import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AllWeights.RingComparison
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace NormFunctor.CoefficientPolynomialSubring
variable {l : ℕ} [Fact l.Prime] (E : Cf l)

def GS {σ : Type} (V : Set σ) : Subring (MvPolynomial σ (Ol l)) :=
  (supported (OE E) V).toSubring.map (MvPolynomial.map (integersInclusion E))

def InE (c : Ol l) : Prop := (c : Ql l) ∈ E

variable {E}

lemma memCoefficientField_mul {a b : Ol l} (ha : InE E a) (hb : InE E b) : InE E (a * b) := by
  unfold InE at *; push_cast; exact E.mul_mem ha hb

lemma memCoefficientField_pow {a : Ol l} (ha : InE E a) (n : ℕ) : InE E (a ^ n) := by
  unfold InE at *; push_cast; exact pow_mem ha n

lemma memCoefficientField_natCast (n : ℕ) : InE E (n : Ol l) := by unfold InE; push_cast; exact E.natCast_mem n

lemma memCoefficientField_inv (u : (Ol l)ˣ) (h : InE E u) : InE E ((u⁻¹ : (Ol l)ˣ) : Ol l) := by
  unfold InE at *
  have e : (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = ((u : Ol l) : Ql l)⁻¹ := by
    refine (eq_inv_of_mul_eq_one_left ?_)
    show ((((u⁻¹ : (Ol l)ˣ) : Ol l) * (u : Ol l) : Ol l) : Ql l) = ((1 : Ol l) : Ql l)
    rw [Units.inv_mul]
  rw [e]; exact inv_mem h

lemma memCoefficientField_zpow (u : (Ol l)ˣ) (h : InE E u) (k : ℤ) : InE E ((u ^ k : (Ol l)ˣ) : Ol l) := by
  rcases k with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    exact memCoefficientField_pow h n
  · rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    exact memCoefficientField_pow (memCoefficientField_inv u h) _

lemma placeElement_mem_coefficientField {L : Fld} [NumberField L] [IsCMField L] (w : Pl L) : InE E (qu l w : Ol l) := by
  unfold qu; split_ifs with h
  · rw [IsUnit.unit_spec]; exact memCoefficientField_natCast _
  · simpa using memCoefficientField_natCast (E := E) 1

variable {σ τ : Type} {V : Set σ} {V' : Set τ}

lemma C_inc_mem (o : OE E) : C (integersInclusion E o) ∈ GS E V :=
  Subring.mem_map.2 ⟨C o, (supported _ _).algebraMap_mem o, map_C _ _⟩

lemma C_mem {c : Ol l} (h : InE E c) : C c ∈ GS E V :=
  C_inc_mem (E := E) (V := V) ⟨(c : Ql l), Subring.mem_inf.2 ⟨h, c.2⟩⟩

lemma X_mem {v : σ} (hv : v ∈ V) : X v ∈ GS E V :=
  Subring.mem_map.2 ⟨X v, X_mem_supported.2 hv, map_X _ _⟩

lemma aeval_mem (f : σ → MvPolynomial τ (Ol l)) (hf : ∀ v ∈ V, f v ∈ GS E V') {p : MvPolynomial σ (Ol l)}
    (hp : p ∈ GS E V) : aeval f p ∈ GS E V' := by
  obtain ⟨t, ht, rfl⟩ := Subring.mem_map.1 hp
  have ht' : t ∈ supported (OE E) V := ht
  rw [supported_eq_range_rename, AlgHom.mem_range] at ht'
  obtain ⟨t₀, rfl⟩ := ht'
  clear hp ht
  induction t₀ using MvPolynomial.induction_on with
  | C o => simpa [rename_C, map_C] using C_inc_mem (E := E) (V := V') o
  | add p q ihp ihq => simp only [map_add]; exact add_mem ihp ihq
  | mul_X p v ihp => simp only [map_mul, rename_X, map_X, aeval_X]; exact mul_mem ihp (hf v.1 v.2)

lemma exists_of_mem {p : MvPolynomial σ (Ol l)} (hp : p ∈ GS E V) :
    ∃ t : MvPolynomial σ (OE E), t.map (integersInclusion E) = p ∧ ↑t.vars ⊆ V := by
  obtain ⟨t, ht, rfl⟩ := Subring.mem_map.1 hp
  exact ⟨t, rfl, mem_supported.1 ht⟩

lemma res_mem (p q : Polynomial (MvPolynomial σ (Ol l))) (hp : p ∈ Polynomial.lifts (GS E V).subtype)
    (hq : q ∈ Polynomial.lifts (GS E V).subtype) (a b : ℕ) : p.resultant q a b ∈ GS E V := by
  obtain ⟨p', rfl⟩ := (Polynomial.mem_lifts _).1 hp
  obtain ⟨q', rfl⟩ := (Polynomial.mem_lifts _).1 hq
  rw [Polynomial.resultant_map_map]
  exact (p'.resultant q' a b).2

lemma comp_lifts {f : Type} [CommRing f] {S : Subring f} {p q : Polynomial f} (hp : p ∈ Polynomial.lifts S.subtype)
    (hq : q ∈ Polynomial.lifts S.subtype) : p.comp q ∈ Polynomial.lifts S.subtype := by
  obtain ⟨p', rfl⟩ := (Polynomial.mem_lifts _).1 hp
  obtain ⟨q', rfl⟩ := (Polynomial.mem_lifts _).1 hq
  exact (Polynomial.mem_lifts _).2 ⟨p'.comp q', Polynomial.map_comp _ _ _⟩

end NormFunctor.CoefficientPolynomialSubring
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting NormFunctor.CoefficientPolynomialSubring
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace NormFunctor.GenericElementVariables
variable {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {E : Cf l}

def SphericalVariablesAbovePrime (m : ℕ) (S : Finset (Pl L)) (ℓ : ℕ) : Set (IxG m S) := {z | (ℓ : 𝓞 L) ∈ z.1.1.asIdeal}
def VU (N : ℕ) (S : Finset (Pl L)) (ℓ : ℕ) : Set (UnitaryTraceFormula.Ix N S) := {z | (ℓ : 𝓞 L) ∈ z.1.1.asIdeal}

variable {m : ℕ} {S : Finset (Pl L)} {ℓ : ℕ}

lemma heckeVariable_mem_supported_spherical {w : Pl L} (hw : (ℓ : 𝓞 L) ∈ w.asIdeal) (i : ℕ) (b : Bool) :
    tv l m S w i b ∈ GS E (SphericalVariablesAbovePrime m S ℓ) := by
  unfold tv
  split_ifs with h0 h1
  · exact one_mem _
  · exact X_mem (show (ℓ : 𝓞 L) ∈ w.asIdeal from hw)
  · exact zero_mem _

lemma heckeVariable_mem_supported_abovePrime {N : ℕ} {w : Pl L} (hw : (ℓ : 𝓞 L) ∈ w.asIdeal) (i : ℕ) :
    tu l N S w i ∈ GS E (VU N S ℓ) := by
  unfold tu
  split_ifs with h0 h1
  · exact one_mem _
  · exact X_mem (show (ℓ : 𝓞 L) ∈ w.asIdeal from hw)
  · exact zero_mem _

lemma gen_mem (N : ℕ) : WeightedShifting.gen l N S ℓ ∈ GS E (VU N S ℓ) := by
  unfold WeightedShifting.gen
  refine finprod_mem_induction (· ∈ GS E (VU N S ℓ)) (one_mem _) (fun _ _ => mul_mem) (fun w hw => ?_)
  unfold heckeResultantGenericElement
  refine mul_mem (Subring.prod_mem _ fun i _ => sub_mem (pow_mem (natCast_mem _ _) _) (one_mem _)) ?_
  induction UnitarySimilitudeShimura.CC.Pres N ℓ using MvPolynomial.induction_on with
  | C z => rw [aeval_C]; simpa using intCast_mem (GS E (VU N S ℓ)) z
  | add p q ihp ihq => rw [map_add]; exact add_mem ihp ihq
  | mul_X p i ihp => rw [map_mul, aeval_X]; exact mul_mem ihp (heckeVariable_mem_supported_abovePrime hw i)

lemma unitarySatake_mem_coefficientPolynomials {p : HeckeRingUnitaryAwayS l (2 * m) S} (hp : p ∈ GS E (VU (2 * m) S ℓ)) (j : ℤ) :
    siegelSatake l m S j p ∈ GS E (SphericalVariablesAbovePrime m S ℓ) := by
  unfold siegelSatake
  rw [AlgHom.comp_apply]
  unfold tw
  refine aeval_mem _ (fun x hx => mul_mem (C_mem (memCoefficientField_zpow _ (placeElement_mem_coefficientField _) _)) (X_mem hx)) (aeval_mem _ (fun x hx => ?_) hp)
  refine Subring.sum_mem _ fun a _ => Subring.sum_mem _ fun b _ => ?_
  split_ifs
  · exact mul_mem (mul_mem (C_mem (memCoefficientField_pow (placeElement_mem_coefficientField _) _)) (heckeVariable_mem_supported_spherical hx _ _))
      (heckeVariable_mem_supported_spherical ((UnitarySimilitudeShimura.E.nat_mem_cPl _ _).2 hx) _ _)
  · exact zero_mem _

lemma gJ_mem_GS (j : ℤ) : twistedSatakeGeneric l m S j ℓ ∈ GS E (SphericalVariablesAbovePrime m S ℓ) :=
  mul_mem (natCast_mem _ _) (unitarySatake_mem_coefficientPolynomials (gen_mem _) j)

lemma hpoly_lifts {R : Type} [CommRing R] {T : Subring R} (N q : ℕ) (t : ℕ → R) (ht : ∀ i, t i ∈ T) :
    UnitarySimilitudeShimura.hpoly N q t ∈ Polynomial.lifts T.subtype := by
  unfold UnitarySimilitudeShimura.hpoly
  refine Subsemiring.sum_mem _ fun j _ => Polynomial.monomial_mem_lifts _ ⟨⟨_, mul_mem (mul_mem
    (pow_mem (neg_mem (one_mem _)) _) (pow_mem (natCast_mem _ _) _)) (ht j)⟩, rfl⟩

lemma res0_mem (j : ℤ) : twistedBlockResultant l m S j ℓ ∈ GS E (SphericalVariablesAbovePrime m S ℓ) := by
  unfold twistedBlockResultant
  refine finprod_mem_induction (· ∈ GS E (SphericalVariablesAbovePrime m S ℓ)) (one_mem _) (fun _ _ => mul_mem) (fun w hw => ?_)
  refine res_mem _ _ (hpoly_lifts _ _ _ fun i => heckeVariable_mem_supported_spherical hw i true)
    (comp_lifts (hpoly_lifts _ _ _ fun i => heckeVariable_mem_supported_spherical ((UnitarySimilitudeShimura.E.nat_mem_cPl _ _).2 hw) i false) ?_) m m
  exact mul_mem (Polynomial.C_mem_lifts (GS E (SphericalVariablesAbovePrime m S ℓ)).subtype ⟨_, C_mem (memCoefficientField_zpow _ (placeElement_mem_coefficientField _) _)⟩) (Polynomial.X_mem_lifts _)

lemma rename_mem {q : ℕ} {p : HeckeRingGLAwayS l m S} (hp : p ∈ GS E (SphericalVariablesAbovePrime m S ℓ)) :
    rename (Sum.inl : IxG m S → TaylorWilesVariableIndexGL m q S) p ∈ GS E (Sum.inl '' SphericalVariablesAbovePrime m S ℓ) := by
  rw [rename_eq_aeval]
  exact aeval_mem _ (fun v hv => X_mem (Set.mem_image_of_mem Sum.inl hv)) hp

lemma genAll_mem {q A B' : ℕ} (w : Fin q → Pl L) (cv : Pl L → (Ol l)ˣ) (hcv : ∀ v, InE E (cv v : Ol l)) :
    genAll l m q A B' S w cv ℓ ∈ GS E (Sum.inl '' SphericalVariablesAbovePrime m S ℓ : Set (TaylorWilesVariableIndexGL m q S)) := by
  unfold genAll
  refine Subring.prod_mem _ fun j _ => mul_mem ?_ ?_
  · exact rename_mem (mul_mem (gJ_mem_GS j) (res0_mem j))
  · unfold heckeOperatorScaling
    refine aeval_mem _ ?_ (rename_mem (mul_mem (gJ_mem_GS j) (res0_mem j)))
    rintro _ ⟨x, hx, rfl⟩
    exact mul_mem (C_mem (memCoefficientField_zpow _ (hcv _) _)) (X_mem (Set.mem_image_of_mem _ hx))

end NormFunctor.GenericElementVariables
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open NormFunctor (TaylorWilesLevelData LvJ levelAwayFromPrime levelArithmeticSubgroup arithmeticSubgroupEmbedding sphericalHeckeMultiset IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ AnnihilatesLatticeCohomology IntegersModPrimePow LatOf IsHyperspecialOutsideLevel AdmissibleFieldData IsPrincipalCongruenceLevel IsHeckeEigenvalueOfRep TorsionRepOfLevel TorsionLocalCondition mkT incO elementarySymmetricValue Cmn)
open WeightedShifting
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace NormFunctor.ClearingDenominators
variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {E : Cf l} {J : LvJ L m}
  {S : Finset (Pl L)} {q n : ℕ} (Y : TaylorWilesLevelData₂ E J S q n)

abbrev LeftVariableSubalgebra : Subalgebra (OE E) Y.T₁ := (rename (Sum.inl : Y.I → Y.I ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m))).range

lemma heckeGenerator_mem_leftVariableSubalgebra (v : Pl L) (k : ℕ) : tY Y v k ∈ LeftVariableSubalgebra Y := by
  unfold tY
  split_ifs with h0 h1
  · exact one_mem _
  · exact ⟨X h1.choose, rename_X _ _⟩
  · exact zero_mem _

lemma cen_le : centralHeckeMonoid Y ≤ (LeftVariableSubalgebra Y).toSubmonoid :=
  Submonoid.closure_le.2 (by rintro _ ⟨a, rfl⟩; exact heckeGenerator_mem_leftVariableSubalgebra Y _ _)

lemma val_clear (hm : 0 < m) (v : Pl L) (k : ℕ) :
    ∃ s ∈ centralHeckeMonoid Y, ∃ r ∈ LeftVariableSubalgebra Y, algebraMap Y.T₁ (Localization (centralHeckeMonoid Y)) s *
      (algebraMap Y.T₁ (Localization (centralHeckeMonoid Y)) (tY Y v (m - k)) *
        Ring.inverse (algebraMap Y.T₁ (Localization (centralHeckeMonoid Y)) (tY Y v m))) = algebraMap Y.T₁ (Localization (centralHeckeMonoid Y)) r := by
  set f := algebraMap Y.T₁ (Localization (centralHeckeMonoid Y))
  by_cases h : ∃ a : Y.I, (Y.inj a).1.1 = v ∧ (Y.inj a).2.val + 1 = m
  · have hs : tY Y v m ∈ centralHeckeMonoid Y := by
      rw [← h.choose_spec.1]
      exact Submonoid.subset_closure ⟨h.choose, rfl⟩
    have hu : IsUnit (f (tY Y v m)) := IsLocalization.map_units (Localization (centralHeckeMonoid Y)) (⟨_, hs⟩ : centralHeckeMonoid Y)
    refine ⟨_, hs, _, heckeGenerator_mem_leftVariableSubalgebra Y v (m - k), ?_⟩
    rw [mul_left_comm, Ring.mul_inverse_cancel _ hu, mul_one]
  · have h0 : tY Y v m = 0 := by
      unfold tY
      rw [if_neg (by omega), dif_neg h]
    refine ⟨1, one_mem _, 0, zero_mem _, ?_⟩
    simp [h0]

lemma clear (hm : 0 < m) (S₁ : Finset (Pl L)) (p : MvPolynomial (IxG m S₁) (OE E)) :
    ∃ D ∈ centralHeckeMonoid Y, ∃ r ∈ LeftVariableSubalgebra Y, algebraMap Y.T₁ (Localization (centralHeckeMonoid Y)) D *
      extendHeckePoint Y S₁ (algebraMap Y.T₁ (Localization (centralHeckeMonoid Y))) (rename (Sum.inl : IxG m S₁ → TaylorWilesVariableIndexGL m q S₁) p) =
        algebraMap Y.T₁ (Localization (centralHeckeMonoid Y)) r := by
  set f := algebraMap Y.T₁ (Localization (centralHeckeMonoid Y))
  induction p using MvPolynomial.induction_on with
  | C o =>
    refine ⟨1, one_mem _, C o, (LeftVariableSubalgebra Y).algebraMap_mem o, ?_⟩
    rw [rename_C]
    simp [extendHeckePoint]
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨D₁, hD₁, r₁, hr₁, e₁⟩ := ih₁
    obtain ⟨D₂, hD₂, r₂, hr₂, e₂⟩ := ih₂
    refine ⟨D₁ * D₂, mul_mem hD₁ hD₂, D₂ * r₁ + D₁ * r₂,
      add_mem (mul_mem (cen_le Y hD₂) hr₁) (mul_mem (cen_le Y hD₁) hr₂), ?_⟩
    rw [map_add, map_add, map_add, map_mul, map_mul, map_mul, ← e₁, ← e₂]
    ring
  | mul_X p z ih =>
    obtain ⟨D₁, hD₁, r₁, hr₁, e₁⟩ := ih
    have hv : ∃ s ∈ centralHeckeMonoid Y, ∃ r ∈ LeftVariableSubalgebra Y, f s * extendHeckePoint Y S₁ f (X (Sum.inl z)) = f r := by
      simp only [extendHeckePoint, eval₂Hom_X', Sum.elim_inl]
      by_cases hz : z.2.2
      · simp only [hz, if_true]
        exact ⟨1, one_mem _, _, heckeGenerator_mem_leftVariableSubalgebra Y _ _, by rw [map_one, one_mul]⟩
      · simp only [hz, Bool.false_eq_true, if_false]
        exact val_clear Y hm _ _
    obtain ⟨s, hs, r', hr', e'⟩ := hv
    refine ⟨D₁ * s, mul_mem hD₁ hs, r₁ * r', mul_mem hr₁ hr', ?_⟩
    simp only [map_mul, rename_X]
    rw [← e₁, ← e']
    ring

end NormFunctor.ClearingDenominators
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup)
open NormFunctor (TaylorWilesLevelData LvJ levelAwayFromPrime levelArithmeticSubgroup arithmeticSubgroupEmbedding sphericalHeckeMultiset IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ AnnihilatesLatticeCohomology IntegersModPrimePow LatOf IsHyperspecialOutsideLevel AdmissibleFieldData IsPrincipalCongruenceLevel IsHeckeEigenvalueOfRep TorsionRepOfLevel TorsionLocalCondition mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace NormFunctor.DegreeShiftingRanges
open WeightedShifting
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {E : Cf l} {J : LvJ L m} {S : Finset (Pl L)}
  {q n : ℕ} (Y : TaylorWilesLevelData₂ E J S q n)

theorem exists_rename_inl_eq_tY (v : Pl L) (k : ℕ) :
    ∃ g : MvPolynomial Y.I (OE E), rename Sum.inl g = tY Y v k := by
  unfold tY
  split_ifs with h0 h
  · exact ⟨1, map_one _⟩
  · exact ⟨X h.choose, rename_X _ _⟩
  · exact ⟨0, map_zero _⟩

theorem cen_range {D : Y.T₁} (hD : D ∈ centralHeckeMonoid Y) : ∃ g : MvPolynomial Y.I (OE E), rename Sum.inl g = D := by
  have : centralHeckeMonoid Y ≤ (rename (R := OE E) (Sum.inl : Y.I → Y.I ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m))).range.toSubmonoid := by
    refine Submonoid.closure_le.2 ?_
    rintro _ ⟨a, rfl⟩
    exact exists_rename_inl_eq_tY Y _ _
  exact this hD

theorem tYm_cases (v : Pl L) : tY Y v m ∈ centralHeckeMonoid Y ∨ tY Y v m = 0 := by
  by_cases h : ∃ a : Y.I, (Y.inj a).1.1 = v
  · obtain ⟨a, rfl⟩ := h
    exact Or.inl (Submonoid.subset_closure ⟨a, rfl⟩)
  · by_cases h0 : m = 0
    · left
      rw [show tY Y v m = 1 from if_pos h0]
      exact one_mem _
    · right
      unfold tY
      rw [if_neg h0, dif_neg]
      rintro ⟨a, ha, -⟩
      exact h ⟨a, ha⟩

theorem inv_map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {a : A} (h : IsUnit a ∨ a = 0) :
    φ (Ring.inverse a) = Ring.inverse (φ a) := by
  rcases h with ⟨u, rfl⟩ | rfl
  · rw [Ring.inverse_unit]
    exact (Ring.inverse_unit (Units.map (φ : A →* B) u)).symm
  · simp

theorem ext_comp (S₁ : Finset (Pl L)) {A B : Type} [CommRing A] [CommRing B] (x : Y.T₁ →+* A) (φ : A →+* B)
    (hx : ∀ v, IsUnit (x (tY Y v m)) ∨ x (tY Y v m) = 0) :
    extendHeckePoint Y S₁ (φ.comp x) = φ.comp (extendHeckePoint Y S₁ x) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [extendHeckePoint]
  · rintro (z | z | z | z)
    · simp only [extendHeckePoint, RingHom.comp_apply, eval₂Hom_X', Sum.elim_inl]
      split_ifs <;> simp [inv_map φ (hx _)]
    all_goals simp [extendHeckePoint]

theorem part_one (E₀ : Fld) (S₁ : Finset (Pl L)) (I : Ideal (HeckeRingGLTaylorWiles l m q S₁)) (A : Type) [CommRing A]
    (x : Y.T₁ →+* A) (hu : ∀ D ∈ centralHeckeMonoid Y, IsUnit (x D)) (hk : pullbackHeckeIdeal Y E₀ S₁ I ≤ RingHom.ker x) :
    KillsSplitPolynomials E₀ (extendHeckePoint Y S₁ x) I := by
  intro t ht hs
  obtain ⟨x', hx⟩ : ∃ x' : Localization (centralHeckeMonoid Y) →+* A, x'.comp (algebraMap Y.T₁ (Localization (centralHeckeMonoid Y))) = x :=
    ⟨IsLocalization.lift (M := centralHeckeMonoid Y) (S := Localization (centralHeckeMonoid Y)) (fun D => hu D.1 D.2), IsLocalization.lift_comp _⟩
  have hun : ∀ v, IsUnit (algebraMap Y.T₁ (Localization (centralHeckeMonoid Y)) (tY Y v m)) ∨
      algebraMap Y.T₁ (Localization (centralHeckeMonoid Y)) (tY Y v m) = 0 := by
    intro v
    rcases tYm_cases Y v with h | h
    · exact Or.inl (IsLocalization.map_units _ (⟨_, h⟩ : centralHeckeMonoid Y))
    · exact Or.inr (by rw [h, map_zero])
  have he := ext_comp Y S₁ (A := Localization (centralHeckeMonoid Y)) (algebraMap Y.T₁ (Localization (centralHeckeMonoid Y))) x' hun
  rw [hx] at he
  rw [he, RingHom.comp_apply]
  have hy : extendHeckePoint Y S₁ (A := Localization (centralHeckeMonoid Y)) (algebraMap Y.T₁ (Localization (centralHeckeMonoid Y))) t ∈
      Ideal.span (extendHeckePoint Y S₁ (A := Localization (centralHeckeMonoid Y)) (algebraMap Y.T₁ (Localization (centralHeckeMonoid Y))) ''
        {t | t.map (integersInclusion E) ∈ I ∧ HasOnlySplitSphericalVars E₀ t}) := Ideal.subset_span ⟨t, ⟨ht, hs⟩, rfl⟩
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (centralHeckeMonoid Y) (extendHeckePoint Y S₁ (A := Localization (centralHeckeMonoid Y)) (algebraMap Y.T₁ (Localization (centralHeckeMonoid Y))) t)
  have hr : r ∈ pullbackHeckeIdeal Y E₀ S₁ I := by
    unfold pullbackHeckeIdeal
    rw [Ideal.mem_comap, ← hrs]
    exact Ideal.mul_mem_right _ _ hy
  have h0 : x r = 0 := hk hr
  have h1 : x' (extendHeckePoint Y S₁ (A := Localization (centralHeckeMonoid Y)) (algebraMap Y.T₁ (Localization (centralHeckeMonoid Y))) t) * x s = 0 := by
    have h2 := congrArg x' hrs
    rw [map_mul, ← RingHom.comp_apply x' (algebraMap Y.T₁ (Localization (centralHeckeMonoid Y))),
      ← RingHom.comp_apply x' (algebraMap Y.T₁ (Localization (centralHeckeMonoid Y))), hx] at h2
    rw [h2]
    exact h0
  exact (hu s.1 s.2).mul_left_eq_zero.1 h1

def IsPolynomialUpToCentral (y : Localization (centralHeckeMonoid Y)) : Prop :=
  ∃ (g : MvPolynomial Y.I (OE E)) (D : centralHeckeMonoid Y), algebraMap Y.T₁ (Localization (centralHeckeMonoid Y)) (rename Sum.inl g) =
      algebraMap Y.T₁ (Localization (centralHeckeMonoid Y)) D * y

theorem good_add {y₁ y₂ : Localization (centralHeckeMonoid Y)} (h₁ : IsPolynomialUpToCentral Y y₁) (h₂ : IsPolynomialUpToCentral Y y₂) : IsPolynomialUpToCentral Y (y₁ + y₂) := by
  obtain ⟨g₁, D₁, e₁⟩ := h₁
  obtain ⟨g₂, D₂, e₂⟩ := h₂
  obtain ⟨d₁, f₁⟩ := cen_range Y D₁.2
  obtain ⟨d₂, f₂⟩ := cen_range Y D₂.2
  refine ⟨g₁ * d₂ + g₂ * d₁, D₁ * D₂, ?_⟩
  simp only [map_add, map_mul, Submonoid.coe_mul]
  rw [f₁, f₂, e₁, e₂]
  ring

theorem good_mul {y₁ y₂ : Localization (centralHeckeMonoid Y)} (h₁ : IsPolynomialUpToCentral Y y₁) (h₂ : IsPolynomialUpToCentral Y y₂) : IsPolynomialUpToCentral Y (y₁ * y₂) := by
  obtain ⟨g₁, D₁, e₁⟩ := h₁
  obtain ⟨g₂, D₂, e₂⟩ := h₂
  refine ⟨g₁ * g₂, D₁ * D₂, ?_⟩
  simp only [map_mul, Submonoid.coe_mul]
  rw [e₁, e₂]
  ring

theorem isPolynomialUpToCentral_heckeGenerator (v : Pl L) (k : ℕ) : IsPolynomialUpToCentral Y (algebraMap Y.T₁ (Localization (centralHeckeMonoid Y)) (tY Y v k)) := by
  obtain ⟨g, hg⟩ := exists_rename_inl_eq_tY Y v k
  exact ⟨g, 1, by simp [hg]⟩

theorem good_inv (v : Pl L) : IsPolynomialUpToCentral Y (Ring.inverse (algebraMap Y.T₁ (Localization (centralHeckeMonoid Y)) (tY Y v m))) := by
  rcases tYm_cases Y v with h | h
  · refine ⟨1, ⟨_, h⟩, ?_⟩
    rw [map_one, map_one]
    exact (Ring.mul_inverse_cancel _ (IsLocalization.map_units _ (⟨_, h⟩ : centralHeckeMonoid Y))).symm
  · exact ⟨0, 1, by simp [h]⟩

theorem part_two (S₁ : Finset (Pl L)) (t : MvPolynomial (TaylorWilesVariableIndexGL m q S₁) (OE E))
    (ht : ∀ z ∈ t.vars, ∃ z', z = Sum.inl z') :
    IsPolynomialUpToCentral Y (extendHeckePoint Y S₁ (A := Localization (centralHeckeMonoid Y)) (algebraMap Y.T₁ (Localization (centralHeckeMonoid Y))) t) := by
  obtain ⟨p, rfl⟩ := exists_rename_eq_of_vars_subset_range t Sum.inl Sum.inl_injective (by
    intro z hz
    obtain ⟨z', rfl⟩ := ht z hz
    exact ⟨z', rfl⟩)
  clear ht
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a, 1, by simp [extendHeckePoint]⟩
  | add p r hp hr =>
    rw [map_add, map_add]
    exact good_add Y hp hr
  | mul_X p z hp =>
    rw [map_mul, map_mul, rename_X]
    refine good_mul Y hp ?_
    simp only [extendHeckePoint, eval₂Hom_X', Sum.elim_inl]
    split_ifs
    · exact isPolynomialUpToCentral_heckeGenerator Y _ _
    · exact good_mul Y (isPolynomialUpToCentral_heckeGenerator Y _ _) (good_inv Y _)

end
end NormFunctor.DegreeShiftingRanges

end
end
