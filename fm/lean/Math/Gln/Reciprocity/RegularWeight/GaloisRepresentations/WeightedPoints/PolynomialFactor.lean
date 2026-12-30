import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DegreeShifting.GenericElement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.MatricesFromTraces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightedPoints.LocalisationDivisibility
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AllWeights.DiagonalTwists
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.SplitPlaces
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting NormFunctor.CoefficientPolynomialSubring NormFunctor.GenericElementVariables
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting.PolynomialFactorDivisibility
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem integersInclusion_injective₂ : Function.Injective (integersInclusion E) := fun a b h =>
  Subtype.ext (congrArg (fun z : Ol l => (z : Ql l)) h)

theorem map_injective' {σ : Type} : Function.Injective (MvPolynomial.map (σ := σ) (integersInclusion E)) :=
  MvPolynomial.map_injective _ integersInclusion_injective₂

def DvS {σ : Type} (E : Cf l) (V : Set σ) (a b : MvPolynomial σ (Ol l)) : Prop := ∃ c ∈ GS E V, b = a * c

theorem dvdWithCofactor_trans {σ : Type} {V : Set σ} {a b c : MvPolynomial σ (Ol l)} (h1 : DvS E V a b) (h2 : DvS E V b c) :
    DvS E V a c := by
  obtain ⟨d, hd, rfl⟩ := h1
  obtain ⟨e, he, rfl⟩ := h2
  exact ⟨d * e, mul_mem hd he, by ring⟩

theorem dvdWithCofactor_mul_right {σ : Type} {V : Set σ} (a : MvPolynomial σ (Ol l)) {b : MvPolynomial σ (Ol l)} (hb : b ∈ GS E V) :
    DvS E V a (a * b) := ⟨b, hb, rfl⟩

theorem dvdWithCofactor_mul_left {σ : Type} {V : Set σ} (a : MvPolynomial σ (Ol l)) {b : MvPolynomial σ (Ol l)} (hb : b ∈ GS E V) :
    DvS E V a (b * a) := ⟨b, hb, mul_comm _ _⟩

theorem dvdWithCofactor_map {σ τ : Type} {V : Set σ} {V' : Set τ} (f : MvPolynomial σ (Ol l) →+* MvPolynomial τ (Ol l))
    (hf : ∀ p ∈ GS E V, f p ∈ GS E V') {a b : MvPolynomial σ (Ol l)} (h : DvS E V a b) : DvS E V' (f a) (f b) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨f c, hf c hc, map_mul f a c⟩

theorem dvd_of_dvdWithCofactor {σ : Type} {V : Set σ} {R : Type} [CommRing R] (f : MvPolynomial σ (OE E) →+* R)
    (tg a' : MvPolynomial σ (OE E)) (h : DvS E V (a'.map (integersInclusion E)) (tg.map (integersInclusion E))) : f a' ∣ f tg := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', -⟩ := exists_of_mem hc
  have e : tg = a' * c' := map_injective' (by rw [map_mul, hc', h])
  rw [e, map_mul]; exact dvd_mul_right _ _

theorem dvdWithCofactor_prod {σ α : Type} {V : Set σ} (s : Finset α) (f : α → MvPolynomial σ (Ol l))
    (hf : ∀ i ∈ s, f i ∈ GS E V) {a : α} (ha : a ∈ s) : DvS E V (f a) (∏ i ∈ s, f i) := by
  rw [← Finset.mul_prod_erase _ f ha]
  exact dvdWithCofactor_mul_right _ (Subring.prod_mem _ fun i hi => hf i (Finset.mem_of_mem_erase hi))

theorem dvdWithCofactor_finprod {σ α : Type} {V : Set σ} (s : Set α) (hs : s.Finite) (f : α → MvPolynomial σ (Ol l))
    (hf : ∀ i ∈ s, f i ∈ GS E V) {a : α} (ha : a ∈ s) : DvS E V (f a) (∏ᶠ i ∈ s, f i) := by
  rw [finprod_mem_eq_finite_toFinset_prod f hs]
  exact dvdWithCofactor_prod _ f (fun i hi => hf i (hs.mem_toFinset.1 hi)) (hs.mem_toFinset.2 ha)

theorem over_finite {L : Fld} [NumberField L] {ℓ : ℕ} (hℓ : ℓ.Prime) :
    {w : Pl L | (ℓ : 𝓞 L) ∈ w.asIdeal}.Finite := by
  have h0 : Ideal.span {(ℓ : 𝓞 L)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hℓ.ne_zero
  refine (Ideal.finite_factors h0).subset fun w hw => ?_
  show w.asIdeal ∣ _
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact hw

end WeightedShifting.PolynomialFactorDivisibility
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting NormFunctor.CoefficientPolynomialSubring NormFunctor.GenericElementVariables WeightedShifting.PolynomialFactorDivisibility
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting.ResultantFactorDivisibility
variable {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {E : Cf l} {m q : ℕ} {S : Finset (Pl L)} {ℓ : ℕ}

def localHeckeResultant (l : ℕ) [Fact l.Prime] (m : ℕ) (S : Finset (Pl L)) (j : ℤ) (ℓ : ℕ) (w : Pl L) : HeckeRingGLAwayS l m S :=
  Polynomial.resultant (UnitarySimilitudeShimura.hpoly m ℓ fun i => tv l m S w i true)
    ((UnitarySimilitudeShimura.hpoly m ℓ fun i => tv l m S (cP w) i false).comp
      (Polynomial.C (C ((qu l w ^ ((m : ℤ) + 2 * j) : (Ol l)ˣ) : Ol l)) * Polynomial.X)) m m

theorem resultant_eq_finprod_localHeckeResultant (j : ℤ) : twistedBlockResultant l m S j ℓ = ∏ᶠ w ∈ {w : Pl L | (ℓ : 𝓞 L) ∈ w.asIdeal}, localHeckeResultant l m S j ℓ w := rfl

theorem localHeckeResultant_mem (j : ℤ) {w : Pl L} (hw : (ℓ : 𝓞 L) ∈ w.asIdeal) : localHeckeResultant l m S j ℓ w ∈ GS E (SphericalVariablesAbovePrime m S ℓ) := by
  refine res_mem _ _ (hpoly_lifts _ _ _ fun i => heckeVariable_mem_supported_spherical hw i true)
    (comp_lifts (hpoly_lifts _ _ _ fun i => heckeVariable_mem_supported_spherical ((UnitarySimilitudeShimura.E.nat_mem_cPl _ _).2 hw) i false) ?_) m m
  exact mul_mem (Polynomial.C_mem_lifts (GS E (SphericalVariablesAbovePrime m S ℓ)).subtype ⟨_, C_mem (memCoefficientField_zpow _ (placeElement_mem_coefficientField _) _)⟩)
    (Polynomial.X_mem_lifts _)

theorem dvdWithCofactor_localHeckeResultant (hℓ : ℓ.Prime) (j : ℤ) {w : Pl L} (hw : (ℓ : 𝓞 L) ∈ w.asIdeal) :
    DvS E (SphericalVariablesAbovePrime m S ℓ) (localHeckeResultant l m S j ℓ w) (twistedBlockResultant l m S j ℓ) := by
  rw [resultant_eq_finprod_localHeckeResultant]
  exact dvdWithCofactor_finprod _ (over_finite hℓ) _ (fun w hw => localHeckeResultant_mem j hw) hw

theorem dvdWithCofactor_satake (j : ℤ) : DvS E (SphericalVariablesAbovePrime m S ℓ) (siegelSatake l m S j (gen l (2 * m) S ℓ)) (twistedSatakeGeneric l m S j ℓ) :=
  ⟨(l : HeckeRingGLAwayS l m S), natCast_mem _ _, by unfold twistedSatakeGeneric; ring⟩

theorem dvS_gJ_mul_res0 (j : ℤ) : DvS E (SphericalVariablesAbovePrime m S ℓ) (twistedSatakeGeneric l m S j ℓ) (twistedSatakeGeneric l m S j ℓ * twistedBlockResultant l m S j ℓ) :=
  dvdWithCofactor_mul_right _ (res0_mem j)

theorem twistedBlockResultant_right (j : ℤ) : DvS E (SphericalVariablesAbovePrime m S ℓ) (twistedBlockResultant l m S j ℓ) (twistedSatakeGeneric l m S j ℓ * twistedBlockResultant l m S j ℓ) :=
  dvdWithCofactor_mul_left _ (gJ_mem_GS j)

theorem heckeOperatorScaling_mem {w : Fin q → Pl L} {cv : Pl L → (Ol l)ˣ} (hcv : ∀ v, InE E (cv v : Ol l))
    {p : HeckeRingGLTaylorWiles l m q S} (hp : p ∈ GS E (Sum.inl '' SphericalVariablesAbovePrime m S ℓ : Set (TaylorWilesVariableIndexGL m q S))) :
    heckeOperatorScaling l m q S w cv p ∈ GS E (Sum.inl '' SphericalVariablesAbovePrime m S ℓ : Set (TaylorWilesVariableIndexGL m q S)) := by
  unfold heckeOperatorScaling
  refine aeval_mem _ ?_ hp
  rintro _ ⟨x, hx, rfl⟩
  exact mul_mem (C_mem (memCoefficientField_zpow _ (hcv _) _)) (X_mem (Set.mem_image_of_mem _ hx))

theorem dvdWithCofactor_rename {a b : HeckeRingGLAwayS l m S} (h : DvS E (SphericalVariablesAbovePrime m S ℓ) a b) :
    DvS E (Sum.inl '' SphericalVariablesAbovePrime m S ℓ : Set (TaylorWilesVariableIndexGL m q S)) (rename Sum.inl a) (rename Sum.inl b) :=
  dvdWithCofactor_map (rename (Sum.inl : IxG m S → TaylorWilesVariableIndexGL m q S)).toRingHom (fun p hp => rename_mem hp) h

theorem dvdWithCofactor_heckeOperatorScaling {w : Fin q → Pl L} {cv : Pl L → (Ol l)ˣ} (hcv : ∀ v, InE E (cv v : Ol l)) {a b : HeckeRingGLTaylorWiles l m q S}
    (h : DvS E (Sum.inl '' SphericalVariablesAbovePrime m S ℓ : Set (TaylorWilesVariableIndexGL m q S)) a b) :
    DvS E (Sum.inl '' SphericalVariablesAbovePrime m S ℓ : Set (TaylorWilesVariableIndexGL m q S)) (heckeOperatorScaling l m q S w cv a) (heckeOperatorScaling l m q S w cv b) :=
  dvdWithCofactor_map (heckeOperatorScaling l m q S w cv).toRingHom (fun p hp => heckeOperatorScaling_mem hcv hp) h

theorem mem_filter {A B' : ℕ} {j : ℤ} (hj : OkJ m A (B' + A + 3 * m + 1) j) :
    j ∈ (Finset.Icc (-((B' + A + 3 * m + 1 : ℕ) : ℤ)) (B' + A + 3 * m + 1 : ℕ)).filter (OkJ m A (B' + A + 3 * m + 1)) := by
  refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ?_, hj⟩
  have := abs_le.1 hj.1
  push_cast at this ⊢
  exact this

theorem dvdWithCofactor_twisted_factor {A B' : ℕ} {w : Fin q → Pl L} {cv : Pl L → (Ol l)ˣ} (hcv : ∀ v, InE E (cv v : Ol l)) {j : ℤ}
    (hj : OkJ m A (B' + A + 3 * m + 1) j) :
    DvS E (Sum.inl '' SphericalVariablesAbovePrime m S ℓ : Set (TaylorWilesVariableIndexGL m q S)) (rename Sum.inl (twistedSatakeGeneric l m S j ℓ * twistedBlockResultant l m S j ℓ))
      (genAll l m q A B' S w cv ℓ) ∧
    DvS E (Sum.inl '' SphericalVariablesAbovePrime m S ℓ : Set (TaylorWilesVariableIndexGL m q S)) (heckeOperatorScaling l m q S w cv (rename Sum.inl (twistedSatakeGeneric l m S j ℓ * twistedBlockResultant l m S j ℓ)))
      (genAll l m q A B' S w cv ℓ) := by
  have hm : ∀ j : ℤ, rename (Sum.inl : IxG m S → TaylorWilesVariableIndexGL m q S) (twistedSatakeGeneric l m S j ℓ * twistedBlockResultant l m S j ℓ) ∈
      GS E (Sum.inl '' SphericalVariablesAbovePrime m S ℓ : Set (TaylorWilesVariableIndexGL m q S)) := fun j => rename_mem (mul_mem (gJ_mem_GS j) (res0_mem j))
  have hp := dvdWithCofactor_prod (E := E) (V := (Sum.inl '' SphericalVariablesAbovePrime m S ℓ : Set (TaylorWilesVariableIndexGL m q S))) _
    (fun j => rename Sum.inl (twistedSatakeGeneric l m S j ℓ * twistedBlockResultant l m S j ℓ) *
      heckeOperatorScaling l m q S w cv (rename Sum.inl (twistedSatakeGeneric l m S j ℓ * twistedBlockResultant l m S j ℓ)))
    (fun j _ => mul_mem (hm j) (heckeOperatorScaling_mem hcv (hm j))) (mem_filter (B' := B') hj)
  exact ⟨dvdWithCofactor_trans (dvdWithCofactor_mul_right _ (heckeOperatorScaling_mem hcv (hm j))) hp, dvdWithCofactor_trans (dvdWithCofactor_mul_left _ (hm j)) hp⟩

end WeightedShifting.ResultantFactorDivisibility
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting NormFunctor.CoefficientPolynomialSubring NormFunctor.GenericElementVariables WeightedShifting.PolynomialFactorDivisibility
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting.HeckeIndexRenaming
variable {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {m : ℕ} {S₁ S₂ : Finset (Pl L)} {ℓ : ℕ}

def sphericalIndexInclusion (hS : S₁ ⊆ S₂) (n : ℕ) : IxG n S₂ → IxG n S₁ := fun z => (⟨z.1.1, fun h => z.1.2.1 (hS h), z.1.2.2⟩, z.2)
def unitaryIndexInclusion (hS : S₁ ⊆ S₂) (N : ℕ) : UnitaryTraceFormula.Ix N S₂ → UnitaryTraceFormula.Ix N S₁ := fun z => (⟨z.1.1, fun h => z.1.2.1 (hS h), z.1.2.2⟩, z.2)

variable (hS : S₁ ⊆ S₂)
include hS

theorem rename_tv {w : Pl L} (hw : w ∉ S₂) (n i : ℕ) (b : Bool) :
    rename (sphericalIndexInclusion hS n) (tv l n S₂ w i b) = tv l n S₁ w i b := by
  unfold tv
  by_cases h0 : i = 0
  · simp [h0]
  by_cases h2 : w ∉ S₂ ∧ cP w ≠ w ∧ i ≤ n
  · have h1 : w ∉ S₁ ∧ cP w ≠ w ∧ i ≤ n := ⟨fun h => h2.1 (hS h), h2.2⟩
    rw [if_neg h0, if_neg h0, dif_pos h2, dif_pos h1, rename_X]; rfl
  · have h1 : ¬ (w ∉ S₁ ∧ cP w ≠ w ∧ i ≤ n) := fun h1 => h2 ⟨hw, h1.2⟩
    rw [if_neg h0, if_neg h0, dif_neg h2, dif_neg h1, map_zero]

theorem rename_tu {w : Pl L} (hw : w ∉ S₂) (N i : ℕ) :
    rename (unitaryIndexInclusion hS N) (tu l N S₂ w i) = tu l N S₁ w i := by
  unfold tu
  by_cases h0 : i = 0
  · simp [h0]
  by_cases h2 : w ∉ S₂ ∧ cP w ≠ w ∧ i ≤ N
  · have h1 : w ∉ S₁ ∧ cP w ≠ w ∧ i ≤ N := ⟨fun h => h2.1 (hS h), h2.2⟩
    rw [if_neg h0, if_neg h0, dif_pos h2, dif_pos h1, rename_X]; rfl
  · have h1 : ¬ (w ∉ S₁ ∧ cP w ≠ w ∧ i ≤ N) := fun h1 => h2 ⟨hw, h1.2⟩
    rw [if_neg h0, if_neg h0, dif_neg h2, dif_neg h1, map_zero]

omit hS in
theorem genN_map {T T' : Type} [CommRing T] [CommRing T'] (f : T →+* T') (N ℓ : ℕ) (t : ℕ → T) :
    f (heckeResultantGenericElement N ℓ t) = heckeResultantGenericElement N ℓ (fun i => f (t i)) := by
  unfold heckeResultantGenericElement
  rw [map_mul, map_prod]
  congr 1
  · simp
  · induction UnitarySimilitudeShimura.CC.Pres N ℓ using MvPolynomial.induction_on with
    | C z => simp
    | add p q ihp ihq => simp only [map_add, ihp, ihq]
    | mul_X p i ihp => simp only [map_mul, aeval_X, ihp]

theorem rename_gen (hp : ℓ.Prime) (hℓ : ∀ v ∈ S₂, (ℓ : 𝓞 L) ∉ v.asIdeal) (N : ℕ) :
    rename (unitaryIndexInclusion hS N) (gen l N S₂ ℓ) = gen l N S₁ ℓ := by
  unfold WeightedShifting.gen
  rw [finprod_mem_eq_finite_toFinset_prod _ (over_finite hp), finprod_mem_eq_finite_toFinset_prod _ (over_finite hp),
    map_prod]
  refine Finset.prod_congr rfl fun w hw => ?_
  have hw' : w ∉ S₂ := fun h => hℓ w h ((over_finite hp).mem_toFinset.1 hw)
  have e := genN_map (rename (R := Ol l) (unitaryIndexInclusion hS N)).toRingHom N ℓ (tu l N S₂ w)
  refine e.trans ?_
  congr 1
  funext i
  exact rename_tu hS hw' N i

theorem rename_tw (j : ℤ) (p : HeckeRingGLAwayS l m S₂) :
    rename (sphericalIndexInclusion hS m) (tw l m S₂ j p) = tw l m S₁ j (rename (sphericalIndexInclusion hS m) p) := by
  have e : (rename (sphericalIndexInclusion hS m)).comp (tw l m S₂ j) = (tw l m S₁ j).comp (rename (sphericalIndexInclusion hS m)) := by
    apply MvPolynomial.algHom_ext
    intro x
    simp [tw, rename_X, sphericalIndexInclusion]
  simpa using AlgHom.congr_fun e p

theorem rename_satU (hℓ : ∀ v ∈ S₂, (ℓ : 𝓞 L) ∉ v.asIdeal) (j : ℤ) {p : HeckeRingUnitaryAwayS l (2 * m) S₂}
    (hp : p ∈ supported (Ol l) (VU (2 * m) S₂ ℓ)) :
    rename (sphericalIndexInclusion hS m) (siegelSatake l m S₂ j p) = siegelSatake l m S₁ j (rename (unitaryIndexInclusion hS (2 * m)) p) := by
  rw [supported_eq_range_rename, AlgHom.mem_range] at hp
  obtain ⟨p₀, rfl⟩ := hp
  have e : ((rename (sphericalIndexInclusion hS m)).comp (siegelSatake l m S₂ j)).comp (rename (Subtype.val : {x // x ∈ VU (2 * m) S₂ ℓ} → UnitaryTraceFormula.Ix (2 * m) S₂)) =
      ((siegelSatake l m S₁ j).comp (rename (unitaryIndexInclusion hS (2 * m)))).comp
        (rename (Subtype.val : {x // x ∈ VU (2 * m) S₂ ℓ} → UnitaryTraceFormula.Ix (2 * m) S₂)) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨x, hx⟩
    have h2 : cP x.1.1 ∉ S₂ := fun h => hℓ _ h ((UnitarySimilitudeShimura.E.nat_mem_cPl _ _).2 hx)
    simp only [AlgHom.comp_apply, rename_X, siegelSatake, aeval_X]
    rw [rename_tw hS]
    congr 1
    simp only [map_sum, apply_ite (rename (sphericalIndexInclusion hS m)), map_mul, rename_C, map_zero, rename_tv hS x.1.2.1, rename_tv hS h2]
    rfl
  simpa using AlgHom.congr_fun e p₀

theorem rename_gJ {E : Cf l} (hp : ℓ.Prime) (hℓ : ∀ v ∈ S₂, (ℓ : 𝓞 L) ∉ v.asIdeal) (j : ℤ) :
    rename (sphericalIndexInclusion hS m) (twistedSatakeGeneric l m S₂ j ℓ) = twistedSatakeGeneric l m S₁ j ℓ := by
  have hg : gen l (2 * m) S₂ ℓ ∈ supported (Ol l) (VU (2 * m) S₂ ℓ) := by
    obtain ⟨t, ht, hv⟩ := exists_of_mem (gen_mem (E := E) (S := S₂) (ℓ := ℓ) (2 * m))
    rw [← ht]
    exact mem_supported.2 ((Finset.coe_subset.2 (vars_map _ _)).trans hv)
  unfold twistedSatakeGeneric
  rw [map_mul, map_natCast, rename_satU hS hℓ j hg, rename_gen hS hp hℓ]

theorem rename_satU_gen {E : Cf l} (hp : ℓ.Prime) (hℓ : ∀ v ∈ S₂, (ℓ : 𝓞 L) ∉ v.asIdeal) (j : ℤ) :
    rename (sphericalIndexInclusion hS m) (siegelSatake l m S₂ j (gen l (2 * m) S₂ ℓ)) = siegelSatake l m S₁ j (gen l (2 * m) S₁ ℓ) := by
  have hg : gen l (2 * m) S₂ ℓ ∈ supported (Ol l) (VU (2 * m) S₂ ℓ) := by
    obtain ⟨t, ht, hv⟩ := exists_of_mem (gen_mem (E := E) (S := S₂) (ℓ := ℓ) (2 * m))
    rw [← ht]
    exact mem_supported.2 ((Finset.coe_subset.2 (vars_map _ _)).trans hv)
  rw [rename_satU hS hℓ j hg, rename_gen hS hp hℓ]

end WeightedShifting.HeckeIndexRenaming
end
end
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
namespace WeightedShifting
def ResultantLift : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime] (m : ℕ) (S : Finset (Pl L))
  (E E' : Cf l) (hE : E ≤ E') (K : ℕ) (y : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (j : ℤ) (ℓ : ℕ) (w : Pl L),
  IsIntegersAlgebraMap hE y → (ℓ : 𝓞 L) ∈ w.asIdeal → Ideal.absNorm w.asIdeal = ℓ → ¬ l ∣ ℓ →
  ∀ u : (FramedDeformation.Trc E' K)ˣ, (u : FramedDeformation.Trc E' K) = (Ideal.absNorm w.asIdeal : ℕ) →
  ∃ g' : MvPolynomial (IxG m S) (OE E), g'.map (integersInclusion E) = ResultantFactorDivisibility.localHeckeResultant l m S j ℓ w ∧
    y g' = Polynomial.resultant (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv y w true))
      ((UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv y (cP w) false)).comp
        (Polynomial.C ((u ^ ((m : ℤ) + 2 * j) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) * Polynomial.X)) m m
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ResultantHeckePolynomial
variable {l : ℕ} [Fact l.Prime]
theorem nat_norm (ℓ : ℕ) (h : ¬ l ∣ ℓ) : ‖(ℓ : Ql l)‖ = 1 := by
  have h1 := PadicAlgCl.norm_extends l (ℓ : ℚ_[l])
  have h2 : ((ℓ : ℚ_[l]) : PadicAlgCl l) = (ℓ : PadicAlgCl l) := map_natCast _ ℓ
  rw [h2] at h1
  change ‖(ℓ : PadicAlgCl l)‖ = 1
  rw [h1, Padic.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2 h
theorem nat_unit (ℓ : ℕ) (h : ¬ l ∣ ℓ) : IsUnit (ℓ : Ol l) := by
  have hn := nat_norm (l := l) ℓ h
  have hne : (ℓ : Ql l) ≠ 0 := by intro h0; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have h3 : ‖(ℓ : Ql l)⁻¹‖ ≤ 1 := by rw [norm_inv, hn, inv_one]
  have h4 : ((Valued.v ((ℓ : Ql l)⁻¹) : NNReal) : ℝ) ≤ 1 := h3
  have hinv : (ℓ : Ql l)⁻¹ ∈ Ol l := (Valuation.mem_valuationSubring_iff _ _).2 (by exact_mod_cast h4)
  have h1 : (ℓ : Ol l) * ⟨_, hinv⟩ = 1 := by
    apply Subtype.ext
    change ((ℓ : Ol l) : Ql l) * (ℓ : Ql l)⁻¹ = 1
    have : ((ℓ : Ol l) : Ql l) = (ℓ : Ql l) := by simp
    rw [this, mul_inv_cancel₀ hne]
  exact ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
theorem residueCardUnit_eq_natCast {L : Fld} [NumberField L] [IsCMField L] (w : Pl L) (ℓ : ℕ) (habs : Ideal.absNorm w.asIdeal = ℓ) (h : ¬ l ∣ ℓ) :
    (qu l w : Ol l) = (ℓ : Ol l) := by
  have hU : IsUnit (((Ideal.absNorm w.asIdeal : ℕ)) : Ol l) := by rw [habs]; exact nat_unit ℓ h
  unfold qu; rw [dif_pos hU, IsUnit.unit_spec, habs]
def coefficientRingUnit {E : Cf l} (u : (Ol l)ˣ) (h1 : NormFunctor.CoefficientPolynomialSubring.InE E (u : Ol l)) (h2 : NormFunctor.CoefficientPolynomialSubring.InE E ((u⁻¹ : (Ol l)ˣ) : Ol l)) : (OE E)ˣ where
  val := ⟨((u : Ol l) : Ql l), h1, (u : Ol l).2⟩
  inv := ⟨(((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l), h2, ((u⁻¹ : (Ol l)ˣ) : Ol l).2⟩
  val_inv := Subtype.ext (by exact congrArg (fun z : Ol l => (z : Ql l)) u.mul_inv)
  inv_val := Subtype.ext (by exact congrArg (fun z : Ol l => (z : Ql l)) u.inv_mul)
theorem map_coefficientRingUnit {E : Cf l} (u : (Ol l)ˣ) h1 h2 : Units.map (integersInclusion E : OE E →* Ol l) (coefficientRingUnit u h1 h2) = u := Units.ext rfl
def tvE (E : Cf l) {L : Fld} [NumberField L] [IsCMField L] (m : ℕ) (S : Finset (Pl L)) (w : Pl L) (i : ℕ) (b : Bool) :
    MvPolynomial (IxG m S) (OE E) :=
  if i = 0 then 1 else if h : w ∉ S ∧ cP w ≠ w ∧ i ≤ m then X (⟨w, h.1, h.2.1⟩, ⟨i, by omega⟩, b) else 0
theorem map_heckeVariable_integersInclusion (E : Cf l) {L : Fld} [NumberField L] [IsCMField L] (m : ℕ) (S : Finset (Pl L)) (w : Pl L) (i : ℕ) (b : Bool) :
    (tvE E m S w i b).map (integersInclusion E) = tv l m S w i b := by
  unfold tvE tv; split_ifs <;> simp
theorem apply_heckeVariable_eq {E E' : Cf l} {K : ℕ} {L : Fld} [NumberField L] [IsCMField L] {m : ℕ} {S : Finset (Pl L)}
    (y : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (w : Pl L) (b : Bool) (i : ℕ) :
    y (tvE E m S w i b) = xv y w b i := by
  unfold tvE xv; split_ifs <;> simp
theorem hpoly_map' {R P : Type} [CommRing R] [CommRing P] (f : R →+* P) (N q : ℕ) (t : ℕ → R) :
    (UnitarySimilitudeShimura.hpoly N q t).map f = UnitarySimilitudeShimura.hpoly N q (f ∘ t) := by
  simp [UnitarySimilitudeShimura.hpoly, Polynomial.map_sum, Polynomial.map_monomial]
end ResultantHeckePolynomial
theorem resultantLift_holds : ResultantLift := by
  intro L _ _ l _ m S E E' hE K y j ℓ w hlin hw habs hl u hu
  set uE := ResultantHeckePolynomial.coefficientRingUnit (E := E) (qu l w) (NormFunctor.CoefficientPolynomialSubring.placeElement_mem_coefficientField w) (NormFunctor.CoefficientPolynomialSubring.memCoefficientField_inv _ (NormFunctor.CoefficientPolynomialSubring.placeElement_mem_coefficientField w)) with huE
  have e5 : ((uE : (OE E)ˣ) : OE E) = (ℓ : OE E) := Subtype.ext (by
    change ((qu l w : Ol l) : Ql l) = _
    rw [ResultantHeckePolynomial.residueCardUnit_eq_natCast w ℓ habs hl]; simp)
  refine ⟨Polynomial.resultant (UnitarySimilitudeShimura.hpoly m ℓ fun i => ResultantHeckePolynomial.tvE E m S w i true)
    ((UnitarySimilitudeShimura.hpoly m ℓ fun i => ResultantHeckePolynomial.tvE E m S (cP w) i false).comp
      (Polynomial.C (C ((uE ^ ((m : ℤ) + 2 * j) : (OE E)ˣ) : OE E)) * Polynomial.X)) m m, ?_, ?_⟩
  · rw [← Polynomial.resultant_map_map, Polynomial.map_comp, ResultantHeckePolynomial.hpoly_map', ResultantHeckePolynomial.hpoly_map']
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, MvPolynomial.map_C]
    have e1 : (MvPolynomial.map (integersInclusion E) ∘ fun i => ResultantHeckePolynomial.tvE E m S w i true) = fun i => tv l m S w i true :=
      funext fun i => ResultantHeckePolynomial.map_heckeVariable_integersInclusion E m S w i true
    have e2 : (MvPolynomial.map (integersInclusion E) ∘ fun i => ResultantHeckePolynomial.tvE E m S (cP w) i false) = fun i => tv l m S (cP w) i false :=
      funext fun i => ResultantHeckePolynomial.map_heckeVariable_integersInclusion E m S (cP w) i false
    have e3 : integersInclusion E ((uE ^ ((m : ℤ) + 2 * j) : (OE E)ˣ) : OE E) = ((qu l w ^ ((m : ℤ) + 2 * j) : (Ol l)ˣ) : Ol l) := by
      change ((Units.map (integersInclusion E : OE E →* Ol l) (uE ^ ((m : ℤ) + 2 * j)) : (Ol l)ˣ) : Ol l) = _
      rw [map_zpow, huE, ResultantHeckePolynomial.map_coefficientRingUnit]
    rw [e1, e2, e3]; rfl
  · rw [← Polynomial.resultant_map_map, Polynomial.map_comp, ResultantHeckePolynomial.hpoly_map', ResultantHeckePolynomial.hpoly_map']
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    have e1 : (y ∘ fun i => ResultantHeckePolynomial.tvE E m S w i true) = xv y w true := funext fun i => ResultantHeckePolynomial.apply_heckeVariable_eq y w true i
    have e2 : (y ∘ fun i => ResultantHeckePolynomial.tvE E m S (cP w) i false) = xv y (cP w) false :=
      funext fun i => ResultantHeckePolynomial.apply_heckeVariable_eq y (cP w) false i
    have e4 : Units.map ((y.comp C : OE E →+* FramedDeformation.Trc E' K) : OE E →* FramedDeformation.Trc E' K) uE = u := by
      apply Units.ext
      change y (C ((uE : (OE E)ˣ) : OE E)) = _
      rw [hlin, hu, e5, map_natCast, map_natCast, habs]
    have e3 : y (C ((uE ^ ((m : ℤ) + 2 * j) : (OE E)ˣ) : OE E)) = ((u ^ ((m : ℤ) + 2 * j) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) := by
      change ((Units.map ((y.comp C : OE E →+* FramedDeformation.Trc E' K) : OE E →* FramedDeformation.Trc E' K) (uE ^ ((m : ℤ) + 2 * j)) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) = _
      rw [map_zpow, e4]
    rw [e1, e2, e3, habs]
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (LvJ IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ IsHyperspecialOutsideLevel AdmissibleFieldData IsHeckeEigenvalueOfRep TorsionRepOfLevel mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section

open WeightedShifting.PolynomialFactorDivisibility WeightedShifting.ResultantFactorDivisibility WeightedShifting.HeckeIndexRenaming NormFunctor.CoefficientPolynomialSubring NormFunctor.GenericElementVariables
namespace WeightedShifting.LinearPointRenaming
variable {L : Fld} [NumberField L] [IsCMField L] {l m : ℕ} [Fact l.Prime] {a : ℕ} {δ₀ : ℝ} {D : WeightedPointData L l m a δ₀} {q : ℕ}
  {E' : Cf l} {K : ℕ}

theorem s1_sub (V : WeightedPointLevelData D q) : V.S1 ⊆ V.S2 := by
  have h : D.S ⊆ D.S₂ := by
    intro v hv
    rw [D.hq₂.2.2.2]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)
  exact Finset.union_subset_union (Finset.union_subset_union h le_rfl) le_rfl

theorem yP_rename (V : WeightedPointLevelData D q) (x : V.Y.T₁ →+* Trc E' K) (g : MvPolynomial (IxG m V.S2) (OE D.E)) :
    yP V V.S1 x (rename (sphericalIndexInclusion (s1_sub V) m) g) = yP V V.S2 x g := by
  have e : (yP V V.S1 x).comp (rename (sphericalIndexInclusion (s1_sub V) m)).toRingHom = yP V V.S2 x := by
    apply MvPolynomial.ringHom_ext
    · intro o; simp [yP, extendHeckePoint]
    · intro z; simp [yP, extendHeckePoint, sphericalIndexInclusion]
  exact RingHom.congr_fun e g

theorem xv_yP_eq_of_not_mem (V : WeightedPointLevelData D q) (x : V.Y.T₁ →+* Trc E' K) {w : Pl L} (hw : w ∉ V.S2) (b : Bool) :
    xv (yP V V.S1 x) w b = xv (yP V V.S2 x) w b := by
  funext i
  unfold xv
  by_cases h0 : i = 0
  · simp [h0]
  by_cases h2 : w ∉ V.S2 ∧ cP w ≠ w ∧ i ≤ m
  · have h1 : w ∉ V.S1 ∧ cP w ≠ w ∧ i ≤ m := ⟨fun h => h2.1 (s1_sub V h), h2.2⟩
    rw [if_neg h0, if_neg h0, dif_pos h2, dif_pos h1, ← yP_rename V x, rename_X]; rfl
  · have h1 : ¬ (w ∉ V.S1 ∧ cP w ≠ w ∧ i ≤ m) := fun h1 => h2 ⟨hw, h1.2⟩
    rw [if_neg h0, if_neg h0, dif_neg h2, dif_neg h1]

theorem zS_apply_C (A : WeightedPointGaloisData D) (V : WeightedPointLevelData D q) (x : V.Y.T₁ →+* Trc E' K) (o : OE D.E) : twistedSphericalHeckePoint A V x (C o) = x (C o) := by
  simp [twistedSphericalHeckePoint, twistedTaylorWilesHeckePoint, twE, extendHeckePoint]

theorem yP_apply_C (V : WeightedPointLevelData D q) (S₁ : Finset (Pl L)) (x : V.Y.T₁ →+* Trc E' K) (o : OE D.E) : yP V S₁ x (C o) = x (C o) := by
  simp [yP, extendHeckePoint]

theorem twistValue_mem_coefficientField (A : WeightedPointGaloisData D) (v : Pl L) : InE D.E (D.cv v : Ol l) := by
  unfold InE
  rw [← A.hcE v]
  exact (Subring.mem_inf.1 (A.cE v : OE D.E).2).1

end WeightedShifting.LinearPointRenaming
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (LvJ IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ IsHyperspecialOutsideLevel AdmissibleFieldData IsHeckeEigenvalueOfRep TorsionRepOfLevel mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section

open WeightedShifting.PolynomialFactorDivisibility WeightedShifting.ResultantFactorDivisibility WeightedShifting.HeckeIndexRenaming WeightedShifting.LinearPointRenaming NormFunctor.CoefficientPolynomialSubring NormFunctor.GenericElementVariables
namespace WeightedShifting.FactorDivisibilityOfResultantLift

theorem absNorm_of {L : Fld} [NumberField L] {ℓ : ℕ} (hsp : MiddleDegreeVanishing.SplitsCompletelyIn L ℓ) {w : Pl L} (hw : (ℓ : 𝓞 L) ∈ w.asIdeal) :
    Ideal.absNorm w.asIdeal = ℓ := by
  rw [← (hsp w hw).1, Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem main (hR : ResultantLift) : LiftFactorsDivide := by
  intro L _ _ l m _ a δ₀ D A q V A₀ B' ℓ r E' hE K x t δ tg hL hP hT hS j hj
  have hcv := twistValue_mem_coefficientField A
  obtain ⟨hfa, hfb⟩ := dvdWithCofactor_twisted_factor (E := D.E) (S := V.S2) (ℓ := ℓ) (A := A₀) (B' := B') (w := V.Y.w) hcv hj
  rw [← hT] at hfa hfb
  have hℓ : ∀ v ∈ V.S2, (ℓ : 𝓞 L) ∉ v.asIdeal := hL.2.2.2
  have hsp : ∀ w : Pl L, (ℓ : 𝓞 L) ∈ w.asIdeal → UnitarySimilitudeShimura.SplitE D.E₀ w := fun w hw =>
    NormFunctor.CompletelySplitPlaces.splitE_of A.base.1 hL.1 hL.2.1 w hw
  have nl : ∀ w : Pl L, (ℓ : 𝓞 L) ∈ w.asIdeal → ¬ l ∣ ℓ := fun w hw h => by
    have e : l = ℓ := (Nat.prime_dvd_prime_iff_eq (Fact.out) hL.1).1 h
    have h1 : w ∈ UnitaryTraceFormula.ovP L l := by
      show ((l : ℕ) : 𝓞 L) ∈ w.asIdeal
      rw [e]; exact hw
    have h2 : w ∈ V.S2 := Finset.mem_union_left _ (Finset.mem_union_left _ (A.base.2.2.2.2 h1))
    exact hℓ w h2 hw
  obtain ⟨g₁, hg₁, hv₁⟩ := exists_of_mem (gJ_mem_GS (E := D.E) (m := m) (S := V.S2) (ℓ := ℓ) j)
  obtain ⟨g₂, hg₂, -⟩ := exists_of_mem (unitarySatake_mem_coefficientPolynomials (E := D.E) (m := m) (S := V.S2) (ℓ := ℓ) (gen_mem (2 * m)) j)
  have tw : ∀ g : MvPolynomial (IxG m V.S2) (OE D.E), (twE m q V.S2 V.Y.w A.cE (rename Sum.inl g)).map (integersInclusion D.E) =
      heckeOperatorScaling l m q V.S2 V.Y.w D.cv (rename Sum.inl (g.map (integersInclusion D.E))) := fun g => by
    rw [(twEMap_holds L l m q V.S2 V.Y.w D.E A.cE D.cv A.hcE _).1, map_rename]
  have d1 : yP V V.S2 x g₁ ∣ extendHeckePoint V.Y V.S2 x tg := dvd_of_dvdWithCofactor (extendHeckePoint V.Y V.S2 x) tg (rename Sum.inl g₁)
    (by rw [map_rename, hg₁]; exact dvdWithCofactor_trans (dvdWithCofactor_rename (dvS_gJ_mul_res0 j)) hfa)
  have d2 : yP V V.S2 x g₂ ∣ extendHeckePoint V.Y V.S2 x tg := dvd_of_dvdWithCofactor (extendHeckePoint V.Y V.S2 x) tg (rename Sum.inl g₂)
    (by rw [map_rename, hg₂]; exact dvdWithCofactor_trans (dvdWithCofactor_rename (dvdWithCofactor_trans (dvdWithCofactor_satake j) (dvS_gJ_mul_res0 j))) hfa)
  have d1' : twistedSphericalHeckePoint A V x g₁ ∣ extendHeckePoint V.Y V.S2 x tg := dvd_of_dvdWithCofactor (extendHeckePoint V.Y V.S2 x) tg
    (twE m q V.S2 V.Y.w A.cE (rename Sum.inl g₁))
    (by rw [tw, hg₁]; exact dvdWithCofactor_trans (dvdWithCofactor_heckeOperatorScaling hcv (dvdWithCofactor_rename (dvS_gJ_mul_res0 j))) hfb)
  have d2' : twistedSphericalHeckePoint A V x g₂ ∣ extendHeckePoint V.Y V.S2 x tg := dvd_of_dvdWithCofactor (extendHeckePoint V.Y V.S2 x) tg
    (twE m q V.S2 V.Y.w A.cE (rename Sum.inl g₂))
    (by rw [tw, hg₂]; exact dvdWithCofactor_trans (dvdWithCofactor_heckeOperatorScaling hcv (dvdWithCofactor_rename (dvdWithCofactor_trans (dvdWithCofactor_satake j) (dvS_gJ_mul_res0 j)))) hfb)
  have sp1 : ∀ v ∈ g₁.vars, SpV D.E₀ v := fun v hv => hsp _ (hv₁ hv)
  have r2 : ∀ w : Pl L, (ℓ : 𝓞 L) ∈ w.asIdeal → ∀ u : (Trc E' K)ˣ, (u : Trc E' K) = (Ideal.absNorm w.asIdeal : ℕ) →
      Polynomial.resultant (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv (yP V V.S2 x) w true))
        ((UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv (yP V V.S2 x) (cP w) false)).comp
          (Polynomial.C ((u ^ ((m : ℤ) + 2 * j) : (Trc E' K)ˣ) : Trc E' K) * Polynomial.X)) m m ∣ extendHeckePoint V.Y V.S2 x tg := by
    intro w hw u hu
    obtain ⟨g', hg', he⟩ := hR L l m V.S2 D.E E' hE K (yP V V.S2 x) j ℓ w (fun o => (yP_apply_C V _ x o).trans (hP.lin o))
      hw (absNorm_of hL.2.1 hw) (nl w hw) u hu
    rw [← he]
    exact dvd_of_dvdWithCofactor (extendHeckePoint V.Y V.S2 x) tg (rename Sum.inl g')
      (by rw [map_rename, hg']; exact dvdWithCofactor_trans (dvdWithCofactor_rename (dvdWithCofactor_trans (dvdWithCofactor_localHeckeResultant hL.1 j hw) (twistedBlockResultant_right j))) hfa)
  have r3 : ∀ w : Pl L, (ℓ : 𝓞 L) ∈ w.asIdeal → ∀ u : (Trc E' K)ˣ, (u : Trc E' K) = (Ideal.absNorm w.asIdeal : ℕ) →
      Polynomial.resultant (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv (twistedSphericalHeckePoint A V x) w true))
        ((UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv (twistedSphericalHeckePoint A V x) (cP w) false)).comp
          (Polynomial.C ((u ^ ((m : ℤ) + 2 * j) : (Trc E' K)ˣ) : Trc E' K) * Polynomial.X)) m m ∣ extendHeckePoint V.Y V.S2 x tg := by
    intro w hw u hu
    obtain ⟨g', hg', he⟩ := hR L l m V.S2 D.E E' hE K (twistedSphericalHeckePoint A V x) j ℓ w (fun o => (zS_apply_C A V x o).trans (hP.lin o))
      hw (absNorm_of hL.2.1 hw) (nl w hw) u hu
    rw [← he]
    exact dvd_of_dvdWithCofactor (extendHeckePoint V.Y V.S2 x) tg (twE m q V.S2 V.Y.w A.cE (rename Sum.inl g'))
      (by rw [tw, hg']; exact dvdWithCofactor_trans (dvdWithCofactor_heckeOperatorScaling hcv (dvdWithCofactor_rename (dvdWithCofactor_trans (dvdWithCofactor_localHeckeResultant hL.1 j hw) (twistedBlockResultant_right j)))) hfb)
  have hS1 := s1_sub V
  refine ⟨⟨⟨rename (sphericalIndexInclusion hS1 m) g₁, ?_, ?_, ?_⟩, ⟨rename (sphericalIndexInclusion hS1 m) g₂, ?_, ?_⟩, ?_⟩,
    ⟨⟨g₁, hg₁, sp1, d1⟩, ⟨g₂, hg₂, d2⟩, r2⟩, ⟨⟨g₁, hg₁, sp1, d1'⟩, ⟨g₂, hg₂, d2'⟩, r3⟩⟩
  · rw [map_rename, hg₁, rename_gJ hS1 (E := D.E) hL.1 hℓ j]
  · intro v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hv)
    exact hsp _ (hv₁ hz)
  · rw [yP_rename]; exact d1
  · rw [map_rename, hg₂, rename_satU_gen hS1 (E := D.E) hL.1 hℓ j]
  · rw [yP_rename]; exact d2
  · intro w hw u hu
    have hw2 : w ∉ V.S2 := fun h => hℓ w h hw
    have hc2 : cP w ∉ V.S2 := fun h => hℓ _ h ((UnitarySimilitudeShimura.E.nat_mem_cPl _ _).2 hw)
    rw [xv_yP_eq_of_not_mem V x hw2 true, xv_yP_eq_of_not_mem V x hc2 false]
    exact r2 w hw u hu

end WeightedShifting.FactorDivisibilityOfResultantLift
end
end
section
namespace WeightedShifting
theorem liftFactorsDivide_holds : LiftFactorsDivide := FactorDivisibilityOfResultantLift.main resultantLift_holds
end WeightedShifting
end
