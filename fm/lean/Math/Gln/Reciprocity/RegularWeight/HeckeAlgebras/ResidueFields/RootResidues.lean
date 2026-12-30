import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GeneralLinearStatements
section

open ChangeOfWeight Filter NumberField IsLocalRing
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace T
def HeckeValuesResidueFinite : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] [IsCMField L] (J₀ : LvJ L Rank.r), ∃ f > 0,
  ∀ (E : Cf l) (q : ℕ) (U : Ultrafilter ℕ) [IsDiscreteValuationRing (OE E)] (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r))
    (X : GLmLevelInput l E L Λ 𝒬) (S : Finset (Pl L)) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool), 0 < Rank.r → X.Ok J₀ → GeneralLinearGlobalData 𝒬 J₀ ix →
    IsHyperspecialOutsideLevel l J₀ S → (∀ n i, Λ.w n i ∉ S ∧ cP (Λ.w n i) ∉ S ∧ ∀ j, cP (Λ.w n i) ≠ Λ.w n j) →
    (∀ n, Λ.κ n = 0 ∨ (l : OE E) ^ n ∈ X.I ^ Λ.κ n) →
    (∀ i k a, X.IsElementarySymmetricValue i k a → ‖a ^ l ^ f - a‖ < 1) ∧
    ∀ i k (j : ∀ n, 𝒬.I n), 0 < k → (∀ n, ix n (j n) = (cP (Λ.w n i), k, true)) → ‖X.vT j ^ l ^ f - X.vT j‖ < 1
end T
namespace EsymmFrobeniusIterate
section
variable {K : Type} [Field K] (φ : K →+* K)

theorem map_esymm_fin₂ {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') {m : ℕ} (x : Fin m → R) (k : ℕ) :
    g (NormFunctor.elementarySymmetricValue x k) = NormFunctor.elementarySymmetricValue (fun a => g (x a)) k := by
  unfold NormFunctor.elementarySymmetricValue; rw [map_sum]; exact Finset.sum_congr rfl fun s _ => map_prod _ _ _

theorem esymm_fin_zero {R : Type} [CommRing R] {m : ℕ} (x : Fin m → R) : NormFunctor.elementarySymmetricValue x 0 = 1 := by
  simp [NormFunctor.elementarySymmetricValue]

theorem esymm_fin_eq_zero_of_lt {R : Type} [CommRing R] {m : ℕ} (x : Fin m → R) (k : ℕ) (hk : m < k) : NormFunctor.elementarySymmetricValue x k = 0 := by
  unfold NormFunctor.elementarySymmetricValue
  rw [Finset.powersetCard_eq_empty.2 (by simpa using hk), Finset.sum_empty]

theorem root_to_root {m : ℕ} (x : Fin m → K) (h : ∀ k, φ (NormFunctor.elementarySymmetricValue x k) = NormFunctor.elementarySymmetricValue x k) (a : Fin m) :
    ∃ b, φ (x a) = x b := by
  set s : Multiset K := Finset.univ.val.map x with hs
  set P : Polynomial K := (s.map fun t => Polynomial.X - Polynomial.C t).prod with hP
  have hcard : Multiset.card s = m := by simp [hs]
  have hes : ∀ j, s.esymm j = NormFunctor.elementarySymmetricValue x j := fun j => by rw [hs, Finset.esymm_map_val]; rfl
  have hmap : P.map φ = P := by
    ext k
    rw [Polynomial.coeff_map]
    by_cases hk : k ≤ m
    · rw [hP, Multiset.prod_X_sub_C_coeff s (by omega), hcard, map_mul, map_pow, map_neg, map_one, hes, h]
    · have hdeg : P.natDegree = m := by rw [hP, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, hcard]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have hev : ∀ y, P.eval y = ∏ b, (y - x b) := fun y => by
    rw [hP, Polynomial.eval_multiset_prod, Multiset.map_map, hs, Multiset.map_map, Finset.prod_eq_multiset_prod]
    simp [Function.comp_def]
  have h0 : P.eval (x a) = 0 := by rw [hev]; exact Finset.prod_eq_zero (Finset.mem_univ a) (sub_self _)
  have h1 : P.eval (φ (x a)) = 0 := by
    rw [← hmap, Polynomial.eval_map, Polynomial.eval₂_at_apply, h0, map_zero]
  rw [hev, Finset.prod_eq_zero_iff] at h1
  obtain ⟨b, _, hb⟩ := h1
  exact ⟨b, sub_eq_zero.1 hb⟩

theorem iter_fix {m : ℕ} (x : Fin m → K) (h : ∀ k, φ (NormFunctor.elementarySymmetricValue x k) = NormFunctor.elementarySymmetricValue x k) (a : Fin m) :
    φ^[m.factorial] (x a) = x a := by
  let g : Set.range x → Set.range x := fun y => ⟨φ y.1, by
    obtain ⟨c, hc⟩ := y.2
    obtain ⟨b, hb⟩ := root_to_root φ x h c
    exact ⟨b, by rw [← hb, hc]⟩⟩
  have gv : ∀ y, (g y).1 = φ y.1 := fun _ => rfl
  have ginj : Function.Injective g := fun y y' e => Subtype.ext (φ.injective (by rw [← gv, ← gv, e]))
  have gbij : Function.Bijective g := Finite.injective_iff_bijective.1 ginj
  let σ : Equiv.Perm (Set.range x) := Equiv.ofBijective g gbij
  have hit : ∀ n y, ((σ ^ n) y).1 = φ^[n] y.1 := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ← ih]; rfl
  have hc : Nat.card (Set.range x) ≤ m := by
    have := Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := x))
    simpa using this
  obtain ⟨c, hcm⟩ := Nat.factorial_dvd_factorial hc
  have h1 : σ ^ m.factorial = 1 := by
    rw [hcm, pow_mul, ← Nat.card_perm, pow_card_eq_one', one_pow]
  have := hit m.factorial ⟨x a, a, rfl⟩
  rw [h1] at this
  exact this.symm
end

section
variable (l : ℕ) [Fact l.Prime]

theorem norm_lt_iff (y : Ol l) : residue (Ol l) y = 0 ↔ ‖(y : Ql l)‖ < 1 := by
  have e := (Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation (Ql l) NNReal)).lt_iff_lt
    (x := (y : Ql l)) (y := 1)
  rw [map_one, map_one] at e
  rw [residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  change _ ↔ ‖(y : Ql l)‖ < 1
  rw [← e, ← PadicAlgCl.valuation_coe]
  exact NNReal.coe_lt_one.symm

theorem res_l : ((l : ℕ) : ResidueField (Ol l)) = 0 := by
  rw [← map_natCast (residue (Ol l)), norm_lt_iff, Subring.coe_natCast, ← PadicAlgCl.valuation_coe,
    PadicAlgCl.valuation_p]
  have : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  push_cast
  rw [one_div]
  exact inv_lt_one_of_one_lt₀ this

instance charRes : CharP (ResidueField (Ol l)) l := (CharP.charP_iff_prime_eq_zero Fact.out).2 (res_l l)

theorem norm_le_of_mem {a : Ql l} (h : a ∈ Ol l) : ‖a‖ ≤ 1 := by
  rw [← PadicAlgCl.valuation_coe]; exact_mod_cast (Valuation.mem_valuationSubring_iff _ _).1 h

theorem mem_of_norm {a : Ql l} (h : ‖a‖ ≤ 1) : a ∈ Ol l := by
  rw [← PadicAlgCl.valuation_coe] at h
  exact (Valuation.mem_valuationSubring_iff _ _).2 (by exact_mod_cast h)

theorem unit_norm (E : Cf l) (u : (OE E)ˣ) : ‖((u : OE E) : Ql l)‖ = 1 := by
  have hm : ∀ w : OE E, (w : Ql l) ∈ Ol l := fun w => (Subring.mem_inf.1 w.2).2
  have h1 := norm_le_of_mem l (hm u)
  have h2 := norm_le_of_mem l (hm ↑u⁻¹)
  have h3 : ((u : OE E) : Ql l) * ((↑u⁻¹ : OE E) : Ql l) = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
  have h4 := congrArg norm h3
  rw [norm_mul, norm_one] at h4
  nlinarith [norm_nonneg ((u : OE E) : Ql l), norm_nonneg ((↑u⁻¹ : OE E) : Ql l)]

theorem frob_iter (f : ℕ) (N : ℕ) (z : ResidueField (Ol l)) :
    (iterateFrobenius (ResidueField (Ol l)) l f)^[N] z = z ^ (l ^ f) ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Function.iterate_succ_apply', ih, iterateFrobenius_def, ← pow_mul, pow_succ]

theorem key (f m : ℕ) (x : Fin m → Ql l) (hx : ∀ a, ‖x a‖ = 1)
    (he : ∀ k, 0 < k → k ≤ m → ‖NormFunctor.elementarySymmetricValue x k ^ l ^ f - NormFunctor.elementarySymmetricValue x k‖ < 1) (a : Fin m) :
    ‖x a ^ (l ^ (f * m.factorial) - 1) - 1‖ < 1 := by
  let x' : Fin m → Ol l := fun a => ⟨x a, mem_of_norm l (hx a).le⟩
  let y : Fin m → ResidueField (Ol l) := fun a => residue (Ol l) (x' a)
  have hco : ∀ k, (((NormFunctor.elementarySymmetricValue x' k : Ol l)) : Ql l) = NormFunctor.elementarySymmetricValue x k := fun k => map_esymm_fin₂ (Ol l).subtype x' k
  have hfix : ∀ k, iterateFrobenius (ResidueField (Ol l)) l f (NormFunctor.elementarySymmetricValue y k) = NormFunctor.elementarySymmetricValue y k := by
    intro k
    rw [iterateFrobenius_def]
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, esymm_fin_zero, one_pow]
    by_cases hkm : k ≤ m
    · rw [← map_esymm_fin₂ (residue (Ol l)) x' k, ← map_pow, ← sub_eq_zero, ← map_sub, norm_lt_iff]
      show ‖(Ol l).subtype (NormFunctor.elementarySymmetricValue x' k ^ l ^ f - NormFunctor.elementarySymmetricValue x' k)‖ < 1
      rw [map_sub, map_pow]
      change ‖(((NormFunctor.elementarySymmetricValue x' k : Ol l)) : Ql l) ^ l ^ f - (((NormFunctor.elementarySymmetricValue x' k : Ol l)) : Ql l)‖ < 1
      rw [hco]
      exact he k hpos hkm
    · rw [esymm_fin_eq_zero_of_lt y k (by omega), zero_pow (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)]
  have hit := iter_fix (iterateFrobenius (ResidueField (Ol l)) l f) y hfix a
  rw [frob_iter, ← pow_mul] at hit
  have hne : y a ≠ 0 := by
    intro h0
    have := (norm_lt_iff l (x' a)).1 h0
    change ‖x a‖ < 1 at this
    rw [hx a] at this
    exact lt_irrefl _ this
  have hpos : 1 ≤ l ^ (f * m.factorial) := Nat.one_le_pow _ _ (Fact.out : l.Prime).pos
  have h1 : y a ^ (l ^ (f * m.factorial) - 1) = 1 := by
    have e : y a ^ (l ^ (f * m.factorial) - 1) * y a = 1 * y a := by
      rw [← pow_succ, Nat.sub_add_cancel hpos, one_mul, hit]
    exact mul_right_cancel₀ hne e
  have h2 : residue (Ol l) (x' a ^ (l ^ (f * m.factorial) - 1) - 1) = 0 := by
    rw [map_sub, map_pow, map_one]
    exact sub_eq_zero.2 h1
  have h3 := (norm_lt_iff l _).1 h2
  rwa [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, OneMemClass.coe_one] at h3
end
end EsymmFrobeniusIterate

open EsymmFrobeniusIterate in
theorem residueField_of_heckeValues_residue : T.HeckeValuesResidueFinite → T.ResFld := by
  intro hC _ l _ L _ _ J₀
  obtain ⟨f, hf, hC'⟩ := hC l L J₀
  refine ⟨l ^ (f * Rank.r.factorial) - 1, ?_, ?_⟩
  · have : 1 < l ^ (f * Rank.r.factorial) :=
      Nat.one_lt_pow (Nat.mul_ne_zero (by omega) (Nat.factorial_ne_zero _)) (Fact.out : l.Prime).one_lt
    omega
  intro r₀ _ E q U _ Λ 𝒬 X S ix τ τc hr hok hgl hgood hw hk hZ z
  obtain ⟨h1, h2⟩ := hC' E q U Λ 𝒬 X S ix hr hok hgl hgood hw hk
  constructor
  · have := key l f Rank.r (fun a => ((τ (z.1, a) : OE E) : Ql l)) (fun a => unit_norm l E _)
      (fun k _ _ => h1 z.1 k _ (hZ.rt z.1 k)) z.2
    simpa using this
  · have := key l f Rank.r (fun a => ((τc (z.1, a) : OE E) : Ql l)) (fun a => unit_norm l E _)
      (fun k hk0 hkr => by
        have ex : ∀ n, ∃ i', ix n i' = (cP (Λ.w n z.1), k, true) := fun n =>
          hZ.all n _ k true (hw n z.1).2.1
            (by rw [show cP (cP (Λ.w n z.1)) = Λ.w n z.1 from AutomorphyLiftingStatement.cPl_cPl _]; exact fun e => (hw n z.1).2.2 z.1 e.symm) (fun a => (hw n z.1).2.2 a) hkr
        choose j hj using ex
        rw [← hZ.rc z.1 k j hk0 hj]
        exact h2 z.1 k j hk0 hj) z.2
    simpa using this
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)}
def RootHeckeOperators (X : GLmLevelInput l E L Λ 𝒬) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool)
    (x : ∀ n, MvPolynomial (IxG X.Lc.V Rank.r) (𝒬.WeylInvariantLevelRing X.I n)) : Prop :=
  (∃ (i : Fin q) (k : ℕ) (y : ∀ n, 𝒬.WeylInvariantLevelRing X.I n), (∀ n, 𝒬.IsElementarySymmetricInvariant X.I n i k (y n)) ∧ x = fun n => MvPolynomial.C (y n)) ∨
  ∃ (i : Fin q) (k : ℕ) (j : ∀ n, 𝒬.I n), 0 < k ∧ (∀ n, ix n (j n) = (cP (Λ.w n i), k, true)) ∧
    x = fun n => MvPolynomial.C (𝒬.tW X.I n (MvPolynomial.X (j n)))
abbrev GLmLevelInput.tT (X : GLmLevelInput l E L Λ 𝒬) (M₀ : ProfiniteCoefficientModule (OE E) X.PG.Δ) : ComplexTower₂ fun n => MvPolynomial (IxG X.Lc.V Rank.r) (𝒬.WeylInvariantLevelRing X.I n) :=
  (X.Pk.𝒟.cy (Y := GLLines L Rank.r) X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M₀).cone (X.Pk.𝒟.th (.inl ()) (X.ϖ ^ X.h * X.u₀))
end
namespace T
def AllR (Φ : ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
    [IsDiscreteValuationRing (OE E)] (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)), GLmLevelInput l E L Λ 𝒬 →
    (∀ n, 𝒬.I n → Pl L × ℕ × Bool) → Prop) : Prop :=
  ∀ [Rank] (l : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] [IsCMField L] (J₀ : LvJ L Rank.r) (E : Cf l) (q : ℕ)
    (U : Ultrafilter ℕ) [IsDiscreteValuationRing (OE E)] (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r))
    (X : GLmLevelInput l E L Λ 𝒬) (S : Finset (Pl L)) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool), 0 < Rank.r → X.Ok J₀ → GeneralLinearGlobalData 𝒬 J₀ ix →
    IsHyperspecialOutsideLevel l J₀ S → (∀ n i, Λ.w n i ∉ S ∧ cP (Λ.w n i) ∉ S ∧ ∀ j, cP (Λ.w n i) ≠ Λ.w n j) →
    (∀ n, Λ.κ n = 0 ∨ (l : OE E) ^ n ∈ X.I ^ Λ.κ n) → Φ l E L q U Λ 𝒬 X ix
def PointTowerBoundedNilpotent : Prop := AllR fun l _ E L _ _ q U _ Λ 𝒬 X ix => ∀ (C : ℕ) (η₀ : X.Lc.dbl.Emb → Fin Rank.r → ℤ)
  (𝔟 : MonoidActionMatrices (PowerSeries (OE E)) X.PG.Δ (X.Lc.dbl.MonomialExponent Rank.r) (PowerSeries.C X.ϖ) LocalDataAtPrime.deg C) (M₀ : ProfiniteCoefficientModule (OE E) X.PG.Δ),
  LocalDataAtPrime.Pts X.β η₀ 𝔟 → IsMono 𝔟 PowerSeries.constantCoeff Set.univ M₀ →
  (X.tT M₀).Bdd U ∧ ∀ x ∈ maximalIdeal (OE E), (X.tT M₀).Nil U (X.Pk.𝒟.al _ x)
def HeckeResiduallyFiniteField : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] [IsCMField L] (J₀ : LvJ L Rank.r), ∃ f > 0,
  ∀ (E : Cf l) (q : ℕ) (U : Ultrafilter ℕ) [IsDiscreteValuationRing (OE E)] (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r))
    (X : GLmLevelInput l E L Λ 𝒬) (S : Finset (Pl L)) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool), 0 < Rank.r → X.Ok J₀ → GeneralLinearGlobalData 𝒬 J₀ ix →
    IsHyperspecialOutsideLevel l J₀ S → (∀ n i, Λ.w n i ∉ S ∧ cP (Λ.w n i) ∉ S ∧ ∀ j, cP (Λ.w n i) ≠ Λ.w n j) →
    (∀ n, Λ.κ n = 0 ∨ (l : OE E) ^ n ∈ X.I ^ Λ.κ n) → ∀ (C : ℕ) (η₀ : X.Lc.dbl.Emb → Fin Rank.r → ℤ)
    (𝔟 : MonoidActionMatrices (PowerSeries (OE E)) X.PG.Δ (X.Lc.dbl.MonomialExponent Rank.r) (PowerSeries.C X.ϖ) LocalDataAtPrime.deg C) (M₀ : ProfiniteCoefficientModule (OE E) X.PG.Δ),
    LocalDataAtPrime.Pts X.β η₀ 𝔟 → IsMono 𝔟 PowerSeries.constantCoeff Set.univ M₀ → ∀ x, RootHeckeOperators X ix x →
    ∀ i, ∃ e : ℕ, ∀ᶠ n in (U : Filter ℕ), ∀ j (v : ComplexCohomology ((X.tT M₀).X n i) j), ((x ^ l ^ f - x) n) ^ e • v = 0
end T
end Classicality
end
end
section

open ChangeOfWeight Filter IsLocalRing
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UniformizerPowerCancellation

section dvr
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}

theorem maximalIdeal_pow_eq_span_uniformiser (hϖ : Irreducible ϖ) (n : ℕ) : maximalIdeal O ^ n = Ideal.span {ϖ ^ n} := by
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.span_singleton_pow]

theorem div_arith (c d i : ℕ) (hc : 0 < c) : i / c ≤ d + (i - d) / c := by
  rcases le_total i d with h | h
  · exact (Nat.div_le_self i c).trans (h.trans (Nat.le_add_right _ _))
  · have h1 : i = (i - d) + d := by omega
    have h2 : d ≤ d * c := Nat.le_mul_of_pos_right d hc
    calc i / c = ((i - d) + d) / c := congrArg (· / c) h1
      _ ≤ ((i - d) + d * c) / c := Nat.div_le_div_right (by omega)
      _ = (i - d) / c + d := Nat.add_mul_div_right _ _ hc
      _ = d + (i - d) / c := Nat.add_comm _ _

variable {Δ Mo : Type} [Monoid Δ] {M : ProfiniteCoefficientModule O Δ} {deg : Mo → ℕ} {c : ℕ}
  {e : M.X ≃ₗ[O] (↥(Set.univ : Set Mo) → O)}

theorem smul_mem_filtration_of_mem_pow (hF : ∀ i μ, μ ∈ M.F i ↔ ∀ j : (Set.univ : Set Mo), e μ j ∈ maximalIdeal O ^ ((i - deg j) / c))
    {k i : ℕ} (hk : i / c ≤ k) {x : O} (hx : x ∈ maximalIdeal O ^ k) (v : M.X) : x • v ∈ M.F i := by
  rw [hF]
  intro j
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right ((Nat.div_le_div_right (Nat.sub_le _ _)).trans hk) hx)

omit [IsDiscreteValuationRing O] in
theorem smul_inj (e : M.X ≃ₗ[O] (↥(Set.univ : Set Mo) → O)) (hϖ : ϖ ≠ 0) (v : M.X) (h : ϖ • v = 0) : v = 0 := by
  apply e.injective
  rw [map_zero]
  funext j
  have := congrFun (congrArg e h) j
  rw [map_smul, map_zero, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  exact (mul_eq_zero.1 this).resolve_left hϖ

theorem cancel_pow (hF : ∀ i μ, μ ∈ M.F i ↔ ∀ j : (Set.univ : Set Mo), e μ j ∈ maximalIdeal O ^ ((i - deg j) / c))
    (hϖ : Irreducible ϖ) (hc : 0 < c) {k i : ℕ} (v : M.X) (h : ϖ ^ k • v ∈ M.F (i + c * k)) : v ∈ M.F i := by
  rw [hF] at h ⊢
  intro j
  have hj := h j
  rw [map_smul, Pi.smul_apply, smul_eq_mul, maximalIdeal_pow_eq_span_uniformiser hϖ, Ideal.mem_span_singleton] at hj
  rw [maximalIdeal_pow_eq_span_uniformiser hϖ, Ideal.mem_span_singleton]
  rcases le_total (deg j) i with hd | hd
  · have hq : (i + c * k - deg j) / c = (i - deg j) / c + k := by
      rw [show i + c * k - deg j = (i - deg j) + k * c by rw [Nat.mul_comm k c]; omega]
      exact Nat.add_mul_div_right _ _ hc
    rw [hq, pow_add, mul_comm (ϖ ^ ((i - deg j) / c))] at hj
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ hϖ.ne_zero)).1 hj
  · rw [show i - deg j = 0 by omega, Nat.zero_div, pow_zero]
    exact one_dvd _

theorem act_div (hF : ∀ i μ, μ ∈ M.F i ↔ ∀ j : (Set.univ : Set Mo), e μ j ∈ maximalIdeal O ^ ((i - deg j) / c))
    (hϖ : Irreducible ϖ) (hc : 0 < c) (a' : Δ → Mo → Mo → O)
    (hact : ∀ δ μ (j : (Set.univ : Set Mo)) (r : ℕ) (T : Finset (Set.univ : Set Mo)),
      (∀ l : (Set.univ : Set Mo), deg l ≤ deg j + c * r → l ∈ T) → ϖ ^ r ∣ e (M.act δ μ) j - ∑ l ∈ T, a' δ j l * e μ l)
    (hfin : ∀ d, {j | deg j ≤ d}.Finite) (δ₀ : Δ) (hdiag : ∀ j l, j ≠ l → a' δ₀ j l = 0)
    (hdiv : ∀ j, ϖ ^ deg j ∣ a' δ₀ j j) (i : ℕ) (μ : M.X) (hμ : μ ∈ M.F i) : ∃ w, M.act δ₀ μ = ϖ ^ (i / c) • w := by
  have key : ∀ j : (Set.univ : Set Mo), ϖ ^ (i / c) ∣ e (M.act δ₀ μ) j := by
    intro j
    let T : Finset (Set.univ : Set Mo) :=
      ((hfin (deg j + c * (i / c))).preimage Subtype.val_injective.injOn).toFinset
    have hT : ∀ l : (Set.univ : Set Mo), deg l ≤ deg j + c * (i / c) → l ∈ T := fun l hl => by simp [T, hl]
    have h1 := hact δ₀ μ j (i / c) T hT
    have hjT : j ∈ T := hT j (Nat.le_add_right _ _)
    rw [Finset.sum_eq_single_of_mem j hjT (fun l _ hl => by
      rw [hdiag _ _ (fun h => hl (Subtype.ext h.symm)), zero_mul])] at h1
    have h2 : ϖ ^ (i / c) ∣ a' δ₀ j j * e μ j := by
      have hm := (hF i μ).1 hμ j
      rw [maximalIdeal_pow_eq_span_uniformiser hϖ, Ideal.mem_span_singleton] at hm
      exact (pow_dvd_pow ϖ (div_arith c (deg j) i hc)).trans (pow_add ϖ _ _ ▸ mul_dvd_mul (hdiv j) hm)
    simpa using dvd_add h1 h2
  choose w hw using key
  refine ⟨e.symm w, e.injective ?_⟩
  rw [map_smul, LinearEquiv.apply_symm_apply]
  funext j
  rw [Pi.smul_apply, smul_eq_mul]
  exact hw j

end dvr
end UniformizerPowerCancellation
end Classicality
end
end
