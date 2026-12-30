import Gln.GaussianModel.MaassForms.TwoLegs.Theta.Coordinates
import Gln.GaussianModel.MaassForms.TwoLegs.Theta.Instability
import Gln.GaussianModel.MaassForms.TwoLegs.Ideles.Main
import Gln.GaussianModel.MaassForms.TwoLegs.Ideles.SplittingFields
import Gln.GaussianModel.MaassForms.TwoLegs.Covers.LargeCovers
import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.AllNumberFields
import Gln.GaussianModel.MaassForms.Line.Frames.ExactReduction

noncomputable section
namespace Maass.Legs
open GaussianFoundations GaussianFoundations.Galois Filter Topology Line Adelic NumberField
open GaussianFoundations.Integers (Cover)
open GaussianFoundations.Motives (Qbar)

variable {ℓ : ℕ} [Fact ℓ.Prime] {τ : Scale} {F E : Type} [Field F] [NumberField F] [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E]
  {L : Lin} [World L] {𝒱 : Ultrafilter ℕ} (W : AllFields τ L)

theorem factors {D : PrimeDivisors L Nat.Primes} (e : ∀ p, D.div p = W.splitting.div p) (i : F →+* Qbar) : Factors D fun 𝔭 => (W.wide i).div (some 𝔭) := by
  refine ⟨fun _ => Wide.div_nonneg _ _, fun _ => (Wide.divisorDegree_div ..).trans (W.unit_wide i), fun h => Wide.div_inf _ (by simpa), ?_⟩
  filter_upwards [Subtype.val_injective.tendsto_cofinite (Nat.cofinite_eq_atTop ▸ eventually_gt_atTop (discr F).natAbs)] with p (l : _ < p.1)
  have mem (𝔭 : Ideles.Place F) : some 𝔭 ∈ Adic.placesAbove₂ (Rat.castHom F) (some (GaussianFoundations.Theta.ratPrimes p).1) ↔ (p.1 : 𝓞 F) ∈ 𝔭.asIdeal := by
    simp [Motives.Fields.NumberFieldEmbedding.under_rat]
  rw [sub_eq_zero.2 ?_, abs_zero, map_zero]
  rw [e, W.splitting_div, ← W.part_rat (i.comp (Rat.castHom F)), ← W.sum_part,
    ← Finset.sum_preimage some _ (Option.some_injective _).injOn _ fun v => by cases v <;> simp]
  refine .trans (Finset.sum_congr rfl fun 𝔭 m => ?_) (finsum_cond_eq_sum_of_cond_iff _ fun _ => (Finset.mem_preimage.trans (mem _)).symm).symm
  replace m := (mem 𝔭).1 (Finset.mem_preimage.1 m)
  have prime := Nat.prime_iff_prime_int.1 p.2
  have := (not_dvd_discr_iff_forall_mem F (𝓞 F) prime).1 (fun d => l.not_ge (Int.natAbs_le_of_dvd_ne_zero d (discr_ne_zero F))) 𝔭.asIdeal 𝔭.isPrime (by simpa)
  have : 𝔭.asIdeal.LiesOver (.span {(p.1 : ℤ)}) := (Ideal.liesOver_span_iff 𝔭.isPrime.ne_top prime).2 (by simpa)
  simp [AllFields.part, Motives.Fields.NumberFieldEmbedding.weight, Ideal.ramificationIdx_eq_one, Ideles.pnorm, ← Ideal.pow_inertiaDeg p.1, Real.logb_pow,
    Real.logb_self_eq_one (Nat.one_lt_cast.2 p.2.one_lt)]

attribute [local instance] Adic.Completion.tensor Adic.Completion.complete Adic.Completion.rich

variable [ExactLines] (𝒞 : Adic.Completion W.rat (FieldUltraproduct.ultra 𝒱 fun _ => L) E) {Q : Quadratic ℓ E} {C : Curve 𝒞.k (Shift ℓ) (Plane ℓ)}

theorem exists_classicalToAdelicEigenforms (im : Q.tr ^ 2 < 4 * Q.nm) (line : IsLine Q 𝒞.adic (·.1) C) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (i : F →+* Qbar) (D : AutomorphicFormDictionary Q F), Bridge (FieldUltraproduct.ultra 𝒱 _) 𝒞.hat (W.wide i).toMatrices D.z C := by
  obtain ⟨F, _, _, ⟨D⟩⟩ := AutomorphicFormDictionary.exists_field im
  have i : F →+* Qbar := (IsAlgClosed.lift (R := ℚ) (S := F) (M := Qbar)).toRingHom
  obtain ⟨z, r, b⟩ := exists_bridge 𝒞 Q (W.wide i) (W.extends_rat i _) D.finrank ⟨_, D.root⟩
  exact ⟨F, _, ‹_›, i, ⟨z, r, D.finrank, im⟩, b C line⟩

variable [Unstable] (le : (𝒱 : Filter ℕ) ≤ atTop) (pat : HasPatterns L)
include le pat

theorem unstable (im : Q.tr ^ 2 < 4 * Q.nm) (gen : Generates Q) (line : IsLine Q 𝒞.adic (·.1) C) {K : SubField 𝒞.k}
    (mem : ∀ Y : L.Sub Unit, Neutral Y → K (𝒞.emb Y)) : Modular.Unstable C K :=
  let ⟨_, _, _, _, D, b⟩ := exists_classicalToAdelicEigenforms W 𝒞 im line
  Theta.unstable D gen le b 𝒞.hat_const pat mem

variable [Boxes] [HasFlows] [Squares] [Frozen] [TwoLines] [Reciprocity] [Sheaves L] [Places L] [Integers.Large L] {Θ : Integers.Theta L}
  (primes : ∀ p, Θ.primes.div p = W.splitting.div p)
include primes

theorem eventually_reciprocity (im : Q.tr ^ 2 < 4 * Q.nm) (line : IsLine Q 𝒞.adic (·.1) C) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (D : AutomorphicFormDictionary Q F), ∀ᶠ N in covers Θ, ∃ A : Artin F N.2 ℓ, HasReciprocity 𝒞.emb C N.2 (D.rel A) := by
  obtain ⟨F, _, _, i, D, b⟩ := exists_classicalToAdelicEigenforms W 𝒞 im line
  obtain ⟨c, p, h⟩ := Unstable.out (W.wide i) D.finrank pat
  obtain ⟨P, balanced, big⟩ := h (c ^ 2 / 2) (by positivity) {D.real.toContinuousLinearMap} isCompact_singleton (by simpa using D.real.bijective)
  let S : Theta.Setting Q (W.wide i) 𝒞.hat 𝒞.emb C := ⟨D, le, b, fun _ _ => 𝒞.hat_const, P, _, balanced⟩
  have lt : S.δ < c ^ 2 := half_lt_self (by positivity)
  exact ⟨F, _, ‹_›, D, (S.eventually_rational line p.le (big D.real rfl) lt (factors W primes i)).mono fun _ => .imp fun A h =>
    S.hasReciprocity line p.le (big D.real rfl) lt h (D.mem_rel A)⟩

theorem exists_reciprocity [ConstantOrbits] {I : Type} [Countable I] (Q : I → Quadratic ℓ E) (C : I → Curve 𝒞.k (Shift ℓ) (Plane ℓ))
    (im : ∀ i, (Q i).tr ^ 2 < 4 * (Q i).nm) (line : ∀ i, IsLine (Q i) 𝒞.adic (·.1) (C i)) :
    ∃ (Z : Flow) (N : Cover Θ Z) (χ : Cyclotomic ℓ Z) (R : ∀ i, Subgroup (Z × (Q i).ideles)), (∀ i, IsAction (Q i) χ (IsFrobenius N) (R i)) ∧
      (∀ i, HasReciprocity 𝒞.emb (C i) N (R i)) ∧ ((∀ p : Away ℓ, ∃ i, SplitsAt (Q i) p) → ⨆ i, (R i).map (.fst _ _) = ⊤) := by
  choose F _ _ D h using fun i => eventually_reciprocity W 𝒞 le pat primes (im i) (line i)
  obtain ⟨⟨Z, N⟩, h⟩ := (eventually_countable_forall.2 h).exists
  choose A h using h
  obtain ⟨χ, a⟩ := exists_cyclotomic ℓ E N
  exact ⟨Z, N, χ, _, fun i => a _ _ (D i) (A i), h, iSup_group D A⟩

end Maass.Legs
