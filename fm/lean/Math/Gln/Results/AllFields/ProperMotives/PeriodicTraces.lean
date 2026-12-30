import Gln.Results.AllFields.ProperMotives.EulerCharacteristicTraces
import Gln.Results.AllFields.ProperMotives.Statement
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.LFunctionMain
import Gln.Results.Clauses.Motives.Projectors.Assembly
import Gln.Results.Clauses.Motives.Projectors.SpreadingFiniteness
import Gln.Results.Clauses.Motives.Projectors.SpreadingCorrespondence
import Gln.Results.Clauses.Motives.Correspondences.WeightsSeparateDegrees

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Filter Polynomial ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Complete

open Projector (Cohomology galois pullBack IsFrobenius)

namespace Rational

variable {k : CharactersWithLocalConditions.Fld} [NumberField k]

def IsRational (χ : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℕ → Gal(CharactersWithLocalConditions.Qb/k) → ℚ_[ℓ]) (v : HeightOneSpectrum (𝓞 k)) : Prop :=
  ∀ g, IsFrobenius v g → ∀ r : ℕ, ∃ t : ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 k) ∉ v.asIdeal → ∀ᶠ n in atTop, χ ℓ n (g⁻¹ ^ r) = t

open Projector in
theorem variety (B : Pair k) {d : ℕ} (h : IsVariety d B.f) : ∀ᶠ v in cofinite, IsRational (fun ℓ _ => Proper.euler (B.space ℓ)) v := by
  obtain ⟨c, hc⟩ := (st_count k B.X B.f d h).2.1 (Over.homMk B.e B.comm)
  filter_upwards [(eventually_all_finset (Finset.range (2 * d + 1))).2 fun i _ => eventually_trace st_finite st_model st_count st_separate h c i] with v hv g frob r
  choose! t ht using fun i mem => hv i mem g frob r
  refine ⟨∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * t i, fun ℓ _ away => (eventually_ge_atTop (2 * d + 1)).mono fun n le => ?_⟩
  refine (euler_eq B.proper (Over.homMk B.e B.comm) (fun i lt => ((EtaleCohomologyTheory.weilCoh ℓ).fin _ d (UnitarySimilitudeShimura.ShimuraTowerCohomology.smoothProjective_baseChange _ h.sp)).2 i lt) le r g⁻¹).symm.trans ?_
  push_cast
  exact Finset.sum_congr rfl fun i mem => by rw [← hc, ht i mem ℓ away]

theorem virtual (L : List ({B : Pair k // ∃ d, IsVariety d B.f} × ℤ)) :
    ∀ᶠ v in cofinite, IsRational (fun ℓ _ n g => (L.map fun t => (t.2 : ℚ_[ℓ]) * Proper.euler (t.1.1.space ℓ) n g).sum) v := by
  induction L with
  | nil => exact .of_forall fun v g _ r => ⟨0, fun ℓ _ _ => .of_forall fun n => Rat.cast_zero.symm⟩
  | cons t L ih =>
    obtain ⟨d, hd⟩ := t.1.2
    filter_upwards [ih, variety t.1.1 hd] with v h h' g frob r
    obtain ⟨a, ha⟩ := h g frob r
    obtain ⟨b, hb⟩ := h' g frob r
    refine ⟨t.2 * b + a, fun ℓ _ away => ((ha ℓ away).and (hb ℓ away)).mono fun n e => ?_⟩
    rw [Rat.cast_add, Rat.cast_mul, Rat.cast_intCast, ← e.1, ← e.2]
    exact List.sum_cons

variable {Y : Scheme.{0}} {f : Y ⟶ Spec (.of k)} {d : ℕ}

variable (f) in
def IsWeil (j : ℕ) (v : HeightOneSpectrum (𝓞 k)) (Q : ℤ[X]) : Prop := Q.Monic ∧ (∀ α ∈ Q.aroots ℂ, ‖α‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ ((j : ℝ) / 2)) ∧
  ∀ g, IsFrobenius v g → ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 k) ∉ v.asIdeal → aeval (galois f ℓ j g⁻¹) ((Q.map (Int.castRingHom ℚ)).map (Rat.castHom ℚ_[ℓ])) = 0

theorem separate {v : HeightOneSpectrum (𝓞 k)} {P : ℕ → ℤ[X]} (weil : ∀ j, IsWeil f j v (P j)) (u : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), Module.End ℚ_[ℓ] (Cohomology f ℓ i))
    {g} (frob : IsFrobenius v g) (N : ℕ → ℚ) {i n : ℕ} (lt : i < n) (formula : ∀ (s ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 k) ∉ v.asIdeal →
      ∑ j ∈ Finset.range n, (-1) ^ j * LinearMap.trace ℚ_[ℓ] _ (u ℓ j * galois f ℓ j g⁻¹ ^ s) = N s) (r : ℕ) :
    ∃ t : ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 k) ∉ v.asIdeal → LinearMap.trace ℚ_[ℓ] _ (u ℓ i * galois f ℓ i g⁻¹ ^ r) = t := by
  have big : (1 : ℝ) < Ideal.absNorm v.asIdeal := Nat.one_lt_cast.2 (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  have norm (j) (α : ℂ) (h : aeval α ((P j).map (Int.castRingHom ℚ)) = 0) := (weil j).2.1 α (Projector.Separate.mem_aroots (weil j).1 h)
  have unit : IsCoprime ((P i).map (Int.castRingHom ℚ)) X := by
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ _ _).2 fun α => or_iff_not_imp_left.2 fun h => ?_
    rw [aeval_X, ← norm_ne_zero_iff, norm i α (not_not.1 h)]
    exact (Real.rpow_pos_of_pos (one_pos.trans big) _).ne'
  have coprime (j) (ne : j ≠ i) : IsCoprime ((P i).map (Int.castRingHom ℚ)) ((P j).map (Int.castRingHom ℚ)) := by
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ _ _).2 fun α => or_iff_not_imp_left.2 fun h h' => ne ?_
    have := (Real.rpow_right_inj (one_pos.trans big) big.ne').1 ((norm j α h').symm.trans (norm i α (not_not.1 h)))
    exact_mod_cast (div_left_inj' two_ne_zero).1 this
  obtain ⟨t, ht⟩ := Chow.exists_value (fun j => (P j).map (Int.castRingHom ℚ)) lt unit coprime N r 0
  exact ⟨t, fun ℓ _ away => ht ℚ_[ℓ] (Cohomology f ℓ) (u ℓ) (fun j => galois f ℓ j g⁻¹) (fun j => (weil j).2.2 g frob ℓ away) fun s _ => formula s ℓ away⟩

variable (hf : Proper.IsSmoothProper d f)
include hf

theorem finite (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) : Module.Finite ℚ_[ℓ] (Cohomology f ℓ i) ∧ (2 * d < i → Subsingleton (Cohomology f ℓ i)) := by
  obtain ⟨b, betti, above, -⟩ := Proper.lFunctions.1.2.2.2.2.1 k Y f d hf i
  obtain ⟨ρ, coh⟩ := (betti ℓ).1
  obtain ⟨β, -⟩ := Projector.Separate.exists_basis coh
  refine ⟨.of_basis β, fun lt => ?_⟩
  obtain rfl := above lt
  exact β.equivFun.injective.subsingleton

theorem weil : ∀ᶠ v in cofinite, ∀ j, ∃ Q, IsWeil f j v Q := by
  have each (j : ℕ) : ∀ᶠ v in cofinite, ∃ Q, IsWeil f j v Q := by
    obtain ⟨b, betti, -, A, U, D, m, S, P, main, side⟩ := Proper.lFunctions.1.2.2.2.2.1 k Y f d hf j
    obtain ⟨c⟩ := Etale.nonempty_equiv k
    filter_upwards [S.eventually_cofinite_notMem] with v hv
    refine ⟨P v, (main.polynomial v hv).1, (main.polynomial v hv).2.2, fun g ⟨𝔓, max, lies, frob⟩ ℓ _ away => ?_⟩
    obtain ⟨ρ, coh⟩ := (betti ℓ).1
    obtain ⟨σ⟩ := Etale.nonempty_ringEquiv ℓ
    exact Projector.Separate.aeval_galois coh g⁻¹ (((side ℓ c σ ρ coh).polynomial v hv away 𝔓 max lies).2 g frob)
  filter_upwards [(eventually_all_finset (Finset.range (2 * d + 1))).2 fun j _ => each j] with v h j
  obtain lt | le := lt_or_ge (2 * d) j
  · exact ⟨1, monic_one, by simp, fun g _ ℓ _ _ => LinearMap.ext fun _ => ((finite hf ℓ j).2 lt).elim _ _⟩
  · exact h j (Finset.mem_range.2 (Nat.lt_succ_of_le le))

theorem eventually_trace (euler : St_Euler) {e : End (Over.mk f)} (he : IsPeriodic e) (i : ℕ) : ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, ∀ g, IsFrobenius v g →
    ∀ r : ℕ, ∃ t : ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 k) ∉ v.asIdeal → LinearMap.trace ℚ_[ℓ] _ (pullBack ℓ i e * galois f ℓ i g⁻¹ ^ r) = t := by
  obtain ⟨L, hL⟩ := euler k (pair hf.2 e) (periodic hf.2 he)
  filter_upwards [virtual L, weil hf] with v h w g frob
  choose P hP using w
  choose N hN using h g frob
  refine separate hP (fun ℓ _ j => pullBack ℓ j e) frob N (n := 2 * d + 1 + i) (by omega) fun s ℓ _ away => ?_
  obtain ⟨n, le, one, two⟩ := ((eventually_ge_atTop (2 * d + 1 + i)).and ((hL ℓ).and (hN s ℓ away))).exists
  exact (euler_eq hf.2 e (fun j hj => (finite hf ℓ j).2 (by omega)) le s g⁻¹).trans ((one _).trans two)

end Rational

open Rational in
theorem traces (euler : St_Euler) : Traces := by
  intro k _ Y f d hf e he i
  have := Etale.infinite_places k
  have all := eventually_trace hf euler he i
  have some (ℓ : ℕ) [prime : Fact ℓ.Prime] : ∃ a : ℚ, LinearMap.trace ℚ_[2] _ (pullBack 2 i e) = a ∧ LinearMap.trace ℚ_[ℓ] _ (pullBack ℓ i e) = a := by
    obtain ⟨v, h, away, away'⟩ := (all.and ((GoodReductionPurity.eventually_away k two_ne_zero).and (GoodReductionPurity.eventually_away k prime.out.ne_zero))).exists
    obtain ⟨g, frob⟩ := Projector.exists_isFrobenius v
    obtain ⟨a, ha⟩ := h g frob 0
    simp only [pow_zero, mul_one] at ha
    exact ⟨a, ha 2 away, ha ℓ away'⟩
  obtain ⟨a, ha, -⟩ := some 2
  refine ⟨⟨a, fun ℓ _ => ⟨(finite hf ℓ i).1, commute i e, ?_⟩⟩, all.mono fun v h 𝔓 max lies g acts => h g ⟨𝔓, max, lies, acts⟩⟩
  obtain ⟨a', two, eq⟩ := some ℓ
  rw [eq, Rat.cast_injective (two.symm.trans ha)]

end MainClauses.ArithmeticGeometry.Complete
