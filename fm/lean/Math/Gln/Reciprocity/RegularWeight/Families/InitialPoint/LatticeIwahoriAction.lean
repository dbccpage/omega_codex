import Gln.Reciprocity.RegularWeight.Families.Patching.ActionThroughSubring
import Gln.Reciprocity.RegularWeight.Families.Patching.DominantDoubleCosets
import Gln.Reciprocity.RegularWeight.Families.Patching.AutomorphicDataStatements
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AutomorphicDatumExistence
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.GeneralLinearDatum
import Gln.Reciprocity.RegularWeight.Families.LocalDatum.MatrixGroupComparison
import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.IwahoriValuedField
import Gln.Reciprocity.RegularWeight.Families.LimitPoints.LocalIwahoriData
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.IwahoriSatake
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.CMFieldStatements
import Gln.Reciprocity.RegularWeight.Families.Patching.AdicCompletenessLocalBase
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalFamily
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ReciprocityAssembly.A (hyperspecialSubgroup hyperspecialAtResidueCharLevel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace ChangeOfWeight
namespace CharpolyCoefficientIndex
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 𝒬b : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {hA : ℕ} [IsLocalRing (PS E hA)] {J' : LvJ L Rank.r}
  {S : Finset (AdelicSymplecticBasics.Pl L)} {ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool} {ixb : ∀ n, 𝒬b.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool}
  {ιb : ∀ n, 𝒬.I n → 𝒬b.I n} {Q : ℕ → FramedDeformation.TaylorWilesPrimes q}
  {Y : ∀ n, TaylorWilesLevelData E L Rank.r q n (GLa L Rank.r) (levelAwayFromPrime l J') (sphericalHeckeMultiset Rank.r S)} {ιx : ∀ n, (Y n).I → 𝒬b.I n}
  {Iw : Set (AdelicSymplecticBasics.Pl L)} {Cw : ℕ → Set (AdelicSymplecticBasics.Pl L)}

structure IndexingHypotheses (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool) (ixb : ∀ n, 𝒬b.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool)
    (ιb : ∀ n, 𝒬.I n → 𝒬b.I n) (Q : ℕ → FramedDeformation.TaylorWilesPrimes q)
    (Y : ∀ n, TaylorWilesLevelData E L Rank.r q n (GLa L Rank.r) (levelAwayFromPrime l J') (sphericalHeckeMultiset Rank.r S)) (ιx : ∀ n, (Y n).I → 𝒬b.I n)
    (Iw : Set (AdelicSymplecticBasics.Pl L)) (Cw : ℕ → Set (AdelicSymplecticBasics.Pl L)) : Prop where
  hb : ∀ n a, ixb n (ιb n a) = ix n a
  hy : ∀ n a, (ix n a).1 ∈ Cw n ∧ ∃ y, ((Y n).inj y).1.1 = (ix n a).1
  ha : ∀ n y, ((Y n).inj y).1.1 ∈ Cw n → ∃ a, ix n a = (((Y n).inj y).1.1, ((Y n).inj y).2.val + 1, true)
  inj : ∀ n, Function.Injective (ixb n)
  tw : ∀ n, TwOf (Y n) (Q n) Iw
  hx : ∀ n a, ixb n (ιx n a) = (((Y n).inj a).1.1, ((Y n).inj a).2.val + 1, true)
  fr : ∀ n i, IsFrob L ((Q n).P i) ((Q n).φ i)

theorem IndexingHypotheses.yEx (h : IndexingHypotheses ix ixb ιb Q Y ιx Iw Cw) (n : ℕ) (a : 𝒬.I n) (k : Fin Rank.r) :
    ∃ y, ((Y n).inj y).1.1 = (ix n a).1 ∧ ((Y n).inj y).2 = k := by
  obtain ⟨y, hy⟩ := (h.hy n a).2
  obtain ⟨y', hy'⟩ := ((h.tw n).rng (((Y n).inj y).1, k)).2 (((h.tw n).rng ((Y n).inj y)).1 ⟨y, rfl⟩)
  exact ⟨y', by rw [hy']; exact hy, by rw [hy']⟩
theorem IndexingHypotheses.full (h : IndexingHypotheses ix ixb ιb Q Y ιx Iw Cw) (n : ℕ) (a : 𝒬.I n) (k : Fin Rank.r) :
    ∃ a', ix n a' = ((ix n a).1, k.val + 1, true) := by
  obtain ⟨y, h1, h2⟩ := h.yEx n a k
  obtain ⟨a', ha'⟩ := h.ha n y (h1 ▸ (h.hy n a).1)
  exact ⟨a', by rw [ha', h1, h2]⟩
theorem IndexingHypotheses.eq (h : IndexingHypotheses ix ixb ιb Q Y ιx Iw Cw) {n : ℕ} {a : 𝒬.I n} {y : (Y n).I} {w : AdelicSymplecticBasics.Pl L} {k : Fin Rank.r}
    (ha : ix n a = (w, k.val + 1, true)) (h1 : ((Y n).inj y).1.1 = w) (h2 : ((Y n).inj y).2 = k) : ιx n y = ιb n a :=
  h.inj n (by rw [h.hx, h.hb, ha, h1, h2])
theorem IndexingHypotheses.gal (h : IndexingHypotheses ix ixb ιb Q Y ιx Iw Cw) {n : ℕ} {γ : G} (hγ : γ ∈ DnW ix Q n) : γ ∈ Gal L := by
  rcases hγ with ⟨i, rfl⟩ | ⟨a, P, -, hP⟩
  · exact inv_mem (h.fr n i).1
  · simpa using inv_mem hP.1

structure FrobeniusHeckeCompatibility₂ (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool) (Q : ℕ → FramedDeformation.TaylorWilesPrimes q)
    (thn : ∀ n, G → ℕ → 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) : Prop where
  e : ∀ n i, (∀ k : Fin Rank.r, 𝒬.IsElementarySymmetricInvariant _ n i (k.val + 1) ((-1) ^ (k.val + 1) * thn n ((Q n).φ i)⁻¹ (Rank.r - (k.val + 1)))) ∧
    thn n ((Q n).φ i)⁻¹ Rank.r = 1 ∧ ∀ e > Rank.r, thn n ((Q n).φ i)⁻¹ e = 0
  d : ∀ n, ∀ γ ∈ DnW ix Q n, (∃ i, γ = ((Q n).φ i)⁻¹) ∨ ∃ a, FrI (ix n a).1 γ ∧ HkP ix n (ix n a).1 (thn n γ)
  s : ∀ n a, ∃ γ, FrI (ix n a).1 γ ∧ HkP ix n (ix n a).1 (thn n γ)
structure GeneratorsInRelation (ιb : ∀ n, 𝒬.I n → 𝒬b.I n) (ιx : ∀ n, (Y n).I → 𝒬b.I n)
    (Rel : ∀ n, Subring ((Y n).PP × 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n)) : Prop where
  t : ∀ n y a, ιx n y = ιb n a → (X (Sum.inl y), 𝒬.tW _ n (X a)) ∈ Rel n
  e : ∀ n (v : Fin q × Fin Rank.r) x, 𝒬.IsElementarySymmetricInvariant _ n v.1 (v.2.val + 1) x → (X (Sum.inr v), x) ∈ Rel n

theorem sgn_rel {R T : Type} [CommRing R] [CommRing T] (Rel : Subring (R × T)) (k N p : ℕ) {x : R} {y : T} (h : (x, y) ∈ Rel) :
    ((-1) ^ k * x, (-1) ^ k * y) ∈ Rel ∧ ((-1) ^ k * (N : R) ^ p * x, (-1) ^ k * (N : T) ^ p * y) ∈ Rel := by
  have h1 := Rel.pow_mem (Rel.neg_mem Rel.one_mem) k
  exact ⟨Rel.mul_mem h1 h, Rel.mul_mem (Rel.mul_mem h1 (Rel.pow_mem (natCast_mem Rel N) p)) h⟩

theorem neg_sgn {R : Type} [CommRing R] (N x : R) :
    -((-1) ^ (0 + 1) * x) = x ∧ -((-1) ^ (0 + 1) * N ^ ((0 + 1) * 0 / 2) * x) = x := by simp

theorem exists_indexed_coefficients {thn : ∀ n, G → ℕ → 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n}
    {Rel : ∀ n, Subring ((Y n).PP × 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n)} (h : IndexingHypotheses ix ixb ιb Q Y ιx Iw Cw)
    (ht : FrobeniusHeckeCompatibility₂ ix Q thn) (hr : GeneratorsInRelation ιb ιx Rel) (n : ℕ) (γ : G) : ∃ x : ℕ → (Y n).PP, γ ∈ DnW ix Q n →
      ((∃ i, γ = ((Q n).φ i)⁻¹ ∧ (∀ k : Fin Rank.r, k.val = 0 → -x (Rank.r - 1) = X (Sum.inr (i, k))) ∧
        (∀ k : Fin Rank.r, x (Rank.r - (k.val + 1)) = (-1) ^ (k.val + 1) * X (Sum.inr (i, k))) ∧ x Rank.r = 1 ∧
        ∀ j > Rank.r, x j = 0) ∨
      ∃ (w : AdelicSymplecticBasics.Pl L) (P : Ideal Zb) (a : Fin Rank.r → (Y n).I), w ∈ Cw n ∧ TameTaylorWilesSystems.Ov w P ∧ IsFrob L P γ⁻¹ ∧
        (∀ k, ((Y n).inj (a k)).1.1 = w ∧ ((Y n).inj (a k)).2 = k) ∧
        (∀ k : Fin Rank.r, k.val = 0 → -x (Rank.r - 1) = X (Sum.inl (a k))) ∧
        (∀ k : Fin Rank.r, x (Rank.r - (k.val + 1)) =
          (-1) ^ (k.val + 1) * (Ideal.absNorm w.asIdeal : (Y n).PP) ^ ((k.val + 1) * k.val / 2) * X (Sum.inl (a k))) ∧
        x Rank.r = 1 ∧ ∀ i > Rank.r, x i = 0) ∧ ∀ e, (x e, thn n γ e) ∈ Rel n := by
  by_cases hγ : γ ∈ DnW ix Q n
  swap
  · exact ⟨0, fun h' => absurd h' hγ⟩
  rcases ht.d n γ hγ with ⟨i, rfl⟩ | ⟨a, ⟨P, hP, hP'⟩, a', ha', h1, h2⟩
  · have hc := monicCoeff_spec fun k : Fin Rank.r => ((-1) ^ (k.val + 1) * X (Sum.inr (i, k)) : (Y n).PP)
    refine ⟨_, fun _ => ⟨Or.inl ⟨i, rfl, fun k hk => ?_, hc⟩, rel_all _ _ _ (fun k => ?_) hc.2 (ht.e n i).2⟩⟩
    · rw [show Rank.r - 1 = Rank.r - (k.val + 1) by rw [hk], hc.1, hk]; exact (neg_sgn 0 _).1
    · have := (sgn_rel (Rel n) (k.val + 1) 0 0 (hr.e n (i, k) _ ((ht.e n i).1 k))).1
      rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at this
      rw [hc.1]; exact this
  · choose y hy using h.yEx n a
    have hc := monicCoeff_spec fun k : Fin Rank.r => ((-1) ^ (k.val + 1) *
      (Ideal.absNorm (ix n a).1.asIdeal : (Y n).PP) ^ ((k.val + 1) * k.val / 2) * X (Sum.inl (y k)) : (Y n).PP)
    refine ⟨_, fun _ => ⟨Or.inr ⟨_, P, y, (h.hy n a).1, hP, hP', hy, fun k hk => ?_, hc⟩,
      rel_all _ _ _ (fun k => ?_) hc.2 h2⟩⟩
    · rw [show Rank.r - 1 = Rank.r - (k.val + 1) by rw [hk], hc.1, hk]; exact (neg_sgn _ _).2
    · rw [hc.1, h1]
      exact (sgn_rel (Rel n) _ _ _ (hr.t n _ _ (h.eq (ha' k) (hy k).1 (hy k).2))).2
end CharpolyCoefficientIndex
end ChangeOfWeight
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ReciprocityAssembly.A (hyperspecialSubgroup hyperspecialAtResidueCharLevel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace ChangeOfWeight
namespace CharpolyCoefficientIndex
theorem norm_abs {l : ℕ} [hl : Fact l.Prime] {L : Fld} [NumberField L] (w : AdelicSymplecticBasics.Pl L) (hw : w ∉ UnitaryTraceFormula.ovP L l) :
    ‖(Ideal.absNorm w.asIdeal : Ql l)‖ = 1 := by
  refine norm_cop ((Nat.Prime.coprime_iff_not_dvd hl.out).2 fun h => hw ?_).symm
  have := w.isPrime
  have : Finite (𝓞 L ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at h
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' l h
  have h0 : x ≠ 0 := fun e => hl.out.one_lt.ne' (by rw [← hx, e, addOrderOf_zero])
  have h1 : ((l : ℕ) : 𝓞 L ⧸ w.asIdeal) * x = 0 := by rw [← nsmul_eq_mul, ← hx]; exact addOrderOf_nsmul_eq_zero x
  have h2 := (mul_eq_zero.1 h1).resolve_right h0
  exact Ideal.Quotient.eq_zero_iff_mem.1 (by rwa [map_natCast])

variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 𝒬b : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {hA : ℕ} [IsLocalRing (PS E hA)] {J' : LvJ L Rank.r}
  {S : Finset (AdelicSymplecticBasics.Pl L)} {ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool} {ixb : ∀ n, 𝒬b.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool}
  {ιb : ∀ n, 𝒬.I n → 𝒬b.I n} {Q : ℕ → FramedDeformation.TaylorWilesPrimes q}
  {Y : ∀ n, TaylorWilesLevelData E L Rank.r q n (GLa L Rank.r) (levelAwayFromPrime l J') (sphericalHeckeMultiset Rank.r S)} {ιx : ∀ n, (Y n).I → 𝒬b.I n}
  {Iw : Set (AdelicSymplecticBasics.Pl L)} {Cw : ℕ → Set (AdelicSymplecticBasics.Pl L)}
  {thn : ∀ n, G → ℕ → 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n}
  {Rel : ∀ n, Subring ((Y n).PP × 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n)} {R' : AutomorphyLiftingStatement.Rep Rank.r (Ol l)} {θ' : IxS Rank.r S → OE E}
  {z₀ : (∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) →+* Ql l} {zz : (∀ n, (Y n).PP) →+* Ql l} {th₀ : (ℕ → G) → ℕ → Ql l} {r : ℝ}

structure PointInBall (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool) (Q : ℕ → FramedDeformation.TaylorWilesPrimes q)
    (thn : ∀ n, G → ℕ → 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) (R' : AutomorphyLiftingStatement.Rep Rank.r (Ol l)) (θ' : IxS Rank.r S → OE E)
    (z₀ : (∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) →+* Ql l) (th₀ : (ℕ → G) → ℕ → Ql l) (r : ℝ) : Prop where
  pos : 0 < r
  tv : ∀ x, IsHeckeEigenvalueOfRep R' x.1.1 (x.2.val + 1) (θ' x)
  ell : ∀ w ∈ UnitaryTraceFormula.ovP L l, w ∈ S
  eqZeroOfEventuallyZero : ∀ f, (∀ᶠ n in (U : Filter ℕ), f n = 0) → z₀ f = 0
  nat : ∀ N : ℕ → ℕ, Tendsto (fun n => (N n : Ql l)) (U : Filter ℕ) (nhds (z₀ fun n => N n))
  lim : ∀ γ : ℕ → G, (∀ n, γ n ∈ Gal L) → ∀ e, Tendsto (fun n => ((gen R' (γ n)).val.charpoly.coeff e : Ql l)) (U : Filter ℕ)
    (nhds (th₀ γ e))
  bal : ∀ γ : ℕ → G, (∀ n, γ n ∈ DnW ix Q n) → ∀ e, ‖z₀ (fun n => thn n (γ n) e) - th₀ γ e‖ ≤ r
  ne : ∀ n, (DnW ix Q n).Nonempty

theorem eventually_norm_sub_spherical_le (h : IndexingHypotheses ix ixb ιb Q Y ιx Iw Cw) (ht : FrobeniusHeckeCompatibility₂ ix Q thn) (hr : GeneratorsInRelation ιb ιx Rel)
    (hb : PointInBall ix Q thn R' θ' z₀ th₀ r) (hz : ∀ f x, (∀ n, (f n, x n) ∈ Rel n) → zz f = z₀ x) (hU : (U : Filter ℕ) ≤ atTop)
    (hd : ∀ n i, l ^ n ∣ Ideal.absNorm ((Y n).w i).asIdeal - 1) (v : Fin q × Fin Rank.r) :
    ∀ᶠ n in (U : Filter ℕ), ‖zz (fun n => X (Sum.inr v)) - θ' ((Y n).sph v)‖ ≤ r := by
  have hD : ∀ n, ((Q n).φ v.1)⁻¹ ∈ DnW ix Q n := fun n => Or.inl ⟨_, rfl⟩
  refine ball_abs _ 1 _ _ _ (fun n => (Ideal.absNorm ((Y n).w v.1).asIdeal : Ql l)) _ ((v.2.val + 1) * v.2.val / 2) (v.2.val + 1)
    r hb.pos norm_one (tend_one hU _ (fun n => fun e => ((Y n).w v.1).ne_bot (Ideal.absNorm_eq_zero_iff.1 e)) fun n => hd n _)
    (hb.lim _ (fun n => h.gal (hD n)) (Rank.r - (v.2.val + 1))) (Eventually.of_forall fun n => ?_) ?_ (hb.bal _ hD _)
  · have := hb.tv ((Y n).sph v)
    rw [((h.tw n).sph v).1, ((h.tw n).sph v).2] at this
    exact this _ _ ((h.tw n).ov v.1) (h.fr n v.1)
  · rw [hz _ _ fun n => hr.e n v _ ((ht.e n v.1).1 v.2), one_pow, mul_one]
    have : (fun n => (-1) ^ (v.2.val + 1) * thn n ((Q n).φ v.1)⁻¹ (Rank.r - (v.2.val + 1))) =
      (-1) ^ (v.2.val + 1) * fun n => thn n ((Q n).φ v.1)⁻¹ (Rank.r - (v.2.val + 1)) := rfl
    rw [this, map_mul, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

theorem eventually_norm_sub_inj_le (h : IndexingHypotheses ix ixb ιb Q Y ιx Iw Cw) (ht : FrobeniusHeckeCompatibility₂ ix Q thn) (hr : GeneratorsInRelation ιb ιx Rel)
    (hb : PointInBall ix Q thn R' θ' z₀ th₀ r) (hz : ∀ f x, (∀ n, (f n, x n) ∈ Rel n) → zz f = z₀ x)
    (hn : ∀ f, (∀ᶠ n in (U : Filter ℕ), f n = 0) → zz f = 0) (a : ∀ n, (Y n).I) :
    ∀ᶠ n in (U : Filter ℕ), ((Y n).inj (a n)).1.1 ∈ Cw n → ‖zz (fun n => X (Sum.inl (a n))) - θ' ((Y n).inj (a n))‖ ≤ r := by
  rcases U.em (fun n => ((Y n).inj (a n)).1.1 ∈ Cw n) with hC | hC
  swap
  · exact hC.mono fun n h1 h2 => absurd h2 h1
  obtain ⟨k, hk⟩ := (Ultrafilter.map (fun n => ((Y n).inj (a n)).2) U).eq_pure_of_finite
  have hk' : ∀ᶠ n in (U : Filter ℕ), ((Y n).inj (a n)).2 = k := by
    have : {k} ∈ Ultrafilter.map (fun n => ((Y n).inj (a n)).2) U := by rw [hk]; simp
    exact this
  have key : ∀ n, ∃ (γ : G) (f : (Y n).PP) (x : 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n), γ ∈ DnW ix Q n ∧ (f, x) ∈ Rel n ∧
      (((Y n).inj (a n)).1.1 ∈ Cw n ∧ ((Y n).inj (a n)).2 = k → FrI ((Y n).inj (a n)).1.1 γ ∧ f = X (Sum.inl (a n)) ∧
        thn n γ (Rank.r - (k.val + 1)) = (-1) ^ (k.val + 1) *
          (Ideal.absNorm ((Y n).inj (a n)).1.1.asIdeal : 𝒬.WeylInvariantLevelRing _ n) ^ ((k.val + 1) * k.val / 2) * x) := fun n => by
    by_cases hg : ((Y n).inj (a n)).1.1 ∈ Cw n ∧ ((Y n).inj (a n)).2 = k
    · obtain ⟨a₀, ha₀⟩ := h.ha n _ hg.1
      obtain ⟨γ, hf, a', ha', h1, -⟩ := ht.s n a₀
      have hD : γ ∈ DnW ix Q n := Or.inr ⟨a₀, hf⟩
      rw [ha₀] at hf ha' h1
      exact ⟨γ, _, _, hD, hr.t n (a n) (a' k) (h.eq (ha' k) rfl hg.2), fun _ => ⟨hf, rfl, h1 k⟩⟩
    · obtain ⟨γ, hγ⟩ := hb.ne n
      exact ⟨γ, 0, 0, hγ, (Rel n).zero_mem, fun h' => absurd h' hg⟩
  choose γ f x hD hR hg using key
  have hev := (hC.and hk').mono hg
  have hN := hb.nat fun n => Ideal.absNorm ((Y n).inj (a n)).1.1.asIdeal
  have hν : ‖z₀ fun n => (Ideal.absNorm ((Y n).inj (a n)).1.1.asIdeal : ℕ)‖ = 1 :=
    tendsto_nhds_unique hN.norm (tendsto_const_nhds.congr fun n =>
      (norm_abs _ fun h' => ((Y n).inj (a n)).1.2 (hb.ell _ h')).symm)
  have h1 : zz (fun n => X (Sum.inl (a n))) = z₀ x := by
    rw [← hz f x hR, ← sub_eq_zero, ← map_sub]
    exact hn _ (hev.mono fun n h' => sub_eq_zero.2 h'.2.1.symm)
  refine (ball_abs _ _ _ _ (fun n => (θ' ((Y n).inj (a n)) : Ql l)) _ _ ((k.val + 1) * k.val / 2) (k.val + 1) r hb.pos hν hN
    (hb.lim γ (fun n => h.gal (hD n)) (Rank.r - (k.val + 1))) ?_ ?_ (hb.bal γ hD _)).mono fun n h' _ => h'
  · filter_upwards [hev, hk'] with n h' h2
    obtain ⟨P, hP, hP'⟩ := h'.1
    have := hb.tv ((Y n).inj (a n)) P _ hP hP'
    rwa [h2, inv_inv] at this
  · have e : (-1) ^ (k.val + 1) * (z₀ fun n => (Ideal.absNorm ((Y n).inj (a n)).1.1.asIdeal : ℕ)) ^ ((k.val + 1) * k.val / 2) * z₀ x =
        z₀ ((-1) ^ (k.val + 1) * (fun n => ((Ideal.absNorm ((Y n).inj (a n)).1.1.asIdeal : ℕ) : 𝒬.WeylInvariantLevelRing _ n)) ^
          ((k.val + 1) * k.val / 2) * x) := by
      rw [map_mul, map_mul, map_pow, map_pow, map_neg, map_one]
    rw [h1, e, ← sub_eq_zero, ← map_sub]
    exact hb.eqZeroOfEventuallyZero _ (hev.mono fun n h' => sub_eq_zero.2 h'.2.2)
end CharpolyCoefficientIndex
end ChangeOfWeight
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ReciprocityAssembly.A (hyperspecialSubgroup hyperspecialAtResidueCharLevel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace ChangeOfWeight
namespace CharpolyCoefficientIndex
theorem badAll {Wt : Type} [Countable Wt] (bad : Wt → ℕ → Finset ℕ) :
    ∃ B : ℕ → Finset ℕ, ∀ μ, ∀ᶠ n in atTop, bad μ n ⊆ B n := by
  obtain ⟨f, hf⟩ := exists_injective_nat Wt
  have h : ∀ n, {μ | f μ < n}.Finite := fun n => (Set.finite_lt_nat n).preimage hf.injOn
  refine ⟨fun n => (h n).toFinset.biUnion fun μ => bad μ n, fun μ => (eventually_gt_atTop (f μ)).mono fun n hn => ?_⟩
  exact Finset.subset_biUnion_of_mem (fun μ => bad μ n) ((h n).mem_toFinset.2 hn)

theorem bot_pow_mem {R : Type} [CommRing R] {I : Ideal R} {s N : ℕ} {f : R}
    (hf : f ∈ (I * ∏ _i : Fin (s + 1), (⊥ : Ideal R)) ^ (N + 1)) : f = 0 := by
  rw [← Ideal.zero_eq_bot, Finset.prod_const, Finset.card_univ, Fintype.card_fin, zero_pow (Nat.succ_ne_zero _), mul_zero,
    zero_pow (Nat.succ_ne_zero _), Ideal.zero_eq_bot] at hf
  exact Ideal.mem_bot.1 hf
theorem killsCohomology_zero {S 𝒢 Γ T : Type} [CommRing S] [Group 𝒢] [Group Γ] [CommRing T] [Algebra S T] {L : ArithmeticGroupCohomology.Level S 𝒢} (a : L.Act T)
    (ι : Γ →* 𝒢) {d : ℕ} (W : Γ →* Matrix (Fin d) (Fin d) S) (A : Type) [CommRing A] [Algebra S A] (j : ℕ) :
    AnnihilatesLatticeCohomology a ι W A j 0 := fun x => zero_smul T x

section
variable {L : Fld} [NumberField L] {m l : ℕ} {J : LvJ L m} [Fact l.Prime] {E : Cf l} [IsCMField L]
  {S : Finset (AdelicSymplecticBasics.Pl L)} {d q n : ℕ} {W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)} {θ' : IxS m S → OE E}
  {T : Finset (Ideal Zb)} {𝒯 : TorsionLocalCondition l (Fin m)} {R' : AutomorphyLiftingStatement.Rep m (Ol l)} {N₁ : ℕ} {ε' : ℝ → ℝ} {Kf : ℕ → ℝ → ℕ → ℕ}
  {Cw : Set (AdelicSymplecticBasics.Pl L)} {b : ℕ} {Q : FramedDeformation.TaylorWilesPrimes q} {Y : TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S)} {s : ℕ}
  {g : MvPolynomial Y.I (OE E)}
theorem degreeShiftingOneLevel_succ {𝔍 : Fin (s + 1) → Ideal Y.T₁} (h : DegreeShiftingOneLevel W θ' T 𝒯 R' N₁ ε' Kf Cw b Q Y g 𝔍) :
    DegreeShiftingOneLevel W θ' T 𝒯 R' (N₁ + 1) ε' (fun a e k => Kf a e k + 1) Cw b Q Y g 𝔍 :=
  ⟨fun f hf => h.1 f (Ideal.pow_le_pow_right (Nat.le_succ _) hf),
    fun i a₂ ε K K' E' hE x t δ h1 h2 => h.2 i a₂ ε K K' E' hE x t δ h1 (Nat.le_of_succ_le h2)⟩
theorem degreeShiftingOneLevel_bot : DegreeShiftingOneLevel W θ' T 𝒯 R' (N₁ + 1) ε' (fun a e k => Kf a e k + 1) Cw 0 Q Y g (fun _ : Fin (s + 1) => ⊥) := by
  refine ⟨fun f hf j => ?_, fun i a₂ ε K K' E' hE x t δ h1 h2 h3 => absurd (h2.trans h3) (Nat.not_succ_le_zero _)⟩
  rw [bot_pow_mem hf]
  exact killsCohomology_zero _ _ _ _ _
end

variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 𝒬b : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {hA : ℕ} [IsLocalRing (PS E hA)] {J' : LvJ L Rank.r}
  {S : Finset (AdelicSymplecticBasics.Pl L)} {ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool} {ixb : ∀ n, 𝒬b.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool}
  {ιb : ∀ n, 𝒬.I n → 𝒬b.I n} {Q : ℕ → FramedDeformation.TaylorWilesPrimes q}
  {Y : ∀ n, TaylorWilesLevelData E L Rank.r q n (GLa L Rank.r) (levelAwayFromPrime l J') (sphericalHeckeMultiset Rank.r S)} {ιx : ∀ n, (Y n).I → 𝒬b.I n}
  {Iw : Set (AdelicSymplecticBasics.Pl L)} {Cw : ℕ → Set (AdelicSymplecticBasics.Pl L)}
  {thn : ∀ n, G → ℕ → 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n}
  {Rel : ∀ n, Subring ((Y n).PP × 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n)} {R' : AutomorphyLiftingStatement.Rep Rank.r (Ol l)} {θ' : IxS Rank.r S → OE E}
  {z₀ : (∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) →+* Ql l} {zz : (∀ n, (Y n).PP) →+* Ql l} {th₀ : (ℕ → G) → ℕ → Ql l}

def gSeq {dL : ℕ} (ℓ : ℕ → ℕ) (ai : ∀ n, Fin dL × Fin Rank.r → 𝒬.I n) (Γ : MvPolynomial (Option (Fin dL × Fin Rank.r)) ℤ) :
    ∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n :=
  aeval (fun o : Option (Fin dL × Fin Rank.r) => o.elim (fun n => (ℓ n : 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n))
    fun z n => 𝒬.tW _ n (X (ai n z))) Γ

theorem up_rel (hr : GeneratorsInRelation ιb ιx Rel) {dL : ℕ} (ℓ : ℕ → ℕ) (ai : ∀ n, Fin dL × Fin Rank.r → 𝒬.I n)
    (iy : ∀ n, Fin dL × Fin Rank.r → (Y n).I) (hi : ∀ n z, ιx n (iy n z) = ιb n (ai n z))
    (Γ : MvPolynomial (Option (Fin dL × Fin Rank.r)) ℤ) (n : ℕ) :
    ((Y n).up (aeval (fun o : Option (Fin dL × Fin Rank.r) => o.elim (ℓ n : MvPolynomial (Y n).I (OE E)) fun z => X (iy n z)) Γ),
      gSeq (E := E) (hA := hA) ℓ ai Γ n) ∈ Rel n := by
  have h := map_gam (Pi.evalRingHom (fun n => 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) n)
    (fun o : Option (Fin dL × Fin Rank.r) => o.elim (fun n => (ℓ n : 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n))
      fun z n => 𝒬.tW _ n (X (ai n z))) Γ
  rw [map_gam, show gSeq (E := E) (hA := hA) ℓ ai Γ n = _ from h]
  refine rel_gam _ _ _ (fun o => ?_) Γ
  cases o with
  | none => exact (by rw [Option.elim_none, map_natCast]; exact natCast_mem (Rel n) (ℓ n))
  | some z =>
    have : (Y n).up (X (iy n z)) = X (Sum.inl (iy n z)) := eval₂Hom_X' _ _ _
    rw [Option.elim_some, this]; exact hr.t n _ _ (hi n z)

theorem galZ (h4 : NormFunctor.C.GalStepE) (D : FramedDeformation.GlobalLiftingData l E Rank.r) (𝒯 : TorsionLocalCondition l (Fin Rank.r)) (C₀ : FramedDeformation.BlockLocalCondition l Rank.r) {s d N₁ dL : ℕ}
    (Wm : levelArithmeticSubgroup l J' →* Matrix (Fin d) (Fin d) (OE E)) (Γ : MvPolynomial (Option (Fin dL × Fin Rank.r)) ℤ) (ℓ : ℕ → ℕ)
    (ε' : ℝ → ℝ) (Kf : ℕ → ℝ → ℕ → ℕ) (b : ℕ → ℕ) (𝔍 : ∀ n, Fin (s + 1) → Ideal (Y n).T₁) (δ₀ : ℝ)
    (iy : ∀ n, Fin dL × Fin Rank.r → (Y n).I) (ai : ∀ n, Fin dL × Fin Rank.r → 𝒬.I n) (ε : ℝ) (K₀ : ℕ)
    (η : Fin q → ∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) (sc : OE E → ∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n)
    (h : IndexingHypotheses ix ixb ιb Q Y ιx Iw Cw) (ht : FrobeniusHeckeCompatibility₂ ix Q thn) (hr : GeneratorsInRelation ιb ιx Rel) (hb : PointInBall ix Q thn R' θ' z₀ th₀ (ε' ε))
    (hz : ∀ f x, (∀ n, (f n, x n) ∈ Rel n) → zz f = z₀ x) (hi : ∀ n z, ιx n (iy n z) = ιb n (ai n z))
    (a1 : D.Ok) (a2 : ¬ D.pol) (a3 : D.L = L) (a4 : D.F = kp L)
    (a5 : ∀ g ∈ Gal L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val) (a6 : TrT 𝒯)
    (a7 : LimitClosureCondition (bothBlocksCondition 𝒯) C₀ False D.F D.L (fun g => D.a g))
    (a8 : ∀ y : PolarisedDeformation.Pt D.R₀, y ∈ PolarisedDeformation.V D.R₀ D.J ↔ ∀ P : D.T, (l : Zb) ∈ P.1 → C₀ D.L P.1 fun g => (D.ρ (Sum.inl P) g).map y)
    (hU : (U : Filter ℕ) ≤ atTop) (hbt : Tendsto b atTop atTop) (hQ : ∀ n, (Q n).Ok l n D.F D.L D.T)
    (hds : ∀ n, DegreeShiftingOneLevel Wm θ' D.T 𝒯 R' N₁ ε' Kf (Cw n) (b n) (Q n) (Y n) (aeval (fun o : Option (Fin dL × Fin Rank.r) =>
      o.elim (ℓ n : MvPolynomial (Y n).I (OE E)) fun z => X (iy n z)) Γ) (𝔍 n))
    (hd : ∀ n i, l ^ n ∣ Ideal.absNorm ((Y n).w i).asIdeal - 1 ∧ IsFrob L ((Q n).P i) ((Q n).φ i) ∧
      δ₀ ≤ ‖(gen R' ((Q n).φ i)).val.charpoly.discr‖) (hne : ∀ n, Nonempty (Y n).I)
    (e1 : 0 < ε) (e2 : ε < 1) (e3 : ε ≤ ‖(l : Ql l)‖ ^ K₀) (e4 : ‖(l : Ql l)‖ ^ K₀ < δ₀)
    (r1 : ∀ n (o : OE E), (C (MvPowerSeries.C o), sc o n) ∈ Rel n) (r2 : ∀ n i, (C (etaVariable E i), η i n) ∈ Rel n)
    (s1 : ∀ o, z₀ (sc o) = o) (s2 : ∀ i, ‖z₀ (η i)‖ ≤ ε' ε) (hg : z₀ (gSeq ℓ ai Γ) ≠ 0)
    (hT : zz (fun n => (Y n).up (aeval (fun o : Option (Fin dL × Fin Rank.r) =>
      o.elim (ℓ n : MvPolynomial (Y n).I (OE E)) fun z => X (iy n z)) Γ)) ≠ 0 →
      (∀ f, (∀ᶠ n in (U : Filter ℕ), f n = 0) → zz f = 0) ∧ ∃ i, TorPt Y U (fun n => 𝔍 n i) zz) :
    ∃ y : PolarisedDeformation.Pt D.R₀, GalPtY D U (fun _ : Fin 1 => 1) Q (DnW ix Q) ε (fun i _ => z₀ (η i))
      (fun γ => -z₀ fun n => thn n (γ n) (Rank.r - 1)) (fun γ e => z₀ fun n => thn n (γ n) e) y := by
  have hg' := (hz _ _ (up_rel hr ℓ ai iy hi Γ)).trans_ne hg
  obtain ⟨hn, i, hi'⟩ := hT hg'
  choose x hx using exists_indexed_coefficients h ht hr
  have hη : ∀ i, zz (constantLevelPolyPiHom Y (etaVariable E i)) = z₀ (η i) := fun i => hz _ _ fun n => r2 n i
  obtain ⟨y, hy⟩ := h4 L Rank.r l E D R' 𝒯 C₀ J' S q s d N₁ dL Wm Γ ℓ θ' ε' Kf b Q Y 𝔍 Iw Cw U δ₀ (DnW ix Q)
    (fun n γ => -x n γ (Rank.r - 1)) x iy _ (fun n => rfl) a1 a2 a3 a4 a5 a6 a7 a8 hU hbt
    (fun n => ⟨hQ n, h.tw n, hds n, hd n⟩) (fun n γ hγ => (hx n γ hγ).1) hne ε K₀ e1 e2 e3 e4 hb.pos.le zz
    (fun o => (hz _ _ fun n => r1 n o).trans (s1 o)) hn (eventually_norm_sub_inj_le h ht hr hb hz hn)
    (eventually_norm_sub_spherical_le h ht hr hb hz hU fun n i => (hd n i).1) (fun i => (hη i).symm ▸ s2 i) hg' i hi'
  refine ⟨y, galPtY_mono le_rfl (funext fun i => funext fun _ => hη i) (fun γ hγ => ?_) hy⟩
  have he : ∀ e, zz (fun n => x n (γ n) e) = z₀ fun n => thn n (γ n) e := fun e => hz _ _ fun n => (hx n _ (hγ n)).2 e
  exact ⟨by rw [← he, ← map_neg]; rfl, funext he⟩
end CharpolyCoefficientIndex
end ChangeOfWeight
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ReciprocityAssembly.A (hyperspecialSubgroup hyperspecialAtResidueCharLevel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace ChangeOfWeight
namespace CharpolyCoefficientIndex
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 𝒬b : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {hA : ℕ} [IsLocalRing (PS E hA)] {J' : LvJ L Rank.r}
  {S : Finset (AdelicSymplecticBasics.Pl L)} {ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool} {ixb : ∀ n, 𝒬b.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool}
  {ιb : ∀ n, 𝒬.I n → 𝒬b.I n} {Q : ℕ → FramedDeformation.TaylorWilesPrimes q}
  {Y : ∀ n, TaylorWilesLevelData E L Rank.r q n (GLa L Rank.r) (levelAwayFromPrime l J') (sphericalHeckeMultiset Rank.r S)} {ιx : ∀ n, (Y n).I → 𝒬b.I n}
  {Iw : Set (AdelicSymplecticBasics.Pl L)} {Cw : ℕ → Set (AdelicSymplecticBasics.Pl L)}

theorem thAll (hF : ∀ w : AdelicSymplecticBasics.Pl L, {γ | FrI w γ}.Infinite) (h : IndexingHypotheses ix ixb ιb Q Y ιx Iw Cw)
    (hφ : ∀ n, Function.Injective (Q n).φ) {Ig : Type} [Finite Ig] {dL : ℕ} (wP : Ig → ℕ → Fin dL → AdelicSymplecticBasics.Pl L)
    (Nr : Ig → ℕ → Fin dL → Set G) (hN : ∀ i n c, {γ | FrI (wP i n c) γ ∧ γ ∈ Nr i n c}.Infinite)
    (hw : ∀ i n c, ∃ a, (ix n a).1 = wP i n c) :
    ∃ (thn : ∀ n, G → ℕ → 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) (γg : Ig → Fin dL → ℕ → G)
      (ai : Ig → ∀ n, Fin dL × Fin Rank.r → 𝒬.I n), FrobeniusHeckeCompatibility₂ ix Q thn ∧ (∀ n g e, g ∉ DnW ix Q n → thn n g e = 0) ∧
      ∀ i c n, FrI (wP i n c) (γg i c n) ∧ γg i c n ∈ Nr i n c ∧ γg i c n ∈ DnW ix Q n ∧ ∀ k : Fin Rank.r,
        ix n (ai i n (c, k)) = (wP i n c, k.val + 1, true) ∧ thn n (γg i c n) (Rank.r - (k.val + 1)) = (-1) ^ (k.val + 1) *
          (Ideal.absNorm (wP i n c).asIdeal : 𝒬.WeylInvariantLevelRing _ n) ^ ((k.val + 1) * k.val / 2) * 𝒬.tW _ n (X (ai i n (c, k))) := by
  choose th g h1 h2 h3 h4 using fun n => exists_stage_operators (E := E) (hA := hA) hF ix Q n (hφ n) (h.full n) (κ := Ig × Fin dL)
    (fun x => wP x.1 n x.2) (fun x => Nr x.1 n x.2) (fun x => hN _ _ _) fun x => hw _ _ _
  choose a ha using fun n x => (h4 n x).2.2
  let t : ∀ n, G → ℕ → 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n := fun n γ => if γ ∈ DnW ix Q n then th n γ else 0
  have ht : ∀ n γ, γ ∈ DnW ix Q n → t n γ = th n γ := fun n γ hγ => if_pos hγ
  have hD : ∀ n x, g n x ∈ DnW ix Q n := fun n x => by
    obtain ⟨a, ha⟩ := hw x.1 n x.2
    exact Or.inr ⟨a, ha ▸ (h4 n x).1⟩
  refine ⟨t, fun i c n => g n (i, c), fun i n z => a n (i, z.1) z.2, ⟨fun n i => ?_, fun n γ hγ => ?_, fun n a => ?_⟩,
    fun n γ e hγ => congrFun (if_neg hγ) e, fun i c n => ⟨(h4 n (i, c)).1, (h4 n (i, c)).2.1, hD n _, fun k =>
      ⟨(ha n (i, c)).1 k, ?_⟩⟩⟩
  · rw [ht n _ (Or.inl ⟨i, rfl⟩)]; exact h1 n i
  · rw [ht n _ hγ]; exact h2 n γ hγ
  · obtain ⟨γ, hf, hk⟩ := h3 n a
    exact ⟨γ, hf, by rw [ht n _ (Or.inr ⟨a, hf⟩)]; exact hk⟩
  · rw [ht n _ (hD n _)]; exact (ha n (i, c)).2.1 k

omit [Rank] [NumberField L] [IsCMField L] in
theorem exists_tendsto_charpoly_coeff (hC : IntegersUltrafilterCompact) (fd : FiniteDimensional ℚ_[l] E) {m : ℕ} (R' : AutomorphyLiftingStatement.Rep m (Ol l))
    (M : G → Matrix (Fin m) (Fin m) (OE E)) (hM : ∀ g ∈ Gal L, (M g).map ((↑) : OE E → Ql l) = (gen R' g).val) :
    ∃ th₀ : (ℕ → G) → ℕ → Ql l, ∀ γ : ℕ → G, (∀ n, γ n ∈ Gal L) → ∀ e,
      Tendsto (fun n => ((gen R' (γ n)).val.charpoly.coeff e : Ql l)) (U : Filter ℕ) (nhds (th₀ γ e)) := by
  choose x hx using fun (γ : ℕ → G) e => hC l E U (fun n => (M (γ n)).charpoly.coeff e) fd
  refine ⟨fun γ e => x γ e, fun γ hγ e => (hx γ e).congr fun n => ?_⟩
  rw [← hM _ (hγ n), show (M (γ n)).map ((↑) : OE E → Ql l) = (M (γ n)).map (OE E).subtype from rfl, Matrix.charpoly_map,
    Polynomial.coeff_map]
  rfl

variable {J : LvJ L Rank.r} {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
theorem thR_scalar_eq_alg (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (x : PS E hA) : thR W (fun n => W.Pk.𝒟.s n x) = 𝔇.alg l x :=
  congrArg (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l)) (funext fun n => (W.pat.s n x).symm)

omit [Rank] in
theorem l_mem : ((l : ℕ) : PS E hA) ∈ maximalIdeal (PS E hA) := fun h => by
  have h1 := (h.map (MvPowerSeries.constantCoeff)).exists_right_inv
  rw [map_natCast] at h1
  obtain ⟨x, hx⟩ := h1
  have h2 : ‖(l : Ql l)‖ * ‖(x : Ql l)‖ = 1 := by
    have := congrArg (OE E).subtype hx
    rw [map_mul, map_natCast, map_one] at this
    rw [← norm_mul, show (l : Ql l) * (x : Ql l) = 1 from this, norm_one]
  have h3 : ‖(x : Ql l)‖ ≤ 1 := by exact_mod_cast x.2.2
  exact (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) norm_l_lt h3).ne h2

theorem zLim (hC : IntegersUltrafilterCompact) (hZ : SupportPointLimit) (fd : FiniteDimensional ℚ_[l] E) (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇)
    (hI : 𝔇.I = maximalIdeal (PS E hA)) {𝒦₀ : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)} (h0 : IsAnchoredToPlainComplexes 𝔇 l 𝒦₀)
    {M : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid} {j : ℕ} {z : 𝔇.Tr l →+* Ql l} (hs : ∀ f : 𝔇.Tr l, (∀ v : 𝒦₀.K j M, f • v = 0) → z f = 0)
    (ho : ∀ o : OE E, z (𝔇.alg l (algebraMap (OE E) (PS E hA) o)) = o) :
    (∀ f, (∀ᶠ n in (U : Filter ℕ), f n = 0) → z.comp (thR W) f = 0) ∧
    ∀ N : ℕ → ℕ, Tendsto (fun n => (N n : Ql l)) (U : Filter ℕ) (nhds (z.comp (thR W) fun n => N n)) := by
  obtain ⟨h1, h2⟩ := hZ l E _ _ _ U 𝔇 𝒦₀ M j z hI l_mem h0 hs ho
  refine ⟨fun f hf => h1 _ (hf.mono fun n hn => ?_), fun N => ?_⟩
  · show W.φ n (C (f n)) = 0
    rw [hn, map_zero, map_zero]
  · obtain ⟨x, hx⟩ := hC l E U (fun n => N n) fd
    have e : z.comp (thR W) (fun n => N n) = x := by
      rw [← h2 _ x hx]
      refine congrArg (fun f => z (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) f)) (funext fun n => ?_)
      show W.φ n (C (N n : 𝒬.WeylInvariantLevelRing _ n)) = _
      rw [map_natCast, map_natCast, map_natCast, map_natCast]
    rw [e]
    exact hx.congr fun n => Subring.coe_natCast _ _

theorem twEx {W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇} {K' : Subgroup (W.LA.G LB.m)} (h : Twin W 𝒬b ιb J' K') :
    ∃ T : AuxiliaryLevelData W J' K', HasAuxiliaryCochainPackage T 𝒬b ιb := by
  obtain ⟨P, 𝔇', φ, ε, h1, h2, h3, h4, h5, h6⟩ := h.ex
  exact ⟨⟨P, 𝔇', φ, ε, h1, h2, h3, h4, h5⟩, h6⟩
end CharpolyCoefficientIndex
end ChangeOfWeight
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ReciprocityAssembly.A (hyperspecialSubgroup hyperspecialAtResidueCharLevel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace ChangeOfWeight
namespace CharpolyCoefficientIndex
set_option maxHeartbeats 6400000 in
theorem asmHolds : Asm := by
  intro sF sC sG sZ sD sW sH sI sT h1 h2 h3 h4 h5 h6 h7 _ l _ E L _ _ q U Λ 𝒬 𝒬b ix ixb ιb J S hA _ O' _ _ LB 𝔇 W s₀ ϖ hL eb iw J' K'
    ι D R' θ' Q Y ιx Iw Cw box CA JA ε' δ₀ K₀ dL cc EllOk OkE Ig _ Nr Wt _ lam hlam Iμ Aμ Vμ Ref x₀ u 𝒦 𝒦₀
    fd hr hσ hU hiw hJ hG gl glb tw hI hη hoe heb hle hb hx ha hinj hY p1 p2 p3 p4 htv hbox hε hK₀ hδ hDS hpr hstd an an0
  have hX : IndexingHypotheses ix ixb ιb Q Y ιx Iw Cw := ⟨hb, fun n a => (hx n a).2.2, ha, fun n => (hinj n).2.1, fun n => (hY n).2.1,
    fun n => (hY n).2.2.2.2.2.1, fun n i => ((hY n).2.2.2.2.2.2 i).2.1⟩
  obtain ⟨T, hT⟩ := twEx tw
  choose d Wm ρC wt V₂ w1 w2 w3 w4 w5 w6 using fun μ => sW h5 h6 l E L q U Λ 𝒬 J hA O' LB 𝔇 W J' K' T s₀ ϖ hL eb ι (lam μ)
    (hlam μ) (Iμ μ) (Vμ μ) (Aμ μ) fd (hiw.imp And.right And.right) hJ hoe heb hle (hstd μ).1 (hstd μ).2
  choose s N₁ Kf 𝓔 Γ g1 g2 g3 g4 using fun μ => hDS (Aμ μ) (wt μ) _ (ρC μ) (d μ) (Wm μ) (w1 μ) (w2 μ) (w3 μ) (w4 μ)
  choose bad hbad using fun μ n => g4 μ n n le_rfl
  obtain ⟨B, hB⟩ := badAll bad
  choose ℓ l1 l2 l3 wP l4 l5 l6 l7 using fun i n => hpr i n (B n)
  obtain ⟨thn, γg, ai, ht, hoff, hγ⟩ := thAll (hA := hA) (sF L) hX (fun n => (hinj n).2.2) wP Nr (fun i n c => (l7 i n c).2.2)
    fun i n c => (l7 i n c).2.1
  obtain ⟨th₀, hth⟩ := exists_tendsto_charpoly_coeff (U := U) sC fd R' (fun g => (D.R' g).toBlocks₁₁) p4
  choose qL hq using fun i => sC l E U (fun n => ℓ i n) fd
  have hq' : ∀ i, Tendsto (fun n => (ℓ i n : Ql l)) (U : Filter ℕ) (nhds (qL i : Ql l)) := fun i =>
    (hq i).congr fun n => Subring.coe_natCast _ _
  choose dl hdl using fun μ => sD l E L q U Λ 𝒬 J hA O' LB 𝔇 W (lam μ)
  have hlp : 0 < ‖(l : Ql l)‖ ^ K₀ := pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) _
  refine ⟨{
    𝔇 := 𝔇, t := LB.t0c, u := u, 𝒦 := 𝒦, η := fun i _ => W.η i
    X := fun γ => -thR W fun n => thn n (γ n) (Rank.r - 1)
    g := 1, Th := fun γ e => thR W fun n => thn n (γ n) e
    rk := hA, gA := fun i => MvPowerSeries.X i
    hgen := fun e x => (sG l E hA e x).imp fun p hp => ⟨Algebra.adjoin_mono Set.subset_union_right hp.1, hp.2⟩
    anchor := an, 𝒦₀ := 𝒦₀, anchor₀ := an0
    hTh := fun γ e => ⟨fun n => W.φ n (C (thn n (γ n) e)), fun n => (W.pat.h0 n _).2 ⟨_, rfl⟩, rfl⟩
    rad := fun ε => ε' (min ε (‖(l : Ql l)‖ ^ K₀)), rad_pos := fun ε h => hε _ (lt_min h hlp)
    th₀ := th₀, dlP := fun μ => if iw then 1 else dl μ
    Ig := Ig, gW := fun i μ => thR W (gSeq (ℓ i) (ai i) (Γ μ)), dL := dL, cc := cc, γg := γg
    γg_mem := fun i c n => (hγ i c n).2.2.1, qL := fun i => qL i, 𝓔 := 𝓔, 𝓔_pure := g2
    gnz := ?_, galR₀ := ?_ }, rfl, thn, ℓ, rfl, rfl, HEq.rfl, HEq.rfl, rfl, fun _ _ => rfl, HEq.rfl, fun _ => rfl, ht.e, ht.d, ht.s,
    hoff, fun ε h => congrArg ε' (min_eq_left h), hth, fun μ val h => ?_, g3, Equiv.refl _, rfl, fun _ => rfl,
    fun i => ⟨hq' i, fun n k => ⟨(hγ i k n).2.1, _, (hγ i k n).1, (l7 i n k).1⟩⟩⟩
  · rintro i μ z α ⟨M, j, hs⟩ ho hα a1 a2 a3 a4 a5
    refine map_aeval_ne_zero_of_generic (g1 μ) (z.comp (thR W)) _ _ (fun c e n => thn n (γg i c n) e) (fun c k => funext fun n => ?_) _
      (tendsto_nhds_unique ((zLim sC sZ fd W hI an0 hs ho).2 (ℓ i)) (hq' i)) α hα a1 a2 a3 a4 a5
    rw [((hγ i c n).2.2.2 k).2, (l7 i n c).1]; rfl
  · rintro ε e1 e2 μ z ⟨j, hs⟩ ⟨i, hg⟩ hd ho hη' hbl
    have hk : KillsPatchedAnnihilator T (V₂ μ) (z.comp (thR W)) := by
      rcases hiw with ⟨-, -, hK⟩ | ⟨hn, -, hK⟩
      · exact sI l E L q U Λ 𝒬 J hA O' LB 𝔇 W J' K' T (lam μ) (Vμ μ) (V₂ μ) 𝒦₀ j z fd hr hI hoe (hlam μ) (w6 μ).1 an0 hs ho hK
      · refine sH h1 l E L q U Λ 𝒬 J hA O' LB 𝔇 W J' K' T (lam μ) (Vμ μ) (V₂ μ) 𝒦₀ j z fd hr hI hoe (hlam μ) (w6 μ).1 an0 hs ho hK
          ((hdl μ _).1 ?_)
        rwa [if_neg hn] at hd
    have hy : ∀ n (x : Fin dL × Fin Rank.r), ∃ y, ((Y n).inj y).1.1 = wP i n x.1 ∧ ((Y n).inj y).2 = x.2 := fun n x => by
      obtain ⟨a, ha'⟩ := (l7 i n x.1).2.1
      exact ha' ▸ hX.yEx n a x.2
    choose iy hiy using hy
    let b : ℕ → ℕ := fun n => if bad μ n ⊆ B n then n else 0
    have hbt : Tendsto b atTop atTop := tendsto_id.congr' ((hB μ).mono fun n hn => (if_pos hn).symm)
    have hds : ∀ n, ∃ 𝔍 : Fin (s μ + 1) → Ideal (Y n).T₁, DegreeShiftingOneLevel (Wm μ) θ' D.T (box (Aμ μ)) R' (N₁ μ + 1) ε'
        (fun a e k => Kf μ a e k + 1) (Cw n) (b n) (Q n) (Y n) (aeval (fun o : Option (Fin dL × Fin Rank.r) =>
          o.elim (ℓ i n : MvPolynomial (Y n).I (OE E)) fun z => X (iy n z)) (Γ μ)) 𝔍 := fun n => by
      by_cases hn : bad μ n ⊆ B n
      · obtain ⟨𝔍, h⟩ := hbad μ n (ℓ i n) (l1 i n) (fun h => l2 i n (hn h)) (l3 i n) (wP i n) (iy n) (l4 i n) (l5 i n) (l6 i n)
          (hiy n)
        exact ⟨𝔍, by rw [show b n = n from if_pos hn]; exact degreeShiftingOneLevel_succ h⟩
      · exact ⟨_, by rw [show b n = 0 from if_neg hn]; exact degreeShiftingOneLevel_bot⟩
    choose 𝔍 h𝔍 using hds
    have hs1 : ∀ o : OE E, z.comp (thR W) (fun n => W.Pk.𝒟.s n (algebraMap (OE E) (PS E hA) o)) = o := fun o =>
      (congrArg z (thR_scalar_eq_alg W _)).trans (ho o)
    obtain ⟨zz, Rel, r0, r1, r2, r3, r4, r5⟩ := sT h2 h3 h7 l E L q U Λ 𝒬 J hA O' LB 𝔇 W J' K' T 𝒬b ixb ιb S ι Q Y ιx Iw (d μ) (s μ)
      (N₁ μ + 1) (Wm μ) (Iμ μ) (V₂ μ) b _ 𝔍 (z.comp (thR W)) fd hr hG (hiw.imp (·.2.1) (·.2.1)) glb hT hη
      (fun n => ⟨(hY n).2.1, (hY n).2.2.1, (hY n).2.2.2.1, (hY n).2.2.2.2.1, (hY n).2.2.2.2.2.1, (h𝔍 n).1⟩)
      (hbt.mono_left hU) (w5 μ) hk hs1
    have hc : ∀ n, Nonempty (Fin dL) := fun n => by
      obtain ⟨P, hP, hl⟩ := Ideal.exists_le_maximal (Ideal.span {((ℓ i n : ℕ) : 𝓞 L)}) fun h => by
        have := congrArg Ideal.absNorm h
        rw [Ideal.absNorm_span_natCast, Ideal.absNorm_top, pow_eq_one_iff_left Module.finrank_pos.ne'] at this
        exact (l1 i n).one_lt.ne' this
      obtain ⟨c, -⟩ := (l5 i n ⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField L)⟩).1
        (hl (Ideal.mem_span_singleton_self _))
      exact ⟨c⟩
    obtain ⟨c₀⟩ := hc 0
    have e0 : 0 < min ε (‖(l : Ql l)‖ ^ K₀) := lt_min e1 hlp
    have hz := zLim sC sZ fd W hI an0 hs ho
    have hη2 : ∀ a, z.comp (thR W) (fun n => W.Pk.𝒟.s n (W.η a)) = z (𝔇.alg l (W.η a)) := fun a => congrArg z (thR_scalar_eq_alg W _)
    obtain ⟨y, hy⟩ := galZ h4 { D with J := JA (Aμ μ) } (box (Aμ μ)) (CA (Aμ μ)) (Wm μ) (Γ μ) (ℓ i) ε' _ b 𝔍 δ₀ iy (ai i) _ K₀
      (fun a n => W.Pk.𝒟.s n (W.η a)) (fun o n => W.Pk.𝒟.s n (algebraMap (OE E) (PS E hA) o)) hX ht ⟨r3, r4⟩
      ⟨hε _ e0, htv, hG.ell, hz.1, hz.2, hth, hbl, fun n => ⟨_, (hγ i c₀ n).2.2.1⟩⟩ r0
      (fun n x => hX.eq ((hγ i x.1 n).2.2.2 x.2).1 (hiy n x).1 (hiy n x).2) (hbox _).2.2.1 p1 p2 p3 p4 (hbox _).1 (hbox _).2.1
      (hbox _).2.2.2 hU hbt (fun n => (hY n).1) h𝔍 (fun n => (hY n).2.2.2.2.2.2) (fun n => ⟨iy n (c₀, ⟨0, hr⟩)⟩) e0
      ((min_le_left _ _).trans_lt e2) (min_le_right _ _) hδ r1 r2 hs1 (fun a => (hη2 a).symm ▸ hη' a 0) hg r5
    exact ⟨y, galPtY_mono (min_le_left _ _) (funext fun a => funext fun _ => hη2 a) (fun γ _ => ⟨(map_neg z _).symm, rfl⟩) hy⟩
  · show eval₂ _ val (if iw then 1 else dl μ) ≠ 0
    by_cases hi : iw
    · rw [if_pos hi, eval₂_one]; exact one_ne_zero
    · rw [if_neg hi]; exact (hdl μ val).2 (h.resolve_left hi)
end CharpolyCoefficientIndex
end ChangeOfWeight
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ReciprocityAssembly.A (hyperspecialSubgroup hyperspecialAtResidueCharLevel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace ChangeOfWeight
namespace CharpolyCoefficientIndex
def AutomorphicDataAssembly : Prop := FrInf → IntegersUltrafilterCompact → PowerSeriesGenerated → SupportPointLimit → DlpEx → WtLat → KillingIwahoriToHyperspecial → KillingIwahoriToIwahori → TorsionPointAllOperators →
  T.IwahoriHyperspecialComparison → T.BigTw → T.TorHs → NormFunctor.C.GalStepE → T.StdExt → T.StdLat → NormFunctor.TopFin → T.AutDatEx2
set_option maxHeartbeats 6400000 in
theorem asmBHolds : AutomorphicDataAssembly := by
  intro sF sC sG sZ sD sW sH sI sT h1 h2 h3 h4 h5 h6 h7 _ l _ E L _ _ q U Λ 𝒬 𝒬b ix ixb ιb J S hA _ O' _ _ LB 𝔇 W s₀ ϖ hL eb iw J' K'
    ι D R' θ' Q Y ιx Iw Cw box CA JA ε' δ₀ K₀ dL cc EllOk OkE Ig _ Nr Wt _ lam hlam Iμ Aμ Vμ Ref x₀ u 𝒦 𝒦₀
    fd hr hσ hU hiw hJ hG gl glb tw hI hη hoe heb hle hb hx ha hinj hY p1 p2 p3 p4 htv hbox hε hK₀ hδ hDS hpr hstd an an0
  have hX : IndexingHypotheses ix ixb ιb Q Y ιx Iw Cw := ⟨hb, fun n a => (hx n a).2.2, ha, fun n => (hinj n).2.1, fun n => (hY n).2.1,
    fun n => (hY n).2.2.2.2.2.1, fun n i => ((hY n).2.2.2.2.2.2 i).2.1⟩
  obtain ⟨T, hT⟩ := twEx tw
  choose d Wm ρC wt V₂ w1 w2 w3 w4 w5 w6 using fun μ => sW h5 h6 l E L q U Λ 𝒬 J hA O' LB 𝔇 W J' K' T s₀ ϖ hL eb ι (lam μ)
    (hlam μ) (Iμ μ) (Vμ μ) (Aμ μ) fd (hiw.imp And.right And.right) hJ hoe heb hle (hstd μ).1 (hstd μ).2
  choose s N₁ Kf 𝓔 Γ g1 g2 g3 g4 using fun μ => hDS (Aμ μ) (wt μ) _ (ρC μ) (d μ) (Wm μ) (w1 μ) (w2 μ) (w3 μ) (w4 μ)
  choose bad hbad using fun μ n => g4 μ n n le_rfl
  obtain ⟨B, hB⟩ := badAll bad
  choose ℓ l1 l2 l3 wP l4 l5 l6 l7 using fun i n => hpr i n (B n)
  obtain ⟨thn, γg, ai, ht, hoff, hγ⟩ := thAll (hA := hA) (sF L) hX (fun n => (hinj n).2.2) wP Nr (fun i n c => (l7 i n c).2.2)
    fun i n c => (l7 i n c).2.1
  obtain ⟨th₀, hth⟩ := exists_tendsto_charpoly_coeff (U := U) sC fd R' (fun g => (D.R' g).toBlocks₁₁) p4
  choose qL hq using fun i => sC l E U (fun n => ℓ i n) fd
  have hq' : ∀ i, Tendsto (fun n => (ℓ i n : Ql l)) (U : Filter ℕ) (nhds (qL i : Ql l)) := fun i =>
    (hq i).congr fun n => Subring.coe_natCast _ _
  choose dl hdl using fun μ => sD l E L q U Λ 𝒬 J hA O' LB 𝔇 W (lam μ)
  have hlp : 0 < ‖(l : Ql l)‖ ^ K₀ := pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) _
  refine ⟨{
    𝔇 := 𝔇, t := LB.t0c, u := u, 𝒦 := 𝒦, η := fun i _ => W.η i
    X := fun γ => -thR W fun n => thn n (γ n) (Rank.r - 1)
    g := 1, Th := fun γ e => thR W fun n => thn n (γ n) e
    rk := hA, gA := fun i => MvPowerSeries.X i
    hgen := fun e x => (sG l E hA e x).imp fun p hp => ⟨Algebra.adjoin_mono Set.subset_union_right hp.1, hp.2⟩
    anchor := an, 𝒦₀ := 𝒦₀, anchor₀ := an0
    hTh := fun γ e => ⟨fun n => W.φ n (C (thn n (γ n) e)), fun n => (W.pat.h0 n _).2 ⟨_, rfl⟩, rfl⟩
    rad := fun ε => ε' (min ε (‖(l : Ql l)‖ ^ K₀)), rad_pos := fun ε h => hε _ (lt_min h hlp)
    th₀ := th₀, dlP := fun μ => if iw then 1 else dl μ
    Ig := Ig, gW := fun i μ => thR W (gSeq (ℓ i) (ai i) (Γ μ)), dL := dL, cc := cc, γg := γg
    γg_mem := fun i c n => (hγ i c n).2.2.1, qL := fun i => qL i, 𝓔 := 𝓔, 𝓔_pure := g2
    gnz := ?_, galR₀ := ?_ }, rfl, thn, ℓ, rfl, rfl, HEq.rfl, HEq.rfl, rfl, fun _ _ => rfl, HEq.rfl, fun _ => rfl, ht.e, ht.d, ht.s,
    hoff, fun ε h => congrArg ε' (min_eq_left h), hth, fun μ val h => ?_, g3, fun i n => ⟨l1 i n, l3 i n⟩, Equiv.refl _, rfl, fun _ => rfl,
    fun i => ⟨hq' i, fun n k => ⟨(hγ i k n).2.1, _, (hγ i k n).1, (l7 i n k).1⟩⟩⟩
  · rintro i μ z α ⟨M, j, hs⟩ ho hα a1 a2 a3 a4 a5
    refine map_aeval_ne_zero_of_generic (g1 μ) (z.comp (thR W)) _ _ (fun c e n => thn n (γg i c n) e) (fun c k => funext fun n => ?_) _
      (tendsto_nhds_unique ((zLim sC sZ fd W hI an0 hs ho).2 (ℓ i)) (hq' i)) α hα a1 a2 a3 a4 a5
    rw [((hγ i c n).2.2.2 k).2, (l7 i n c).1]; rfl
  · rintro ε e1 e2 μ z ⟨j, hs⟩ ⟨i, hg⟩ hd ho hη' hbl
    have hk : KillsPatchedAnnihilator T (V₂ μ) (z.comp (thR W)) := by
      rcases hiw with ⟨-, -, hK⟩ | ⟨hn, -, hK⟩
      · exact sI l E L q U Λ 𝒬 J hA O' LB 𝔇 W J' K' T (lam μ) (Vμ μ) (V₂ μ) 𝒦₀ j z fd hr hI hoe (hlam μ) (w6 μ).1 an0 hs ho hK
      · refine sH h1 l E L q U Λ 𝒬 J hA O' LB 𝔇 W J' K' T (lam μ) (Vμ μ) (V₂ μ) 𝒦₀ j z fd hr hI hoe (hlam μ) (w6 μ).1 an0 hs ho hK
          ((hdl μ _).1 ?_)
        rwa [if_neg hn] at hd
    have hy : ∀ n (x : Fin dL × Fin Rank.r), ∃ y, ((Y n).inj y).1.1 = wP i n x.1 ∧ ((Y n).inj y).2 = x.2 := fun n x => by
      obtain ⟨a, ha'⟩ := (l7 i n x.1).2.1
      exact ha' ▸ hX.yEx n a x.2
    choose iy hiy using hy
    let b : ℕ → ℕ := fun n => if bad μ n ⊆ B n then n else 0
    have hbt : Tendsto b atTop atTop := tendsto_id.congr' ((hB μ).mono fun n hn => (if_pos hn).symm)
    have hds : ∀ n, ∃ 𝔍 : Fin (s μ + 1) → Ideal (Y n).T₁, DegreeShiftingOneLevel (Wm μ) θ' D.T (box (Aμ μ)) R' (N₁ μ + 1) ε'
        (fun a e k => Kf μ a e k + 1) (Cw n) (b n) (Q n) (Y n) (aeval (fun o : Option (Fin dL × Fin Rank.r) =>
          o.elim (ℓ i n : MvPolynomial (Y n).I (OE E)) fun z => X (iy n z)) (Γ μ)) 𝔍 := fun n => by
      by_cases hn : bad μ n ⊆ B n
      · obtain ⟨𝔍, h⟩ := hbad μ n (ℓ i n) (l1 i n) (fun h => l2 i n (hn h)) (l3 i n) (wP i n) (iy n) (l4 i n) (l5 i n) (l6 i n)
          (hiy n)
        exact ⟨𝔍, by rw [show b n = n from if_pos hn]; exact degreeShiftingOneLevel_succ h⟩
      · exact ⟨_, by rw [show b n = 0 from if_neg hn]; exact degreeShiftingOneLevel_bot⟩
    choose 𝔍 h𝔍 using hds
    have hs1 : ∀ o : OE E, z.comp (thR W) (fun n => W.Pk.𝒟.s n (algebraMap (OE E) (PS E hA) o)) = o := fun o =>
      (congrArg z (thR_scalar_eq_alg W _)).trans (ho o)
    obtain ⟨zz, Rel, r0, r1, r2, r3, r4, r5⟩ := sT h2 h3 h7 l E L q U Λ 𝒬 J hA O' LB 𝔇 W J' K' T 𝒬b ixb ιb S ι Q Y ιx Iw (d μ) (s μ)
      (N₁ μ + 1) (Wm μ) (Iμ μ) (V₂ μ) b _ 𝔍 (z.comp (thR W)) fd hr hG (hiw.imp (·.2.1) (·.2.1)) glb hT hη
      (fun n => ⟨(hY n).2.1, (hY n).2.2.1, (hY n).2.2.2.1, (hY n).2.2.2.2.1, (hY n).2.2.2.2.2.1, (h𝔍 n).1⟩)
      (hbt.mono_left hU) (w5 μ) hk hs1
    have hc : ∀ n, Nonempty (Fin dL) := fun n => by
      obtain ⟨P, hP, hl⟩ := Ideal.exists_le_maximal (Ideal.span {((ℓ i n : ℕ) : 𝓞 L)}) fun h => by
        have := congrArg Ideal.absNorm h
        rw [Ideal.absNorm_span_natCast, Ideal.absNorm_top, pow_eq_one_iff_left Module.finrank_pos.ne'] at this
        exact (l1 i n).one_lt.ne' this
      obtain ⟨c, -⟩ := (l5 i n ⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField L)⟩).1
        (hl (Ideal.mem_span_singleton_self _))
      exact ⟨c⟩
    obtain ⟨c₀⟩ := hc 0
    have e0 : 0 < min ε (‖(l : Ql l)‖ ^ K₀) := lt_min e1 hlp
    have hz := zLim sC sZ fd W hI an0 hs ho
    have hη2 : ∀ a, z.comp (thR W) (fun n => W.Pk.𝒟.s n (W.η a)) = z (𝔇.alg l (W.η a)) := fun a => congrArg z (thR_scalar_eq_alg W _)
    obtain ⟨y, hy⟩ := galZ h4 { D with J := JA (Aμ μ) } (box (Aμ μ)) (CA (Aμ μ)) (Wm μ) (Γ μ) (ℓ i) ε' _ b 𝔍 δ₀ iy (ai i) _ K₀
      (fun a n => W.Pk.𝒟.s n (W.η a)) (fun o n => W.Pk.𝒟.s n (algebraMap (OE E) (PS E hA) o)) hX ht ⟨r3, r4⟩
      ⟨hε _ e0, htv, hG.ell, hz.1, hz.2, hth, hbl, fun n => ⟨_, (hγ i c₀ n).2.2.1⟩⟩ r0
      (fun n x => hX.eq ((hγ i x.1 n).2.2.2 x.2).1 (hiy n x).1 (hiy n x).2) (hbox _).2.2.1 p1 p2 p3 p4 (hbox _).1 (hbox _).2.1
      (hbox _).2.2.2 hU hbt (fun n => (hY n).1) h𝔍 (fun n => (hY n).2.2.2.2.2.2) (fun n => ⟨iy n (c₀, ⟨0, hr⟩)⟩) e0
      ((min_le_left _ _).trans_lt e2) (min_le_right _ _) hδ r1 r2 hs1 (fun a => (hη2 a).symm ▸ hη' a 0) hg r5
    exact ⟨y, galPtY_mono (min_le_left _ _) (funext fun a => funext fun _ => hη2 a) (fun γ _ => ⟨(map_neg z _).symm, rfl⟩) hy⟩
  · show eval₂ _ val (if iw then 1 else dl μ) ≠ 0
    by_cases hi : iw
    · rw [if_pos hi, eval₂_one]; exact one_ne_zero
    · rw [if_neg hi]; exact (hdl μ val).2 (h.resolve_left hi)
end CharpolyCoefficientIndex
end ChangeOfWeight
end
end
section

open ChangeOfWeight Classicality NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ)

noncomputable section
namespace ChangeOfWeight.IwahoriLatticeRestriction

theorem j_ratGL_mem_iwahori [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
    {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ}
    [IsLocalRing (PS E hA)] {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
    (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (hJ : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w Rank.r)
    (γ : GLq L Rank.r) (hγ : γ ∈ NormFunctor.levelArithmeticSubgroup l J) : W.j (rationalToAdelicGL₅ L Rank.r γ) ∈ W.LA.SemilocalIwahoriSubgroup LB.m := by
  refine (LocalMatrixDictionary.mem_iwahori_iff_isIwahoriElement W.LA LB.m).2 fun v => ?_
  have hw : W.pa v ∈ UnitaryTraceFormula.ovP L l := (W.loc.mem _).2 ⟨v, rfl⟩
  have h1 : localComponentGL (W.pa v) (rationalToAdelicGL₅ L Rank.r γ) ∈ AutomorphicRepresentationsGL.Iw (W.pa v) Rank.r := by
    have := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hγ (W.pa v)) hw
    rw [← hJ _ hw]; exact this
  obtain ⟨h2, h3⟩ := AutomorphicCohomology.UnipotentTorusConjugation.memI.1 h1
  intro i j
  refine ⟨?_, ?_, fun hij => ?_⟩
  · refine (NearbyCycles.LocalFieldIwahoriMembership.mem_iff W.loc v _).2 ?_
    rw [W.hj]; exact (h2 _ _).1
  · refine (NearbyCycles.LocalFieldIwahoriMembership.mem_iff W.loc v _).2 ?_
    rw [show ((W.j (rationalToAdelicGL₅ L Rank.r γ) v)⁻¹ : GL _ _) = W.j (rationalToAdelicGL₅ L Rank.r γ)⁻¹ v by rw [map_inv]; rfl, W.hj, map_inv]
    exact (h2 _ _).2
  · rw [← Units.val_inv_eq_inv_val]
    refine (NearbyCycles.LocalFieldIwahoriMembership.mul_inv_mem_iff W.loc v _).2 ?_
    rw [W.hj]
    exact h3 _ _ (Fin.lt_def.2 (by rw [Fin.val_cast, Fin.val_cast]; exact Fin.lt_def.1 hij))

theorem mem_iwahori_of_image_mem [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
    {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ}
    [IsLocalRing (PS E hA)] {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
    (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (hJ : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w Rank.r)
    (γ : GLq L Rank.r) (hγ : γ ∈ NormFunctor.levelArithmeticSubgroup l J) (h : W.j (rationalToAdelicGL₅ L Rank.r γ) ∈ W.P.Δ) :
    (W.e ⟨_, h⟩ : LB.IntegralMatrix₂) ∈ LB.IwahoriSet₂ := by
  refine (LocalMatrixDictionary.phi_mem_iwahori_iff W.D (W.e ⟨_, h⟩)).1 ?_
  rw [W.he]
  exact j_ratGL_mem_iwahori W hJ γ hγ

def quotientKerPointEquiv {A R : Type} [CommRing A] [CommRing R] [Algebra R A] (f : A →ₐ[R] R) (I : Ideal A)
    (h : RingHom.ker f = I) : A ⧸ I ≃+* R :=
  (Ideal.quotEquivOfEq h.symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := (f : A →+* R)) fun o => ⟨algebraMap R A o, f.commutes o⟩)

theorem quotientKerPointEquiv_mk {A R : Type} [CommRing A] [CommRing R] [Algebra R A] (f : A →ₐ[R] R) (I : Ideal A)
    (h : RingHom.ker f = I) (y : A) : quotientKerPointEquiv f I h (Ideal.Quotient.mk I y) = f y := rfl

theorem mulVec_map {R S : Type} [CommRing R] [CommRing S] {d : ℕ} (φ : R →+* S) (N : Matrix (Fin d) (Fin d) R)
    (u : Fin d → R) : (fun i => φ ((N.mulVec u) i)) = (N.map φ).mulVec (fun i => φ (u i)) :=
  funext fun i => RingHom.map_mulVec φ N u i

end ChangeOfWeight.IwahoriLatticeRestriction
end
end
section

open ChangeOfWeight Classicality NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Matrix

noncomputable section
namespace ChangeOfWeight.IwahoriLatticeRestriction

theorem eq_one_of_biinvariant_of_mem_iwahori {O : Type} [CommRing O] {LB : LocalDataAtP O} {R : Type} [One R] (nv : LB.IwahoriTorusMonoid → R)
    (hbi : ∀ k δ k' : LB.IwahoriTorusMonoid, k.1 ∈ LB.IwahoriSet₂ → k'.1 ∈ LB.IwahoriSet₂ → nv (k * δ * k') = nv δ) (h1 : nv 1 = 1)
    (δ : LB.IwahoriTorusMonoid) (hδ : δ.1 ∈ LB.IwahoriSet₂) : nv δ = 1 := by
  have := hbi δ 1 1 hδ (IwahoriGroupReduction.one_mem LB)
  rwa [mul_one, mul_one, h1] at this

set_option maxHeartbeats 1000000 in
theorem act_eq [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
    {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ}
    [IsLocalRing (PS E hA)] {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
    {A : Type} [CommRing A] [Algebra O' A] (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (hJ : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w Rank.r)
    {J' : LvJ L Rank.r} (hle : NormFunctor.levelArithmeticSubgroup l J ≤ NormFunctor.levelArithmeticSubgroup l J')
    (M₀ : ProfiniteCoefficientModule A LB.IwahoriTorusMonoid) (V' : ProfiniteCoefficientModule A LB.UniformiserPowerDetMonoid) (ev : M₀.X ≃ₗ[A] V'.X) (nv : LB.IwahoriTorusMonoid → O')
    (hDl : ∀ δ : LB.IwahoriTorusMonoid, δ.1 ∈ LB.UniformiserPowerDetMonoid)
    (hact : ∀ (δ : LB.IwahoriTorusMonoid) (h : δ.1 ∈ LB.UniformiserPowerDetMonoid) x,
      V'.act ⟨δ.1, h⟩ (ev x) = algebraMap O' A (nv δ) • ev (M₀.act δ x))
    (hbi : ∀ k δ k' : LB.IwahoriTorusMonoid, k.1 ∈ LB.IwahoriSet₂ → k'.1 ∈ LB.IwahoriSet₂ → nv (k * δ * k') = nv δ) (h1 : nv 1 = 1)
    {d : ℕ} (Wm : NormFunctor.levelArithmeticSubgroup l J' →* Matrix (Fin d) (Fin d) (OE E)) (I : Ideal A)
    (eV : V'.X ≃ₗ[A] (Fin d → A ⧸ I))
    (hWm : ∀ (γ : NormFunctor.levelArithmeticSubgroup l J') (g : LB.UniformiserPowerDetMonoid),
      (∀ v a b, (W.j (rationalToAdelicGL₅ L Rank.r γ) v).val a b = (W.D.op (g.1 a b) v : W.LA.K v)) →
      ∀ x, eV (V'.act g x) = ((Wm γ).map fun o => algebraMap O' (A ⧸ I) (W.D.oe o)) *ᵥ eV x)
    (γ : NormFunctor.levelArithmeticSubgroup l J) (h : W.j (rationalToAdelicGL₅ L Rank.r γ) ∈ W.P.Δ) (x : M₀.X) :
    eV (ev (M₀.act (W.e ⟨_, h⟩) x)) =
      ((Wm (Subgroup.inclusion hle γ)).map fun o => algebraMap O' (A ⧸ I) (W.D.oe o)) *ᵥ eV (ev x) := by
  obtain ⟨δ, hδe⟩ : ∃ δ, δ = W.e ⟨_, h⟩ := ⟨_, rfl⟩
  rw [← hδe]
  have hI : (δ : LB.IntegralMatrix₂) ∈ LB.IwahoriSet₂ := hδe ▸ mem_iwahori_of_image_mem W hJ (γ : GLq L Rank.r) γ.2 h
  have hφ : (W.D.φ δ : W.LA.G LB.m) = W.j (rationalToAdelicGL₅ L Rank.r γ) := hδe ▸ W.he ⟨_, h⟩
  have hnv : algebraMap O' A (nv δ) = 1 := by
    rw [eq_one_of_biinvariant_of_mem_iwahori nv hbi h1 δ hI]; exact RingHom.map_one _
  have h2 := hact δ (hDl δ) x
  rw [hnv, one_smul] at h2
  rw [← h2]
  refine hWm (Subgroup.inclusion hle γ) ⟨δ.1, hDl δ⟩ (fun v a b => ?_) (ev x)
  rw [Subgroup.coe_inclusion, ← hφ]
  exact W.D.φ_eq δ v a b

theorem back {A R : Type} [CommRing A] [CommRing R] [Algebra R A] {O' : Type} [CommRing O'] [Algebra O' A]
    (f : A →ₐ[R] R) (I : Ideal A) (hker : RingHom.ker f = I) (oe : R ≃+* O')
    (halg : ∀ o, algebraMap O' A (oe o) = algebraMap R A o) {d : ℕ} (N : Matrix (Fin d) (Fin d) R)
    (u : Fin d → A ⧸ I) :
    (fun i => quotientKerPointEquiv f I hker (((N.map fun o => algebraMap O' (A ⧸ I) (oe o)) *ᵥ u) i)) =
      N *ᵥ (fun i => quotientKerPointEquiv f I hker (u i)) := by
  funext i
  change (quotientKerPointEquiv f I hker).toRingHom _ = _
  rw [RingHom.map_mulVec, Matrix.map_map]
  congr 1
  ext a b
  simp only [Matrix.map_apply, Function.comp_apply]
  rw [IsScalarTower.algebraMap_apply O' A (A ⧸ I), halg, Ideal.Quotient.algebraMap_eq]
  exact (quotientKerPointEquiv_mk f I hker _).trans (f.commutes _)

def coordQ {A R : Type} [CommRing A] [CommRing R] [Algebra R A] (f : A →ₐ[R] R) (I : Ideal A)
    (hker : RingHom.ker f = I) {X Y : Type} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y] {d : ℕ}
    (ev : X ≃ₗ[A] Y) (eV : Y ≃ₗ[A] (Fin d → A ⧸ I)) : X ≃+ (Fin d → R) :=
  (ev.toAddEquiv.trans eV.toAddEquiv).trans (AddEquiv.piCongrRight fun _ => (quotientKerPointEquiv f I hker).toAddEquiv)

theorem coordQ_apply {A R : Type} [CommRing A] [CommRing R] [Algebra R A] (f : A →ₐ[R] R) (I : Ideal A)
    (hker : RingHom.ker f = I) {X Y : Type} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y] {d : ℕ}
    (ev : X ≃ₗ[A] Y) (eV : Y ≃ₗ[A] (Fin d → A ⧸ I)) (v : X) :
    coordQ f I hker ev eV v = fun i => quotientKerPointEquiv f I hker (eV (ev v) i) := rfl

theorem coordQ_smul {A R : Type} [CommRing A] [CommRing R] [Algebra R A] (f : A →ₐ[R] R) (I : Ideal A)
    (hker : RingHom.ker f = I) {X Y : Type} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y] {d : ℕ}
    (ev : X ≃ₗ[A] Y) (eV : Y ≃ₗ[A] (Fin d → A ⧸ I)) (y : A) (v : X) :
    coordQ f I hker ev eV (y • v) = f y • coordQ f I hker ev eV v := by
  rw [coordQ_apply, coordQ_apply, LinearEquiv.map_smul, LinearEquiv.map_smul]
  funext i
  rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul, quotientKerPointEquiv_mk, smul_eq_mul]

set_option maxHeartbeats 1000000 in
theorem act_coordQ [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
    {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ}
    [IsLocalRing (PS E hA)] {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
    {A : Type} [CommRing A] [Algebra O' A] [Algebra (OE E) A] (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇)
    (hJ : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w Rank.r)
    {J' : LvJ L Rank.r} (hle : NormFunctor.levelArithmeticSubgroup l J ≤ NormFunctor.levelArithmeticSubgroup l J')
    (M₀ : ProfiniteCoefficientModule A LB.IwahoriTorusMonoid) (V' : ProfiniteCoefficientModule A LB.UniformiserPowerDetMonoid) (ev : M₀.X ≃ₗ[A] V'.X) (nv : LB.IwahoriTorusMonoid → O')
    (hDl : ∀ δ : LB.IwahoriTorusMonoid, δ.1 ∈ LB.UniformiserPowerDetMonoid)
    (hact : ∀ (δ : LB.IwahoriTorusMonoid) (h : δ.1 ∈ LB.UniformiserPowerDetMonoid) x,
      V'.act ⟨δ.1, h⟩ (ev x) = algebraMap O' A (nv δ) • ev (M₀.act δ x))
    (hbi : ∀ k δ k' : LB.IwahoriTorusMonoid, k.1 ∈ LB.IwahoriSet₂ → k'.1 ∈ LB.IwahoriSet₂ → nv (k * δ * k') = nv δ) (h1 : nv 1 = 1)
    {d : ℕ} (Wm : NormFunctor.levelArithmeticSubgroup l J' →* Matrix (Fin d) (Fin d) (OE E)) (I : Ideal A)
    (eV : V'.X ≃ₗ[A] (Fin d → A ⧸ I))
    (hWm : ∀ (γ : NormFunctor.levelArithmeticSubgroup l J') (g : LB.UniformiserPowerDetMonoid),
      (∀ v a b, (W.j (rationalToAdelicGL₅ L Rank.r γ) v).val a b = (W.D.op (g.1 a b) v : W.LA.K v)) →
      ∀ x, eV (V'.act g x) = ((Wm γ).map fun o => algebraMap O' (A ⧸ I) (W.D.oe o)) *ᵥ eV x)
    (f : A →ₐ[OE E] OE E) (hker : RingHom.ker f = I)
    (halg : ∀ o, algebraMap O' A (W.D.oe o) = algebraMap (OE E) A o)
    (γ : NormFunctor.levelArithmeticSubgroup l J) (h : W.j (rationalToAdelicGL₅ L Rank.r γ) ∈ W.P.Δ) (x : M₀.X) :
    coordQ f I hker ev eV (M₀.act (W.e ⟨_, h⟩) x) = ((Wm.comp (Subgroup.inclusion hle)) γ) *ᵥ coordQ f I hker ev eV x := by
  rw [coordQ_apply, coordQ_apply, MonoidHom.comp_apply, act_eq W hJ hle M₀ V' ev nv hDl hact hbi h1 Wm I eV hWm γ h x,
    back f I hker W.D.oe halg]

end ChangeOfWeight.IwahoriLatticeRestriction
end
end
