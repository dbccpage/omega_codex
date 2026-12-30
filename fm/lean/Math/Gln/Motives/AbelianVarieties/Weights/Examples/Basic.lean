import Gln.Motives.Weights.Statement

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Weights.Examples
open Weights.Statement NumberField Filter Polynomial Topology

theorem exists_ι (ℓ : ℕ) [Fact ℓ.Prime] (M : Type) [Field M] [NumberField M] : Nonempty (M →+* PadicAlgCl ℓ) :=
  inferInstance

open Cardinal in
theorem exists_j (ℓ : ℕ) [Fact ℓ.Prime] : Nonempty (PadicAlgCl ℓ →+* ℂ) := by
  have h1 : #ℚ_[ℓ] = 𝔠 := by
    refine le_antisymm ?_ (continuum_le_cardinal_of_nontriviallyNormedField _)
    refine (mk_quotient_le.trans (mk_subtype_le _)).trans ?_
    simp
  have h2 : #(PadicAlgCl ℓ) = 𝔠 := by
    refine le_antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[ℓ] _).trans ?_)
      (h1 ▸ mk_le_of_injective (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective)
    exact max_le h1.le aleph0_le_continuum
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := PadicAlgCl ℓ) (L := ℂ)
    (h2 ▸ aleph0_lt_continuum) (Cardinal.eq.1 (h2.trans mk_complex.symm))
  exact ⟨e⟩

theorem densityOne_of_cofinite {ι : Type} [Infinite ι] {N : ι → ℕ} (fin : ∀ x, {i | N i ≤ x}.Finite)
    {P : ι → Prop} (h : ∀ᶠ i in cofinite, P i) : DensityOne N P := by
  have big : Tendsto (fun x => {i | N i ≤ x}.ncard) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    obtain ⟨s, rfl⟩ := Infinite.exists_subset_card_eq ι n
    filter_upwards [eventually_ge_atTop (s.sup N)] with x hx
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun i hi => (Finset.le_sup hi).trans hx) (fin x)
  have lim := (tendsto_const_nhds (x := ({i | ¬ P i}.ncard : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop.comp big)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using lim.const_sub 1) tendsto_const_nhds ?_
    (.of_forall fun x => div_le_one_of_le₀ (Nat.cast_le.2 ?_) (Nat.cast_nonneg _))
  · filter_upwards [big.eventually_gt_atTop 0] with x hx
    have pos : (0 : ℝ) < {i | N i ≤ x}.ncard := Nat.cast_pos.2 hx
    change _ ≤ ({i | N i ≤ x ∧ P i}.ncard / {i | N i ≤ x}.ncard : ℝ)
    rw [sub_le_iff_le_add, ← add_div, one_le_div pos]
    refine mod_cast (Set.ncard_le_ncard (fun i hi => ?_) (((fin x).subset fun _ h => h.1).union
      (eventually_cofinite.1 h))).trans (Set.ncard_union_le {i | N i ≤ x ∧ P i} _)
    exact (em (P i)).imp (⟨hi, ·⟩) id
  · exact Set.ncard_le_ncard (s := {i | N i ≤ x ∧ P i}) (fun _ h => h.1) (fin x)

theorem finite_primes (x : ℕ) : {p : Nat.Primes | p.val ≤ x}.Finite :=
  (Set.finite_Iic x).preimage Nat.Primes.coe_nat_injective.injOn

theorem tendsto_primes : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop :=
  Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite

def prime : Place ℚ ≃ Nat.Primes := Rat.HeightOneSpectrum.primesEquiv

theorem asIdeal_eq (v : Place ℚ) : v.asIdeal = Ideal.span {((prime v).val : 𝓞 ℚ)} := by
  have h := congrArg (Ideal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm)
    (Rat.HeightOneSpectrum.span_natGenerator v)
  rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.map_symm,
    Ideal.comap_map_of_bijective _ (RingEquiv.bijective _)] at h
  exact h.symm

theorem placeNorm_rat_eq_prime₂ (v : Place ℚ) : ResidueFieldSize v = (prime v).val := by
  rw [ResidueFieldSize, asIdeal_eq, Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  simp

theorem prime_placeNorm_rat₂ (v : Place ℚ) : (ResidueFieldSize v).Prime := placeNorm_rat_eq_prime₂ v ▸ (prime v).2

theorem placeNorm_rat_mem_asIdeal (v : Place ℚ) : (ResidueFieldSize v : 𝓞 ℚ) ∈ v.asIdeal := Ideal.absNorm_mem _

theorem tendsto_placeNorm : Tendsto (ResidueFieldSize (K := ℚ)) cofinite atTop :=
  (tendsto_primes.comp prime.injective.tendsto_cofinite).congr fun v => (placeNorm_rat_eq_prime₂ v).symm

theorem mem_of_liesOver {v : Place ℚ} {P : Ideal (𝓞 (AlgebraicClosure ℚ))} (h : P.LiesOver v.asIdeal) :
    ↑(ResidueFieldSize v) ∈ P := by
  simpa using (Ideal.mem_of_liesOver P v.asIdeal _).1 (placeNorm_rat_mem_asIdeal v)

theorem liesOver_of_mem {v : Place ℚ} {P : Ideal (𝓞 (AlgebraicClosure ℚ))} (hP : P.IsPrime) (h : ↑(ResidueFieldSize v) ∈ P) :
    P.LiesOver v.asIdeal := by
  refine ⟨v.isMaximal.eq_of_le Ideal.IsPrime.ne_top' ?_⟩
  rw [asIdeal_eq, Ideal.span_singleton_le_iff_mem, ← placeNorm_rat_eq_prime₂]
  simpa using h

theorem isFrobeniusAt_iff {v : Place ℚ} {σ : NumberFieldGaloisGroup ℚ} : IsFrobeniusAt v σ ↔ IsFrobenius (ResidueFieldSize v) σ :=
  exists_congr fun _ => and_congr_right fun hP => and_congr ⟨mem_of_liesOver, liesOver_of_mem hP⟩ Iff.rfl

theorem isInertiaAt_iff {v : Place ℚ} {σ : NumberFieldGaloisGroup ℚ} : IsInertiaAt v σ ↔ IsInertia (ResidueFieldSize v) σ :=
  exists_congr fun _ => and_congr_right fun hP => and_congr ⟨mem_of_liesOver, liesOver_of_mem hP⟩ Iff.rfl

theorem eq_of_mem {R : Type} [CommRing R] {P : Ideal R} (hP : P.IsPrime) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : ↑p ∈ P) (h' : ↑q ∈ P) : p = q := by
  by_contra ne
  obtain ⟨a, b, c⟩ : IsCoprime (p : R) q := ((Nat.coprime_primes hp hq).2 ne).cast
  exact hP.one_notMem (c ▸ P.add_mem (P.mul_mem_left _ h) (P.mul_mem_left _ h'))

section
variable {k G : Type} [Field k] [Group G] {d : ℕ}

def ofMatrix (ρ : G →* Matrix (Fin d) (Fin d) k) : Representation k G (Fin d → k) :=
  (Matrix.toLinAlgEquiv' (R := k) (n := Fin d)).toAlgHom.toMonoidHom.comp ρ

theorem ofMatrix_apply (ρ : G →* Matrix (Fin d) (Fin d) k) (σ) : ofMatrix ρ σ = (ρ σ).toLin' := rfl

theorem ofMatrix_eq_one {ρ : G →* Matrix (Fin d) (Fin d) k} {σ} (h : ρ σ = 1) : ofMatrix ρ σ = 1 := by
  rw [ofMatrix_apply, h, Matrix.toLin'_one]; rfl

theorem isContinuous_ofMatrix [TopologicalSpace G] [TopologicalSpace k] [IsTopologicalRing k]
    {ρ : G →* Matrix (Fin d) (Fin d) k} (c : Continuous ρ) : IsContinuous (ofMatrix ρ) :=
  fun _ l => l.continuous_on_pi.comp (c.matrix_mulVec continuous_const)
end

variable {ℓ : ℕ} [Fact ℓ.Prime] {d w : ℕ}

structure IsExample (w : ℕ) (Q : ℕ → ℤ[X]) (ρ : AbsoluteGaloisGroupOfRationals →* Matrix (Fin d) (Fin d) ℚ_[ℓ]) : Prop where
  continuous : Continuous ρ
  unramified : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, IsInertia p σ → ρ σ = 1
  charpoly : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, IsFrobenius p σ → (ρ σ).charpoly = (Q p).map (Int.castRingHom _)
  monic (p) : (Q p).Monic
  degree (p) : (Q p).natDegree = d
  pure : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ z ∈ ((Q p).map (Int.castRingHom ℂ)).roots, ‖z‖ = (p : ℝ) ^ (w / 2 : ℝ)

def polys (Q : ℕ → ℤ[X]) (v : Place ℚ) : ℚ[X] := (Q (ResidueFieldSize v)).map (Int.castRingHom ℚ)

theorem map_polys {k : Type} [Field k] (e : ℚ →+* k) (Q v) : (polys Q v).map e = (Q (ResidueFieldSize v)).map (Int.castRingHom k) := by
  rw [polys, Polynomial.map_map, RingHom.ext_int (e.comp _) (Int.castRingHom k)]

def reps (ρ : AbsoluteGaloisGroupOfRationals →* Matrix (Fin d) (Fin d) ℚ_[ℓ]) : Reps ℓ ℚ ℚ d :=
  fun _ => ofMatrix (G := NumberFieldGaloisGroup ℚ) ((algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).mapMatrix.toMonoidHom.comp ρ)

namespace IsExample
variable {Q : ℕ → ℤ[X]} {ρ : AbsoluteGaloisGroupOfRationals →* Matrix (Fin d) (Fin d) ℚ_[ℓ]} (h : IsExample w Q ρ)
include h

theorem isGaloisRep : IsGaloisRep (ofMatrix ρ) :=
  ⟨isContinuous_ofMatrix h.continuous, h.unramified.mono fun _ u hp σ hσ => ofMatrix_eq_one (u hp σ hσ)⟩

theorem good (p₀ : ℕ) : ∀ᶠ p : ℕ in atTop, p.Prime → Statement.Good p₀ (ofMatrix ρ) p := by
  filter_upwards [h.isGaloisRep.unramified, eventually_ge_atTop p₀, eventually_ne_atTop ℓ] with p u a b hp
  exact ⟨hp, a, b, u hp⟩

theorem coeff_le : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ i,
    |((Q p).coeff i : ℝ)| ≤ ((p : ℝ) ^ (w / 2 : ℝ)) ^ (d - i) * d.choose i := by
  filter_upwards [h.pure] with p pure hp i
  simpa [h.degree] using coeff_le_of_roots_le i (h.monic p) (IsAlgClosed.splits _) fun z hz => (pure hp z hz).le

theorem smallValues :
    SmallValues (fun σ => LinearMap.trace _ _ (ofMatrix ρ σ)) (fun p => -(Q p).nextCoeff) (w / 2) := by
  refine ⟨by positivity, h.charpoly.mono fun p c hp σ hσ => ?_, ?_⟩
  · rw [ofMatrix_apply, Matrix.trace_toLin'_eq, Matrix.trace_eq_neg_charpoly_nextCoeff, c hp σ hσ,
      nextCoeff_map (RingHom.injective_int _)]
    simp
  obtain ⟨N, hN⟩ := eventually_atTop.1 h.coeff_le
  have pos : 0 ≤ ∑ p ∈ Finset.range N, |((Q p).nextCoeff : ℝ)| := by positivity
  refine ⟨d.choose (d - 1) + ∑ p ∈ Finset.range N, |((Q p).nextCoeff : ℝ)|, fun p hp => ?_⟩
  have one : 1 ≤ (p : ℝ) ^ (w / 2 : ℝ) := Real.one_le_rpow (mod_cast hp.one_le) (by positivity)
  have c0 : (0 : ℝ) ≤ d.choose (d - 1) := by positivity
  rw [Int.cast_neg, abs_neg]
  rcases lt_or_ge p N with lt | ge
  · nlinarith [Finset.single_le_sum (f := fun p => |((Q p).nextCoeff : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 lt)]
  rcases d.eq_zero_or_pos with d0 | d0
  · rw [show (Q p).nextCoeff = 0 by simp [nextCoeff, h.degree, d0], Int.cast_zero, abs_zero]
    positivity
  · have := hN p ge hp (d - 1)
    rw [show d - (d - 1) = 1 by omega, pow_one] at this
    rw [nextCoeff_of_natDegree_pos (by rwa [h.degree]), h.degree]
    nlinarith

theorem smallTrace : ∃ C : ℝ, ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ σ, IsFrobenius p σ → SmallTrace (ofMatrix ρ σ) (C * (p : ℝ) ^ (w / 2 : ℝ)) :=
  h.smallValues.bound.imp fun _ b => h.smallValues.eq.mono fun p e hp σ hσ => ⟨_, e hp σ hσ, b p hp⟩

theorem mostlySmall : MostlySmall (ofMatrix ρ) (w / 2) :=
  ⟨by positivity, h.smallTrace.imp fun _ s =>
    densityOne_of_cofinite finite_primes ((tendsto_primes.eventually s).mono fun p s => s p.2)⟩

theorem isGaloisRepK : IsNumberFieldGaloisRepresentation (K := ℚ) (ofMatrix ρ) :=
  ⟨h.isGaloisRep.continuous, (tendsto_placeNorm.eventually h.isGaloisRep.unramified).mono
    fun v u σ hσ => u (prime_placeNorm_rat₂ v) σ (isInertiaAt_iff.1 hσ)⟩

theorem mostlySmallK : MostlySmallOverNumberField (K := ℚ) (ofMatrix ρ) (w / 2) :=
  have : Infinite (Place ℚ) := prime.infinite_iff.2 inferInstance
  ⟨by positivity, h.smallTrace.imp fun _ s => densityOne_of_cofinite
    (fun x => by simpa using eventually_cofinite.1 (tendsto_placeNorm.eventually_gt_atTop x))
    ((tendsto_placeNorm.eventually s).mono fun v s σ hσ => s (prime_placeNorm_rat₂ v) σ (isFrobeniusAt_iff.1 hσ))⟩

theorem eventually_cofinite_good_place₂ (p₀ : ℕ) : ∀ᶠ v in cofinite, IsLargeUnramifiedPlace (K := ℚ) ℓ p₀ (ofMatrix ρ) v := by
  filter_upwards [tendsto_placeNorm.eventually (h.good p₀)] with v g
  obtain ⟨hp, a, b, u⟩ := g (prime_placeNorm_rat₂ v)
  refine ⟨ResidueFieldSize v, hp, a, b, placeNorm_rat_mem_asIdeal v, ?_, fun v' m σ hσ => u σ ?_⟩
  · rw [Rat.numberField_discr]
    exact_mod_cast hp.not_dvd_one
  · rw [eq_of_mem v'.isPrime hp (prime_placeNorm_rat₂ v') m (placeNorm_rat_mem_asIdeal v')]
    exact isInertiaAt_iff.1 hσ

theorem compatible {ℓ' : ℕ} [Fact ℓ'.Prime] {ρ' : AbsoluteGaloisGroupOfRationals →* Matrix (Fin d) (Fin d) ℚ_[ℓ']} (h' : IsExample w Q ρ') :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, IsFrobenius p σ → ∃ Q : ℚ[X],
      (ofMatrix ρ σ).charpoly = Q.map (Rat.castHom _) ∧ (ofMatrix ρ' σ).charpoly = Q.map (Rat.castHom _) := by
  filter_upwards [h.charpoly, h'.charpoly] with p c c' hp σ hσ
  refine ⟨(Q p).map (Int.castRingHom ℚ), ?_, ?_⟩
  · rw [ofMatrix_apply, Matrix.charpoly_toLin', c hp σ hσ, Polynomial.map_map]
    congr 1
  · rw [ofMatrix_apply, Matrix.charpoly_toLin', c' hp σ hσ, Polynomial.map_map]
    congr 1

theorem isSystem : IsSystem (polys Q) (reps ρ) := by
  refine ⟨fun _ => ⟨isContinuous_ofMatrix (h.continuous.matrix_map (continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))), ?_⟩,
    fun ι => ?_, w * d + d, ?_⟩
  · filter_upwards [tendsto_placeNorm.eventually h.unramified] with v u σ hσ
    exact ofMatrix_eq_one ((congrArg (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).mapMatrix
      (u (prime_placeNorm_rat₂ v) σ (isInertiaAt_iff.1 hσ))).trans (map_one _))
  · filter_upwards [tendsto_placeNorm.eventually h.charpoly] with v c σ hσ
    refine (Matrix.charpoly_toLin' _).trans ((Matrix.charpoly_map (ρ σ) (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))).trans ?_)
    rw [c (prime_placeNorm_rat₂ v) σ (isFrobeniusAt_iff.1 hσ), map_polys, Polynomial.map_map]
    exact congrArg (Polynomial.map · _) (RingHom.ext_int _ _)
  · filter_upwards [tendsto_placeNorm.eventually h.coeff_le] with v c i
    simp only [polys, coeff_map, eq_intCast, map_intCast, Complex.norm_intCast]
    refine ⟨isIntegral_algebraMap (R := ℤ), fun _ => (c (prime_placeNorm_rat₂ v) i).trans ?_⟩
    have one : (1 : ℝ) ≤ ResidueFieldSize v := mod_cast (prime_placeNorm_rat₂ v).one_le
    rw [pow_add, pow_mul]
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ _ |>.trans
      (pow_le_pow_right₀ (one_le_pow₀ one) (Nat.sub_le _ _))) ?_ (by positivity) (by positivity)
    · rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le one (half_le_self w.cast_nonneg)
    · exact_mod_cast (Nat.choose_le_two_pow d i).trans (Nat.pow_le_pow_left (prime_placeNorm_rat₂ v).two_le _)

theorem hasWeight : ∃ S, HasWeight (polys Q) S w := by
  refine ⟨(eventually_cofinite.1 (tendsto_placeNorm.eventually h.pure)).toFinset, fun v hv e => ?_⟩
  rw [rootsIn, map_polys]
  rw [Set.Finite.mem_toFinset] at hv
  exact not_not.1 hv (prime_placeNorm_rat₂ v)

end IsExample
end Weights.Examples
