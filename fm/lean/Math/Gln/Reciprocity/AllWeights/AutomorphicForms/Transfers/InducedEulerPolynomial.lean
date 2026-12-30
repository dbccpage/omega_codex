import Mathlib

open NumberField IsDedekindDomain Filter Polynomial

noncomputable section

namespace ReciprocityAllWeights.Euler

def poly (s : Multiset ℂ) : ℂ[X] := (s.map fun a => 1 - C a * X).prod

theorem poly_add (s t : Multiset ℂ) : poly (s + t) = poly s * poly t := by simp [poly]

theorem poly_sum {ι : Type} (T : Finset ι) (s : ι → Multiset ℂ) : poly (∑ i ∈ T, s i) = ∏ i ∈ T, poly (s i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [poly]
  | insert i T h ih => rw [Finset.sum_insert h, Finset.prod_insert h, poly_add, ih]

theorem poly_nthRoots {f : ℕ} (pos : 0 < f) (z : ℂ) : poly (nthRoots f z) = 1 - C z * X ^ f := by
  have monic : (X ^ f - C z : ℂ[X]).Monic := monic_X_pow_sub_C z pos.ne'
  have split := (IsAlgClosed.splits (X ^ f - C z : ℂ[X])).eq_prod_roots_of_monic monic
  have card : (nthRoots f z).card = f := by
    rw [nthRoots, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_X_pow_sub_C]
  refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun x (hx : x ≠ 0) => ?_)
  have value := congrArg (eval x⁻¹) split
  rw [eval_multiset_prod, Multiset.map_map] at value
  have each : (nthRoots f z).map (fun a => eval x (1 - C a * X)) = (nthRoots f z).map fun a => x * eval x⁻¹ (X - C a) :=
    Multiset.map_congr rfl fun a _ => by simp; field_simp
  change eval x (poly _) = _
  rw [poly, eval_multiset_prod, Multiset.map_map]
  refine (congrArg Multiset.prod each).trans ?_
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, card]
  refine (congrArg (x ^ f * ·) value.symm).trans ?_
  simp
  field_simp

theorem poly_bind {f : ℕ} (pos : 0 < f) (s : Multiset ℂ) : poly (s.bind (nthRoots f)) = expand ℂ f (poly s) := by
  induction s using Multiset.induction_on with
  | empty => simp [poly]
  | cons z s ih =>
    rw [Multiset.cons_bind, poly_add, ih, poly_nthRoots pos, ← Multiset.singleton_add, poly_add, map_mul]
    simp [poly]

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem finite_fibre (v : HeightOneSpectrum (𝓞 F)) : {w : HeightOneSpectrum (𝓞 K) | w.under (𝓞 F) = v}.Finite := by
  have := v.isMaximal
  refine Set.Finite.of_finite_image (f := HeightOneSpectrum.asIdeal) ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K)).subset ?_)
    fun _ _ _ _ => HeightOneSpectrum.ext
  rintro _ ⟨w, rfl, rfl⟩
  exact ⟨w.isPrime, ⟨rfl⟩⟩

theorem poly_induced (b : HeightOneSpectrum (𝓞 K) → Multiset ℂ) (v : HeightOneSpectrum (𝓞 F)) :
    poly (∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 K) | w.under (𝓞 F) = v}, (b w).bind (nthRoots (w.asIdeal.inertiaDeg (𝓞 F)))) =
      ∏ᶠ w ∈ {w : HeightOneSpectrum (𝓞 K) | w.under (𝓞 F) = v}, expand ℂ (w.asIdeal.inertiaDeg (𝓞 F)) (poly (b w)) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_fibre v), finprod_mem_eq_finite_toFinset_prod _ (finite_fibre v), poly_sum]
  refine Finset.prod_congr rfl fun w _ => poly_bind ?_ _
  have := w.isPrime
  exact Ideal.inertiaDeg_pos _ _

theorem epsilon_eq_under [Nonempty (HeightOneSpectrum (𝓞 F))] (w : HeightOneSpectrum (𝓞 K)) :
    (Classical.epsilon fun v : HeightOneSpectrum (𝓞 F) =>
      ∀ x : 𝓞 F, x ∈ v.asIdeal ↔ RingOfIntegers.mapRingHom (algebraMap F K) x ∈ w.asIdeal) = w.under (𝓞 F) :=
  HeightOneSpectrum.ext (Ideal.ext (Classical.epsilon_spec (p := fun v : HeightOneSpectrum (𝓞 F) =>
    ∀ x : 𝓞 F, x ∈ v.asIdeal ↔ RingOfIntegers.mapRingHom (algebraMap F K) x ∈ w.asIdeal) ⟨w.under (𝓞 F), fun _ => Iff.rfl⟩))

theorem poly_induced_log (u : HeightOneSpectrum (𝓞 K) → HeightOneSpectrum (𝓞 F)) (hu : ∀ w, u w = w.under (𝓞 F))
    (b b' : HeightOneSpectrum (𝓞 K) → Multiset ℂ) (hb : ∀ w, b' w = b w) (v : HeightOneSpectrum (𝓞 F)) :
    poly (∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 K) | w.under (𝓞 F) = v}, (b w).bind (nthRoots (w.asIdeal.inertiaDeg (𝓞 F)))) =
      ∏ᶠ w ∈ {w | u w = v}, expand ℂ (Nat.log (Ideal.absNorm (u w).asIdeal) (Ideal.absNorm w.asIdeal)) (poly (b' w)) := by
  obtain rfl : u = _ := funext hu
  obtain rfl : b' = b := funext hb
  rw [poly_induced]
  refine finprod_congr fun w => finprod_congr fun _ => ?_
  have := w.isPrime
  have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  rw [← Ideal.absNorm_pow_inertiaDeg (w.under (𝓞 F)).asIdeal w.asIdeal, Nat.log_pow (NumberField.HeightOneSpectrum.one_lt_absNorm _)]

theorem eventually_above {P : HeightOneSpectrum (𝓞 K) → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 F) = v →
      w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ P w := by
  have unramified : ∀ᶠ w : HeightOneSpectrum (𝓞 K) in cofinite, w.asIdeal.ramificationIdx (𝓞 F) = 1 := by
    filter_upwards [(Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 K))).compl_mem_cofinite] with w hw
    exact Ideal.ramificationIdx_eq_one_iff.2 (not_dvd_differentIdeal_iff.1 hw)
  refine ((eventually_cofinite.1 (unramified.and h)).image fun w => w.under (𝓞 F)).eventually_cofinite_notMem.mono fun v out w e => ?_
  by_contra no
  exact out ⟨w, no, e⟩

theorem bind_eq_sum {r : ℕ} (s b : Fin r → Multiset ℂ) (q : ℝ) (x : Fin r → ℝ) (zero : ∀ i, x i = 0) (eq : ∀ i, s i = b i) :
    Finset.univ.val.bind s = ∑ i, (b i).map fun z : ℂ => z * (q ^ (-x i) : ℝ) := by
  obtain rfl : s = b := funext eq
  simp only [zero, neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one, Multiset.map_id']
  rfl

end ReciprocityAllWeights.Euler
