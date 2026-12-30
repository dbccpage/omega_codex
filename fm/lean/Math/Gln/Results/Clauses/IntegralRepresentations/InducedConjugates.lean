import Gln.Results.Clauses.IntegralRepresentations.FunctionalEquationStatements
import Gln.Results.Clauses.IntegralRepresentations.Burnside
import Gln.Results.Clauses.IntegralRepresentations.Flags
import Gln.Results.Clauses.IntegralRepresentations.CompositionSeries
import Gln.Results.Clauses.IntegralRepresentations.PowerSums
import Gln.Results.Clauses.IntegralRepresentations.FrobeniusElements
import Gln.Results.Clauses.IntegralRepresentations.FinitePlaces
import Gln.Results.Clauses.IntegralRepresentations.JordanHolder
import Gln.Results.Clauses.IntegralRepresentations.ScalarDescent
import Gln.Results.Clauses.IntegralRepresentations.TransportOfStructure
import Gln.Results.Clauses.IntegralRepresentations.Towers
import Gln.Results.Clauses.IntegralRepresentations.NumberFieldPrimeSum
import Gln.Results.Clauses.IntegralRepresentations.PadicModel
import Gln.Results.Clauses.IntegralRepresentations.Purity

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open NumberField IsDedekindDomain Polynomial Filter

namespace InducedConjugates
variable {K : Type} [Field K] [NumberField K] {ℓ d : ℕ} [Fact ℓ.Prime]

theorem norm_prime (u : Place ℚ) : (norm u).Prime := by
  obtain ⟨p, hp, hu⟩ := BPlaces.exists_prime u
  have h := BPlaces.norm_dvd hu
  rw [Module.finrank_self, pow_one] at h
  rwa [(Nat.dvd_prime_two_le hp (BPlaces.two_le u)).1 h]

theorem eventually_over {q : Place K → Prop} (h : ∀ᶠ v in cofinite, q v) :
    ∀ᶠ u : Place ℚ in cofinite, ∀ v, LiesOver v (norm u) → q v := by
  obtain ⟨N, hN⟩ := NumberFieldPrimeSum.exists_bound (places K) (eventually_cofinite.1 h)
  filter_upwards [(BPlaces.finite_le (K := ℚ) N).eventually_cofinite_notMem] with u hu v hv
  exact not_not.1 (hN _ (not_le.1 hu).le (norm_prime u) v hv)

theorem eventually_not_dvd {a : ℤ} (ha : a ≠ 0) : ∀ᶠ u : Place ℚ in cofinite, ¬ (norm u : ℤ) ∣ a :=
  (BPlaces.finite_le (K := ℚ) a.natAbs).eventually_cofinite_notMem.mono fun _ hu h =>
    hu (Nat.le_of_dvd (Int.natAbs_pos.2 ha) (Int.natCast_dvd.1 h))

theorem norm_mem {𝔓 : Ideal (𝓞 (AlgebraicClosure K))} {v : Place K} (h : IsPrimeOver 𝔓 v) : (norm v : 𝓞 (AlgebraicClosure K)) ∈ 𝔓 :=
  (TTowers.liesOver_iff h.2 _).1 (TTowers.liesOver_norm v)

section
variable {A B : Type} [CommRing A] [CommRing B] {p : ℕ}

def overProduct (P : Place K → A[X]) (p : ℕ) : A[X] := ∏ᶠ v ∈ {v : Place K | LiesOver v p}, expand A (Nat.log p (norm v)) (P v)

theorem overProduct_eq (P : Place K → A[X]) (hp : p.Prime) :
    overProduct P p = ∏ v ∈ (BPlaces.finite_over hp).toFinset, expand A (Nat.log p (norm v)) (P v) :=
  finprod_mem_eq_finite_toFinset_prod _ _

theorem overProduct_congr {P Q : Place K → A[X]} (h : ∀ v, LiesOver v p → P v = Q v) : overProduct P p = overProduct Q p :=
  finprod_mem_congr rfl fun v hv => by rw [h v hv]

theorem map_overProduct (φ : A →+* B) (P : Place K → A[X]) (hp : p.Prime) :
    (overProduct P p).map φ = overProduct (fun v => (P v).map φ) p := by
  simp only [overProduct_eq _ hp, Polynomial.map_prod, map_expand]

theorem monic_overProduct {P : Place K → A[X]} (hp : p.Prime) (h : ∀ v, LiesOver v p → (P v).Monic) : (overProduct P p).Monic := by
  rw [overProduct_eq _ hp]
  refine monic_prod_of_monic _ _ fun v hv => ?_
  rw [Set.Finite.mem_toFinset] at hv
  obtain ⟨f, hf, hn⟩ := BPlaces.norm_eq_pow v p hp hv
  rw [hn, Nat.log_pow hp.one_lt]
  exact (h v hv).expand hf

theorem isRoot_overProduct [IsDomain A] {P : Place K → A[X]} (hp : p.Prime) {z : A} (h : (overProduct P p).IsRoot z) :
    ∃ v f, LiesOver v p ∧ 0 < f ∧ norm v = p ^ f ∧ (P v).IsRoot (z ^ f) := by
  rw [overProduct_eq _ hp, isRoot_prod] at h
  obtain ⟨v, hv, h⟩ := h
  rw [Set.Finite.mem_toFinset] at hv
  obtain ⟨f, hf, hn⟩ := BPlaces.norm_eq_pow v p hp hv
  rw [hn, Nat.log_pow hp.one_lt, IsRoot, expand_eval] at h
  exact ⟨v, f, hv, hf, hn, h⟩

end

theorem weil_of_pow (ι : PadicAlgCl ℓ →+* ℂ) {p f w : ℕ} (hf : 0 < f) {y : PadicAlgCl ℓ} (hy : IsWeilInteger (p ^ f) w y) {z : ℂ}
    (hz : ι y = z ^ f) : IsIntegral ℤ z ∧ ∀ z' ∈ (minpoly ℚ z).aroots ℂ, ‖z'‖ = (p : ℝ) ^ ((w : ℝ) / 2) := by
  refine ⟨.of_pow hf (hz ▸ map_isIntegral_int ι hy.1), fun z' hz' => ?_⟩
  have hd : minpoly ℚ z ∣ expand ℚ f (minpoly ℚ y) :=
    minpoly.dvd _ _ (by rw [expand_aeval, ← hz, ← LPurity.minpoly_embedding ι, minpoly.aeval])
  have h0 := aeval_eq_zero_of_dvd_aeval_eq_zero hd (mem_aroots.1 hz').2
  rw [expand_aeval] at h0
  have h := hy.2 _ (mem_aroots.2 ⟨minpoly.ne_zero hy.1.tower_top, h0⟩)
  rw [norm_pow, Nat.cast_pow, ← Real.rpow_pow_comm (Nat.cast_nonneg p)] at h
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) hf.ne').1 h

variable (K) in
theorem exists_matches : ∃ (k : IntermediateField ℚ Qbar) (_ : NumberField k),
    Nonempty ((ofField K).Matches (ofSub k)) ∧ k.fixingSubgroup.index = Module.finrank ℚ K := by
  have : IsAlgClosure ℚ (AlgebraicClosure K) := ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ K _⟩
  let φ := IsAlgClosure.equiv ℚ (AlgebraicClosure K) Qbar
  let g : K →ₐ[ℚ] Qbar := φ.toAlgHom.comp (IsScalarTower.toAlgHom ℚ K _)
  let f : K ≃+* g.fieldRange := (AlgEquiv.ofInjectiveField g).toRingEquiv
  have := NumberField.of_ringEquiv _ _ f
  refine ⟨g.fieldRange, this, ⟨TransportOfStructure.matching f φ.toRingEquiv (fun _ => rfl) IntegralRep.discr⟩, ?_⟩
  rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
  exact (AlgEquiv.ofInjectiveField g).toLinearEquiv.finrank_eq.symm

omit [NumberField K] in
theorem exists_rep (R : Gal K →ₜ* Mat d (PadicAlgCl ℓ))
    (h : ∀ᶠ v : Place K in cofinite, ∀ 𝔓, IsPrimeOver 𝔓 v → ∀ σ, InInertiaOf 𝔓 σ → R σ = 1) : ∃ r : Rep K ℓ d, ∀ σ, r.mat σ = R σ :=
  ⟨⟨⟨R.toMonoidHom.toHomUnits, Units.continuous_iff.2 ⟨R.continuous, R.continuous.comp continuous_inv⟩⟩,
    h.mono fun _ hv 𝔓 h𝔓 σ hσ => Units.ext (hv 𝔓 h𝔓 σ hσ)⟩, fun _ => rfl⟩

theorem exists_induced (hI : St_induce_closed) (hC : St_induced_charpoly) (U : Rep K ℓ d) (P : Place K → (PadicAlgCl ℓ)[X])
    (hP : ∀ᶠ v in cofinite, ∀ σ, IsFrobenius v σ → (U.mat σ).charpoly = P v) :
    ∃ r : Rep ℚ ℓ (d * Module.finrank ℚ K), ∀ᶠ u in cofinite, ∀ σ, IsFrobenius u σ → (r.mat σ).charpoly = overProduct P (norm u) := by
  obtain ⟨k, _, ⟨M⟩, hk⟩ := exists_matches K
  have : k.fixingSubgroup.FiniteIndex := ⟨hk ▸ Module.finrank_pos.ne'⟩
  let R : k.fixingSubgroup →ₜ* Mat d (PadicAlgCl ℓ) := U.hom.comp ⟨M.e.symm.toMulEquiv.toMonoidHom, M.e.symm.continuous⟩
  have hR (σ) : R (M.e σ) = U.mat σ := congrArg U.mat (M.e.symm_apply_apply σ)
  obtain ⟨R', htr, hker⟩ := hI AbsoluteGaloisRat k.fixingSubgroup ℓ d R k.fixingSubgroup_isOpen
  have hunr : ∀ᶠ u : Place ℚ in cofinite, (ofSub k).Unram (norm u) :=
    (eventually_not_dvd (discr_ne_zero k)).mono fun u => TTowers.unram (norm_prime u)
  obtain ⟨r, hr⟩ := exists_rep (K := ℚ) R' (by
    filter_upwards [hunr, eventually_over U.unramified] with u hu hU 𝔓 h𝔓 σ hσ
    refine hker σ fun g => ?_
    have hc := NumberFieldPrimeSum.inertQ_conj (p := norm u) (σ := σ) ⟨𝔓, h𝔓.1, norm_mem h𝔓, hσ⟩ g
    refine ⟨hu _ hc, ?_⟩
    obtain ⟨v, hv, hi⟩ := (TTowers.inertQ (k := k) (σ := ⟨_, hu _ hc⟩) (norm_prime u)).1 hc
    obtain ⟨v, rfl⟩ := M.b.surjective v
    obtain ⟨τ, hτ⟩ := M.e.surjective ⟨_, hu _ hc⟩
    obtain ⟨𝔔, h𝔔, hi⟩ := (M.inert v τ).1 (hτ ▸ hi)
    exact (congrArg R hτ).symm.trans ((hR τ).trans (congrArg Units.val (hU v ((M.lies v _).1 hv) 𝔔 h𝔔 τ hi))))
  rw [← hk]
  refine ⟨r, ?_⟩
  filter_upwards [hunr, eventually_over hP] with u hu hU σ ⟨𝔓, h𝔓, hσ⟩
  rw [hr]
  refine (hC k _ _ _ (norm u) R.toMonoidHom R'.toMonoidHom (fun v => P (M.b.symm v)) σ (norm_prime u) hu
    ⟨𝔓, h𝔓.1, norm_mem h𝔓, hσ⟩ htr fun v τ hv hτ => ?_).trans ?_
  · obtain ⟨v, rfl⟩ := M.b.surjective v
    obtain ⟨τ, rfl⟩ := M.e.surjective τ
    rw [Equiv.symm_apply_apply, ← hU v ((M.lies v _).1 hv) τ ((M.frob v τ).1 hτ), ← hR]
    rfl
  · refine (finprod_mem_eq_of_bijOn M.b (M.b.bijOn fun v => M.lies v _) fun v _ => ?_).symm
    rw [Equiv.symm_apply_apply, show norm (M.b v) = norm v from M.norm v]

end InducedConjugates

open InducedConjugates in
theorem adic (h₁ : NumberFieldArithmeticProperties) (h₂ : St_induce_closed) (h₃ : St_induced_charpoly) : St_adic := by
  intro K _ _ ℓ n d w _ ρ U ι hρ hU hw
  have hS := series_facts series flag_charpoly split_unique iso_charpoly subquotient charpoly_of_traces
  obtain ⟨_, R, e, hM⟩ :=
    model h₁ entries restriction hS places irred_map split_unique flag_charpoly series charpoly_of_traces K ℓ n ρ hρ
  obtain ⟨c⟩ := (hS K ℓ).series ρ
  obtain ⟨E, _, P, hP, hμ⟩ := LPurity.exists_field frobenius iso_charpoly (h₁ K).polynomialFields hM ι c hU hw
  have hgood : ∀ᶠ v in cofinite, ρ.IsGood v := eventually_cofinite.2 (BPlaces.good ℓ ρ)
  choose F hF using LPurity.exists_frobenius (K := K) frobenius
  let φ : E ≃+* (ι.comp E.subtype).fieldRange := RingHom.rangeRestrictFieldEquiv _
  refine ⟨(ι.comp E.subtype).fieldRange, fun u => (overProduct P (norm u)).map (φ.toRingHom.comp (algebraMap (𝓞 E) E)),
    .of_ringEquiv _ _ φ, ?_, fun μ => ?_⟩
  · filter_upwards [eventually_over hgood, eventually_over U.unramified] with u hg hu
    have hp := norm_prime u
    have h : U.inducedPolynomial ι (norm u) = overProduct (fun v => (U.mat (F v)).charpoly.map ι) (norm u) :=
      overProduct_congr fun v hv => by rw [(«local» K ℓ d U v).2 _ (hu v hv) (hF v)]
    rw [h]
    refine ⟨?_, monic_overProduct hp fun v _ => (Matrix.charpoly_monic _).map ι, fun z hz => ?_⟩
    · rw [Polynomial.map_map, map_overProduct _ _ hp]
      refine overProduct_congr fun v hv => ?_
      rw [hP v _ (hg v hv) (hF v), Polynomial.map_map]
      rfl
    · obtain ⟨v, f, hv, hf, hn, hz⟩ := isRoot_overProduct hp (isRoot_of_mem_roots hz)
      rw [← mem_roots ((Matrix.charpoly_monic _).map ι).ne_zero, (IsAlgClosed.splits _).roots_map ι, Multiset.mem_map] at hz
      obtain ⟨y, hy, hz⟩ := hz
      exact weil_of_pow ι hf (hn ▸ hw v _ (hg v hv) (hF v) y hy) hz
  · obtain ⟨j, hj⟩ := hμ (μ.comp φ.toRingHom)
    obtain rfl : c.dim j = d := by
      have := BPlaces.infinite (K := K)
      obtain ⟨v, hv⟩ := hgood.exists
      have h := congrArg natDegree (hj v _ hv (hF v))
      have h' := congrArg natDegree (hP v _ hv (hF v))
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, ← Polynomial.map_map, natDegree_map] at h h'
      exact h.trans h'.symm
    obtain ⟨r, hr⟩ := exists_induced h₂ h₃ (c.factor j) _ (hgood.mono fun v hv σ => hj v σ hv)
    refine ⟨r, hr.mono fun u hu σ hσ => ?_⟩
    rw [hu σ hσ, Polynomial.map_map, map_overProduct _ _ (norm_prime u), RingHom.comp_assoc]

end MainClauses.IntegralRep
