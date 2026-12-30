import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.Family

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open Filter Topology MvPolynomial ShtukaTheory.Abelian.Reference Module

namespace ChartNoetherNormalisation
variable {m e : ℕ} {I : Ideal (MvPolynomial (Fin m) ℚ)} {h : Fin e → MvPolynomial (Fin m) ℚ}

def lin (M : Fin e × Fin m → ℂ) : (Fin m → ℂ) →ₗ[ℂ] Fin e → ℂ := Matrix.toLin' (Matrix.of fun j k => M (j, k))

theorem lin_apply (M : Fin e × Fin m → ℂ) (x j) : lin M x j = ∑ k, M (j, k) * x k := rfl

theorem lin_surjective (T : (Fin m → ℂ) →ₗ[ℂ] Fin e → ℂ) : ∃ M, lin M = T :=
  ⟨fun p => LinearMap.toMatrix' T p.1 p.2, Matrix.toLin'_toMatrix' T⟩

section Linear
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem exists_lin (A S : V →ₗ[ℂ] Fin e → ℂ) {D : V →ₗ[ℂ] Fin m → ℂ} (hD : Function.Injective D) :
    ∃ M, A + lin M ∘ₗ D = S := by
  obtain ⟨L, hL⟩ := D.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hD)
  obtain ⟨M, hM⟩ := lin_surjective ((S - A) ∘ₗ L)
  exact ⟨M, by rw [hM, LinearMap.comp_assoc, hL, LinearMap.comp_id, add_sub_cancel]⟩

theorem exists_rat [FiniteDimensional ℂ V] (A : V →ₗ[ℂ] Fin e → ℂ) (D : V →ₗ[ℂ] Fin m → ℂ) {M₀ : Fin e × Fin m → ℂ}
    (H : Function.Injective (A + lin M₀ ∘ₗ D)) :
    ∃ M : Fin e × Fin m → ℚ, Function.Injective (A + lin (fun p => M p) ∘ₗ D) := by
  obtain ⟨R, hR⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 H)
  let b := finBasis ℂ V
  let P : MvPolynomial (Fin e × Fin m) ℂ := Matrix.det (Matrix.of fun a c =>
    ∑ j, C (b.repr (R (Pi.single j 1)) a) * (C (A (b c) j) + ∑ k, X (j, k) * C (D (b c) k)))
  have hP (M) : eval M P = LinearMap.det (R ∘ₗ (A + lin M ∘ₗ D)) := by
    rw [← LinearMap.det_toMatrix b, RingHom.map_det]
    congr 1
    ext a c
    rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, pi_eq_sum_univ' ((A + lin M ∘ₗ D) (b c))]
    simp [lin_apply, mul_comm]
  by_contra! no
  have : P = 0 := funext_set (fun _ => Set.range ((↑) : ℚ → ℂ))
    (fun _ => Set.infinite_range_of_injective Rat.cast_injective) fun x hx => by
      choose M hM using fun p => hx p trivial
      obtain rfl : (fun p => (M p : ℂ)) = x := _root_.funext hM
      rw [hP, map_zero, LinearMap.det_eq_zero_iff_ker_ne_bot]
      exact fun k => no M (Function.Injective.of_comp (f := R) (LinearMap.ker_eq_bot.1 k))
  have := hP M₀
  simp_all

end Linear

def pr (h : Fin e → MvPolynomial (Fin m) ℚ) (M : Fin e × Fin m → ℂ) (x : Fin m → ℂ) : Fin e → ℂ :=
  (fun j => aeval x (h j)) + lin M x

theorem finite_fibre (H : Approx.Integral I h) (M : Fin e × Fin m → ℂ) (u : Fin e → ℂ) :
    {x ∈ zeroLocus ℂ I | pr h M x = u}.Finite := by
  choose P mon root using H
  let t : Approx.Par e m → ℂ := Sum.elim u M
  refine (Set.Finite.pi' fun k => Polynomial.finite_setOf_isRoot ((mon k).map (aeval t).toRingHom).ne_zero).subset ?_
  rintro x ⟨o, rfl⟩ k
  refine (Polynomial.eval_map ..).trans (root k ℂ t x ⟨o, ?_⟩)
  ext (j | j) <;> rfl

section Analytic
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {Ψ : V → Fin m → ℂ} {v : V}

theorem strict (h : Fin e → MvPolynomial (Fin m) ℚ) (an : AnalyticAt ℂ Ψ v) : ∃ A : V →ₗ[ℂ] Fin e → ℂ, ∀ M,
    HasStrictFDerivAt (fun u => pr h M (Ψ u)) (A + lin M ∘ₗ (fderiv ℂ Ψ v).toLinearMap).toContinuousLinearMap v := by
  have a : AnalyticAt ℂ (fun u j => aeval (Ψ u) (h j)) v :=
    analyticAt_pi_iff.2 fun j => .aeval_mvPolynomial (analyticAt_pi_iff.1 an) (h j)
  refine ⟨(fderiv ℂ (fun u j => aeval (Ψ u) (h j)) v).toLinearMap, fun M => ?_⟩
  exact a.hasStrictFDerivAt.add ((lin M).toContinuousLinearMap.hasStrictFDerivAt.comp v an.hasStrictFDerivAt)

theorem finrank_le (H : Approx.Integral I h) (an : AnalyticAt ℂ Ψ v) (inj : Function.Injective (fderiv ℂ Ψ v))
    (on : ∀ᶠ u in 𝓝 v, Ψ u ∈ zeroLocus ℂ I) : finrank ℂ V ≤ e := by
  by_contra! lt
  have := FiniteDimensional.complete ℂ V
  obtain ⟨i, hi⟩ := (finrank_le_iff_exists_linearMap (R := ℂ) (M := (Fin e → ℂ) × ℂ) (M' := V)).1 (by simpa using lt)
  obtain ⟨S, hS⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  obtain ⟨L, hL⟩ := (fderiv ℂ Ψ v).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  obtain ⟨A, hA⟩ := strict h an
  obtain ⟨M, hM⟩ := exists_lin A (.fst _ _ _ ∘ₗ S) (D := (fderiv ℂ Ψ v).toLinearMap) inj
  let l := (LinearMap.snd _ _ _ ∘ₗ S ∘ₗ L).toContinuousLinearMap
  have G := ((hA M).prodMk (l.hasStrictFDerivAt.comp v an.hasStrictFDerivAt)).map_nhds_eq_of_surj (by
    rw [hM, LinearMap.range_eq_top]
    refine fun y => ⟨i y, ?_⟩
    have a : S (i y) = y := LinearMap.congr_fun hS y
    have b : L (fderiv ℂ Ψ v (i y)) = i y := LinearMap.congr_fun hL (i y)
    simp [l, a, b])
  have near := (Continuous.prodMk_right (pr h M (Ψ v))).continuousAt.preimage_mem_nhds (x := l (Ψ v))
    (G.ge (image_mem_map on))
  refine infinite_of_mem_nhds _ near (((finite_fibre H M (pr h M (Ψ v))).image l).subset ?_)
  rintro w ⟨u, o, eq⟩
  exact ⟨Ψ u, ⟨o, congrArg Prod.fst eq⟩, congrArg Prod.snd eq⟩

theorem exists_injOn {F : V → Fin e → ℂ} {T : V →ₗ[ℂ] Fin e → ℂ} (d : HasStrictFDerivAt F T.toContinuousLinearMap v)
    (inj : Function.Injective T) : ∃ N ∈ 𝓝 v, Set.InjOn F N := by
  have := FiniteDimensional.complete ℂ V
  obtain ⟨R, hR⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  have G : HasStrictFDerivAt (fun u => R (F u)) (ContinuousLinearEquiv.refl ℂ V : V →L[ℂ] V) v :=
    (R.toContinuousLinearMap.hasStrictFDerivAt.comp v d).congr_fderiv
      (ContinuousLinearMap.ext fun u => LinearMap.congr_fun hR u)
  refine ⟨_, G.eventually_left_inverse, fun a ha b hb eq => ?_⟩
  exact Eq.trans (Eq.symm ha) (Eq.trans (congrArg (fun y => G.localInverse _ _ _ (R y)) eq) hb)

end Analytic

def poly (h : Fin e → MvPolynomial (Fin m) ℚ) (M : Fin e × Fin m → ℚ) (j : Fin e) : MvPolynomial (Fin m) ℚ :=
  h j + ∑ k, C (M (j, k)) * X k

theorem integral (H : Approx.Integral I h) (M : Fin e × Fin m → ℚ) :
    ((Ideal.Quotient.mkₐ ℚ I).comp (aeval (poly h M))).toRingHom.IsIntegral := by
  set q := Ideal.Quotient.mkₐ ℚ I
  set φ := q.comp (aeval (poly h M)) with hφ
  have hq (f) : aeval (fun k => q (X k)) f = q f := (AlgHom.congr_fun (aeval_unique q) f).symm
  have int (k) : φ.toRingHom.IsIntegralElem (q (X k)) := by
    obtain ⟨P, mon, root⟩ := H k
    let s : Approx.Par e m → MvPolynomial (Fin e) ℚ := Sum.elim X fun p => C (M p)
    refine ⟨P.map (aeval s).toRingHom, mon.map _, ?_⟩
    rw [Polynomial.eval₂_map, Approx.Family.comp_rat]
    refine root _ _ (fun k => q (X k)) ⟨fun f hf => (hq f).trans (Ideal.Quotient.eq_zero_iff_mem.2 hf), ?_⟩
    ext (j | j)
    · change aeval _ (h j) + ∑ k, φ (C (M (j, k))) * q (X k) = φ (X j)
      rw [hq, hφ]
      simp only [AlgHom.comp_apply, aeval_X, aeval_C, poly, map_add, map_sum, map_mul, algebraMap_eq]
    · rfl
  intro a
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℚ I a
  change φ.toRingHom.IsIntegralElem (q f)
  induction f using MvPolynomial.induction_on with
  | C c =>
    have : q (C c) = φ.toRingHom (C c) := (q.commutes c).trans (φ.commutes c).symm
    rw [this]
    exact φ.toRingHom.isIntegralElem_map
  | add f g a b => rw [map_add]; exact a.add _ b
  | mul_X f k a => rw [map_mul]; exact a.mul _ (int k)

theorem injective {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A] (φ : MvPolynomial (Fin e) ℚ →ₐ[ℚ] A)
    (int : φ.toRingHom.IsIntegral) {π : Fin e → A} (ind : AlgebraicIndependent ℚ π) : Function.Injective φ := by
  obtain ⟨u, rfl⟩ : ∃ u, φ = aeval u := ⟨_, aeval_unique φ⟩
  let R := Algebra.adjoin ℚ (Set.range u)
  let r (i) : R := ⟨u i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have : Algebra.IsIntegral R A := by
    refine ⟨fun a => ?_⟩
    obtain ⟨P, mon, root⟩ := int a
    refine ⟨P.map (aeval r).toRingHom, mon.map _, ?_⟩
    rwa [Polynomial.eval₂_map, Approx.Family.comp_rat]
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ u ind.cardinalMk_le_trdeg).1

end ChartNoetherNormalisation

open ChartNoetherNormalisation in
theorem proj : StProj := by
  rintro m I _ prime ⟨V, _, _, _, Ψ, v, an, rfl, inj, on, onto⟩
  obtain ⟨e, h, π, H, ind⟩ := Approx.Family.exists_integral (I := I) (Ideal.Quotient.mkₐ ℚ I) Ideal.Quotient.mk_surjective
    fun f => Ideal.Quotient.eq_zero_iff_mem.1
  obtain ⟨S, hS⟩ := (finrank_le_iff_exists_linearMap (R := ℂ) (M := V) (M' := Fin e → ℂ)).1
    (by simpa using finrank_le H an inj on)
  obtain ⟨A, hA⟩ := strict h an
  obtain ⟨M₀, rfl⟩ := exists_lin A S (D := (fderiv ℂ Ψ v).toLinearMap) inj
  obtain ⟨M, hM⟩ := exists_rat A _ hS
  obtain ⟨N, hN, injOn⟩ := exists_injOn (hA _) hM
  refine ⟨e, poly h M, injective _ (integral H M) ind, integral H M, Ψ '' N, onto (image_mem_map hN), ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ eq
  have key (x : Fin m → ℂ) : pr h (fun p => M p) x = fun i => aeval x (poly h M i) := by
    ext j
    simp [pr, poly, lin_apply]
  exact congrArg Ψ (injOn ha hb ((key _).trans (eq.trans (key _).symm)))

end AbelianMotives.ClassicalResults₂.SiegelFamily
