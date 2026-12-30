import Mathlib
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open Filter Topology

namespace NoetherNormalisationEtale
open Polynomial

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

theorem exists_lift_of_injective [IsDomain R] [IsDomain A] [Algebra.IsIntegral R A] [FaithfulSMul R A] (τ : R →+* ℂ)
    (h : Function.Injective τ) : ∃ ψ : A →+* ℂ, ∀ r, ψ (algebraMap R A r) = τ r := by
  let : Algebra R ℂ := τ.toAlgebra
  have : FaithfulSMul R ℂ := (faithfulSMul_iff_algebraMap_injective _ _).2 h
  let l : A →ₐ[R] ℂ := IsAlgClosed.lift
  exact ⟨l.toRingHom, l.commutes⟩

theorem exists_lift [Algebra.IsIntegral R A] (τ : R →+* ℂ) (h : ∀ r, algebraMap R A r = 0 → τ r = 0) :
    ∃ ψ : A →+* ℂ, ∀ r, ψ (algebraMap R A r) = τ r := by
  have := RingHom.ker_isPrime τ
  obtain ⟨Q, -, hQ, hQ'⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker τ) (⊥ : Ideal A)
    (fun r hr => h r (by simpa [Ideal.mem_comap] using hr))
  have : Q.LiesOver (RingHom.ker τ) := ⟨hQ'.symm⟩
  have : Algebra.IsIntegral (R ⧸ RingHom.ker τ) (A ⧸ Q) := Algebra.IsIntegral.tower_top (R := R)
  obtain ⟨l, hl⟩ := exists_lift_of_injective (A := A ⧸ Q) (RingHom.kerLift τ) (RingHom.kerLift_injective τ)
  exact ⟨l.comp (Ideal.Quotient.mk Q), fun r => hl (Ideal.Quotient.mk _ r)⟩

theorem finite_algHom [Algebra R ℂ] [Module.Finite R A] : Finite (A →ₐ[R] ℂ) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := A)
  choose p hp hp0 using fun a : A => Algebra.IsIntegral.isIntegral (R := R) a
  refine Finite.of_injective (fun (ψ : A →ₐ[R] ℂ) (a : s) => (⟨ψ a, (hp a).mem_rootSet.2 ?_⟩ : (p a).rootSet ℂ)) ?_
  · rw [aeval_algHom_apply, aeval_def, hp0, map_zero]
  · intro ψ ψ' h
    apply AlgHom.toLinearMap_injective
    exact LinearMap.ext_on hs fun a ha => congrArg Subtype.val (congrFun h ⟨a, ha⟩)

theorem map_aeval (ψ : A →+* ℂ) (σ : R →+* ℂ) (h : ∀ r, ψ (algebraMap R A r) = σ r) (p : R[X]) (a : A) :
    ψ (aeval a p) = (p.map σ).eval (ψ a) := by
  rw [aeval_def, hom_eval₂, eval_map]
  congr 1
  exact RingHom.ext h

theorem exists_limit [Algebra.IsIntegral R A] {S : Type} (F : Ultrafilter S) (ψ : S → A →+* ℂ) (c : R → ℂ)
    (h : ∀ r, Tendsto (fun s => ψ s (algebraMap R A r)) F (𝓝 (c r))) :
    ∃ χ : A →+* ℂ, ∀ a, Tendsto (fun s => ψ s a) F (𝓝 (χ a)) := by
  have key : ∀ a, ∃ x, Tendsto (fun s => ψ s a) F (𝓝 x) := by
    intro a
    obtain ⟨p, hp, hp0⟩ := Algebra.IsIntegral.isIntegral (R := R) a
    obtain ⟨C, hC⟩ : ∃ C : NNReal, ∀ i ∈ Finset.range p.natDegree, ‖c (p.coeff i)‖₊ < C :=
      ⟨(Finset.range p.natDegree).sup (fun i => ‖c (p.coeff i)‖₊) + 1, fun i hi =>
        lt_of_le_of_lt (Finset.le_sup (f := fun i => ‖c (p.coeff i)‖₊) hi) (lt_add_one _)⟩
    have ev : ∀ᶠ s in F, ∀ i ∈ Finset.range p.natDegree, ‖ψ s (algebraMap R A (p.coeff i))‖₊ < C :=
      (eventually_all_finset _).2 fun i hi => (h _).nnnorm.eventually_lt_const (hC i hi)
    have bd : ∀ᶠ s in F, ψ s a ∈ Metric.closedBall (0 : ℂ) (C + 1) := by
      filter_upwards [ev] with s hs
      have hm := hp.map ((ψ s).comp (algebraMap R A))
      have hr : (p.map ((ψ s).comp (algebraMap R A))).IsRoot (ψ s a) := by
        rw [IsRoot.def, ← map_aeval (ψ s) ((ψ s).comp (algebraMap R A)) (fun _ => rfl), aeval_def, hp0, map_zero]
      have h1 := hr.norm_lt_cauchyBound hm.ne_zero
      rw [cauchyBound, hm.leadingCoeff, hp.natDegree_map, nnnorm_one, div_one] at h1
      have h2 : (Finset.range p.natDegree).sup
          (fun i => ‖(p.map ((ψ s).comp (algebraMap R A))).coeff i‖₊) ≤ C :=
        Finset.sup_le fun i hi => by rw [coeff_map]; exact (hs i hi).le
      have h3 : ‖ψ s a‖₊ ≤ C + 1 := h1.le.trans (by gcongr)
      rw [mem_closedBall_zero_iff]
      exact_mod_cast h3
    obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ) (C + 1)).ultrafilter_le_nhds' (F.map fun s => ψ s a) bd
    exact ⟨x, hx⟩
  choose χ hχ using key
  refine ⟨{ toFun := χ, map_one' := ?_, map_zero' := ?_, map_mul' := fun a b => ?_, map_add' := fun a b => ?_ }, hχ⟩
  · exact tendsto_nhds_unique (hχ 1) (by simp)
  · exact tendsto_nhds_unique (hχ (a * b)) (by simpa using (hχ a).mul (hχ b))
  · exact tendsto_nhds_unique (hχ 0) (by simp)
  · exact tendsto_nhds_unique (hχ (a + b)) (by simpa using (hχ a).add (hχ b))

theorem exists_nodal {n : ℕ} {p : ℂ[X]} (hp : p.Monic) (hn : p.natDegree = n) :
    ∃ a : Fin n → ℂ, p = Lagrange.nodal Finset.univ a := by
  have h1 := (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
  have h2 : p.roots.toList.length = n := by
    rw [Multiset.length_toList, ← hn, (IsAlgClosed.splits p).natDegree_eq_card_roots]
  subst h2
  refine ⟨p.roots.toList.get, ?_⟩
  rw [Lagrange.nodal]
  conv_lhs => rw [h1, ← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe]
  exact (Fin.prod_univ_fun_getElem _ (fun x => X - C x)).symm

theorem deriv_nodal {n : ℕ} (a : Fin n → ℂ) (i : Fin n) :
    (derivative (Lagrange.nodal Finset.univ a)).eval (a i) = 0 ↔ ∃ j, j ≠ i ∧ a i = a j := by
  rw [Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ i), Lagrange.eval_nodal, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

variable [IsDomain R] [IsDomain A] [IsIntegrallyClosed R] [FaithfulSMul R A]

theorem exists_point [Algebra.IsIntegral R A] (u : A) (σ : R →+* ℂ) (a : ℂ) (ha : ((minpoly R u).map σ).eval a = 0) :
    ∃ ψ : A →+* ℂ, (∀ r, ψ (algebraMap R A r) = σ r) ∧ ψ u = a := by
  let : Algebra R[X] A := (aeval (R := R) u).toRingHom.toAlgebra
  have : IsScalarTower R R[X] A := .of_algebraMap_eq fun r => ((aeval (R := R) u).commutes r).symm
  have : Algebra.IsIntegral R[X] A := Algebra.IsIntegral.tower_top (R := R)
  obtain ⟨ψ, hψ⟩ := exists_lift (A := A) (eval₂RingHom σ a) fun p hp => by
    obtain ⟨q, rfl⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral (R := R) u) (p := p) hp
    rw [eval_map] at ha
    rw [map_mul, coe_eval₂RingHom, ha, zero_mul]
  have hψ' : ∀ p : R[X], ψ (aeval u p) = eval₂ σ a p := hψ
  exact ⟨ψ, fun r => by simpa using hψ' (C r), by simpa using hψ' X⟩

theorem simple_root [Algebra.IsIntegral R A] {S : Type} (F : Ultrafilter S) (σ : S → R →+* ℂ) (φ : A →+* ℂ)
    (hσ : ∀ r, Tendsto (fun s => σ s r) F (𝓝 (φ (algebraMap R A r)))) (u : A) (Δ : R)
    (hΔ : aeval u (derivative (minpoly R u)) ∣ algebraMap R A Δ) (hne : ∀ᶠ s in F, σ s Δ ≠ 0)
    (sep : ∀ ψ : A →+* ℂ, (∀ r, ψ (algebraMap R A r) = φ (algebraMap R A r)) → ψ u = φ u → ψ = φ)
    (inj : ∀ ψ ψ' : S → A →+* ℂ, (∀ s r, ψ s (algebraMap R A r) = ψ' s (algebraMap R A r)) →
      (∀ a, Tendsto (fun s => ψ s a) F (𝓝 (φ a))) → (∀ a, Tendsto (fun s => ψ' s a) F (𝓝 (φ a))) →
      ∀ᶠ s in F, ψ s = ψ' s) :
    φ (aeval u (derivative (minpoly R u))) ≠ 0 := by
  intro h0
  have hm : (minpoly R u).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral u)
  choose a ha using fun s => exists_nodal (hm.map (σ s)) (hm.natDegree_map _)
  choose ψ hψ hψu using fun i s => exists_point u (σ s) (a s i)
    (by rw [ha s]; exact Lagrange.eval_nodal_at_node (Finset.mem_univ i))
  choose χ hχ using fun i => exists_limit F (ψ i) (fun r => φ (algebraMap R A r))
    (fun r => by simpa only [hψ] using hσ r)
  have hχφ : ∀ i r, χ i (algebraMap R A r) = φ (algebraMap R A r) := fun i r =>
    tendsto_nhds_unique (hχ i _) (by simpa only [hψ] using hσ r)
  have hP : (minpoly R u).map (φ.comp (algebraMap R A)) = Lagrange.nodal Finset.univ fun i => χ i u := by
    refine Polynomial.funext fun w => ?_
    have t1 : Tendsto (fun s => ((minpoly R u).map (σ s)).eval w) F
        (𝓝 (((minpoly R u).map (φ.comp (algebraMap R A))).eval w)) := by
      simp only [eval_map, eval₂_eq_sum_range]
      exact tendsto_finsetSum _ fun i _ => (hσ _).mul_const _
    refine tendsto_nhds_unique t1 ?_
    simp only [ha, Lagrange.eval_nodal]
    exact tendsto_finsetProd _ fun i _ => Tendsto.const_sub _ (by simpa only [hψu] using hχ i u)
  have e1 := map_aeval φ (φ.comp (algebraMap R A)) (fun _ => rfl) (minpoly R u) u
  rw [minpoly.aeval, map_zero, hP, Lagrange.eval_nodal, eq_comm, Finset.prod_eq_zero_iff] at e1
  obtain ⟨i, -, hi⟩ := e1
  rw [sub_eq_zero] at hi
  rw [map_aeval φ (φ.comp (algebraMap R A)) (fun _ => rfl), ← derivative_map, hP, hi] at h0
  obtain ⟨j, hji, hj⟩ := (deriv_nodal (fun i => χ i u) i).1 h0
  have ci := sep _ (hχφ i) hi.symm
  have cj := sep _ (hχφ j) (hj.symm.trans hi.symm)
  have ev := inj (ψ i) (ψ j) (fun s r => by rw [hψ, hψ]) (ci ▸ hχ i) (cj ▸ hχ j)
  obtain ⟨s, hs, hs'⟩ := (ev.and hne).exists
  apply hs'
  obtain ⟨b, hb⟩ := hΔ
  rw [← hψ i s, hb, map_mul, map_aeval _ _ (hψ i s), ← derivative_map, ha s, hψu,
    (deriv_nodal (a s) i).2 ⟨j, hji, by rw [← hψu, ← hψu, hs]⟩, zero_mul]

theorem exists_dvd [CharZero R] [Algebra.IsIntegral R A] (u : A) :
    ∃ Δ : R, Δ ≠ 0 ∧ aeval u (derivative (minpoly R u)) ∣ algebraMap R A Δ := by
  have hu := Algebra.IsIntegral.isIntegral (R := R) u
  refine (Algebra.IsIntegral.isIntegral (R := R) _).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero fun h => ?_)
  have h1 : derivative (minpoly R u) ≠ 0 := fun h' =>
    (minpoly.natDegree_pos hu).ne' (derivative_eq_zero.1 h')
  exact (minpoly.IsIntegrallyClosed.degree_le_of_ne_zero h1 h).not_gt (degree_derivative_lt (minpoly.ne_zero hu))

theorem exists_primitive [Algebra ℚ R] [Algebra ℚ A] [IsScalarTower ℚ R A] [Module.Finite R A] {ι : Type} [Finite ι]
    (W : ι → Submodule ℚ A) (hW : ∀ i, W i ≠ ⊤) : ∃ u : A, (∀ i, u ∉ W i) ∧
      ∀ y : A, ∃ g : R[X], aeval u (derivative (minpoly R u)) * y = aeval u g := by
  let K := FractionRing R
  let L := FractionRing A
  let : Algebra K L := FractionRing.liftAlgebra R L
  have : IsScalarTower R K L := FractionRing.isScalarTower_liftAlgebra R L
  have : FiniteDimensional K L := inferInstance
  have : CharZero R := algebraRat.charZero R
  have : CharZero K := IsFractionRing.charZero_of_isFractionRing R
  have := Field.finite_intermediateField_of_exists_primitive_element K L (Field.exists_primitive_element K L)
  let V : {M : IntermediateField K L // M ≠ ⊤} → Submodule ℚ A := fun M =>
    ((M.1.toSubalgebra.toSubmodule.restrictScalars R).comap (IsScalarTower.toAlgHom R A L).toLinearMap).restrictScalars ℚ
  have mV : ∀ M a, a ∈ V M ↔ algebraMap A L a ∈ M.1 := fun M a => Iff.rfl
  have hV : ∀ M, V M ≠ ⊤ := fun M h => M.2 (eq_top_iff.2 fun x _ => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective A x
    exact div_mem ((mV M a).1 (h ▸ Submodule.mem_top)) ((mV M b).1 (h ▸ Submodule.mem_top)))
  obtain ⟨u, hu⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (Sum.elim W V) (by rintro (i | M); exacts [hW i, hV M])
  refine ⟨u, fun i => hu (.inl i), fun y => ?_⟩
  have top : IntermediateField.adjoin K {algebraMap A L u} = ⊤ := by
    by_contra h
    exact hu (.inr ⟨_, h⟩) ((mV _ _).2 (IntermediateField.mem_adjoin_simple_self K _))
  rw [IntermediateField.adjoin_eq_top_iff, Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top] at top
  have hu' := Algebra.IsIntegral.isIntegral (R := R) u
  have hmin := minpoly.isIntegrallyClosed_eq_field_fractions K L hu'
  obtain ⟨g, hg, hg'⟩ := exists_derivative_mul_eq_and_isIntegral_coeff
    (φ := (aeval (R := K) (algebraMap A L u)).restrictScalars R) top (f := minpoly K (algebraMap A L u))
    (minpoly.monic (Algebra.IsIntegral.isIntegral _)) (fun i => by rw [hmin, coeff_map]; exact isIntegral_algebraMap)
    (minpoly.ker_aeval_eq_span_minpoly K _) (y := algebraMap A L y)
    (Algebra.IsIntegral.isIntegral (R := R) y).algebraMap
  obtain ⟨q, rfl⟩ := (mem_lifts (f := algebraMap R K) g).1
    ((lifts_iff_coeff_lifts g).2 fun n => IsIntegrallyClosed.isIntegral_iff.1 (hg' n))
  refine ⟨q, IsFractionRing.injective A L ?_⟩
  rw [hmin, derivative_map] at hg
  simpa only [AlgHom.coe_restrictScalars', aeval_map_algebraMap, aeval_algebraMap_apply, map_mul] using hg

theorem smooth_away [Algebra.IsIntegral R A] (u : A)
    (h : ∀ y : A, ∃ g : R[X], aeval u (derivative (minpoly R u)) * y = aeval u g) :
    Algebra.FormallySmooth R (Localization.Away (aeval u (derivative (minpoly R u)))) := by
  have hu := Algebra.IsIntegral.isIntegral (R := R) u
  let P : StandardEtalePair R := ⟨minpoly R u, minpoly.monic hu, derivative (minpoly R u), 1, 0, 1, by simp⟩
  set f := aeval u (derivative (minpoly R u)) with hf
  let l : AdjoinRoot P.f →ₐ[R] A := AdjoinRoot.liftAlgHom _ (Algebra.ofId R A) u (minpoly.aeval R u)
  have hl : ∀ p, l (AdjoinRoot.mk P.f p) = aeval u p := fun p => rfl
  have li : Function.Injective l := (injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    exact AdjoinRoot.mk_eq_zero.2 (minpoly.isIntegrallyClosed_dvd hu hx)
  let : Algebra (AdjoinRoot P.f) A := l.toRingHom.toAlgebra
  have : IsScalarTower R (AdjoinRoot P.f) A := .of_algebraMap_eq fun r => (l.commutes r).symm
  have am : ∀ x, algebraMap (AdjoinRoot P.f) (Localization.Away f) x = algebraMap A _ (l x) := fun x => rfl
  have lg : l (AdjoinRoot.mk P.f P.g) = f := rfl
  have : IsLocalization.Away (AdjoinRoot.mk P.f P.g) (Localization.Away f) := by
    refine IsLocalization.Away.mk _ ?_ (fun s => ?_) fun a b hab => ?_
    · rw [am, lg]; exact IsLocalization.Away.algebraMap_isUnit f
    · obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj f s
      obtain ⟨g, hg⟩ := h a
      refine ⟨n + 1, AdjoinRoot.mk P.f g, ?_⟩
      rw [am, am, lg, hl, ← hg, map_mul, ← ha]; ring
    · rw [am, am] at hab
      obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq f hab
      exact ⟨n, li (by simpa only [map_mul, map_pow, lg] using hn)⟩
  exact .of_equiv (P.equivAwayAdjoinRoot.trans ((IsLocalization.algEquiv (.powers (AdjoinRoot.mk P.f P.g))
    (Localization.Away (AdjoinRoot.mk P.f P.g)) (Localization.Away f)).restrictScalars R))

theorem exists_separating [Algebra ℚ R] [Algebra ℚ A] [IsScalarTower ℚ R A] [Module.Finite R A] (φ : A →+* ℂ) :
    ∃ u : A, (∀ ψ : A →+* ℂ, (∀ r, ψ (algebraMap R A r) = φ (algebraMap R A r)) → ψ u = φ u → ψ = φ) ∧
      Algebra.FormallySmooth R (Localization.Away (aeval u (derivative (minpoly R u)))) := by
  let : Algebra R ℂ := (φ.comp (algebraMap R A)).toAlgebra
  have := finite_algHom (R := R) (A := A)
  obtain ⟨u, hu, h⟩ := exists_primitive (R := R) (fun ψ : {ψ : A →ₐ[R] ℂ // ψ.toRingHom ≠ φ} =>
    (AlgHom.equalizer ψ.1.toRingHom.toRatAlgHom φ.toRatAlgHom).toSubmodule) fun ψ h =>
      ψ.2 (RingHom.ext fun a => (h ▸ Submodule.mem_top :
        a ∈ (AlgHom.equalizer ψ.1.toRingHom.toRatAlgHom φ.toRatAlgHom).toSubmodule))
  refine ⟨u, fun ψ h1 h2 => ?_, smooth_away u h⟩
  by_contra hne
  exact hu ⟨⟨ψ, h1⟩, hne⟩ h2

open MvPolynomial in
theorem neBot {e : ℕ} {Δ : MvPolynomial (Fin e) ℚ} (h : Δ ≠ 0) (s : Fin e → ℂ) :
    (𝓝[{x | MvPolynomial.aeval x Δ ≠ 0}] s).NeBot := by
  refine frequently_iff_neBot.1 fun hs => ?_
  apply h
  apply MvPolynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  refine MvPolynomial.funext fun x => ?_
  have := (AnalyticOnNhd.eval_mvPolynomial (MvPolynomial.map (algebraMap ℚ ℂ) Δ)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ s) (by
      filter_upwards [hs] with y hy
      simpa [MvPolynomial.eval_map, MvPolynomial.aeval_def] using hy) (Set.mem_univ x)
  simpa using this

theorem local_smooth {m e : ℕ} (I : Ideal (MvPolynomial (Fin m) ℚ)) {B : Type} [CommRing B] [IsDomain B] [Algebra ℚ B]
    (π : MvPolynomial (Fin m) ℚ →ₐ[ℚ] B) (hπ : Function.Surjective π) (hI : ∀ p ∈ I, π p = 0) (φ : B →+* ℂ)
    (t : Fin e → MvPolynomial (Fin m) ℚ) (hi : Function.Injective (π.comp (MvPolynomial.aeval t)))
    (hint : (π.comp (MvPolynomial.aeval t)).toRingHom.IsIntegral) (U : Set (Fin m → ℂ))
    (hU : U ∈ 𝓝[MvPolynomial.zeroLocus ℂ I] fun i => φ (π (.X i)))
    (hinj : Set.InjOn (fun x : Fin m → ℂ => fun i => MvPolynomial.aeval x (t i)) U) :
    ∃ f, φ f ≠ 0 ∧ Algebra.FormallySmooth ℚ (Localization.Away f) := by
  have : Algebra.FiniteType ℚ B := .of_surjective π hπ
  have pt : ∀ (ψ : B →+* ℂ) (p : MvPolynomial (Fin m) ℚ),
      MvPolynomial.aeval (fun i => ψ (π (.X i))) p = ψ (π p) := fun ψ p =>
    (DFunLike.congr_fun (MvPolynomial.aeval_unique (ψ.toRatAlgHom.comp π)) p).symm
  set ν := π.comp (MvPolynomial.aeval t) with hν
  let : Algebra (MvPolynomial (Fin e) ℚ) B := ν.toRingHom.toAlgebra
  have : IsScalarTower ℚ (MvPolynomial (Fin e) ℚ) B :=
    .of_algebraMap_eq fun r => (ν.commutes r).symm
  have : Algebra.IsIntegral (MvPolynomial (Fin e) ℚ) B := ⟨hint⟩
  have : FaithfulSMul (MvPolynomial (Fin e) ℚ) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hi
  have : Algebra.FiniteType (MvPolynomial (Fin e) ℚ) B :=
    .of_restrictScalars_finiteType ℚ _ _
  have : Module.Finite (MvPolynomial (Fin e) ℚ) B := Algebra.IsIntegral.finite
  have aX : ∀ i, algebraMap (MvPolynomial (Fin e) ℚ) B (.X i) = π (t i) :=
    fun i => show ν (.X i) = _ by simp [hν]
  obtain ⟨u, sep, hs⟩ := exists_separating (R := MvPolynomial (Fin e) ℚ) φ
  obtain ⟨Δ, hΔ0, hΔ⟩ := exists_dvd (R := MvPolynomial (Fin e) ℚ) u
  refine ⟨_, ?_, Algebra.FormallySmooth.comp ℚ (MvPolynomial (Fin e) ℚ)
    (Localization.Away (aeval u (derivative (minpoly (MvPolynomial (Fin e) ℚ) u))))⟩
  let s₀ : Fin e → ℂ := fun i => φ (ν (.X i))
  have := neBot hΔ0 s₀
  have hF := Ultrafilter.of_le (𝓝[{x | MvPolynomial.aeval x Δ ≠ 0}] s₀)
  refine simple_root (Ultrafilter.of (𝓝[{x | MvPolynomial.aeval x Δ ≠ 0}] s₀))
    (fun s => (MvPolynomial.aeval s).toRingHom) φ (fun r => ?_) u Δ hΔ (hF self_mem_nhdsWithin) sep ?_
  · have e0 : φ (ν r) = MvPolynomial.aeval s₀ r :=
      DFunLike.congr_fun (MvPolynomial.aeval_unique (φ.toRatAlgHom.comp ν)) r
    have c : Continuous fun s : Fin e → ℂ => MvPolynomial.aeval s r := by
      simpa only [MvPolynomial.eval_map, MvPolynomial.aeval_def] using
        (MvPolynomial.map (algebraMap ℚ ℂ) r).continuous_eval
    change Tendsto (fun s : Fin e → ℂ => MvPolynomial.aeval s r) _ (𝓝 (φ (ν r)))
    rw [e0]
    exact (c.tendsto s₀).mono_left (hF.trans nhdsWithin_le_nhds)
  · generalize Ultrafilter.of (𝓝[{x | MvPolynomial.aeval x Δ ≠ 0}] s₀) = F
    have inU : ∀ ψ : (Fin e → ℂ) → B →+* ℂ, (∀ a, Tendsto (fun s => ψ s a) F (𝓝 (φ a))) →
        ∀ᶠ s in F, (fun i => ψ s (π (.X i))) ∈ U := fun ψ hψ =>
      (tendsto_nhdsWithin_iff (s := MvPolynomial.zeroLocus ℂ I) (f := fun s i => ψ s (π (.X i)))).2
        ⟨tendsto_pi_nhds.2 fun i => hψ _, .of_forall fun s p hp => by
        rw [pt, hI p hp, map_zero]⟩ hU
    intro ψ ψ' h1 h2 h3
    filter_upwards [inU ψ h2, inU ψ' h3] with s a b
    have := hinj a b (funext fun i => by simp only [pt, ← aX, h1])
    refine RingHom.ext fun x => ?_
    obtain ⟨p, rfl⟩ := hπ x
    rw [← pt, ← pt, this]

theorem smooth_of_points {B : Type} [CommRing B] [Algebra ℚ B] [Algebra.FinitePresentation ℚ B]
    (h : ∀ φ : B →+* ℂ, ∃ f, φ f ≠ 0 ∧ Algebra.FormallySmooth ℚ (Localization.Away f)) : Algebra.Smooth ℚ B := by
  refine ⟨Algebra.smoothLocus_eq_univ_iff.1 (Set.eq_univ_of_forall fun p => ?_), inferInstance⟩
  obtain ⟨M, hM, hpM⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  let := Ideal.Quotient.field M
  have := finite_of_finite_type_of_isJacobsonRing ℚ (B ⧸ M)
  obtain ⟨ψ, -⟩ := exists_lift (A := B ⧸ M) (algebraMap ℚ ℂ) fun r hr => by
    rw [(map_eq_zero _).1 hr, map_zero]
  obtain ⟨f, hf, hs⟩ := h (ψ.comp (Ideal.Quotient.mk M))
  refine Algebra.basicOpen_subset_smoothLocus_iff.2 hs fun hp => hf ?_
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (hpM hp), map_zero]

end NoetherNormalisationEtale

theorem etale : StEtale := by
  intro m I hI h
  have : Algebra.FinitePresentation ℚ (MvPolynomial (Fin m) ℚ ⧸ I) := .quotient (IsNoetherian.noetherian I)
  refine NoetherNormalisationEtale.smooth_of_points fun φ => ?_
  suffices hz : (fun i => φ (Ideal.Quotient.mkₐ ℚ I (.X i))) ∈ MvPolynomial.zeroLocus ℂ I by
    obtain ⟨e, t, hi, hint, U, hU, hinj⟩ := h _ hz
    exact NoetherNormalisationEtale.local_smooth I (Ideal.Quotient.mkₐ ℚ I) (Ideal.Quotient.mkₐ_surjective ℚ I)
      (fun p hp => Ideal.Quotient.eq_zero_iff_mem.2 hp) φ t hi hint U hU hinj
  intro p hp
  have := DFunLike.congr_fun (MvPolynomial.aeval_unique (φ.toRatAlgHom.comp (Ideal.Quotient.mkₐ ℚ I))) p
  refine this.symm.trans ?_
  change φ (Ideal.Quotient.mk I p) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.2 hp, map_zero]

end AbelianMotives.ClassicalResults₂.SiegelFamily
