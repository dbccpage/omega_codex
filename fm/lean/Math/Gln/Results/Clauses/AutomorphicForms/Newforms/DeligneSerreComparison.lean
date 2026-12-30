import Gln.Results.Clauses.AutomorphicForms.Newforms.Steps
import Gln.Reciprocity.LocalLanglands.Compatibility.LocalGlobal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Newform
open LocalLanglandsTheory LocalLanglandsTheory.Div WeilDeligneTheory
open GeneralLinearForms.MainStatements₂.Classical2 (nm)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob SphI)

section
variable {K : Type} [Field K] [NumberField K] (σ : K ≃+* ℚ)
include σ

theorem span_prime {p : ℕ} (hp : p.Prime) : (Ideal.span {(p : 𝓞 K)}).IsMaximal ∧ Ideal.span {(p : 𝓞 K)} ≠ ⊥ ∧ Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p := by
  let φ : 𝓞 K ≃+* ℤ := (RingOfIntegers.mapRingEquiv σ).trans Rat.ringOfIntegersEquiv
  have pr : Prime (p : 𝓞 K) := by
    rw [← MulEquiv.prime_iff φ, map_natCast]
    exact Nat.prime_iff_prime_int.1 hp
  have ne : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by simpa using pr.ne_zero
  refine ⟨((Ideal.span_singleton_prime pr.ne_zero).2 pr).isMaximal ne, ne, ?_⟩
  have : Module.finrank ℤ (𝓞 K) = 1 := φ.toAddEquiv.toIntLinearEquiv.finrank_eq.trans (Module.finrank_self ℤ)
  rw [Ideal.absNorm_span_singleton, show (p : 𝓞 K) = algebraMap ℤ _ (p : ℤ) by simp, Algebra.norm_algebraMap, this]
  simp

theorem span_eq_and_nm_eq {p : ℕ} (hp : p.Prime) {v : RamanujanSelberg.Pl K} (m : (p : 𝓞 K) ∈ v.asIdeal) : Ideal.span {(p : 𝓞 K)} = v.asIdeal ∧ nm v = p := by
  have e := (span_prime σ hp).1.eq_of_le v.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 m)
  exact ⟨e, by rw [nm, ← e]; exact (span_prime σ hp).2.2⟩

theorem nm_prime_and_mem_asIdeal (v : RamanujanSelberg.Pl K) : (nm v).Prime ∧ ((nm v : ℕ) : 𝓞 K) ∈ v.asIdeal := by
  obtain ⟨p, -, hp, -, -, h⟩ := place v
  rw [(span_eq_and_nm_eq σ hp ((h p hp).2 rfl)).2]
  exact ⟨hp, (h p hp).2 rfl⟩

theorem nm_injective₂ : Function.Injective fun v : RamanujanSelberg.Pl K => nm v := fun v w e => IsDedekindDomain.HeightOneSpectrum.ext (by
  rw [← (span_eq_and_nm_eq σ (nm_prime_and_mem_asIdeal σ v).1 (nm_prime_and_mem_asIdeal σ v).2).1, ← (span_eq_and_nm_eq σ (nm_prime_and_mem_asIdeal σ w).1 (nm_prime_and_mem_asIdeal σ w).2).1, show nm v = nm w from e])

theorem prod_level {N : ℕ} (pos : 0 < N) : ∏ᶠ v : RamanujanSelberg.Pl K, RamanujanSelberg.q v ^ N.factorization (nm v) = N := by
  rw [finprod_eq_prod_of_mulSupport_subset (s := N.primeFactors.preimage _ (nm_injective₂ σ).injOn) _ fun v h => by
    rw [Finset.mem_coe, Finset.mem_preimage, ← Nat.support_factorization, Finsupp.mem_support_iff]
    exact fun z => h (by simp [z])]
  refine (Finset.prod_preimage (fun v : RamanujanSelberg.Pl K => nm v) N.primeFactors _ (fun p : ℕ => (p : ℝ) ^ N.factorization p) fun p m no => (no ?_).elim).trans ?_
  · have h := span_prime σ (Nat.prime_of_mem_primeFactors m)
    exact ⟨⟨_, h.1.isPrime, h.2.1⟩, h.2.2⟩
  · conv_rhs => rw [← Nat.prod_factorization_pow_eq_self pos.ne']
    simp [Finsupp.prod]
end

variable {k : Fld} [NumberField k] {A : Isob k} {b : AutomorphicTensorProduct.Pl k → Multiset (ℂ × ℕ)} {μ : Multiset ℂ} {T : Multiset ℝ} {C : ℝ} {η : ℂ} {Λ : ℂ → ℂ}

theorem dd_eq_zero₂ (one : OnePlace k) (u : AutomorphicTensorProduct.Unit A) (t : TemperedInf A) (c : Completes (fun v => euler (RamanujanSelberg.q v) (b v)) μ T C η Λ) (Λ0 : Λ ≠ 0)
    (hb : ∀ v, ∀ y ∈ b v, ‖y.1‖ = 1) (ae : ∀ᶠ v in cofinite, localLFactorInv A v = euler (RamanujanSelberg.q v) (b v)) (v s) : dd A b v s = 0 := by
  obtain ⟨-, f, g, Q, x, df, dg, dQ, Q0, hp, fe⟩ := Cmp.all s_gamma s_arch s_chars s_bridge s_local compatibilityPrerequisites_holds A u t
  obtain ⟨cof, l⟩ := (s_local s_chars s_bridge compatibilityPrerequisites_holds k).2 A u
  obtain ⟨S, mem, hS⟩ : ∃ S : Finset (AutomorphicTensorProduct.Pl k), v ∈ S ∧ ∀ w ∉ S, (localEpsilonFactor A w = 1 ∧ SphI A w) ∧ localLFactorInv A w = euler (RamanujanSelberg.q w) (b w) := by
    have fin := eventually_cofinite.1 (cof.and ae)
    exact ⟨insert v fin.toFinset, Finset.mem_insert_self _ _, fun w no => by_contra fun h => no (Finset.mem_insert_of_mem (fin.mem_toFinset.2 h))⟩
  have two := (s_two k _ μ T C η Λ c Λ0).2 (localLFactorInv A) (dualLFactorInv A) f g Q (fun s => epsInf A * GammaRealQuotient (shifts A) s * ∏ᶠ v, localEpsilonFactor A v s) x S
    (fun v => ⟨(Cmp.differentiable_euler_and_ne_zero (one_lt_q v) (hb v)).1, (l v).1.1, (l v).1.2.1, (Cmp.differentiable_euler_and_ne_zero (one_lt_q v) (hb v)).2, (l v).1.2.2.2.1, (l v).1.2.2.2.2⟩)
    df dg dQ Q0 hp fe fun v hv => ⟨(hS v hv).2, funext fun s => by rw [(((l v).2.2.2.2 (hS v hv).1.2).2 s).2, (hS v hv).2]⟩
  have cmp : BaseChangeAndInduction.MeromorphicEq (fun s => η * (C : ℂ) ^ (1 / 2 - s) * GammaRealQuotient μ s * ∏ v ∈ S, ratio (euler (RamanujanSelberg.q v) (b v)) s)
      fun s => epsInf A * GammaRealQuotient (shifts A) s * ∏ v ∈ S, localEpsilonFactor A v s * (localLFactorInv A v s / dualLFactorInv A v (1 - s)) := by
    refine two.mono fun s e => e.trans ?_
    show epsInf A * GammaRealQuotient (shifts A) s * (∏ᶠ v, localEpsilonFactor A v s) * _ = epsInf A * GammaRealQuotient (shifts A) s * _
    rw [Cmp.fin fun v hv => (hS v hv).1.1, Finset.prod_mul_distrib, mul_assoc]
  obtain ⟨d, B, hd, hB⟩ := s_gamma.1 μ
  obtain ⟨d', B', hd', hB'⟩ := s_gamma.1 (shifts A)
  obtain ⟨-, e0, -⟩ := (s_arch s_gamma compatibilityPrerequisites_holds k).2 A
  have C0 : (C : ℂ) ≠ 0 := by exact_mod_cast c.2.1.ne'
  have η0 : η ≠ 0 := fun z => by simpa [z] using c.2.2.1
  have key := (split s_sep S (fun v => nm v) (dd A b) (fun s => d' s - d s) (max B B')
    (fun v => ⟨(one.1 v).1, per_dd_of_q_eq_prime_pow s_seg s_chars s_bridge s_local compatibilityPrerequisites_holds u hb v (one.1 v).1 one_pos (q_pow (pow_one _).symm)⟩)
    (fun s m => by
      by_cases z : d s = 0
      · exact (hB' s fun c' => m (by simp [z, c'])).trans (le_max_right _ _)
      · exact (hB s z).trans (le_max_left _ _)) fun s => by
      have l' := div_mul (div_mul (div_unit (f := fun s => η * (C : ℂ) ^ (1 / 2 - s))
          ((Differentiable.const_cpow (by fun_prop) (Or.inl C0)).const_mul η)
          fun s => mul_ne_zero η0 fun c => C0 ((cpow_eq_zero_iff _ _).1 c).1) hd)
        (div_prod S fun v => (s_seg _ _ (one_lt_q v) (hb v)).1)
      have r := div_mul (div_mul (div_unit (f := fun _ => epsInf A) (by fun_prop) fun _ => e0) hd') (div_prod S fun v => (l v).2.1)
      have := div_eq l' r cmp.order s
      simp only [dd]
      rw [Finset.sum_sub_distrib]
      linarith).2 (nm v) s
  refine .trans (.symm ?_) key
  exact Finset.sum_eq_single_of_mem (f := fun w => dd A b w s) v (by simpa using mem) fun w m ne => (ne (one.2 (Finset.mem_filter.1 m).2)).elim

theorem compare (G : LanglandsGroup) (one : OnePlace k) (u : AutomorphicTensorProduct.Unit A) (c : Completes (fun v => euler (RamanujanSelberg.q v) (b v)) μ T C η Λ) (Λ0 : Λ ≠ 0)
    (hb : ∀ v, ∀ y ∈ b v, ‖y.1‖ = 1) (ae : ∀ᶠ v in cofinite, localLFactorInv A v = euler (RamanujanSelberg.q v) (b v)) : (fun v => euler (RamanujanSelberg.q v) (b v)) = localLFactorInv A := by
  obtain ⟨D, hD⟩ := G
  have B : Base D := ⟨compatibilityPrerequisites_holds, hD, s_weil D, fun k => s_reps D k _, s_reps, fun k _ => lawsTranslation_holds compatibilityPrerequisites_holds D (s_weil D) k (hD k _), s_circle, s_seg, s_bridge, s_chars, s_wt, s_factor⟩
  have d := s_div s_seg s_sep s_gamma s_arch s_chars s_bridge s_local compatibilityPrerequisites_holds (s_cmp s_two s_gamma s_arch s_chars s_bridge s_local compatibilityPrerequisites_holds)
  have L : (fam D B.weil).All (fam D B.weil).Laws := fun k _ => s_family s_ev s_inner s_indRep s_ind D B k
  have h3 := rankOneCompatibility_holds s_chars s_bridge compatibilityPrerequisites_holds _ L
  have h6 := cuspidalSupportCharacter_holds s_chars compatibilityPrerequisites_holds (brauerInductionReduction_holds s_chars compatibilityPrerequisites_holds fun k _ => (h3 k).2.1) _ L h3
    (henniartIsometry_holds s_sep s_chars compatibilityPrerequisites_holds _ L (deligneSerreDivisorComparison_holds s_seg s_sep s_chars s_bridge s_local compatibilityPrerequisites_holds d _ L) h3)
  obtain ⟨t, a, _, _, _, _, _, E, -, e, -⟩ := Root.eqn s_local s_ev s_fac s_small B h6 (localGlobal.2 D hD).1 u
  rw [← e]
  funext v
  obtain ⟨-, ⟨x, hx⟩, -, inj, -⟩ := s_seg _ _ (one_lt_q v) (hb v)
  obtain ⟨-, ⟨y, hy⟩, -⟩ := s_seg _ _ (one_lt_q v) (E.2.2.1 v)
  have z := s_sep.2.2 (fun s => (segmentPointCount (RamanujanSelberg.q v) (b v) s : ℤ) - segmentPointCount (RamanujanSelberg.q v) (a v) s) (max x y) (fun s => by
    have h1 := dd_eq_zero₂ one u t c Λ0 hb ae v s
    have h2 := dd_eq_zero₂ one u t E.1 E.2.1 E.2.2.1 (.of_forall fun w => (congrFun e w).symm) v s
    simp only [dd] at h1 h2
    linarith) fun s m => by
      by_cases z : segmentPointCount (RamanujanSelberg.q v) (b v) s = 0
      · exact (hy s fun c' => m (by simp [z, c'])).trans (le_max_right _ _)
      · exact (hx s z).trans (le_max_left _ _)
  rw [inj (a v) (E.2.2.1 v) (funext fun s => by exact_mod_cast sub_eq_zero.1 (congrFun z s))]

end MainClauses.ArithmeticGeometry.Newform
