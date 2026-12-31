import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.Defs
import Gln.ForMathlib.Height.Roots
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
open ShtukaTheory.Abelian MvPolynomial NumberField

section
variable {K σ τ : Type} [Field K]

def coordHom (k : τ) : Polynomial (MvPolynomial σ K) →+* MvPolynomial (σ ⊕ τ) K :=
  Polynomial.eval₂RingHom (rename Sum.inl : MvPolynomial σ K →ₐ[K] _).toRingHom (X (.inr k))

theorem eval_inl (w : σ ⊕ τ → K) (c : MvPolynomial σ K) : eval w (rename Sum.inl c) = eval (w ∘ .inl) c := eval_rename _ _ _

theorem eval_coordHom (k : τ) (w : σ ⊕ τ → K) (Q : Polynomial (MvPolynomial σ K)) :
    eval w (coordHom k Q) = (Q.map (eval (w ∘ .inl))).eval (w (.inr k)) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [coordHom, eval_inl]

theorem exists_point [IsAlgClosed K] [Finite σ] (I : Ideal (MvPolynomial σ K)) [I.IsPrime] {c} (hc : c ∉ I) :
    ∃ w : σ → K, (∀ f ∈ I, eval w f = 0) ∧ eval w c ≠ 0 := by
  by_contra h
  push Not at h
  exact hc (IsPrime.vanishingIdeal_zeroLocus (K := K) I ▸ fun w hw => h w hw)

theorem exists_relation [IsAlgClosed K] [Finite σ] [Finite τ] (I : Ideal (MvPolynomial (σ ⊕ τ) K)) [I.IsPrime]
    (fin : ∀ x : σ → K, {y : τ → K | ∀ f ∈ I, eval (Sum.elim x y) f = 0}.Finite) (k : τ) :
    ∃ Q : Polynomial (MvPolynomial σ K), coordHom k Q ∈ I ∧ ∃ i, rename Sum.inl (Q.coeff i) ∉ I := by
  by_contra h
  push Not at h
  let φ := (Ideal.Quotient.mk I).comp (coordHom (σ := σ) (K := K) k)
  have ft : φ.FiniteType := by
    refine RingHom.FiniteType.of_comp_finiteType (f := Polynomial.C.comp C) ?_
    have : φ.comp (Polynomial.C.comp C) = algebraMap K _ := by
      ext a
      simp [φ, coordHom, ← Ideal.Quotient.mk_algebraMap]
    rw [this]
    exact RingHom.finiteType_algebraMap.2 inferInstance
  obtain ⟨S, hS⟩ := PrimeSpectrum.exists_constructibleSetData_iff.2
    (PrimeSpectrum.isConstructible_range_comap (RingHom.FinitePresentation.of_finiteType.1 ft))
  have mem : PrimeSpectrum.comap φ ⊥ ∈ S.toSet := hS ▸ ⟨_, rfl⟩
  obtain ⟨B, hB, hg, hf⟩ := Set.mem_iUnion₂.1 mem
  have ker : ∀ Q, Q ∈ (PrimeSpectrum.comap φ ⊥).asIdeal ↔ coordHom k Q ∈ I := fun Q => Ideal.Quotient.eq_zero_iff_mem
  have hf' : coordHom k B.f ∉ I := fun h => hf (Set.singleton_subset_iff.2 ((ker _).2 h))
  obtain ⟨w, hw, hw'⟩ := exists_point I hf'
  set x := w ∘ Sum.inl with hx
  have P₀ : B.f.map (eval x) ≠ 0 := fun e => hw' (by rw [eval_coordHom, ← hx, e, Polynomial.eval_zero])
  refine Set.infinite_univ ((((fin x).image fun y => y k).union (Polynomial.finite_setOfPred_isRoot P₀)).subset fun t _ => ?_)
  by_cases ht : (B.f.map (eval x)).IsRoot t
  · exact .inr ht
  left
  let ψ : Polynomial (MvPolynomial σ K) →+* K := (Polynomial.evalRingHom t).comp (Polynomial.mapRingHom (eval x))
  have : PrimeSpectrum.comap ψ ⊥ ∈ S.toSet := by
    refine Set.mem_iUnion₂.2 ⟨B, hB, fun Q hQ => ?_, fun e => ht (e (Set.mem_singleton B.f))⟩
    have z : Q.map (eval x) = 0 := by
      ext i
      rw [Polynomial.coeff_map, hx, ← eval_inl]
      exact hw _ (h Q ((ker Q).1 (hg hQ)) i)
    have : ψ Q = 0 := by simp [ψ, z]
    exact this
  obtain ⟨q, hq⟩ := hS ▸ this
  obtain ⟨v, hv, -⟩ := exists_point (q.asIdeal.comap (Ideal.Quotient.mk I)) (c := 1)
    ((Ideal.ne_top_iff_one _).1 (Ideal.IsPrime.ne_top inferInstance))
  have van : ∀ Q, ψ Q = 0 → eval v (coordHom k Q) = 0 := fun Q hQ => by
    have : Q ∈ (PrimeSpectrum.comap φ q).asIdeal := hq ▸ hQ
    exact hv _ this
  have e₁ : ∀ s, v (.inl s) = x s := fun s => by
    have := van (Polynomial.C (X s) - Polynomial.C (C (x s))) (by simp [ψ])
    rw [map_sub, map_sub, sub_eq_zero] at this
    simpa [eval_coordHom] using this
  have e₂ : v (.inr k) = t := by
    have := van (Polynomial.X - Polynomial.C (C t)) (by simp [ψ])
    rw [map_sub, map_sub, sub_eq_zero] at this
    simpa [eval_coordHom] using this
  refine ⟨v ∘ .inr, fun f hf => ?_, e₂⟩
  have : Sum.elim x (v ∘ .inr) = v := by
    ext (s | s)
    · exact (e₁ s).symm
    · rfl
  rw [this]
  refine hv f ?_
  rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hf]
  exact zero_mem _

variable [CharZero K] [Algebra.IsAlgebraic ℚ K] [Fintype σ]

omit [Algebra.IsAlgebraic ℚ K] in
theorem one_le_height (x : σ → K) : 1 ≤ height x := le_add_of_nonneg_right (sum_absLogHeight₁_nonneg x)

theorem height_eval_le (p : MvPolynomial σ K) : ∃ C : ℝ, ∀ x : σ → K, absLogHeight₁ (eval x p) ≤ C * height x := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨absLogHeight₁ a, fun x => by
      rw [eval_C]; exact le_mul_of_one_le_right (absLogHeight₁_nonneg a) (one_le_height x)⟩
  | add p q hp hq =>
    obtain ⟨C, hp⟩ := hp
    obtain ⟨C', hq⟩ := hq
    refine ⟨C + C' + Real.log 2, fun x => ?_⟩
    have := absLogHeight₁_add_le (eval x p) (eval x q)
    have := le_mul_of_one_le_right (Real.log_nonneg one_le_two) (one_le_height x)
    rw [map_add]
    linarith [hp x, hq x]
  | mul_X p i hp =>
    obtain ⟨C, hp⟩ := hp
    refine ⟨C + 1, fun x => ?_⟩
    have := absLogHeight₁_mul_le (eval x p) (x i)
    have h : absLogHeight₁ (x i) ≤ height x :=
      (Finset.single_le_sum (f := fun i => absLogHeight₁ (x i)) (fun i _ => absLogHeight₁_nonneg _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    rw [map_mul, eval_X]
    linarith [hp x]

theorem height_root_le (Q : Polynomial (MvPolynomial σ K)) : ∃ C : ℝ, ∀ (x : σ → K) (t : K), Q.map (eval x) ≠ 0 →
    (Q.map (eval x)).IsRoot t → absLogHeight₁ t ≤ C * height x := by
  choose C hC using fun i => height_eval_le (Q.coeff i)
  refine ⟨∑ i ∈ Finset.range (Q.natDegree + 1), C i + Q.natDegree, fun x t h₀ ht => ?_⟩
  have d : (Q.map (eval x)).natDegree ≤ Q.natDegree := Polynomial.natDegree_map_le
  refine (Polynomial.absLogHeight₁_le_of_isRoot h₀ ht).trans ?_
  rw [add_mul]
  refine add_le_add ?_ ?_
  · refine ((absLogHeight_le_affineLogHeight _).trans (affineLogHeight_le_sum _)).trans ?_
    rw [Fin.sum_univ_eq_sum_range fun i => absLogHeight₁ ((Q.map (eval x)).coeff i), Finset.sum_mul]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ d))
      fun i _ _ => absLogHeight₁_nonneg _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Polynomial.coeff_map]
    exact hC i x
  · refine ((Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 d)).trans ?_
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_height x)

theorem height_coord_le [IsAlgClosed K] [Finite τ] (k : τ) (I : Ideal (MvPolynomial (σ ⊕ τ) K))
    (fin : ∀ x : σ → K, {y : τ → K | ∀ f ∈ I, eval (Sum.elim x y) f = 0}.Finite) :
    ∃ C : ℝ, ∀ w : σ ⊕ τ → K, (∀ f ∈ I, eval w f = 0) → absLogHeight₁ (w (.inr k)) ≤ C * height (w ∘ .inl) := by
  induction I using IsNoetherian.induction with
  | hgt I ih =>
  have cut : ∀ a ∉ I, ∃ C : ℝ, ∀ w : σ ⊕ τ → K, (∀ f ∈ I, eval w f = 0) → eval w a = 0 →
      absLogHeight₁ (w (.inr k)) ≤ C * height (w ∘ .inl) := fun a ha => by
    obtain ⟨C, hC⟩ := ih (I ⊔ Ideal.span {a}) (Submodule.lt_sup_iff_notMem.2 ha)
      fun x => (fin x).subset fun y hy f hf => hy f (Ideal.mem_sup_left hf)
    refine ⟨C, fun w hw hwa => hC w fun f hf => ?_⟩
    have : I ⊔ Ideal.span {a} ≤ RingHom.ker (eval w) := sup_le hw ((Ideal.span_singleton_le_iff_mem _).2 hwa)
    exact this hf
  have up : ∀ {a C C' : ℝ} {x : σ → K}, a ≤ C * height x → C ≤ C' → a ≤ C' * height x := fun h h' =>
    h.trans (mul_le_mul_of_nonneg_right h' (zero_le_one.trans (one_le_height _)))
  by_cases hI : Ideal.IsPrime I
  · obtain ⟨Q, hQ, i, hi⟩ := exists_relation I fin k
    obtain ⟨C, hC⟩ := cut _ hi
    obtain ⟨C', hC'⟩ := height_root_le Q
    refine ⟨max C C', fun w hw => ?_⟩
    by_cases z : Q.map (eval (w ∘ .inl)) = 0
    · refine up (hC w hw ?_) (le_max_left _ _)
      rw [eval_inl, ← Polynomial.coeff_map, z, Polynomial.coeff_zero]
    · exact up (hC' _ _ z ((eval_coordHom k w Q).symm.trans (hw _ hQ))) (le_max_right _ _)
  rcases Ideal.not_isPrime_iff.1 hI with rfl | ⟨a, ha, b, hb, hab⟩
  · exact ⟨0, fun w hw => absurd (hw 1 Submodule.mem_top) (by simp)⟩
  obtain ⟨C, hC⟩ := cut a ha
  obtain ⟨C', hC'⟩ := cut b hb
  refine ⟨max C C', fun w hw => ?_⟩
  rcases mul_eq_zero.1 ((map_mul _ a b).symm.trans (hw _ hab)) with z | z
  · exact up (hC w hw z) (le_max_left _ _)
  · exact up (hC' w hw z) (le_max_right _ _)

end

theorem lMachine : LMachine := by
  intro σ τ _ _ I fin
  have iff : ∀ w : σ ⊕ τ → Qbar, (∀ f ∈ I.map (map (algebraMap ℚ Qbar)), eval w f = 0) ↔ ∀ f ∈ I, aeval w f = 0 := fun w => by
    have e : ∀ f : MvPolynomial (σ ⊕ τ) ℚ, eval w (map (algebraMap ℚ Qbar) f) = aeval w f := fun f => by
      rw [eval_map, aeval_def]
    refine ⟨fun h f hf => e f ▸ h _ (Ideal.mem_map_of_mem _ hf), fun h => ?_⟩
    have : I.map (map (algebraMap ℚ Qbar)) ≤ RingHom.ker (eval w) := Ideal.map_le_iff_le_comap.2 fun f hf => (e f).trans (h f hf)
    exact this
  choose C hC using fun k => height_coord_le k (I.map (map (algebraMap ℚ Qbar))) fun x => by
    simpa only [iff] using fin x
  refine ⟨1 + ∑ k, C k, fun x y h => ?_⟩
  rw [add_mul, one_mul, Finset.sum_mul]
  exact add_le_add (one_le_height x) (Finset.sum_le_sum fun k _ => hC k (Sum.elim x y) ((iff _).2 h))

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
