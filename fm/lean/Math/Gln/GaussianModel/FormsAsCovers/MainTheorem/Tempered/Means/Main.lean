import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Means.ParameterSeparation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.Main

namespace FormsAsCovers.Summit.Tempered

open Infinity Mean Coef
open Capelli (Weights leftFunDerivation)

variable {k : ℕ} {σ : ℝ}

namespace Mean

open scoped IsMulCommutative in
theorem exists_hom {ι B : Type*} [Ring B] [Algebra ℂ B] (f : ι → B) (h : ∀ i j, Commute (f i) (f j)) : ∃ ρ : MvPolynomial ι ℂ →ₐ[ℂ] B, ∀ i, ρ (.X i) = f i :=
  have := Algebra.isMulCommutative_adjoin ℂ (s := .range f) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; intros; exact h i j)
  ⟨(Algebra.adjoin ℂ (.range f)).val.comp (MvPolynomial.aeval fun i => ⟨f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩), by simp⟩

theorem commute_block {D : Module.End ℂ (Weights (k + 2))} {e} (h : ∀ a ∈ [0, 1], ∀ b ∈ [0, 1], Commute D (rightF e a b)) : Commute D (tr e) ∧ Commute D (block (rightF e) 0) := by
  simp only [List.forall_mem_cons] at h
  obtain ⟨⟨a, b, -⟩, ⟨c, d, -⟩, -⟩ := h
  exact ⟨a.add_right d, ((a.sub_right (.zero_right _)).mul_right ((d.sub_right (.one_right _)).sub_right (.zero_right _))).sub_right (b.mul_right c)⟩

variable (k) in
theorem exists_actsAsBlockOperators : ∃ ρ : MvPolynomial (Option (Bool ⊕ Bool ⊕ Bool)) ℂ →ₐ[ℂ] Module.End ℂ (Weights (k + 2)), (∀ e, ρ (.X (some (.inl e))) = leftFunDerivation e 0 0) ∧
    ActsAsBlockOperators ρ (fun e => .X (some (.inr (.inl e)))) (fun e => .X (some (.inr (.inr e)))) (.X none) := by
  have turn s e := commute_block (k := k) (D := stretch s) (e := e) fun _ _ _ _ => translate_rightF ..
  have left e' e := commute_block (k := k) (D := leftFunDerivation e' 0 0) (e := e) fun _ _ _ _ => commute_rightF (leftF_mem_envelope _ _ _) ..
  have trace e' e := commute_block (k := k) (D := tr e') (e := e) fun a x b y => by
    obtain rfl | ne := eq_or_ne e' e
    swap; · exact (rightF_mixed ne ..).add_left (rightF_mixed ne ..)
    rw [commute_iff_eq, ← sub_eq_zero, tr, add_mul, mul_add, add_sub_add_comm, isGL_rightF, isGL_rightF]
    obtain rfl | rfl := List.mem_pair.1 x <;> obtain rfl | rfl := List.mem_pair.1 y <;> simp
  have minor := commute_block (k := k) (D := block (rightF false) 0) (e := true) fun _ _ _ _ => (commute_block fun _ _ _ _ => rightF_mixed (by simp) ..).2.symm
  have row s e : Commute (stretch (k := k) s) (leftFunDerivation e 0 0) :=
    have c a : Commute (stretch (k := k) s) (Capelli.leftDer e a a) := LinearMap.ext fun u => by simp [stretch, leftDer_diag]
    (c 0).sub_right ((Commute.sum_right _ _ _ fun a _ => c a).smul_right _)
  refine (exists_hom (Option.elim · (stretch (2 * Real.pi * .I)) (Sum.elim (leftFunDerivation · 0 0) (Sum.elim tr fun e => block (rightF e) 0))) ?_).imp
    fun _ h => ⟨fun _ => h _, fun _ => h _, fun _ => h _, h _⟩
  rintro (_ | e | e | e) (_ | f | f | f)
  exacts [.refl _, row .., (turn ..).1, (turn ..).2, (row ..).symm, (eq_or_ne e f).elim (· ▸ .refl _) (commute_leftF_of_ne · ..), (left ..).1, (left ..).2,
    (turn ..).1.symm, (left ..).1.symm, (trace ..).1, (trace ..).2, (turn ..).2.symm, (left ..).2.symm, (trace ..).2.symm,
    by cases e <;> cases f; exacts [.refl _, minor.2, minor.2.symm, .refl _]]

theorem turn_apply (u : Weights (k + 2)) (g) : stretch (2 * Real.pi * .I) u g = u ((-(2 * Real.pi * .I / (k + 2)) : ℂ).exp • g) :=
  (stretch_apply ..).trans (congrArg u (by ext i j; by_cases e : i = 0 <;> simp [first, e, mul_sub, Complex.exp_sub, Complex.exp_neg, div_eq_mul_inv]))

theorem commute_centre {φ} (h : IsBump φ) (s) {D} (m : D ∈ centre k) : Commute (lift φ * stretch s) D := by
  have right e := commute_block (D := lift φ * stretch s) (e := e) fun _ _ _ _ => (lift_rightF h ..).mul_left (translate_rightF ..)
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute m ?_
  rintro _ (rfl | ⟨e, rfl | rfl⟩)
  rotate_left; exacts [(right e).1, (right e).2, LinearMap.ext fun u => Weights.ext fun g m => by
    simp only [Module.End.mul_apply]
    rw [turn_apply, lift_apply h m, lift_apply (g := (_ : ℂ) • g) h ((Matrix.det_smul (.of g) _).trans_ne (by simpa using m))]
    congr! 3 with w
    rw [stretch_apply s, stretch_apply s, turn_apply]; congr 1; ext
    generalize Complex.exp (-_) = c
    simp only [shear, Pi.smul_apply, smul_eq_mul, mul_left_comm (w _) c, ← Finset.mul_sum]; ring]

end Mean

theorem separates (o : 0 ≤ σ) (lt : σ < 4⁻¹) (μ : Bool → Fin (k + 2) → ℂ) : Separates σ μ := by
  obtain ⟨δ, pδ, room⟩ : ∃ δ > 0, 4 * σ + 4 * δ ≤ 1 := ⟨4⁻¹ - σ, by linarith, by linarith⟩
  obtain ⟨ρ, left, names⟩ := exists_actsAsBlockOperators k
  have r e (a b : Fin (k + 2)) : rightF e a b ∈ finiteOrder σ μ := rightAlg_le (rightF_mem _ _ _)
  have fin a : ρ a ∈ finiteOrder σ μ := by
    refine (MvPolynomial.adjoin_range_X.ge.trans (Algebra.adjoin_le (S := (finiteOrder σ μ).comap ρ) (Set.range_subset_iff.2 ?_))) trivial
    rintro (_ | e | e | e) <;> simp only [SetLike.mem_coe, Subalgebra.mem_comap, left, names.trace, names.det, names.unit, block, sub_zero]
    exacts [translate_mem _, envelope_le (leftF_mem_envelope _ _ _), add_mem (r _ _ _) (r _ _ _), sub_mem (mul_mem (r _ _ _) (sub_mem (r _ _ _) (one_mem _))) (mul_mem (r _ _ _) (r _ _ _))]
  obtain ⟨K, big, h⟩ := ((Filter.eventually_ge_atTop (2 * k + 2)).and (eventually_small (μ := μ) o pδ room).natCast_atTop).exists
  replace h a (v : Vanishes σ μ K (ρ a)) : a ∈ small fin Tied (goal k δ) := h _ (fin a) (fun _ s b => commute_centre b s v.1) <|
    v.2.imp fun _ h _ _ c => (h c).imp fun _ h i t l a => h.2 i t a l
  have : Algebra.IsIntegral ℂ (_ ⧸ small fin Tied (goal k δ)) := ⟨Ideal.Quotient.mk_surjective.forall.2 fun a => by
    have int {a} m : IsIntegral ℂ (Ideal.Quotient.mkₐ ℂ (small fin Tied (goal k δ)) a) := (names.exists_monic o lt μ K (a := a) m).imp fun p => .imp_right fun v =>
      (Polynomial.aeval_algHom_apply _ a p).trans (Ideal.Quotient.eq_zero_iff_mem.2 (h _ v))
    refine (MvPolynomial.adjoin_range_X.ge.trans (Algebra.adjoin_le (S := (integralClosure ℂ _).comap (Ideal.Quotient.mkₐ ℂ (small fin Tied (goal k δ)))) (Set.range_subset_iff.2 ?_))) trivial
    rintro (_ | e | e | e)
    exacts [int (.inl rfl), isIntegral_left fin o (by linarith) left _ (goal_ge (by linarith)) e, int (.inr ⟨e, .inl rfl⟩), int (.inr ⟨e, .inr rfl⟩)]⟩
  have := this.finite
  exact separates_of o pδ room fin left names.trace (names.det false) names.unit fun χ zero ν root => by
    simpa only [mul_comm (2 * Real.pi * Complex.I)] using names.block_exponent_le o lt χ big (fun a v => zero a (h a v)) root

end FormsAsCovers.Summit.Tempered
