import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.Defs

set_option maxSynthPendingDepth 1

noncomputable section
namespace ShtukaTheory.Abelian.Reference.Approx.Disc
open Filter MvPolynomial Matrix

theorem exists_det_ne {K ι : Type} [Field K] {m : ℕ} (ρ : ι → Fin m → K) (H : ∀ ξ, (∀ i, ρ i ⬝ᵥ ξ = 0) → ξ = 0) :
    ∃ r : Fin m → ι, (of fun i => ρ (r i)).det ≠ 0 := by
  have top : Submodule.span K (Set.range ρ) = ⊤ := by
    by_contra n
    obtain ⟨f, f0, k⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    obtain ⟨ξ, rfl⟩ := (dotProductEquiv K (Fin m)).surjective f
    exact f0 (by rw [H ξ fun i => (dotProduct_comm ..).trans (k (Submodule.subset_span ⟨i, rfl⟩)), map_zero])
  obtain ⟨κ, a, -, s, l⟩ := exists_linearIndependent' K ρ
  let q := (Pi.basisFun K (Fin m)).indexEquiv (.mk l (s.trans top).ge)
  exact ⟨a ∘ q, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (l.comp q q.injective))).ne_zero⟩

theorem exists_extension {R S K : Type} [CommRing R] [CommRing S] [Field K] [IsAlgClosed K] {f : R →+* S} (i : f.IsIntegral)
    (g : R →+* K) (k : ∀ a, f a = 0 → g a = 0) : ∃ φ : S →+* K, ∀ a, φ (f a) = g a := by
  let := f.toAlgebra
  have : Algebra.IsIntegral R S := ⟨i⟩
  have := RingHom.ker_isPrime g
  obtain ⟨Q, -, _, q⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker g) (⊥ : Ideal S) k
  let : Algebra (R ⧸ Q.under R) K := (Ideal.Quotient.lift _ g q.le).toAlgebra
  have : FaithfulSMul (R ⧸ Q.under R) K :=
    (faithfulSMul_iff_algebraMap_injective ..).2 (RingHom.lift_injective_of_ker_le_ideal _ q.le q.ge)
  let φ : S ⧸ Q →ₐ[R ⧸ Q.under R] K := IsAlgClosed.lift
  exact ⟨φ.toRingHom.comp (Ideal.Quotient.mk Q), fun a => φ.commutes (Ideal.Quotient.mk _ a)⟩

theorem exists_derivation {k R : Type} (K : Type) [CommRing k] [CommRing R] [CommRing K] [Algebra k R] [Algebra R K] [Algebra k K]
    [IsScalarTower k R K] [Algebra.FormallyEtale R K] (d : Derivation k R K) : ∃ D : Derivation k K K, ∀ a, D (algebraMap R K a) = d a :=
  ⟨(d.liftKaehlerDifferential.liftBaseChange K ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k R K).symm.toLinearMap).compDer (KaehlerDifferential.D k K),
    fun a => by simp [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]⟩

theorem exists_generic (k ι : Type) [Field k] [CharZero k] [DecidableEq ι] :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra k K) (M : ι → K),
      ∀ i, ∃ D : Derivation k K K, ∀ j, D (M j) = if j = i then 1 else 0 := by
  let R := MvPolynomial ι k
  let K := AlgebraicClosure (FractionRing R)
  have : Algebra.FormallyEtale R (FractionRing R) := .of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallyEtale (FractionRing R) K := .of_isSeparable _ _
  have : Algebra.FormallyEtale R K := .comp R (FractionRing R) K
  refine ⟨K, inferInstance, inferInstance, inferInstance, fun i => algebraMap R K (X i), fun i => ?_⟩
  obtain ⟨D, h⟩ := exists_derivation K (mkDerivation k fun j => if j = i then (1 : K) else 0)
  exact ⟨D, fun j => (h _).trans (mkDerivation_X ..)⟩

variable {σ : Type} {m : ℕ} {K L : Type} [CommRing K] [Algebra ℚ K] [CommRing L] [Algebra ℚ L]

theorem exists_int_multiple (f : MvPolynomial σ ℚ) :
    ∃ (n : ℤ) (g : MvPolynomial σ ℤ), n ≠ 0 ∧ g.map (algebraMap ℤ ℚ) = n * f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨a.den, a.num, by simp, by simpa [-Rat.den_mul_eq_num] using congrArg (C (σ := σ)) a.den_mul_eq_num.symm⟩
  | add f g a b =>
    obtain ⟨n, F, n0, a⟩ := a
    obtain ⟨k, G, k0, b⟩ := b
    exact ⟨n * k, k * F + n * G, mul_ne_zero n0 k0, by simp only [map_add, map_mul, map_intCast, a, b]; push_cast; ring⟩
  | mul_X f i a =>
    obtain ⟨n, F, n0, a⟩ := a
    exact ⟨n, F * X i, n0, by rw [map_mul, a, map_X, mul_assoc]⟩

theorem hom_aeval (φ : K →+* L) (x : σ → K) (f : MvPolynomial σ ℚ) : φ (aeval x f) = aeval (fun i => φ (x i)) f :=
  comp_aeval_apply _ φ.toRatAlgHom f

omit [Algebra ℚ K] [Algebra ℚ L] in
theorem hom_aeval_int [Algebra ℤ K] [Algebra ℤ L] (φ : K →+* L) (x : σ → K) (f : MvPolynomial σ ℤ) :
    φ (aeval x f) = aeval (fun i => φ (x i)) f := by
  induction f using MvPolynomial.induction_on <;> simp [*]

def grad (f : MvPolynomial (Fin m) ℚ) (x : Fin m → K) (k : Fin m) : K := aeval x (pderiv k f)

@[simp] theorem grad_C (a : ℚ) (x : Fin m → K) : grad (C a) x = 0 := by ext; simp [grad]

@[simp] theorem grad_add (f g) (x : Fin m → K) : grad (f + g) x = grad f x + grad g x := by ext; simp [grad]

@[simp] theorem grad_mul_X (f i) (x ξ : Fin m → K) : grad (f * X i) x ⬝ᵥ ξ = aeval x f * ξ i + x i * (grad f x ⬝ᵥ ξ) := by
  simp [grad, dotProduct, add_mul, Finset.sum_add_distrib, Pi.single_apply, apply_ite (aeval x), Finset.mul_sum, mul_assoc]

theorem chain (D : Derivation ℚ K K) (f) (x : Fin m → K) : D (aeval x f) = grad f x ⬝ᵥ fun k => D (x k) := by
  induction f using MvPolynomial.induction_on <;> simp [*]

theorem large_mem (f : MvPolynomial σ ℚ) :
    ∀ᶠ v in large, ∀ p (x : σ → Qbar), (∀ k, x k ∈ v.valuationRingAtPrime p) → aeval x f ∈ v.valuationRingAtPrime p :=
  (large_aeval f).mono fun _ h _ x i => (h x x fun k => ⟨i k, by simp⟩).1

theorem large_grad (f : MvPolynomial (Fin m) ℚ) :
    ∀ᶠ v in large, ∀ k p (x : Fin m → Qbar), (∀ k, x k ∈ v.valuationRingAtPrime p) → grad f x k ∈ v.valuationRingAtPrime p := eventually_all.2 fun _ => large_mem _

theorem large_taylor (f : MvPolynomial (Fin m) ℚ) : ∀ᶠ v in large, ∀ p (x ξ : Fin m → Qbar), (∀ k, x k ∈ v.valuationRingAtPrime p) →
    (∀ k, ξ k ∈ v.valuationRingAtPrime p) → ∀ c ∈ v.valuationRingAtPrime p, ∃ r ∈ v.valuationRingAtPrime p, aeval (x + c • ξ) f = aeval x f + c * (grad f x ⬝ᵥ ξ + r * c) := by
  induction f using MvPolynomial.induction_on with
  | C a => exact .of_forall fun _ _ _ _ _ _ _ _ => ⟨0, zero_mem _, by rw [grad_C]; simp⟩
  | add f g a b =>
    filter_upwards [a, b] with v a b p x ξ hx hξ c hc
    obtain ⟨r, hr, a⟩ := a p x ξ hx hξ c hc
    obtain ⟨s, hs, b⟩ := b p x ξ hx hξ c hc
    exact ⟨_, add_mem hr hs, by simp only [map_add, a, b, grad_add, add_dotProduct]; ring⟩
  | mul_X f i a =>
    filter_upwards [a, large_grad f] with v a g p x ξ hx hξ c hc
    obtain ⟨r, hr, a⟩ := a p x ξ hx hξ c hc
    have : grad f x ⬝ᵥ ξ ∈ v.valuationRingAtPrime p := sum_mem fun k _ => mul_mem (g k p x hx) (hξ k)
    exact ⟨_, add_mem (mul_mem hr (add_mem (hx i) (mul_mem hc (hξ i)))) (mul_mem this (hξ i)), by simp [a]; ring⟩

theorem large_span {ι : Type} {g : ι → MvPolynomial σ ℚ} {f} (h : f ∈ Ideal.span (Set.range g)) : ∃ s : Finset ι, ∀ᶠ v in large,
    ∀ x : σ → Qbar, (∀ k, v.abs (x k) ≤ 1) → (∀ i ∈ s, v.abs (aeval x (g i)) < 1) → v.abs (aeval x f) < 1 := by
  classical
  induction h using Submodule.span_induction with
  | mem f h => obtain ⟨i, rfl⟩ := h; exact ⟨{i}, .of_forall fun _ _ _ h => h i (by simp)⟩
  | zero => exact ⟨∅, by simp⟩
  | add f g _ _ a b =>
    obtain ⟨s, a⟩ := a
    obtain ⟨t, b⟩ := b
    refine ⟨s ∪ t, ?_⟩
    filter_upwards [a, b, large_prime] with v a b p x i h
    rw [Finset.forall_mem_union] at h
    rw [map_add (aeval x)]
    exact (AlgebraicPrime.isNonarchimedean p _ _).trans_lt (max_lt (a x i h.1) (b x i h.2))
  | smul c f _ a =>
    refine a.imp fun s a => ?_
    filter_upwards [a, large_mem c, large_prime] with v a b p x i h
    rw [smul_eq_mul, map_mul, map_mul]
    exact (mul_le_of_le_one_left (v.abs.nonneg _) (b p x i)).trans_lt (a x i h)

theorem abs_det_lt {v : AlgebraicPrime} (p : v.p.Prime) {J : Matrix (Fin m) (Fin m) Qbar} (hJ : ∀ i j, J i j ∈ v.valuationRingAtPrime p) {ξ k} (one : ξ k = 1)
    (h : ∀ i, v.abs ((J *ᵥ ξ) i) < 1) : v.abs J.det < 1 := by
  have a (i) : v.abs (J.adjugate k i) ≤ 1 := by
    let A : Matrix _ _ (v.valuationRingAtPrime p) := of fun i j => ⟨_, hJ i j⟩
    have : (A.adjugate k i).1 = J.adjugate k i := congrFun₂ ((v.valuationRingAtPrime p).subtype.map_adjugate A) k i
    exact this ▸ (A.adjugate k i).2
  have : J.det = (J.adjugate *ᵥ J *ᵥ ξ) k := by simp [adjugate_mul, smul_mulVec, one]
  rw [this, mulVec, dotProduct]
  exact Finset.sum_induction _ (v.abs · < 1) (fun _ _ a b => (AlgebraicPrime.isNonarchimedean p _ _).trans_lt (max_lt a b)) (by simp)
    fun i _ => (v.abs.map_mul ..).trans_lt ((mul_le_of_le_one_left (v.abs.nonneg _) (a i)).trans_lt (h i))

theorem exists_direction {v : AlgebraicPrime} {x y : Fin m → Qbar} (n : Near v.abs x y) (ne : x ≠ y) :
    ∃ (c : Qbar) (ξ : Fin m → Qbar) (k : Fin m), c ≠ 0 ∧ v.abs c < 1 ∧ (∀ k, v.abs (ξ k) ≤ 1) ∧ ξ k = 1 ∧ y = x + c • ξ := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
  have : Nonempty (Fin m) := ⟨j⟩
  obtain ⟨k, hk⟩ := Finite.exists_max fun k => v.abs (y k - x k)
  have c : y k - x k ≠ 0 := v.abs.pos_iff.1 ((v.abs.pos (sub_ne_zero.2 hj.symm)).trans_le (hk j))
  refine ⟨_, fun i => (y i - x i) / (y k - x k), k, c, (v.abs.map_sub ..).trans_lt (n k).2, fun i => ?_, div_self c, ?_⟩
  · rw [map_div₀]; exact div_le_one_of_le₀ (hk i) (v.abs.nonneg _)
  · ext; simp [mul_div_cancel₀ _ c]

end ShtukaTheory.Abelian.Reference.Approx.Disc
