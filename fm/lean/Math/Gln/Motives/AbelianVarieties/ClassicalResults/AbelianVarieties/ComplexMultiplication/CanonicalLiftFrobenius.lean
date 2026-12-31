import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.Basic

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.ComplexMultiplication
open Matrix Polynomial
open ShtukaTheory.Abelian (Same HaveSameReduction Ordinary HomologyBasisIndex Qbar GalQ intMat Family IsPrimeOver IsFrob DeligneModule intMat_mul coe_mul)
open VersalFamily (E)

namespace OrdinaryFrobeniusFactorisation
variable {g : ℕ}

theorem act_mul (c d : Mx g ℤ) (t : Tor g) : act (c * d) t = act c (act d t) := by
  ext i
  simp only [act, mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem act_one (t : Tor g) : act 1 t = t := by
  ext i
  simp [act, one_apply]

theorem act_sub (c : Mx g ℤ) (s t : Tor g) : act c (s - t) = act c s - act c t := by
  ext i
  simp [act, smul_sub]

theorem act_zero (c : Mx g ℤ) : act c 0 = 0 := by
  ext i
  simp [act]

theorem act_nsmul (c : Mx g ℤ) (n : ℕ) (t : Tor g) : act c (n • t) = n • act c t := by
  ext i
  simp only [act, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _

theorem nsmul_act (c : Mx g ℤ) (n : ℕ) (t : Tor g) : act (n • c) t = n • act c t := by
  ext i
  simp only [act, Pi.smul_apply, Finset.smul_sum, Matrix.smul_apply, smul_assoc]

theorem cls_surjective (t : Tor g) : ∃ a, cls a = t := by
  choose a ha using fun i => QuotientAddGroup.mk_surjective (t i)
  exact ⟨a, funext ha⟩

theorem cls_eq (u : Mx g ℤ) (n : ℕ) (a b : HomologyBasisIndex g → ℚ) : cls (intMat ℚ u *ᵥ a - n • b) = act u (cls a) - n • cls b := by
  ext i
  let π : ℚ →+ AddCircle (1 : ℚ) := QuotientAddGroup.mk' _
  change π (∑ k, (u i k : ℚ) * a k - n • b i) = ∑ k, u i k • π (a k) - n • π (b i)
  simp only [map_sub, map_sum, map_nsmul, ← zsmul_eq_mul, map_zsmul]

theorem intMat_inj (R : Type) [Ring R] [CharZero R] {A B : Mx g ℤ} (h : intMat R A = intMat R B) : A = B := by
  ext i k
  exact Int.cast_injective (α := R) (congrFun (congrFun h i) k)

theorem intMat_nsmul (R : Type) [Ring R] (n : ℕ) (A : Mx g ℤ) : intMat R (n • A) = n • intMat R A :=
  map_nsmul (Int.castRingHom R).mapMatrix n A

theorem nsmul_cancel {R : Type} [Ring R] [IsDomain R] [CharZero R] {n : ℕ} (hn : n ≠ 0) {A B : Mx g R} (h : n • A = n • B) :
    A = B := by
  ext i k
  exact nsmul_right_injective hn (congrFun (congrFun h i) k)

theorem intMat_one (R : Type) [Ring R] : intMat R (1 : Mx g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem intMat_aeval (R : Type) [CommRing R] (F : Mx g ℤ) (P : ℤ[X]) :
    aeval (intMat R F) (P.map (Int.castRingHom R)) = intMat R (aeval F P) := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]
  exact aeval_algHom_apply (Int.castRingHom R).mapMatrix.toIntAlgHom F P

theorem mul_aeval {R A : Type} [CommRing R] [Ring A] [Algebra R A] {f F F' : A} (h : f * F = F' * f) (q : R[X]) :
    f * aeval F q = aeval F' q * f := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, mul_add, add_mul, ha, hb]
  | monomial n a =>
    simp only [aeval_monomial, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc, (SemiconjBy.pow_right h n).eq]

theorem form_mulVec (A ψ : Mx g ℝ) (a b : HomologyBasisIndex g → ℝ) : (A *ᵥ a) ⬝ᵥ ψ *ᵥ A *ᵥ b = a ⬝ᵥ (Aᵀ * ψ * A) *ᵥ b := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a Aᵀ, vecMul_transpose]

theorem ext_form {M N : Mx g ℝ} (h : ∀ a b, a ⬝ᵥ M *ᵥ b = a ⬝ᵥ N *ᵥ b) : M = N := by
  ext i k
  simpa using h (Pi.single i 1) (Pi.single k 1)

variable {p : ℕ} {v : AbsoluteValue Qbar ℝ} {P : ℤ[X]} {j : ℝ[X]}

theorem int_le (hv : IsPrimeOver p v) (z : ℤ) : v z ≤ 1 :=
  hv.ultra.apply_intCast_le_one (by simp) (by simp) (by simp)

theorem p_lt (hv : IsPrimeOver p v) : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hv.prime.one_lt)

theorem coprime_iff (hv : IsPrimeOver p v) (z : ℤ) : IsCoprime z p ↔ v z = 1 := by
  have mul (a : ℤ) (y : Qbar) (h : v y < 1) : v (a * y) < 1 := by
    rw [map_mul]; exact (mul_le_of_le_one_left (v.nonneg _) (int_le hv a)).trans_lt h
  have hp : v p < 1 := hv.apply_eq ▸ p_lt hv
  constructor
  · rintro ⟨a, b, h⟩
    by_contra n
    have h' : (a : Qbar) * z + b * p = 1 := by exact_mod_cast h
    have := (hv.ultra (a * z) (b * p)).trans_lt (max_lt (mul a _ ((int_le hv z).lt_of_ne n)) (mul b _ hp))
    simp [h'] at this
  · intro h
    refine ((Nat.prime_iff_prime_int.1 hv.prime).irreducible.coprime_iff_not_dvd.2 ?_).symm
    rintro ⟨c, rfl⟩
    have := mul c _ hp
    rw [mul_comm] at this
    push_cast at h
    exact this.ne h

theorem prod_unit {K : Type} [Field K] (e : Qbar →+* K) (s : Multiset K) (h : ∀ μ ∈ s, ∃ a, μ = e a ∧ v a = 1) :
    ∃ a, s.prod = e a ∧ v a = 1 :=
  Multiset.prod_induction (fun μ => ∃ a, μ = e a ∧ v a = 1) s
    (by rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩; exact ⟨a * b, by simp, by simp [ha, hb]⟩) ⟨1, by simp, by simp⟩ h

theorem coprime_det (hv : IsPrimeOver p v) (o : Ordinary p P) {F V : Mx g ℤ} (hP : aeval F P = 0)
    (hV : F * V = p • (1 : Mx g ℤ)) : IsCoprime (F + V).det p := by
  have pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hv.prime.pos)
  have root (α : Qbar) (h : (intMat Qbar F).charpoly.eval α = 0) : aeval α P = 0 := by
    have := spectrum.subset_polynomial_aeval _ (P.map (Int.castRingHom Qbar)) ⟨α, Matrix.mem_spectrum_iff_isRoot_charpoly.2 h, rfl⟩
    rw [intMat_aeval, hP, spectrum.mem_iff] at this
    by_contra n
    refine this ?_
    rw [RingHom.ext_int (Int.castRingHom Qbar) (algebraMap ℤ Qbar), show intMat Qbar (0 : Mx g ℤ) = 0 by simp, sub_zero]
    exact (Ne.isUnit ((eval_map_algebraMap P α).trans_ne n)).map _
  have sum (α β : Qbar) (m : α * β = p) (h : aeval α P = 0) : v (α + β) = 1 := by
    have m' : v α * v β = (p : ℝ)⁻¹ := by rw [← map_mul, m, hv.apply_eq]
    rcases o.slopes α hv h with h | h
    · rw [h, one_mul] at m'
      rw [hv.ultra.add_eq_left_of_lt (by simp) (by rw [h, m']; exact p_lt hv), h]
    · rw [h, mul_eq_left₀ pos.ne'] at m'
      rw [hv.ultra.add_eq_right_of_lt (by simp) (by rw [h, m']; exact p_lt hv), m']
  rw [coprime_iff hv, Int.cast_det, det_eq_prod_roots_charpoly]
  obtain ⟨a, e, ha⟩ := prod_unit (v := v) (RingHom.id Qbar) (intMat Qbar (F + V)).charpoly.roots fun μ h => by
    refine ⟨μ, rfl, ?_⟩
    have h := (mem_roots'.1 h).2
    rw [IsRoot, Matrix.eval_charpoly] at h
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (μ ^ 2 - 4 * p) two_pos
    have m : (μ + s) / 2 * ((μ - s) / 2) = p := by linear_combination (-1 / 4 : Qbar) * hs
    have a : (μ + s) / 2 + (μ - s) / 2 = μ := by ring
    generalize (μ + s) / 2 = α at m a
    generalize (μ - s) / 2 = β at m a
    subst a
    have hV' := congrArg (intMat Qbar) hV
    rw [intMat_mul, intMat_nsmul, intMat_one, ← Nat.cast_smul_eq_nsmul Qbar, ← m] at hV'
    have add : intMat Qbar (F + V) = intMat Qbar F + intMat Qbar V := by ext; simp
    have : (scalar _ α - intMat Qbar F) * (scalar _ β - intMat Qbar F) =
        -intMat Qbar F * (scalar _ (α + β) - intMat Qbar (F + V)) := by
      simp only [add, scalar_apply, ← smul_one_eq_diagonal, mul_sub, sub_mul, mul_add, neg_mul, hV', smul_mul_assoc,
        mul_smul_comm, mul_one, one_mul]
      module
    have := congrArg det this
    rw [det_mul, det_mul, h, mul_zero, ← Matrix.eval_charpoly, ← Matrix.eval_charpoly, mul_eq_zero] at this
    rcases this with k | k
    · exact sum _ _ m (root _ k)
    · rw [add_comm]; exact sum _ _ (by rw [mul_comm, m]) (root _ k)
  exact (congrArg v e).trans ha

theorem aeval_eigen (T : (HomologyBasisIndex g → ℝ) →ₗ[ℝ] E g) (F : Mx g ℝ) (L : E g →ₗ[ℂ] E g) (h : ∀ a, L (T a) = T (F *ᵥ a))
    {a} {μ : ℂ} (ha : L (T a) = μ • T a) (q : ℝ[X]) : T (aeval F q *ᵥ a) = aeval μ q • T a := by
  have pow (n : ℕ) : T (F ^ n *ᵥ a) = μ ^ n • T a := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← mulVec_mulVec, ← h, ih, map_smul, ha, smul_smul, pow_succ]
  induction q using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, add_mulVec, add_smul, ha, hb]
  | monomial n c => simp only [aeval_monomial, ← Algebra.smul_def, smul_mulVec, map_smul, pow, smul_assoc]

theorem im_inner (L : E g →ₗ[ℂ] E g) {r : ℝ} (h : ∀ w, ‖L w‖ ^ 2 = r * ‖w‖ ^ 2) (a b : E g) :
    (inner ℂ (L a) (L b)).im = r * (inner ℂ a b).im := by
  have im (a b : E g) : ‖Complex.I • a + b‖ ^ 2 = ‖Complex.I • a‖ ^ 2 + 2 * (inner ℂ a b).im + ‖b‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), inner_smul_left]
    simp
  have h₁ := h (Complex.I • a + b)
  have h₂ := h (Complex.I • a)
  rw [map_add, map_smul, im, im] at h₁
  rw [map_smul] at h₂
  linear_combination (1 / 2) * (h₁ - h₂ - h b)

theorem length_F (D : DeligneModule g p P j) (a : HomologyBasisIndex g → ℝ) :
    (aeval (intMat ℝ D.F) j *ᵥ intMat ℝ D.F *ᵥ a) ⬝ᵥ intMat ℝ D.ψ *ᵥ intMat ℝ D.F *ᵥ a =
      p * ((aeval (intMat ℝ D.F) j *ᵥ a) ⬝ᵥ intMat ℝ D.ψ *ᵥ a) := by
  have s := congrArg (intMat ℝ) D.similitude
  rw [intMat_mul, intMat_mul, intMat_nsmul] at s
  rw [mulVec_mulVec a (aeval _ _), ← mul_aeval rfl, ← mulVec_mulVec, form_mulVec,
    show (intMat ℝ D.F)ᵀ = intMat ℝ D.Fᵀ from rfl, s, smul_mulVec, dotProduct_smul, nsmul_eq_mul]

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Family ℓ g} {z z' : Fin X.m → ℂ}

theorem exists_induces (c : Mx g ℤ) (h : ∀ a b, X.period z b = Complex.I • X.period z a →
    X.period z' (intMat ℝ c *ᵥ b) = Complex.I • X.period z' (intMat ℝ c *ᵥ a)) : ∃ L, Induces X z z' c L := by
  let T : E g →ₗ[ℝ] E g := (X.period z').toLinearMap ∘ₗ (intMat ℝ c).mulVecLin ∘ₗ (X.period z).symm.toLinearMap
  have hI (w : E g) : T (Complex.I • w) = Complex.I • T w := h _ _ (by simp)
  have split (s : ℂ) (w : E g) : s • w = s.re • w + s.im • Complex.I • w := by
    conv_lhs => rw [← s.re_add_im, add_smul, mul_smul]
    rfl
  refine ⟨⟨T.toAddHom, fun s w => ?_⟩, fun a => by simp [T]⟩
  change T (s • w) = s • T w
  rw [split, split s (T w), map_add, map_smul, map_smul, hI]

theorem form_induces {c ψ ψ' : Mx g ℤ} {L} {r : ℕ} (h : Induces X z z' c L) (n : ∀ w, ‖L w‖ ^ 2 = r * ‖w‖ ^ 2)
    (hψ : ∀ a b, (inner ℂ (X.period z a) (X.period z b)).im = a ⬝ᵥ intMat ℝ ψ *ᵥ b)
    (hψ' : ∀ a b, (inner ℂ (X.period z' a) (X.period z' b)).im = a ⬝ᵥ intMat ℝ ψ' *ᵥ b) : cᵀ * ψ' * c = r • ψ := by
  refine intMat_inj ℝ (ext_form fun a b => ?_)
  rw [intMat_mul, intMat_mul, intMat_nsmul, smul_mulVec, dotProduct_smul, nsmul_eq_mul, ← hψ, ← im_inner L n, h, h, hψ',
    form_mulVec]
  rfl

theorem alternating {ψ : Mx g ℤ} (hψ : ∀ a b, (inner ℂ (X.period z a) (X.period z b)).im = a ⬝ᵥ intMat ℝ ψ *ᵥ b) :
    ψᵀ = -ψ := by
  ext i k
  have h := hψ (Pi.single k 1) (Pi.single i 1)
  rw [← inner_conj_symm, Complex.conj_im, hψ] at h
  simp at h
  exact_mod_cast h.symm

theorem induces_pow {c : Mx g ℤ} {L} (h : Induces X z z c L) (m k : ℕ) : Induces X z z (m • c ^ k) ((m : ℂ) • L ^ k) := by
  have pow : Induces X z z (c ^ k) (L ^ k) := by
    induction k with
    | zero => intro a; simp
    | succ k ih => intro a; rw [pow_succ, pow_succ, intMat_mul, ← mulVec_mulVec, Module.End.mul_apply, h, ih]
  intro a
  rw [LinearMap.smul_apply, pow, intMat_nsmul, smul_mulVec, map_nsmul, Nat.cast_smul_eq_nsmul]

variable {D : DeligneModule g p P j} {e : Qbar →+* ℂ} {x y : Fin X.m → Qbar} {f : Mx g ℤ}

theorem onto (h : IsUnit f) (a : HomologyBasisIndex g → ℝ) : ∃ b, intMat ℝ f *ᵥ b = a := by
  obtain ⟨k, hk⟩ := h.exists_right_inv
  exact ⟨intMat ℝ k *ᵥ a, by rw [mulVec_mulVec, ← intMat_mul, hk, intMat_one, one_mulVec]⟩

theorem induces_of_similar (h : IsCM X D e x f) {c : Mx g ℤ} {r : ℝ} (s : X.IsSimilar D y e r (intMat ℝ (c * f))) :
    ∃ L, Induces X (e ∘ x) (e ∘ y) c L ∧ ∀ w, ‖L w‖ ^ 2 = r * ‖w‖ ^ 2 := by
  have k (a) : intMat ℝ c *ᵥ intMat ℝ f *ᵥ a = intMat ℝ (c * f) *ᵥ a := by rw [mulVec_mulVec, intMat_mul]
  obtain ⟨L, hL⟩ := exists_induces (X := X) (z := e ∘ x) (z' := e ∘ y) c fun a b hb => by
    obtain ⟨a, rfl⟩ := onto h.unit a
    rw [← h.similar.complex] at hb
    rw [(X.period _).injective hb, k, k, s.complex]
  refine ⟨L, hL, fun w => ?_⟩
  obtain ⟨a, rfl⟩ := (X.period (e ∘ x)).surjective w
  obtain ⟨a, rfl⟩ := onto h.unit a
  rw [hL, k, s.length, h.similar.length, one_mul]

theorem similar_mul {θ : Mx g ℝ} (s : X.IsSimilar D x e 1 θ) : X.IsSimilar D x e p (θ * intMat ℝ D.F) where
  complex a := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec a (intMat ℝ D.F), mul_aeval rfl, ← mulVec_mulVec, s.complex]
  length a := by rw [← mulVec_mulVec, s.length, length_F, one_mul]

theorem similar_of_mul {θ : Mx g ℝ} (s : X.IsSimilar D x e p (θ * intMat ℝ D.F)) (o : ∀ a, ∃ b, intMat ℝ D.F *ᵥ b = a) :
    X.IsSimilar D x e 1 θ where
  complex a := by
    obtain ⟨a, rfl⟩ := o a
    have := s.complex a
    rwa [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec a (intMat ℝ D.F), mul_aeval rfl, ← mulVec_mulVec] at this
  length a := by
    obtain ⟨a, rfl⟩ := o a
    rw [length_F, one_mul, ← s.length, mulVec_mulVec]

theorem similar_nsmul {θ : Mx g ℝ} {r : ℝ} (s : X.IsSimilar D x e r θ) (n : ℕ) : X.IsSimilar D x e (n ^ 2 * r) (n • θ) where
  complex a := by rw [smul_mulVec, smul_mulVec, map_nsmul, map_nsmul, s.complex, smul_comm]
  length a := by
    rw [smul_mulVec, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, mul_pow, s.length, Real.norm_natCast, mul_assoc]

theorem det_unit (hv : IsPrimeOver p v) (o : Ordinary p P) (ty : ∀ a : Qbar, aeval a P = 0 → (aeval (e a) j = Complex.I ↔ v a < 1))
    (h : IsCM X D e x f) {F : Mx g ℤ} (hF : F * f = f * D.F) {L M : E g →ₗ[ℂ] E g} (hL : Induces X (e ∘ x) (e ∘ x) F L)
    (hM : ∀ w, L (M w) = (p : ℂ) • w) : ∃ δ, LinearMap.det M = e δ ∧ v δ = 1 := by
  have p0 : (p : ℂ) ≠ 0 := by exact_mod_cast hv.prime.ne_zero
  have p0' : (p : ℝ) ≠ 0 := by exact_mod_cast hv.prime.ne_zero
  rw [Module.End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  refine prod_unit e _ fun μ hμ => ?_
  obtain ⟨w, hw⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly M μ).2 (mem_roots'.1 hμ).2).exists_hasEigenvector
  have k := hM w
  rw [hw.apply_eq_smul, map_smul] at k
  have w0 := hw.2
  have μ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at k
    exact smul_ne_zero p0 w0 k.symm
  have k' : L w = (p / μ) • w := by rw [div_eq_inv_mul, mul_smul, ← k, inv_smul_smul₀ μ0]
  obtain ⟨a, rfl⟩ := (X.period (e ∘ x)).surjective w
  obtain ⟨a, rfl⟩ := onto h.unit a
  have ev := aeval_eigen ((X.period (e ∘ x)).toLinearMap ∘ₗ (intMat ℝ f).mulVecLin) (intMat ℝ D.F) L (fun a => by
    refine (hL _).trans ?_
    simp only [LinearMap.comp_apply, mulVecLin_apply, mulVec_mulVec, ← intMat_mul, hF, LinearEquiv.coe_coe]) (a := a) k'
  simp only [LinearMap.comp_apply, mulVecLin_apply, LinearEquiv.coe_coe] at ev
  have e₁ := ev j
  have e₂ := ev (P.map (Int.castRingHom ℝ))
  rw [h.similar.complex] at e₁
  rw [intMat_aeval, D.root, ← algebraMap_int_eq, aeval_map_algebraMap] at e₂
  have e₁ := smul_left_injective ℂ w0 e₁
  have e₂ : aeval (p / μ) P = 0 := (smul_eq_zero.1 (e₂.symm.trans (by simp))).resolve_right w0
  obtain ⟨α, hα⟩ := (IsAlgClosed.splits (P.map (Int.castRingHom Qbar))).mem_range_of_isRoot (o.monic.map _).ne_zero
    (i := e) (x := p / μ) (by rw [Polynomial.map_map, RingHom.ext_int (e.comp _) (algebraMap ℤ ℂ), IsRoot, eval_map_algebraMap, e₂])
  have r : aeval α P = 0 := e.injective <| by
    rw [map_zero, ← e₂, ← hα]
    exact (aeval_algHom_apply e.toIntAlgHom α P).symm
  have lt := (ty α r).1 (hα ▸ e₁.symm)
  refine ⟨p / α, by rw [map_div₀, hα, map_natCast]; field_simp, ?_⟩
  rw [map_div₀, hv.apply_eq, (o.slopes α hv r).resolve_left lt.ne, div_self (inv_ne_zero p0')]

end OrdinaryFrobeniusFactorisation
open OrdinaryFrobeniusFactorisation

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem fLift (hT : FTransport ℓ) (hF : FFrobenius ℓ) (hU : AUnimodular) : OrdinaryFrobeniusFactorisation ℓ := by
  intro X g hg B pair conj tr red et p P j D v e x f σ τ κ hv ne o ty h int fr hτ car
  obtain ⟨move, uniq, transport⟩ := hT g (X g) B
  have abs := fr.abs_apply hv hv.prime.ne_zero
  have on' := h.on.gal σ
  have p0 : (p : ℝ) ≠ 0 := by exact_mod_cast hv.prime.ne_zero
  obtain ⟨S, hS⟩ : ∃ S, IsMove (X g) x e σ S := (B.isUnit_betti on' e).dvd
  have fr₁ : IsFrob v (p ^ 1) σ := by rwa [pow_one]
  have keeps : Keeps P j e σ := fun a r k => by
    have r' : aeval (σ a) P = 0 := by
      refine (aeval_algHom_apply (σ : Qbar →+* Qbar).toIntAlgHom a P).trans ?_
      rw [r, map_zero]
    rw [ty _ r', abs]
    exact (ty a r).1 k
  obtain ⟨θ, -, sim, hθ⟩ := hF X g p P j D e x f p 1 v σ S hg B pair (transport conj) tr o.separable h keeps hS hv ne int fr₁
  rw [pow_one] at sim
  obtain ⟨⟨f, i, fi, if'⟩, rfl⟩ := h.unit
  change IsCM (X g) D e x f at h
  change (S * intMat ℤ_[ℓ] f).map _ = _ at hθ
  obtain ⟨n, U, n0, hn⟩ : ∃ (n : ℕ) (U : Mx g ℤ), n ≠ 0 ∧ ∀ a b, ((U * f) a b : ℚ) = n * θ a b := by
    refine ⟨θ.den, θ.num * i, θ.den_ne_zero, fun a b => ?_⟩
    rw [mul_assoc, if', mul_one, ← θ.num_div_den a b, mul_div_cancel₀ _ (by exact_mod_cast θ.den_ne_zero)]
  have Uθ : intMat ℝ (U * f) = n • θ.map ((↑) : ℚ → ℝ) := by
    ext a b
    simpa using congrArg ((↑) : ℚ → ℝ) (hn a b)
  have US : intMat ℤ_[ℓ] U = n • S := by
    have : intMat ℤ_[ℓ] (U * f) = n • (S * intMat ℤ_[ℓ] f) := by
      ext a b
      have k : (((S * intMat ℤ_[ℓ] f) a b : ℤ_[ℓ]) : ℚ_[ℓ]) = θ a b := congrFun (congrFun hθ a) b
      have l := congrArg ((↑) : ℚ → ℚ_[ℓ]) (hn a b)
      simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast, ← k] at l
      rw [Matrix.smul_apply, nsmul_eq_mul]
      change (((U * f) a b : ℤ) : ℤ_[ℓ]) = _
      exact Subtype.ext (by simpa using l)
    rw [← mul_one U, ← fi, ← mul_assoc, intMat_mul, this, smul_mul_assoc, mul_assoc, ← intMat_mul, fi, intMat_one, mul_one]
  obtain ⟨LU, hLU, nU⟩ := induces_of_similar h (c := U) (Uθ ▸ similar_nsmul sim n)
  obtain ⟨F, hFf⟩ : ∃ F, F * f = f * D.F := ⟨f * D.F * i, by rw [mul_assoc, if', mul_one]⟩
  obtain ⟨L, hL, nL⟩ := induces_of_similar h (c := F) (y := x) (r := p) (by rw [hFf, intMat_mul]; exact similar_mul h.similar)
  obtain ⟨ψ, dψ, hψ⟩ := B.principal (h.on.map e)
  obtain ⟨ψ', dψ', hψ'⟩ := B.principal (on'.map e)
  have uψ : IsUnit ψ := (isUnit_iff_isUnit_det _).2 (dψ ▸ isUnit_one)
  have uψ' : IsUnit ψ' := (isUnit_iff_isUnit_det _).2 (dψ' ▸ isUnit_one)
  have sF := form_induces hL nL hψ hψ
  have sU := form_induces (r := n ^ 2 * p) hLU (by exact_mod_cast nU) hψ hψ'
  obtain ⟨V, hV⟩ : ∃ V, Fᵀ * ψ = ψ * V := uψ.dvd
  have FV : F * V = p • (1 : Mx g ℤ) := by
    have : V * F = p • (1 : Mx g ℤ) := uψ.mul_left_cancel (by rw [← mul_assoc, ← hV, sF, mul_smul_comm, mul_one])
    have := congrArg (intMat ℝ) this
    rw [intMat_mul, intMat_nsmul, intMat_one, ← Nat.cast_smul_eq_nsmul ℝ, ← inv_smul_eq_iff₀ p0, ← smul_mul_assoc,
      mul_eq_one_comm, mul_smul_comm, inv_smul_eq_iff₀ p0] at this
    exact intMat_inj ℝ (by rw [intMat_mul, this, intMat_nsmul, intMat_one, Nat.cast_smul_eq_nsmul])
  have LV (a) : L ((X g).period (e ∘ x) (intMat ℝ V *ᵥ a)) = (p : ℂ) • (X g).period (e ∘ x) a := by
    rw [hL, mulVec_mulVec, ← intMat_mul, FV, intMat_nsmul, intMat_one, smul_mulVec, one_mulVec, map_nsmul,
      Nat.cast_smul_eq_nsmul]
  have inj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun w hw => by simpa [hw, p0] using nL w
  obtain ⟨M, hM⟩ := exists_induces (X := X g) (z := e ∘ x) (z' := e ∘ x) V fun a b hb => inj <| by
    rw [map_smul, LV, LV, hb, smul_comm]
  obtain ⟨δ, hδ, vδ⟩ := det_unit hv o ty h hFf hL (M := M) fun w => by
    obtain ⟨a, rfl⟩ := ((X g).period (e ∘ x)).surjective w
    rw [hM, LV]
  have root : aeval F P = 0 := by
    rw [← mul_one (aeval F P), ← fi, ← mul_assoc, ← mul_aeval hFf.symm, D.root, mul_zero, zero_mul]
  obtain ⟨κ', car', hκ⟩ := conj (e ∘ x) τ (h.on.map e)
  obtain rfl := uniq _ _ _ _ (h.on.map e) car car'
  rw [show τ ∘ e ∘ x = e ∘ σ ∘ x from funext fun _ => hτ _] at hκ
  obtain ⟨F', -, -, κF, -⟩ := hκ F L hL
  obtain ⟨V', M', hM', κV, ch⟩ := hκ V M hM
  have comm {c c' : Mx g ℤ} (k : ∀ t, κ (act c t) = act c' (κ t)) : U * c = c' * U := intMat_inj ℤ_[ℓ] <| by
    rw [intMat_mul, intMat_mul, US, smul_mul_assoc, mul_smul_comm, move x e σ S τ κ c c' h.on hS hτ car k]
  have hδ' : LinearMap.det M' = e (σ δ) := by
    rw [← hτ, ← hδ, LinearMap.det_eq_sign_charpoly_coeff, LinearMap.det_eq_sign_charpoly_coeff, ch]
    simp
  have κpow (k : ℕ) (t) : κ (act (V ^ k) t) = act (V' ^ k) (κ t) := by
    induction k with
    | zero => simp [act_one]
    | succ k ih => rw [pow_succ', pow_succ', act_mul, act_mul, κV, ih]
  obtain ⟨u, uu, hu, κu⟩ := hU g p n F V F' V' ψ ψ' U κ hv.prime n0.bot_lt FV (coprime_det hv o root FV) (alternating hψ) uψ uψ'
    hV sU (comm κF) (comm κV) κV fun t m k hm ht => by
      obtain ⟨a, rfl⟩ := cls_surjective t
      obtain ⟨b, hb⟩ := cls_surjective (κ (cls a))
      have vm : v m = 1 := by
        exact_mod_cast (coprime_iff hv m).1 (Nat.isCoprime_iff_coprime.2 (hv.prime.coprime_iff_not_dvd.2 hm).symm)
      have := et p v (σ ∘ x) e _ _ (m ^ g * σ δ ^ k) _ hv on' (fun i => (abs _).trans_le (int i)) (induces_pow hM' m k)
        (by simp [hδ']) (by simp [vm, abs, vδ]) ?_
        (red p 1 v σ x e S τ κ U LU n hv ne h.on int fr₁ hS hτ car hLU US a b hb.symm)
      · rwa [cls_eq, hb, sub_eq_zero] at this
      · rw [cls_eq, hb, act_sub, act_nsmul, nsmul_act, nsmul_act, ← κpow, ← map_nsmul, ht, ← act_mul,
          ← (SemiconjBy.pow_right (comm κV) k).eq, act_mul, ← act_nsmul, ht, act_zero, map_zero, smul_zero, sub_zero]
  have assoc : u * F * f = u * f * D.F := by rw [mul_assoc, hFf, mul_assoc]
  refine ⟨u * f, ⟨on', uu.mul h.unit, similar_of_mul ?_ fun a => ⟨(p : ℝ)⁻¹ • intMat ℝ (i * V * f) *ᵥ a, ?_⟩⟩, ?_, fun t m hm ht => ?_⟩
  · rw [hu, smul_mul_assoc, assoc, intMat_nsmul] at Uθ
    rw [← intMat_mul, nsmul_cancel n0 Uθ]
    exact sim
  · have : D.F * (i * V * f) = p • (1 : Mx g ℤ) := h.unit.mul_left_cancel <| by
      rw [← mul_assoc, ← hFf, ← mul_assoc, ← mul_assoc, mul_assoc F f i, fi, mul_one, FV, smul_mul_assoc, mul_smul_comm,
        one_mul, mul_one]
    rw [mulVec_smul, mulVec_mulVec, ← intMat_mul, this, intMat_nsmul, intMat_one, smul_mulVec, one_mulVec,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ p0]
  · rw [hu, intMat_nsmul] at US
    change _ * _ * intMat ℤ_[ℓ] f = _
    rw [hS, mul_assoc, ← nsmul_cancel n0 US, ← intMat_mul, assoc]
  · change κ (act f t) = _
    rw [κu _ m 0 hm (by rw [pow_zero, act_one, ← act_nsmul, ht, act_zero]), ← act_mul, assoc]

end AbelianMotives.ClassicalResults₂.ComplexMultiplication
