import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂.HeisFrame
open ShtukaTheory.Abelian Matrix Complex
open AppellHumbert₂ (E lat Theta)
open SiegelFamily (Frame)
open scoped Real

variable {g n : ℕ} (F : Frame g n 3)

def mult (β w : E g) : ℂ := exp (-(3 * π * inner ℂ β w) - 3 * π / 2 * inner ℂ β β)

def phase (β β' : E g) : ℂ := exp (-(3 * π / 2 * (inner ℂ β β' - inner ℂ β' β)))

def Transl (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (β : E g) (C : ℂ) : Prop :=
  ∀ w, M *ᵥ F.θ w = (C * mult β w) • F.θ (w + β)

def Inv (ι : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Prop := ∀ w, ι *ᵥ F.θ w = F.θ (-w)

def third (b : HomologyBasisIndex g → ℤ) : E g := F.Ω fun i => b i / 3

theorem chi_ne (a) : F.χ a ≠ 0 := fun h => by simpa [h] using F.norm a

theorem shift (a w) : F.θ (w + lat F.Ω a) =
    (F.χ a * exp (3 * π * inner ℂ (lat F.Ω a) w + 3 * π / 2 * inner ℂ (lat F.Ω a) (lat F.Ω a))) • F.θ w := by
  funext i
  have h := (F.theta i).shift a w
  simp only [AppellHumbert₂.fac, _root_.smul_apply, one_apply_eq_self, inner_smul_right] at h
  rw [h, Pi.smul_apply, smul_eq_mul]
  congr 3
  push_cast
  ring

theorem ext {M M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (h : ∀ w, M *ᵥ F.θ w = M' *ᵥ F.θ w) : M = M' := by
  ext i j
  have := Fintype.linearIndependent_iff.1 F.indep (fun k => M i k - M' i k) (by
    funext w
    have := congrFun (h w) i
    simp only [mulVec, dotProduct] at this
    simp [Finset.sum_apply, sub_mul, Finset.sum_sub_distrib, this]) j
  exact sub_eq_zero.1 this

variable {F} {M M' ι ι' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {β β' : E g} {C C' : ℂ}

theorem Transl.unique (h : Transl F M β C) (h' : Transl F M' β C) : M = M' := ext F fun w => by rw [h w, h' w]

theorem Inv.unique (h : Inv F ι) (h' : Inv F ι') : ι = ι' := ext F fun w => by rw [h w, h' w]

theorem Transl.smul (h : Transl F M β C) (s : ℂ) : Transl F (s • M) β (s * C) := fun w => by
  rw [smul_mulVec, h w, smul_smul, mul_assoc]

theorem Transl.scalar (h : Transl F M β C) (h' : Transl F M β C') : C = C' := by
  have := (h 0).symm.trans (h' 0)
  exact mul_right_cancel₀ (exp_ne_zero _) (smul_left_injective ℂ (F.ne _) this)

theorem Transl.mul (h : Transl F M β C) (h' : Transl F M' β' C') : Transl F (M * M') (β + β') (C * C' * phase β β') := fun w => by
  rw [← mulVec_mulVec, h' w, mulVec_smul, h, smul_smul, add_assoc, add_comm β' β]
  congr 1
  have : mult β' w * mult β (w + β') = phase β β' * mult (β + β') w := by
    simp only [mult, phase, ← exp_add, inner_add_left, inner_add_right]
    congr 1
    ring
  linear_combination C * C' * this

theorem Transl.conj (h : Transl F M β C) (i : Inv F ι) : Transl F (ι * M * ι) (-β) C := fun w => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, i w, h, mulVec_smul, i, neg_add, neg_neg]
  simp [mult]

variable (F)

theorem transl_one : Transl F 1 0 1 := fun w => by simp [mult]

theorem transl_lat (a) : Transl F 1 (lat F.Ω a) (F.χ a)⁻¹ := fun w => by
  rw [shift, smul_smul, one_mulVec, mul_mul_mul_comm, inv_mul_cancel₀ (chi_ne F a), mult, ← exp_add]
  simp

theorem lat_neg (a : HomologyBasisIndex g → ℤ) : lat F.Ω (-a) = -lat F.Ω a := by
  rw [lat, lat, ← map_neg]; congr 1; funext i; simp

theorem chi_neg (a) : F.χ a * F.χ (-a) = 1 := by
  have h := (transl_lat F a).mul (transl_lat F (-a))
  rw [lat_neg, add_neg_cancel, mul_one] at h
  have := h.scalar (transl_one F)
  simp only [phase, inner_neg_left, inner_neg_right, sub_self, mul_zero, neg_zero, exp_zero, mul_one, ← mul_inv] at this
  exact inv_eq_one.1 this

theorem chi_zero : F.χ 0 = 1 := by
  have h := transl_lat F 0
  have e : lat F.Ω 0 = 0 := by rw [lat, ← map_zero F.Ω]; congr 1; funext i; simp
  rw [e] at h
  exact inv_eq_one.1 (h.scalar (transl_one F))

theorem third_zero : third F 0 = 0 := by rw [third, ← map_zero F.Ω]; congr 1; funext i; simp

theorem third_add (b b') : third F (b + b') = third F b + third F b' := by
  rw [third, third, third, ← map_add]; congr 1; funext i; simp [add_div]

theorem lat_eq (b) : lat F.Ω b = third F b + third F b + third F b := by
  rw [third, lat, ← map_add, ← map_add]; congr 1; funext i; simp only [Pi.add_apply]; ring

theorem form : ∃ ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ, ψ.det = 1 ∧ ∀ b b',
    inner ℂ (third F b) (third F b') - inner ℂ (third F b') (third F b) = 2 * I * (b ⬝ᵥ ψ *ᵥ b' : ℤ) / 9 := by
  obtain ⟨ψ, d, h⟩ := F.principal
  refine ⟨ψ, d, fun b b' => ?_⟩
  rw [← inner_conj_symm (third F b'), sub_conj, third, third, h]
  have : (fun i => (b i : ℝ) / 3) ⬝ᵥ intMat ℝ ψ *ᵥ (fun i => (b' i : ℝ) / 3) = (b ⬝ᵥ ψ *ᵥ b' : ℤ) / 9 := by
    simp only [dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  push_cast
  ring

variable {F}

theorem Transl.cube {b} (h : Transl F M (third F b) C) : M ^ 3 = (C ^ 3 * F.χ b) • 1 := by
  have h3 := (h.mul h).mul h
  rw [← lat_eq] at h3
  rw [pow_three']
  refine h3.unique ?_
  have := (transl_lat F b).smul (C ^ 3 * F.χ b)
  rw [mul_inv_cancel_right₀ (chi_ne F b)] at this
  simpa [phase, inner_add_left, inner_add_right, pow_three'] using this

theorem Transl.symm (h : Transl F M β C) (i : Inv F ι) : ι * M * ι * M = (C ^ 2) • 1 := by
  have h2 := (h.conj i).mul h
  rw [neg_add_cancel] at h2
  refine h2.unique ?_
  have e : C * C * phase (-β) β = C ^ 2 * 1 := by simp [phase, pow_two]
  rw [e]
  exact (transl_one F).smul (C ^ 2)

theorem Transl.normal {b} (h : Transl F M (third F b) C) (i : Inv F ι) (h3 : M ^ 3 = 1) (h2 : ι * M * ι * M = 1) :
    F.χ b ^ 2 = 1 ∧ C = F.χ b := by
  have a3 := congrFun (congrFun (h.cube.symm.trans h3) 0) 0
  have a2 := congrFun (congrFun ((h.symm i).symm.trans h2) 0) 0
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at a3 a2
  have e : C = F.χ b := by linear_combination (-C) * a3 + (C ^ 2 + 1) * F.χ b * a2
  exact ⟨e ▸ a2, e⟩

theorem phase_pow (b b') : phase (third F b) (third F b') ^ 6 = 1 := by
  obtain ⟨ψ, -, h⟩ := form F
  rw [phase, h, ← exp_nat_mul, exp_eq_one_iff]
  exact ⟨-(b ⬝ᵥ ψ *ᵥ b'), by push_cast; ring⟩

theorem phase_comm (b : HomologyBasisIndex g → ℤ) (i) (hi : ¬ 3 ∣ b i) : ∃ b', ∃ ω : ℂ, ω ^ 2 + ω + 1 = 0 ∧
    phase (third F b) (third F b') = ω * phase (third F b') (third F b) := by
  obtain ⟨ψ, d, h⟩ := form F
  have e : b ⬝ᵥ ψ *ᵥ ψ.adjugate *ᵥ Pi.single i 1 = b i := by
    rw [mulVec_mulVec, mul_adjugate, d, one_smul, one_mulVec, dotProduct_single, mul_one]
  have h' := h b (ψ.adjugate *ᵥ Pi.single i 1)
  rw [e] at h'
  refine ⟨ψ.adjugate *ᵥ Pi.single i 1, exp (-(2 * π * I * b i / 3)), ?_, ?_⟩
  · have h3 : exp (-(2 * π * I * b i / 3)) ^ 3 = 1 := by
      rw [← exp_nat_mul, exp_eq_one_iff]
      exact ⟨-b i, by push_cast; ring⟩
    have h1 : exp (-(2 * π * I * b i / 3)) - 1 ≠ 0 := by
      rw [sub_ne_zero, Ne, exp_eq_one_iff]
      rintro ⟨k, hk⟩
      refine hi ⟨-k, ?_⟩
      have : (2 * π * I : ℂ) * b i = 2 * π * I * (3 * -k : ℤ) := by push_cast; linear_combination (-3) * hk
      exact_mod_cast mul_left_cancel₀ two_pi_I_ne_zero this
    apply mul_left_cancel₀ h1
    linear_combination h3
  · rw [phase, phase, ← exp_add]
    congr 1
    linear_combination (-(3 * π)) * h'

theorem Inv.half (i : Inv F ι) (a : HomologyBasisIndex g → ℤ) (s : F.χ a ^ 2 = 1) :
    ι *ᵥ F.θ (F.Ω fun k => a k / 2) = F.χ a • F.θ (F.Ω fun k => a k / 2) := by
  have e : lat F.Ω a = (F.Ω fun k => a k / 2) + F.Ω fun k => a k / 2 := by
    rw [lat, ← map_add]; congr 1; funext k; simp
  have h := shift F a (-F.Ω fun k => a k / 2)
  rw [e, neg_add_cancel_left] at h
  rw [i]
  conv_rhs => rw [h, smul_smul, ← mul_assoc, ← pow_two, s]
  simp only [inner_add_left, inner_add_right, inner_neg_right]
  ring_nf
  simp

variable (F)

theorem exists_matrix (hc : AppellHumbert₂.StCount) (card : n + 1 = 3 ^ g) (φ : E g → Fin (n + 1) → ℂ)
    (hφ : ∀ i, Theta F.Ω (((3 : ℕ) : ℂ) • 1) F.χ fun w => φ w i) :
    ∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, ∀ w, M *ᵥ F.θ w = φ w := by
  have : ∀ i, ∃ c : Fin (n + 1) → ℂ, ∑ k, c k • (fun w => F.θ w k) = fun w => φ w i := fun i => by
    rw [← Submodule.mem_span_range_iff_exists_fun]
    by_contra hn
    have := hc g F.Ω 3 (n + 2) F.χ (Fin.cons (fun w => φ w i) fun k w => F.θ w k) F.principal (by norm_num) (chi_ne F)
      (Fin.cases (hφ i) F.theta) (linearIndependent_finCons.2 ⟨F.indep, hn⟩)
    omega
  choose c h using this
  refine ⟨of c, fun w => funext fun i => ?_⟩
  simpa [mulVec, dotProduct, Finset.sum_apply] using congrFun (h i) w

theorem exists_inv (hc : AppellHumbert₂.StCount) (card : n + 1 = 3 ^ g) (s : ∀ a, F.χ a ^ 2 = 1) : ∃ ι, Inv F ι := by
  refine exists_matrix F hc card (fun w => F.θ (-w)) fun i => ⟨(F.theta i).diff.comp differentiable_id.neg, fun a v => ?_⟩
  have e : F.χ (-a) = F.χ a := by linear_combination F.χ a * chi_neg F a - F.χ (-a) * s a
  have h := (F.theta i).shift (-a) (-v)
  rw [lat_neg, e] at h
  rw [neg_add, h]
  simp only [AppellHumbert₂.fac, map_neg, inner_neg_neg]

theorem exists_transl (hc : AppellHumbert₂.StCount) (card : n + 1 = 3 ^ g) (b) (C : ℂ) : ∃ M, Transl F M (third F b) C := by
  refine exists_matrix F hc card (fun w => (C * mult (third F b) w) • F.θ (w + third F b)) fun i => ⟨?_, fun a v => ?_⟩
  · have h1 : Differentiable ℂ fun w : E g => inner ℂ (third F b) w := (innerSL ℂ (third F b)).differentiable
    have h2 : Differentiable ℂ fun w => F.θ (w + third F b) i := (F.theta i).diff.comp (differentiable_id.add_const _)
    simp only [mult, Pi.smul_apply, smul_eq_mul]
    fun_prop
  · obtain ⟨ψ, -, h⟩ := form F
    have k : mult (third F b) (v + lat F.Ω a) * AppellHumbert₂.fac (((3 : ℕ) : ℂ) • 1) (lat F.Ω a) (v + third F b) =
        AppellHumbert₂.fac (((3 : ℕ) : ℂ) • 1) (lat F.Ω a) v * mult (third F b) v := by
      simp only [AppellHumbert₂.fac, mult, _root_.smul_apply, one_apply_eq_self, inner_smul_right, ← exp_add]
      rw [exp_eq_exp_iff_exists_int]
      refine ⟨a ⬝ᵥ ψ *ᵥ b, ?_⟩
      simp only [lat_eq, inner_add_left, inner_add_right]
      push_cast
      linear_combination (9 * π) * h a b
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [add_right_comm, (F.theta i).shift a (v + third F b)]
    linear_combination C * F.χ a * F.θ (v + third F b) i * k

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂.HeisFrame
