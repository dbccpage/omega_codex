import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.ThetaDimensionBound

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
open ShtukaTheory.Abelian Matrix Complex
open AppellHumbert₂ (E Period lat Theta Principal)
open scoped Real

namespace LatticeAveraging
variable {g : ℕ}

def ee (x : ℝ) : ℂ := exp (π * I * x)

theorem realExpChar_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  rw [ee, ee, ee, ← exp_add]; congr 1; push_cast; ring

theorem realExpChar_zero : ee 0 = 1 := by simp [ee]

theorem ee_ne_zero₅ (x : ℝ) : ee x ≠ 0 := exp_ne_zero _

theorem ee_two_mul_eq_one (n : ℤ) : ee (2 * n) = 1 := by
  rw [ee, ← exp_int_mul_two_pi_mul_I n]; congr 1; push_cast; ring

theorem realExpChar_pow (x : ℝ) (r : ℕ) : ee x ^ r = ee (r * x) := by
  rw [ee, ee, ← exp_nat_mul]; congr 1; push_cast; ring

theorem exists_even_of_ee_eq_one {x : ℝ} (h : ee x = 1) : ∃ n : ℤ, x = 2 * n := by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  refine ⟨n, ?_⟩
  have h1 : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  have h2 : (x : ℂ) = 2 * n := mul_left_cancel₀ h1 (by rw [hn]; ring)
  exact_mod_cast h2

theorem root_ee_rat (q : ℚ) : Root (ee q) := by
  refine .inr ⟨2 * q.den, by have := q.den_pos; omega, ?_⟩
  rw [realExpChar_pow, ← ee_two_mul_eq_one q.num]
  congr 1
  have h : (q : ℝ) * q.den = q.num := by exact_mod_cast q.mul_den_eq_num
  push_cast
  rw [← h]; ring

def en (r : ℕ) (z : ℤ) : ℂ := ee (2 * z / r)

theorem intExpChar_add (r : ℕ) (x y : ℤ) : en r (x + y) = en r x * en r y := by
  rw [en, en, en, ← realExpChar_add]; congr 1; push_cast; ring

theorem intExpChar_zero (r : ℕ) : en r 0 = 1 := by simp [en, realExpChar_zero]

theorem en_ne_zero (r : ℕ) (x : ℤ) : en r x ≠ 0 := ee_ne_zero₅ _

theorem en_self_mul_eq_one {r : ℕ} (hr : 0 < r) (x : ℤ) : en r (r * x) = 1 := by
  have h : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  rw [en, ← ee_two_mul_eq_one x]; congr 1; push_cast; field_simp

theorem en_pow_eq_one {r : ℕ} (hr : 0 < r) (x : ℤ) : en r x ^ r = 1 := by
  have h : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  rw [en, realExpChar_pow, ← ee_two_mul_eq_one x]; congr 1; field_simp

theorem intExpChar_mul (r : ℕ) {N : ℕ} (hN : 0 < N) (x : ℤ) : en (r * N) (N * x) = en r x := by
  have h : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [en, en]; congr 1; push_cast
  rw [mul_comm (N : ℝ), ← mul_assoc, mul_div_mul_right _ _ h]

theorem en_two_eq_ee (x : ℤ) : en 2 x = ee x := by
  rw [en]; congr 1; push_cast; ring

theorem dvd_of_en_eq_one {r : ℕ} (hr : 0 < r) {x : ℤ} (h : en r x = 1) : (r : ℤ) ∣ x := by
  have h0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  obtain ⟨n, hn⟩ := exists_even_of_ee_eq_one h
  refine ⟨n, ?_⟩
  have h1 : (x : ℝ) = r * n := by field_simp at hn; linarith
  exact_mod_cast h1

theorem exists_en_of_pow_eq_one {r : ℕ} (hr : 0 < r) {ζ : ℂ} (h : ζ ^ r = 1) : ∃ z, ζ = en r z := by
  haveI : NeZero r := ⟨hr.ne'⟩
  obtain ⟨i, -, hi⟩ := (Complex.isPrimitiveRoot_exp r hr.ne').eq_pow_of_pow_eq_one h
  refine ⟨i, ?_⟩
  rw [← hi, en, ee, ← exp_nat_mul]; congr 1; push_cast; ring

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem char_eq {r : ℕ} (hr : 0 < r) (ρ : (ι → ℤ) → ℂ) (hadd : ∀ a b, ρ (a + b) = ρ a * ρ b) (hp : ∀ a, ρ a ^ r = 1) :
    ∃ n : ι → ℤ, ∀ a, ρ a = en r (a ⬝ᵥ n) := by
  choose n hn using fun i => exists_en_of_pow_eq_one hr (hp (Pi.single i 1))
  have hne : ∀ a, ρ a ≠ 0 := fun a h => by have := hp a; rw [h, zero_pow hr.ne'] at this; exact zero_ne_one this
  have h0 : ρ 0 = 1 := mul_left_cancel₀ (hne 0) (by rw [← hadd, add_zero, mul_one])
  refine ⟨n, fun a => ?_⟩
  induction a using Pi.single_induction with
  | zero => rw [h0, zero_dotProduct, intExpChar_zero]
  | add a b ha hb => rw [hadd, add_dotProduct, intExpChar_add, ha, hb]
  | single i m =>
    rw [single_dotProduct]
    induction m using Int.induction_on with
    | zero => rw [Pi.single_zero, h0, zero_mul, intExpChar_zero]
    | succ m hm => rw [Pi.single_add, hadd, hm, hn, add_mul, intExpChar_add, one_mul]
    | pred m hm =>
      refine mul_right_cancel₀ (hne (Pi.single i 1)) ?_
      rw [← hadd, ← Pi.single_add, sub_add_cancel, hm, hn, ← intExpChar_add]
      congr 1; ring

abbrev up {N : ℕ} (a : ι → Fin N) : ι → ℤ := fun i => (a i : ℕ)

theorem sum_shift {V : Type} [AddCommMonoid V] {N : ℕ} (hN : 0 < N) (F : (ι → ℤ) → V) (hF : ∀ a b, F (a + N • b) = F a)
    (b : ι → ℤ) : ∑ a : ι → Fin N, F (b + up a) = ∑ a : ι → Fin N, F (up a) := by
  haveI : NeZero N := ⟨hN.ne'⟩
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  let c : ι → Fin N := fun i => ⟨(b i % N).toNat, by
    have := Int.emod_lt_of_pos (b i) hN'
    omega⟩
  have hc : ∀ i, ((c i : ℕ) : ℤ) = b i % N := fun i => Int.toNat_of_nonneg (Int.emod_nonneg _ hN'.ne')
  refine Fintype.sum_equiv (Equiv.addLeft c) _ _ fun a => ?_
  rw [← hF (up _) fun i => (b i + (a i : ℕ)) / N]
  congr 1
  funext i
  simp only [up, Equiv.coe_addLeft, Pi.add_apply, Pi.smul_apply, Fin.val_add, nsmul_eq_mul, Nat.cast_add, Int.natCast_mod, hc,
    Int.emod_add_emod]
  exact (Int.emod_add_mul_ediv _ _).symm

theorem orth {N : ℕ} (hN : 0 < N) (a b : ι → Fin N) :
    ∑ m : ι → Fin N, en N (up m ⬝ᵥ (up a - up b)) = if a = b then (N : ℂ) ^ Fintype.card ι else 0 := by
  split_ifs with h
  · simp [h, intExpChar_zero]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    have h1 := sum_shift hN (fun m => en N (m ⬝ᵥ (up a - up b))) (fun m s => by
      rw [add_dotProduct, intExpChar_add, smul_dotProduct, nsmul_eq_mul, en_self_mul_eq_one hN, mul_one]) (Pi.single i 1)
    simp only [add_dotProduct, intExpChar_add, single_dotProduct, one_mul, ← Finset.mul_sum] at h1
    by_contra h2
    have h3 := dvd_of_en_eq_one hN ((mul_eq_right₀ h2).1 h1)
    have h4 := Int.eq_zero_of_abs_lt_dvd h3 (by
      have := (a i).2
      have := (b i).2
      simp only [up, Pi.sub_apply, abs_lt]
      omega)
    simp only [up, Pi.sub_apply] at h4
    exact hi (Fin.ext (by omega))

end

def B (v w : E g) : ℝ := (inner ℂ v w).im

theorem B_swap (v w : E g) : B w v = -B v w := by
  rw [B, B, ← inner_conj_symm w v, conj_im]

def sh (k : ℕ) (w : E g) : (E g → ℂ) →ₗ[ℂ] (E g → ℂ) where
  toFun := shift k w
  map_add' φ ψ := by funext z; simp only [shift, Pi.add_apply]; ring
  map_smul' c φ := by funext z; simp only [shift, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem sh_apply (k : ℕ) (w : E g) (φ : E g → ℂ) (z : E g) :
    sh k w φ z = exp (-(π * k * inner ℂ w z + π * k / 2 * inner ℂ w w)) * φ (z + w) := by
  rw [exp_neg, ← AppellHumbert₂.CountAux.fac_eq]; rfl

theorem sh_zero (k : ℕ) (φ : E g → ℂ) : sh k 0 φ = φ := by
  funext z; simp [sh_apply]

theorem sh_sh (k : ℕ) (v w : E g) (φ : E g → ℂ) : sh k v (sh k w φ) = ee (k * B v w) • sh k (v + w) φ := by
  funext z
  have h : inner ℂ v w - inner ℂ w v = 2 * (B v w : ℂ) * I := by
    rw [← inner_conj_symm w v, sub_conj, B]; push_cast; rfl
  simp only [sh_apply, Pi.smul_apply, smul_eq_mul, ee, ← mul_assoc, ← exp_add, add_assoc z, inner_add_left, inner_add_right]
  congr 2
  push_cast
  linear_combination (π * k / 2) * h

theorem sh_comm (k : ℕ) (v w : E g) (φ : E g → ℂ) : sh k v (sh k w φ) = ee (2 * k * B v w) • sh k w (sh k v φ) := by
  rw [sh_sh, sh_sh, smul_smul, ← realExpChar_add, B_swap v w, add_comm w v]
  congr 2; ring

theorem sh_ne (k : ℕ) (w : E g) {φ : E g → ℂ} (h : φ ≠ 0) : sh k w φ ≠ 0 := fun h1 => by
  have h2 := sh_sh k (-w) w φ
  rw [h1, map_zero, neg_add_cancel, sh_zero] at h2
  exact smul_ne_zero (ee_ne_zero₅ _) h h2.symm

theorem sh_diff (k : ℕ) (w : E g) {φ : E g → ℂ} (h : Differentiable ℂ φ) : Differentiable ℂ (sh k w φ) := by
  have h1 : Differentiable ℂ fun z : E g => inner ℂ w z := (innerSL ℂ w).differentiable
  rw [funext (sh_apply k w φ)]
  exact (((h1.const_mul _).add_const _).neg.cexp).mul (h.comp (differentiable_id.add_const w))

theorem theta_iff {Ω : Period g} {k : ℕ} {χ : (HomologyBasisIndex g → ℤ) → ℂ} {φ : E g → ℂ} :
    Theta Ω ((k : ℂ) • 1) χ φ ↔ Differentiable ℂ φ ∧ ∀ a, sh k (lat Ω a) φ = χ a • φ := by
  have h0 : ∀ w z : E g, AppellHumbert₂.fac ((k : ℂ) • 1) w z ≠ 0 := fun w z => exp_ne_zero _
  have h1 : ∀ a z, φ (z + lat Ω a) = χ a * AppellHumbert₂.fac ((k : ℂ) • 1) (lat Ω a) z * φ z ↔ sh k (lat Ω a) φ z = (χ a • φ) z := by
    intro a z
    change _ ↔ (AppellHumbert₂.fac ((k : ℂ) • 1) (lat Ω a) z)⁻¹ * φ (z + lat Ω a) = χ a * φ z
    rw [inv_mul_eq_iff_eq_mul₀ (h0 _ _), mul_left_comm, mul_assoc]
  exact ⟨fun h => ⟨h.diff, fun a => funext fun z => (h1 a z).1 (h.shift a z)⟩,
    fun h => ⟨h.1, fun a z => (h1 a z).2 (congrFun (h.2 a) z)⟩⟩

theorem theta_one {Ω : Period g} {χ : (HomologyBasisIndex g → ℤ) → ℂ} {φ : E g → ℂ} : Theta Ω 1 χ φ ↔ Theta Ω (((1 : ℕ) : ℂ) • 1) χ φ := by
  rw [Nat.cast_one, one_smul]

theorem theta_sh {Ω : Period g} {k : ℕ} {χ : (HomologyBasisIndex g → ℤ) → ℂ} {φ : E g → ℂ} (h : Theta Ω ((k : ℂ) • 1) χ φ) (w : E g) :
    Theta Ω ((k : ℂ) • 1) (fun a => χ a * ee (2 * k * B (lat Ω a) w)) (sh k w φ) := by
  rw [theta_iff] at h ⊢
  exact ⟨sh_diff k w h.1, fun a => by rw [sh_comm, h.2, map_smul, smul_smul, mul_comm]⟩

theorem lat_add (Ω : Period g) (a b : HomologyBasisIndex g → ℤ) : lat Ω (a + b) = lat Ω a + lat Ω b := by
  rw [lat, lat, lat, ← map_add]; congr 1; funext i; simp

theorem lat_zero (Ω : Period g) : lat Ω 0 = 0 := by
  rw [lat, ← map_zero Ω]; congr 1; funext i; simp

theorem rat_add (Ω : Period g) (a b : HomologyBasisIndex g → ℚ) : rat Ω (a + b) = rat Ω a + rat Ω b := by
  rw [rat, rat, rat, ← map_add]; congr 1; funext i; simp

theorem rat_div (Ω : Period g) (a : HomologyBasisIndex g → ℤ) (r : ℕ) : (rat Ω fun i => a i / r) = (r : ℝ)⁻¹ • lat Ω a := by
  rw [rat, lat, ← map_smul]; congr 1; funext i; simp [div_eq_inv_mul]

theorem B_smul (c : ℝ) (v w : E g) : B v (c • w) = c * B v w := by
  rw [B, B, ← Complex.coe_smul, inner_smul_right, im_ofReal_mul]

theorem smul_B (c : ℝ) (v w : E g) : B (c • v) w = c * B v w := by
  rw [B_swap, B_smul, B_swap]; ring

theorem form {Ω : Period g} (h : Principal Ω) : ∃ ψ ψ' : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ, ψ * ψ' = 1 ∧ ψ' * ψ = 1 ∧
    ∀ a b, B (lat Ω a) (lat Ω b) = ((a ⬝ᵥ ψ *ᵥ b : ℤ) : ℝ) := by
  obtain ⟨ψ, hd, hψ⟩ := h
  refine ⟨ψ, ψ.adjugate, by rw [mul_adjugate, hd, one_smul], by rw [adjugate_mul, hd, one_smul], fun a b => ?_⟩
  rw [B, lat, lat, hψ]
  simp only [dotProduct, mulVec, Matrix.map_apply]
  push_cast
  rfl

theorem B_rat {Ω : Period g} (h : Principal Ω) (a b : HomologyBasisIndex g → ℚ) : ∃ q : ℚ, B (rat Ω a) (rat Ω b) = q := by
  obtain ⟨ψ, -, hψ⟩ := h
  refine ⟨∑ i, a i * ∑ j, ψ i j * b j, ?_⟩
  rw [B, rat, rat, hψ]
  simp only [dotProduct, mulVec, Matrix.map_apply]
  push_cast
  rfl

theorem val_eq (Ω : Period g) (k : ℕ) (φ : E g → ℂ) (a : HomologyBasisIndex g → ℚ) : val Ω k φ a = sh k (rat Ω a) φ 0 := by
  have h : (inner ℂ (rat Ω a) (rat Ω a) : ℂ) = (‖rat Ω a‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
  rw [val, sh_apply, zero_add, inner_zero_right, h, mul_comm]
  push_cast
  congr 2; ring

theorem semi {Ω : Period g} {k : ℕ} {χ : (HomologyBasisIndex g → ℤ) → ℂ} {φ : E g → ℂ} (h : Theta Ω ((k : ℂ) • 1) χ φ) (h0 : φ ≠ 0) (a b) :
    χ a * χ b = ee (k * B (lat Ω a) (lat Ω b)) * χ (a + b) := by
  have h1 := sh_sh k (lat Ω a) (lat Ω b) φ
  have h2 := (theta_iff.1 h).2
  rw [← lat_add, h2, h2, map_smul, h2, smul_smul, smul_smul, mul_comm] at h1
  exact smul_left_injective ℂ h0 h1

theorem tors_ne {χ : (HomologyBasisIndex g → ℤ) → ℂ} (h : Tors χ) (a) : χ a ≠ 0 := fun h1 => by
  obtain ⟨r, hr, h⟩ := h
  have := h a
  rw [h1, zero_pow hr.ne'] at this
  exact zero_ne_one this

end LatticeAveraging
open LatticeAveraging

theorem lShift : LShift := by
  intro g k Ω hΩ
  refine ⟨fun v w φ => ?_, fun φ a b => ?_, fun χ φ w h => ?_, fun χ χ' φ φ' hk hχ hχ' h0 h0' h h' => ?_, ?_⟩
  · refine (sh_sh k v w φ).trans ?_
    rw [ee, B]
    congr 2
    push_cast; ring
  · obtain ⟨q, hq⟩ := B_rat hΩ b a
    refine ⟨ee ((k * q : ℚ)), ee_ne_zero₅ _, root_ee_rat _, ?_⟩
    have h := congrFun (sh_sh k (rat Ω b) (rat Ω a) φ) 0
    rw [val_eq, val_eq, add_comm a, rat_add]
    push_cast
    rw [← hq]
    exact h
  · convert theta_sh h w using 3
    · rw [ee, B]
      congr 1
      push_cast; ring
    · rfl
  · obtain ⟨ψ, ψ', h1, -, hψ⟩ := form hΩ
    have hne := tors_ne hχ
    obtain ⟨r, hr, hχ⟩ := hχ
    obtain ⟨r', hr', hχ'⟩ := hχ'
    obtain ⟨n, hn⟩ := char_eq (mul_pos hr hr') (fun a => χ' a / χ a) (fun a b => by
      rw [div_mul_div_comm, semi h h0, semi h' h0', mul_div_mul_left _ _ (ee_ne_zero₅ _)]) (fun a => by
      rw [div_pow, pow_mul (χ a), hχ, pow_mul', hχ']; simp)
    refine ⟨fun i => (ψ' *ᵥ n) i / (k * (r * r') : ℕ), ?_⟩
    have h2 := theta_sh h (rat Ω fun i => (ψ' *ᵥ n) i / (k * (r * r') : ℕ))
    have h3 : (fun a => χ a * ee (2 * k * B (lat Ω a) (rat Ω fun i => (ψ' *ᵥ n) i / (k * (r * r') : ℕ)))) = χ' := by
      funext a
      have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
      rw [rat_div, B_smul, hψ, mulVec_mulVec, h1, one_mulVec, (div_eq_iff (hne a)).1 (hn a), mul_comm, en]
      congr 2
      push_cast
      field_simp
    rwa [h3] at h2
  · have hc : Continuous fun x : HomologyBasisIndex g → ℝ => Ω x := Ω.toLinearMap.continuous_of_finiteDimensional
    exact (Ω.surjective.denseRange).comp (DenseRange.piMap fun _ : HomologyBasisIndex g => Rat.denseRange_cast (𝕜 := ℝ)) hc

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
