import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.ThetaGroup

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.PeriodTheorem
open ShtukaTheory.Abelian Matrix Complex
open AppellHumbert₂ (E Period lat Theta Principal)
open CanonicalThetaHeight (shift val)
open CanonicalThetaHeight.LatticeAveraging
open scoped Real

namespace Values
variable {g : ℕ}

def dil (c : ℝ) (φ : E g → ℂ) (z : E g) : ℂ := φ (c • z)

theorem dil_dil {c : ℝ} (hc : c ≠ 0) (φ : E g → ℂ) : dil c (dil c⁻¹ φ) = φ := by
  funext z; rw [dil, dil, inv_smul_smul₀ hc]

theorem dil_inj {c : ℝ} (hc : c ≠ 0) {φ ψ : E g → ℂ} (h : dil c φ = dil c ψ) : φ = ψ := by
  funext z
  have := congrFun h (c⁻¹ • z)
  rwa [dil, dil, smul_inv_smul₀ hc] at this

theorem dil_diff (c : ℝ) {φ : E g → ℂ} (h : Differentiable ℂ φ) : Differentiable ℂ (dil c φ) :=
  h.comp (differentiable_id.const_smul c)

theorem sh_dil (n : ℕ) (w : E g) (φ : E g → ℂ) : sh (n ^ 2) w (dil n φ) = dil n (sh 1 ((n : ℝ) • w) φ) := by
  funext z
  rw [dil, sh_apply, sh_apply, dil, smul_add, ← Complex.coe_smul _ w, ← Complex.coe_smul _ z]
  simp only [inner_smul_left, inner_smul_right, conj_ofReal]
  congr 2
  push_cast; ring

theorem lat_smul (Ω : Period g) (n : ℕ) (a : HomologyBasisIndex g → ℤ) : lat Ω (n • a) = (n : ℝ) • lat Ω a := by
  rw [lat, lat, ← map_smul]; congr 1; funext i; simp

theorem fr_eq (Ω : Period g) (n : ℕ) (a : HomologyBasisIndex g → ℤ) : fr Ω n a = (n : ℝ)⁻¹ • lat Ω a := by
  rw [fr, lat, ← map_smul]; congr 1; funext i; simp [div_eq_inv_mul]

theorem B_self (v : E g) : B v v = 0 := by have := B_swap v v; linarith

theorem ee_int_sq (x : ℤ) : ee x ^ 2 = 1 := by
  rw [realExpChar_pow, ← ee_two_mul_eq_one x]; norm_num

theorem exists_half (hc : AppellHumbert₂.StCount) {Ω : Period g} (hΩ : Principal Ω) {χ χ' : (HomologyBasisIndex g → ℤ) → ℂ} {φ φ' : E g → ℂ}
    (hχ : ∀ a, χ a ^ 2 = 1) (hχ' : ∀ a, χ' a ^ 2 = 1) (h0 : φ ≠ 0) (h0' : φ' ≠ 0)
    (h : Theta Ω (((1 : ℕ) : ℂ) • 1) χ φ) (h' : Theta Ω (((1 : ℕ) : ℂ) • 1) χ' φ') :
    ∃ (κ : ℂ) (e : HomologyBasisIndex g → ℤ), φ' = κ • sh 1 (fr Ω 2 e) φ := by
  obtain ⟨ψ, ψ', h1, -, hψ⟩ := form hΩ
  have hne := tors_ne ⟨2, two_pos, hχ⟩
  obtain ⟨n, hn⟩ := char_eq two_pos (fun a => χ' a / χ a) (fun a b => by
    rw [div_mul_div_comm, semi h h0, semi h' h0', mul_div_mul_left _ _ (ee_ne_zero₅ _)]) (fun a => by
    rw [div_pow, hχ, hχ', div_one])
  have h2 := theta_sh h (fr Ω 2 (ψ' *ᵥ n))
  have h3 : (fun a => χ a * ee (2 * (1 : ℕ) * B (lat Ω a) (fr Ω 2 (ψ' *ᵥ n)))) = χ' := by
    funext a
    rw [fr_eq, B_smul, hψ, mulVec_mulVec, h1, one_mulVec, (div_eq_iff (hne a)).1 (hn a), mul_comm, en]
    congr 2
    push_cast
    ring
  rw [h3] at h2
  by_contra hcon
  have h4 : LinearIndependent ℂ ![sh 1 (fr Ω 2 (ψ' *ᵥ n)) φ, φ'] :=
    (LinearIndependent.pair_iff' (sh_ne 1 _ h0)).2 fun κ hκ => hcon ⟨κ, _, hκ.symm⟩
  have h5 := hc g Ω 1 2 χ' _ hΩ one_pos (tors_ne ⟨2, two_pos, hχ'⟩) (fun i => by
    fin_cases i
    · exact h2
    · exact h') h4
  simp at h5

end Values
open Values

theorem values : LGroup → TorsionTateModuleGaloisAction → CanonicalThetaHeight.LShift → AppellHumbert₂.StCount → LValues := by
  intro hG hA _ hc g n d k F hF χ φ σ N hχ h0 hφ hσ hN
  rw [theta_one] at hφ
  obtain ⟨m₀, hm₀, hG⟩ := hG g n d k F hF σ hσ
  obtain ⟨-, hex, hone, hcong, hdvd, hmul, -⟩ := hA g n d k F hF
  obtain ⟨ψ, -, -, -, hψ⟩ := form F.principal
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * (N * m₀) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hm : 0 < r ^ 2 := by positivity
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hm₀' : (m₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm₀.ne'
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr0.ne'
  obtain ⟨u, hu⟩ := hex σ _ hσ hm
  obtain ⟨v, hv⟩ := hex σ.symm _ (fun a ha => σ.symm_apply_eq.2 (hσ a ha).symm) hm
  have huv := hmul _ _ _ _ _ hu hv
  rw [show σ * σ.symm = 1 from RingEquiv.ext fun x => σ.apply_symm_apply x] at huv
  choose w hw using (hcong 1 _ 1 _ hm (hone _)).1 huv
  have onto : ∀ μ : HomologyBasisIndex g → ℤ, ∃ a b, μ = u *ᵥ a + r • b := fun μ => by
    have h1 : (1 : Mx g ℤ) = u * v + r • r • of w := by
      rw [← sub_eq_iff_eq_add']
      ext i j
      rw [hw]; simp; ring
    refine ⟨v *ᵥ μ, (r • of w) *ᵥ μ, ?_⟩
    rw [mulVec_mulVec, ← smul_mulVec, ← add_mulVec, ← h1, one_mulVec]
  have e1 : ∀ a, (r : ℝ) • fr F.Ω (r ^ 2) (2 • m₀ • a) = fr F.Ω N a := fun a => by
    rw [fr_eq, fr_eq, lat_smul, lat_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    rw [hr]; push_cast; field_simp
  have e2 : ∀ a, fr F.Ω N (N • a) = lat F.Ω a := fun a => by rw [fr_eq, lat_smul, inv_smul_smul₀ hN']
  have hφ' := theta_iff.1 hφ
  have hf : Theta F.Ω (((r ^ 2 : ℕ) : ℂ) • 1) 1 (dil r φ) := theta_iff.2 ⟨dil_diff _ hφ'.1, fun a => by
    have h1 := semi hφ h0 ((N * m₀) • a) ((N * m₀) • a)
    rw [B_self, mul_zero, realExpChar_zero, one_mul, ← sq, hχ, ← two_nsmul, smul_smul, ← hr] at h1
    rw [sh_dil, ← lat_smul, hφ'.2, ← h1, one_smul, Pi.one_apply, one_smul]⟩
  obtain ⟨f', hf', hf0, c1, c2, c3⟩ := hG _ hm ⟨r * (2 * N), by rw [hr]; ring⟩ u hu _ hf fun h => h0 (dil_inj hr' h)
  obtain ⟨φ', hd, rfl⟩ : ∃ φ', Differentiable ℂ φ' ∧ f' = dil r φ' := ⟨_, dil_diff _ hf'.diff, (dil_dil hr' f').symm⟩
  have h0' : φ' ≠ 0 := fun h => hf0 (by rw [h]; rfl)
  have s1 : ∀ a ϑ, shift (r ^ 2) (fr F.Ω (r ^ 2) (2 • m₀ • a)) (dil r ϑ) = dil r (sh 1 (fr F.Ω N a) ϑ) := fun a ϑ => by
    rw [← e1, ← sh_dil]; rfl
  have eig : ∀ μ, ∃ c : ℂ, c ^ 2 = 1 ∧ sh 1 (lat F.Ω μ) φ' = c • φ' := fun μ => by
    obtain ⟨a, b, rfl⟩ := onto μ
    have h1 := c1 (m₀ • N • a) (χ a) (by rw [s1, e2, hφ'.2]; rfl)
    rw [mulVec_smul, mulVec_smul, s1, e2] at h1
    have h2 : sh 1 (lat F.Ω (u *ᵥ a)) φ' = σ (χ a) • φ' := dil_inj hr' h1
    have h3 := (theta_iff.1 hf').2 b
    rw [sh_dil, ← lat_smul, Pi.one_apply, one_smul] at h3
    have h4 := sh_sh 1 (lat F.Ω (u *ᵥ a)) (lat F.Ω (r • b)) φ'
    rw [dil_inj hr' h3, h2, ← lat_add, hψ, Nat.cast_one, one_mul, eq_comm, ← eq_inv_smul_iff₀ (ee_ne_zero₅ _), smul_smul] at h4
    exact ⟨_, by rw [mul_pow, inv_pow, ee_int_sq, ← map_pow, hχ, map_one, inv_one, one_mul], h4⟩
  choose χ' hχ' hs using eig
  obtain ⟨κ, e, he⟩ := exists_half hc F.principal hχ hχ' h0 h0' hφ (theta_iff.2 ⟨hd, hs⟩)
  refine ⟨u, hdvd _ _ _ _ hm ⟨r * (2 * m₀), by rw [hr]; ring⟩ hu, ⟨κ, e, fun a => ?_⟩, fun a b => ?_⟩
  · have h1 := c2 (m₀ • a)
    rw [mulVec_smul, s1, s1, dil, dil, smul_zero, he, map_smul] at h1
    rw [val_eq, val_eq, rat_div, rat_div, ← fr_eq, ← fr_eq]
    exact h1
  · have h1 := c3 (m₀ • a) (m₀ • b)
    have h2 : ∀ a b : HomologyBasisIndex g → ℤ, 4 * π * I * (inner ℂ (lat F.Ω (m₀ • a)) (lat F.Ω (m₀ • b))).im / ((r ^ 2 : ℕ) : ℂ) =
        π * I * (inner ℂ (fr F.Ω N a) (fr F.Ω N b)).im := fun a b => by
      have hN'' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      have hm₀'' : (m₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm₀.ne'
      rw [← B, ← B, fr_eq, fr_eq, lat_smul, lat_smul, B_smul, B_smul, smul_B, smul_B, hr]
      push_cast; field_simp; ring
    rwa [mulVec_smul, mulVec_smul, h2, h2] at h1

end AbelianMotives.ClassicalResults₂.PeriodTheorem
