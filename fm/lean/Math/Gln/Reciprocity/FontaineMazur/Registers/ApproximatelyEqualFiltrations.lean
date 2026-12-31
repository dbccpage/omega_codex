import Gln.Reciprocity.FontaineMazur.Registers.Model
import Gln.Reciprocity.FontaineMazur.Fibres.Defs

noncomputable section

open Finset Real Discrete FontaineMazurTheory.Fibres
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Registers

variable {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} (V : PlaceDepths P bad law) {G : Ground Λ} {p j : ℕ} {δ ε ε' B : ℝ}
  {h h' y y' : RealFiltration G.Sub}

theorem defect_le_defect_add {d : Λ} (hd : 0 ≤ d) (n₁ : ‖h‖ ≤ B) (n₂ : ‖h'‖ ≤ B) (n₃ : ‖y‖ ≤ B) (n₄ : ‖y'‖ ≤ B) :
    defect d h' y' ≤ defect d h y + size d * (2 * B * (dist h h' + dist y y')) := by
  have sq {a b : RealFiltration G.Sub} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) : ‖b‖ ^ 2 ≤ ‖a‖ ^ 2 + 2 * B * dist a b := by
    have : ‖b‖ ≤ dist a b + ‖a‖ := dist_triangle_left b 0 a
    nlinarith [EuclideanCone.norm_nonneg a, EuclideanCone.norm_nonneg b, dist_nonneg (x := a) (y := b)]
  have s := size_nonneg hd
  have := (le_abs_self _).trans (abs_pairing_sub_le hd h h' y y')
  grw [n₃, n₂] at this
  unfold defect
  linear_combination this + size d / 2 * (sq n₁ n₂ + sq n₃ n₄)

omit [Group K] in
theorem sum_size_smul (hp : p.Prime) (good : p ∉ bad) (δ : ℝ) : ∑ g, size (δ • V p g) = δ * log p := by
  rw [← size_sum, ← smul_sum, V.sum_eq good, size_smul, P.size_eq hp]

variable [Registers G] (ρ : K →* LocalPerm)

theorem defect_perm {d : Λ} (hd : 0 ≤ d) (g : LocalPerm) (x y : RealFiltration G.Sub) :
    defect d (g • x) (g • y) = defect d x y := (G.perm g).defect_filt hd x y

omit [Group K] in
theorem mismatch_perm (hδ : 0 ≤ δ) (k : LocalPerm) (h : RealFiltration G.Sub) (y : K → RealFiltration G.Sub) :
    mismatch V p δ (k • h) (fun g => k • y g) = mismatch V p δ h y := by
  simp only [mismatch, defect_perm (smul_nonneg hδ (V.nonneg p _))]

structure Agree (p j : ℕ) (δ ε : ℝ) (h y : RealFiltration G.Sub) : Prop where
  prime : p.Prime
  good : p ∉ bad
  pos : 0 < δ
  le : mismatch V p δ h (fun g => (ρ (g ^ j))⁻¹ • y) ≤ δ * log p * ε

namespace Agree

variable {V ρ} (a : Agree V ρ p j δ ε h y)

include a

theorem size_pos : 0 < δ * log p := mul_pos a.pos (log_pos (mod_cast a.prime.one_lt))

theorem nonneg (g : K) : 0 ≤ δ • V p g := smul_nonneg a.pos.le (V.nonneg p g)

theorem mono (le : ε ≤ ε') : Agree V ρ p j δ ε' h y :=
  { a with le := a.le.trans (mul_le_mul_of_nonneg_left le a.size_pos.le) }

theorem norm_sub_sq_le : (‖h‖ - ‖y‖) ^ 2 ≤ ε := by
  refine le_of_mul_le_mul_left (le_trans ?_ a.le) a.size_pos
  rw [← sum_size_smul V a.prime a.good, sum_mul]
  refine sum_le_sum fun g _ => ?_
  have h₁ := (le_abs_self _).trans (abs_pairing_le (a.nonneg g) h ((ρ (g ^ j))⁻¹ • y))
  have h₂ := (le_abs_self _).trans (abs_pairing_le (a.nonneg g) ((ρ (g ^ j))⁻¹ • y) h)
  simp only [defect, EuclideanCone.norm_group_smul] at h₁ h₂ ⊢
  linarith

theorem perturb (n₁ : ‖h‖ ≤ B) (n₂ : ‖h'‖ ≤ B) (n₃ : ‖y‖ ≤ B) (n₄ : ‖y'‖ ≤ B) :
    Agree V ρ p j δ (ε + 4 * B * (dist h h' + dist y y')) h' y' := by
  refine { a with le := ?_ }
  grw [mul_add (δ * log p), ← a.le, ← sum_size_smul V a.prime a.good, sum_mul]
  rw [mismatch, mismatch, ← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  rw [← EuclideanCone.norm_group_smul (ρ (g ^ j))⁻¹] at n₃ n₄
  have h₁ := defect_le_defect_add (a.nonneg g) n₁ n₂ n₃ n₄
  have h₂ := defect_le_defect_add (a.nonneg g) n₃ n₄ n₁ n₂
  rw [dist_smul] at h₁ h₂
  linarith

theorem sum_defect_le : ∑ g, defect (δ • V p g) y (ρ (g ^ j) • h) ≤ δ * log p * ε := by
  refine (sum_le_sum fun g _ => ?_).trans a.le
  rw [← defect_perm (a.nonneg g) (ρ (g ^ j))⁻¹, inv_smul_smul]
  exact le_add_of_nonneg_left (defect_nonneg (a.nonneg g) _ _)

theorem exists_point {Ω : Type} [Finite Ω] [Nonempty Ω] {Q : Placement Ω} (point : ∀ g, IsPoint Q (ρ g • y))
    {H A : ℝ} (ht : HtLE h H) (pos : 0 < A) (large : A ≤ δ * log p) :
    ∃ u, IsPoint Q u ∧ HtLE u (A * ‖y‖ ^ 2 / 4) ∧ ‖u‖ ≤ ‖y‖ ∧ dist h u ^ 2 ≤ 2 * ε + 2 * (H / A) := by
  obtain ⟨t, t₀, t₁, ht'⟩ : ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ t * (δ * log p) = A :=
    ⟨_, (div_pos pos a.size_pos).le, (div_le_one a.size_pos).2 large, div_mul_cancel₀ _ a.size_pos.ne'⟩
  have apart : Depth.Apart univ fun g => t • δ • V p g :=
    .smul (.smul ⟨fun g _ => V.nonneg p g, fun _ _ _ _ => V.disjoint p⟩ fun _ _ => a.pos.le) fun _ _ => t₀
  let z (g : K) := (ρ (g ^ j))⁻¹ • y
  have total : ∑ g, size (t • δ • V p g) * ‖z g‖ = A * ‖y‖ := by
    simp only [z, EuclideanCone.norm_group_smul, size_smul t, ← sum_mul, ← mul_sum,
      sum_size_smul V a.prime a.good, ht']
  have norm := norm_barycentre_le apart z
  have height := htLE_barycentre apart z
  have test := (isBarycentre_barycentre apart z).le_inner ht
  have isPoint : IsPoint Q (barycentre univ _ z) := isPoint_barycentre apart fun g => by
    simpa only [map_inv] using point (g ^ j)⁻¹
  rw [total] at norm height
  generalize barycentre univ _ z = β at *
  have coe : (A⁻¹.toNNReal : ℝ) = A⁻¹ := Real.coe_toNNReal _ (by positivity)
  have norm' : ‖A⁻¹.toNNReal • β‖ ≤ ‖y‖ := by rwa [EuclideanCone.norm_smul, coe, inv_mul_le_iff₀ pos]
  refine ⟨_, (isSubcone_isPoint Q).2 A⁻¹.toNNReal _ isPoint, (height.smul _).mono (by rw [coe]; field_simp; rfl),
    norm', ?_⟩
  have sum : δ * log p * ((‖h‖ ^ 2 + ‖y‖ ^ 2) / 2) ≤ ∑ g, pairing (δ • V p g) h (z g) + δ * log p * ε := by
    grw [← a.le, ← sum_size_smul V a.prime a.good, sum_mul, mismatch, ← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    have := defect_nonneg (a.nonneg g) (z g) h
    simp only [defect, z, EuclideanCone.norm_group_smul] at this ⊢
    linarith
  have lower := sum_le_sum fun g (_ : g ∈ univ) => mul_pairing_le_pairing_smul (a.nonneg g) h (z g) t₀ t₁
  rw [← mul_sum] at lower
  have : (‖h‖ ^ 2 + ‖y‖ ^ 2) / 2 - ε ≤ A⁻¹ * (⟪h, β⟫ + H) := by
    rw [le_inv_mul_iff₀ pos, ← ht']
    linear_combination test + lower + t * sum
  rw [EuclideanCone.dist_sq_eq, EuclideanCone.inner_smul_right, coe]
  linear_combination 2 * this + pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) norm' 2

end Agree

end FontaineMazurTheory.Registers
