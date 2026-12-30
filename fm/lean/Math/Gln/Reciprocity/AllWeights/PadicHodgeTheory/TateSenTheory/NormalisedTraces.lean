import Mathlib

set_option maxHeartbeats 200000

noncomputable section

open Finset

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.AxTateTraces

variable {p : ℕ} [Fact p.Prime] {V : Type} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V]

theorem sub_le {x y : V} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))

theorem add_le {x y : V} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

theorem pow_sub_le (γ : Module.End ℚ_[p] V) (hγ : ∀ y, ‖γ y‖ ≤ ‖y‖) (y : V) (k : ℕ) : ‖(γ ^ k) y - y‖ ≤ ‖γ y - y‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : (γ ^ (k + 1)) y - y = γ ((γ ^ k) y - y) + (γ y - y) := by
      rw [pow_succ', Module.End.mul_apply, map_sub]; abel
    rw [this]
    exact add_le ((hγ _).trans ih) le_rfl

theorem core (γ ψ : Module.End ℚ_[p] V) (F : Submodule ℚ_[p] V) (T : ℕ → V →ₗ[ℚ_[p]] V) (hc : Commute γ ψ)
    (hγ : ∀ y, ‖γ y‖ ≤ ‖y‖) (hψ : ∀ y, ‖ψ y - y‖ ≤ (p : ℝ)⁻¹ ^ 2 * ‖y‖) (γF : ∀ y ∈ F, γ y ∈ F) (ψF : ∀ y ∈ F, ψ y ∈ F)
    (T₁ : ∀ l y, (γ ^ p ^ l) y = y → T l y = y) (T₂ : ∀ l, ∀ y ∈ F, T l ((γ ^ p ^ l) y) = T l y) (δ : ℝ) (m : ℕ) :
    ∀ x ∈ F, (γ ^ p ^ m) x = x → (∀ l ≤ m, ‖T l ((γ - ψ) x)‖ ≤ δ) → ‖ψ x - x‖ ≤ δ := by
  have pF : ∀ k, ∀ y ∈ F, (γ ^ k) y ∈ F := fun k y hy => by
    induction k with
    | zero => exact hy
    | succ k ih => rw [pow_succ']; exact γF _ ih
  have T₃ : ∀ l k, ∀ y ∈ F, T l ((γ ^ (p ^ l * k)) y) = T l y := fun l k y hy => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, add_comm, pow_add, Module.End.mul_apply, T₂ l _ (pF _ _ hy), ih]
  have cm : ∀ k y, (γ ^ k) ((γ - ψ) y) = (γ - ψ) ((γ ^ k) y) := fun k y =>
    LinearMap.congr_fun (((Commute.refl γ).sub_right hc).pow_left k).eq y
  have fx : ∀ l y, (γ ^ p ^ l) y = y → T l ((γ - ψ) y) = (γ - ψ) y := fun l y h => T₁ l _ (by rw [cm, h])
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction m with
  | zero =>
    intro x _ h hT
    have := hT 0 le_rfl
    rw [fx 0 x h] at this
    rw [pow_zero, pow_one] at h
    rwa [LinearMap.sub_apply, h, norm_sub_rev] at this
  | succ m ih =>
    intro x hx h hT
    obtain ⟨B, hB⟩ : ∃ B : Module.End ℚ_[p] V, B = ∑ i ∈ range p, (γ ^ p ^ m) ^ i := ⟨_, rfl⟩
    have Bap : ∀ y, B y = ∑ i ∈ range p, (γ ^ (p ^ m * i)) y := fun y => by
      rw [hB, LinearMap.sum_apply]; simp only [pow_mul]
    obtain ⟨z, hz⟩ : ∃ z, z = (p : ℚ_[p])⁻¹ • B x := ⟨_, rfl⟩
    have zF : z ∈ F := by rw [hz, Bap]; exact F.smul_mem _ (F.sum_mem fun i _ => pF _ _ hx)
    have zf : (γ ^ p ^ m) z = z := by
      have := LinearMap.congr_fun (mul_geom_sum (γ ^ p ^ m) p) x
      rw [← hB, ← pow_mul, ← pow_succ, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.sub_apply, h,
        Module.End.one_apply, Module.End.one_apply, sub_self, sub_eq_zero] at this
      rw [hz, map_smul, this]
    have dF : (γ - ψ) x ∈ F := F.sub_mem (γF _ hx) (ψF _ hx)
    have Tz : ∀ l ≤ m, T l ((γ - ψ) z) = T l ((γ - ψ) x) := fun l hl => by
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hl
      rw [hz, Bap, map_smul, map_smul, map_sum, map_sum]
      simp only [← cm, pow_add p, mul_assoc, T₃ l _ _ dF]
      rw [sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℚ_[p], smul_smul, inv_mul_cancel₀ p0, one_smul]
    have h₁ := ih z zF zf fun l hl => by rw [Tz l hl]; exact hT l (hl.trans m.le_succ)
    have h₂ : ‖(γ - ψ) (x - z)‖ ≤ δ := by
      rw [map_sub, ← fx _ x h, ← fx _ z zf, Tz m le_rfl]
      exact sub_le (hT _ le_rfl) (hT _ m.le_succ)
    have zi : ∀ i, (γ ^ (p ^ m * i)) z = z := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [Nat.mul_succ, pow_add, Module.End.mul_apply, zf, ih]
    have B0 : B (x - z) = 0 := by
      rw [map_sub, Bap z]
      simp only [zi]
      rw [sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℚ_[p], hz, smul_smul, mul_inv_cancel₀ p0, one_smul, sub_self]
    obtain ⟨y, hy⟩ : ∃ y, y = x - z := ⟨_, rfl⟩
    rw [← hy] at h₂ B0
    have h₃ : (p : ℝ)⁻¹ * ‖y‖ ≤ ‖γ y - y‖ := by
      have : ‖∑ i ∈ range p, ((γ ^ (p ^ m * i)) y - y)‖ ≤ ‖γ y - y‖ :=
        IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => pow_sub_le γ hγ y _
      rwa [sum_sub_distrib, ← Bap, B0, zero_sub, norm_neg, sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℚ_[p],
        norm_smul, Padic.norm_p] at this
    have h₄ : ‖γ y - y‖ ≤ max δ ((p : ℝ)⁻¹ ^ 2 * ‖y‖) := by
      rw [show γ y - y = (γ - ψ) y + (ψ y - y) by rw [LinearMap.sub_apply]; abel]
      exact add_le (h₂.trans (le_max_left _ _)) ((hψ y).trans (le_max_right _ _))
    have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have q0 : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
    have q1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ p1
    have δ0 : 0 ≤ δ := (norm_nonneg _).trans h₂
    have h₅ : (p : ℝ)⁻¹ ^ 2 * ‖y‖ ≤ δ := by
      have := mul_nonneg q0.le (norm_nonneg y)
      rcases le_max_iff.1 (h₃.trans h₄) with h | h <;> nlinarith
    rw [show ψ x - x = (ψ y - y) + (ψ z - z) by rw [hy, map_sub]; abel]
    exact add_le ((hψ y).trans h₅) h₁

variable {ι : Type} [Fintype ι]

def mat (ψ : Matrix ι ι ℤ_[p]) : Module.End ℚ_[p] (ι → V) where
  toFun x a := ∑ b, (ψ a b : ℚ_[p]) • x b
  map_add' _ _ := funext fun _ => by simp [sum_add_distrib]
  map_smul' c _ := funext fun _ => by simp [smul_sum, smul_comm c]

theorem mat_le (ψ : Matrix ι ι ℤ_[p]) {c r : ℝ} (c0 : 0 ≤ c) (r0 : 0 ≤ r) (h : ∀ a b, ‖ψ a b‖ ≤ c) (x : ι → V) (hx : ∀ b, ‖x b‖ ≤ r) (a : ι) :
    ‖mat ψ x a‖ ≤ c * r :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg c0 r0) fun b _ => by
    rw [norm_smul]
    exact mul_le_mul (h a b) (hx b) (norm_nonneg _) c0

omit [IsUltrametricDist V] in
theorem mat_sub_one [DecidableEq ι] (ψ : Matrix ι ι ℤ_[p]) (x : ι → V) (a : ι) : mat (ψ - 1) x a = mat ψ x a - x a := by
  change ∑ b, _ = ∑ b, _ - _
  simp only [Matrix.sub_apply, PadicInt.coe_sub, sub_smul, sum_sub_distrib]
  rw [sum_eq_single a (f := fun b => (((1 : Matrix ι ι ℤ_[p]) a b : ℤ_[p]) : ℚ_[p]) • x b)
    (fun b _ h => by rw [Matrix.one_apply_ne' h, PadicInt.coe_zero, zero_smul]) (by simp), Matrix.one_apply_eq, PadicInt.coe_one, one_smul]

theorem tuple [DecidableEq ι] (γ : Module.End ℚ_[p] V) (ψ : Matrix ι ι ℤ_[p]) (F : Submodule ℚ_[p] V) (T : ℕ → V →ₗ[ℚ_[p]] V)
    (hγ : ∀ y, ‖γ y‖ ≤ ‖y‖) (hψ : ∀ a b, ‖(ψ - 1) a b‖ ≤ (p : ℝ)⁻¹ ^ 2) (γF : ∀ y ∈ F, γ y ∈ F)
    (T₁ : ∀ l y, (γ ^ p ^ l) y = y → T l y = y) (T₂ : ∀ l, ∀ y ∈ F, T l ((γ ^ p ^ l) y) = T l y ∧ ‖T l y‖ ≤ p * ‖y‖)
    {δ : ℝ} (δ0 : 0 ≤ δ) (m : ℕ) (x : ι → V) (xF : ∀ a, x a ∈ F) (hm : ∀ a, (γ ^ p ^ m) (x a) = x a)
    (hx : ∀ a, ‖γ (x a) - mat ψ x a‖ ≤ δ) (a : ι) : ‖mat ψ x a - x a‖ ≤ p * δ := by
  have pw : ∀ k (y : ι → V) a, ((γ.compLeft ι : Module.End ℚ_[p] (ι → V)) ^ k) y a = (γ ^ k) (y a) := fun k y a => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]; rfl
  have mF : ∀ y : ι → V, (∀ a, y a ∈ F) → ∀ a, mat ψ y a ∈ F := fun y hy a => F.sum_mem fun b _ => F.smul_mem _ (hy b)
  have := core (γ.compLeft ι) (mat ψ) (Submodule.pi Set.univ fun _ => F) (fun l => (T l).compLeft ι)
    (LinearMap.ext fun y => funext fun a => by
      change γ (∑ b, _) = ∑ b, _
      simp [map_sum])
    (fun y => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => (hγ _).trans (norm_le_pi_norm y a))
    (fun y => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => by
      rw [Pi.sub_apply, ← mat_sub_one]
      exact mat_le _ (by positivity) (norm_nonneg _) hψ y (norm_le_pi_norm y) a)
    (fun y hy a h => γF _ (hy a h)) (fun y hy a _ => mF y (fun b => hy b trivial) a)
    (fun l y h => funext fun a => T₁ l _ (by rw [← pw, h]))
    (fun l y hy => funext fun a => by
      change T l _ = T l _
      rw [pw]
      exact (T₂ l _ (hy a trivial)).1)
    (p * δ) m x (fun a _ => xF a) (funext fun a => by rw [pw, hm])
    fun l _ => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a =>
      (T₂ l _ (F.sub_mem (γF _ (xF a)) (mF x xF a))).2.trans (mul_le_mul_of_nonneg_left (hx a) p.cast_nonneg)
  exact (norm_le_pi_norm (mat ψ x - x) a).trans this

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.AxTateTraces
