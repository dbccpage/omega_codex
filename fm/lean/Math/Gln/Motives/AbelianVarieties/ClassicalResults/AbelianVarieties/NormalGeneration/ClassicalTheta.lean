import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NormalGeneration.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv.KClassical
open Complex
open SiegelFamily (sym siegel IsClassicalThetaFunction classicalThetaSeries)
open scoped Real

variable {g : ℕ} {τ : sym g}

def space (d : ℕ) (τ : sym g) (u : Fin g → ℂ) : Submodule ℂ ((Fin g → ℂ) → ℂ) where
  carrier := {f | IsClassicalThetaFunction d τ u f}
  add_mem' ha hb := ⟨ha.diff.add hb.diff, fun j z => by simp only [Pi.add_apply, ha.one, hb.one],
    fun j z => by simp only [Pi.add_apply, ha.tau, hb.tau, mul_add]⟩
  zero_mem' := ⟨differentiable_const 0, fun _ _ => rfl, fun _ _ => by simp⟩
  smul_mem' c f h := ⟨h.diff.const_smul c, fun j z => by simp only [Pi.smul_apply, h.one],
    fun j z => by simp only [Pi.smul_apply, h.tau, smul_eq_mul]; ring⟩

theorem mem_space {d : ℕ} {u : Fin g → ℂ} {f : (Fin g → ℂ) → ℂ} : f ∈ space d τ u ↔ IsClassicalThetaFunction d τ u f := Iff.rfl

theorem cl_mul {a b : ℕ} {u u' w : Fin g → ℂ} {f f' : (Fin g → ℂ) → ℂ} (h : a • u + b • u' = (a + b) • w)
    (hf : IsClassicalThetaFunction a τ u f) (hf' : IsClassicalThetaFunction b τ u' f') : IsClassicalThetaFunction (a + b) τ w (f * f') := by
  refine ⟨hf.diff.mul hf'.diff, fun j z => by simp only [Pi.mul_apply, hf.one, hf'.one], fun j z => ?_⟩
  have h1 := congrFun h j
  simp only [Pi.add_apply, Pi.smul_apply] at h1
  simp only [nsmul_eq_mul] at h1
  rw [Pi.mul_apply, Pi.mul_apply, hf.tau, hf'.tau, mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  push_cast at h1 ⊢
  linear_combination (-(2 * π * I)) * h1

theorem mul_le {a b : ℕ} {u u' w : Fin g → ℂ} (h : a • u + b • u' = (a + b) • w) :
    space a τ u * space b τ u' ≤ space (a + b) τ w :=
  Submodule.mul_le.2 fun _ hf _ hf' => cl_mul h hf hf'

theorem cl_neg {d : ℕ} {u : Fin g → ℂ} {f : (Fin g → ℂ) → ℂ} (hf : IsClassicalThetaFunction d τ u f) : IsClassicalThetaFunction d τ (-u) fun z => f (-z) := by
  refine ⟨hf.diff.comp differentiable_id.neg, fun j z => ?_, fun j z => ?_⟩
  · have h := hf.one j (-(z + Pi.single j 1))
    rw [← h]
    congr 1
    abel
  · have h := hf.tau j (-(z + τ.1 j))
    have h1 : -(z + τ.1 j) + τ.1 j = -z := by abel
    rw [h1] at h
    rw [h, ← mul_assoc, ← Complex.exp_add]
    simp only [Pi.neg_apply, Pi.add_apply]
    have h2 : -(π * I * d * τ.1 j j) - 2 * π * I * d * (z j + -u j) +
        (-(π * I * d * τ.1 j j) - 2 * π * I * d * (-(z j + τ.1 j j) + u j)) = 0 := by ring
    rw [h2, Complex.exp_zero, one_mul]

theorem base_le (hB : LevelThreeProductsGenerateLevelSix) (hτ : τ ∈ siegel g) {u u' w : Fin g → ℂ} (h : u + u' = 2 • w) :
    space 6 τ w ≤ space 3 τ u * space 3 τ u' := by
  intro f hf
  refine Submodule.span_le.2 ?_ (hB g τ u u' w f hτ h hf)
  rintro _ ⟨f₁, f₂, h₁, h₂, rfl⟩
  exact Submodule.mul_mem_mul h₁ h₂

theorem step_le (hB : LevelThreeProductsGenerateLevelSix) (hS : TranslateProductsGenerateLevelSum) (hτ : τ ∈ siegel g) {c : ℕ} (hc : 0 < c) :
    space (6 + c) τ 0 ≤ space 3 τ 0 * space (3 + c) τ 0 := by
  intro f hf
  refine Submodule.span_le.2 ?_ (hS g 6 c τ 0 f (by norm_num) hc hτ hf)
  rintro _ ⟨v, v', f₁, f₂, h, h₁, h₂, rfl⟩
  have h3 : space 6 τ v * space c τ v' ≤ space 3 τ 0 * space (3 + c) τ 0 :=
    calc space 6 τ v * space c τ v' ≤ space 3 τ 0 * space 3 τ (2 • v) * space c τ v' :=
          mul_le_mul' (base_le hB hτ (zero_add _)) le_rfl
      _ = space 3 τ 0 * (space 3 τ (2 • v) * space c τ v') := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul' le_rfl (mul_le (by rw [smul_smul, smul_zero]; exact h.trans (smul_zero _)))
  exact h3 (Submodule.mul_mem_mul h₁ h₂)

theorem six_le (hB : LevelThreeProductsGenerateLevelSix) (hS : TranslateProductsGenerateLevelSum) (hτ : τ ∈ siegel g) {k : ℕ} (hk : 0 < k) :
    space (6 * (k + 1)) τ 0 ≤ space 6 τ 0 * space (6 * k) τ 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have h1 := step_le hB hS hτ (c := 6 * (n + 1)) (by omega)
  have h2 := step_le hB hS hτ (c := 6 * n + 3) (by omega)
  rw [show 6 + 6 * (n + 1) = 6 * (n + 1 + 1) by omega] at h1
  rw [show 6 + (6 * n + 3) = 3 + 6 * (n + 1) by omega, show 3 + (6 * n + 3) = 6 * (n + 1) by omega] at h2
  calc space (6 * (n + 1 + 1)) τ 0 ≤ space 3 τ 0 * (space 3 τ 0 * space (6 * (n + 1)) τ 0) :=
        h1.trans (mul_le_mul' le_rfl h2)
    _ = space 3 τ 0 * space 3 τ 0 * space (6 * (n + 1)) τ 0 := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul' (mul_le (a := 3) (b := 3) (by simp)) le_rfl

theorem le_span (hB : SiegelFamily.StBasis) (hτ : τ ∈ siegel g) {d m : ℕ} (hd : 0 < d) (hm : m = d ^ g) {u : Fin g → ℂ}
    {f : Fin m → (Fin g → ℂ) → ℂ} (hf : ∀ i, IsClassicalThetaFunction d τ u (f i)) (hli : LinearIndependent ℂ f) :
    space d τ u ≤ Submodule.span ℂ (Set.range f) := by
  obtain ⟨h1, h2⟩ := hB g d τ u hd hτ
  have h3 : space d τ u ≤ Submodule.span ℂ (Set.range fun (c : Fin g → Fin d) z => classicalThetaSeries d c τ (z + u)) := by
    intro φ hφ
    obtain ⟨k, hk⟩ := h2 φ hφ
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨k, ?_⟩
    funext z
    simp [hk]
  have h4 : Submodule.span ℂ (Set.range f) ≤ space d τ u := Submodule.span_le.2 (Set.range_subset_iff.2 hf)
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range fun (c : Fin g → Fin d) z => classicalThetaSeries d c τ (z + u))
  refine h3.trans (Submodule.eq_of_le_of_finrank_eq (h4.trans h3) ?_).ge
  rw [finrank_span_eq_card hli, finrank_span_eq_card h1]
  simp [hm]

end AbelianMotives.ClassicalResults₂.Cv.KClassical
