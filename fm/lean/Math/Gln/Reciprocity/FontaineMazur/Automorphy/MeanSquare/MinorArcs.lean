import Gln.Reciprocity.FontaineMazur.Automorphy.MeanSquare.Oscillation
import Gln.Reciprocity.FontaineMazur.Automorphy.MeanSquare.Antiperiods

noncomputable section

open NumberField Matrix Filter
open LocalHarmonicAnalysis.FlathNumberField (φK)

namespace FontaineMazurTheory.Automorphy.MeanSquare

variable {K : Type} [Field K] [NumberField K] {n N m : ℕ} {ε M : ℝ} {W : G K n → ℂ} {y : Fin n → Adele K} {h z : G K n}
  {A : Type} [AddCommGroup A]

structure IsShear (N : ℕ) (ε : ℝ) (h : G K n) (y : Fin n → Adele K) (S : A → G K n) (B : A →+ Fin n → Adele K) : Prop where
  add : ∀ a b, S (a + b) = S a * S b
  fixes : ∀ a b, (S a).val *ᵥ B b = B b
  periods : ∀ a, ∃ c, (HasLevel N (h⁻¹ * S c * h) ∧ displacement (h⁻¹ * S c * h) ≤ ε ∧ IsTiny N ε ((h⁻¹).val *ᵥ B c)) ∧
    ∃ (γ : _) (ξ : Fin n → K), S (c - a) = rat K γ ∧ y + B (c - a) = (rat K γ).val *ᵥ y + fun i => φK K (ξ i)
  anti : ∀ δ, ∃ a x, rat K δ * S a = upper x * rat K δ ∧ psi K (superSum x) * lastRowCharacter (B a) (rat K δ) = -1

def IsMinor (N : ℕ) (ε : ℝ) (h : G K n) (y : Fin n → Adele K) : Prop :=
  ∃ (A : Type) (_ : AddCommGroup A) (S : A → G K n) (B : _), IsShear N ε h y S B

def HasBoundedTermCount (C : ℝ) (W : G K n → ℂ) (h : G K n) : Prop := ∃ s : Finset (GL (Fin n) K ⧸ unipotent n K), s.card ≤ C ∧
  ∀ z ∈ ball K n 2, ∀ γ ∉ s, W (rat K γ.out⁻¹ * (h * z)) = 0

theorem wave_rat_eq_one (ξ : Fin n → K) (δ : GL (Fin n) K) : lastRowCharacter (fun i => φK K (ξ i)) (rat K δ) = 1 :=
  (congrArg (psi K) ((φK K).map_dotProduct (lastRow δ) ξ).symm).trans (psi_rat _)

theorem series_inv_mulVec (W : G K n → ℂ) (y : Fin n → Adele K) (h : G K n) : series W ((h⁻¹).val *ᵥ y) h =
    ∑' γ : GL (Fin n) K ⧸ unipotent n K, lastRowCharacter y (rat K γ.out⁻¹) * W (rat K γ.out⁻¹ * h) :=
  tsum_congr fun γ => by rw [← lastRowCharacter, ← lastRowCharacter_mul, mul_inv_cancel_right, mul_comm]

theorem term_out (hW : IsWhittaker W) (δ : GL (Fin n) K) (y : Fin n → Adele K) (h : G K n) :
    lastRowCharacter y (rat K (δ : _ ⧸ unipotent n K).out⁻¹) * W (rat K (δ : _ ⧸ unipotent n K).out⁻¹ * h) =
      lastRowCharacter y (rat K δ⁻¹) * W (rat K δ⁻¹ * h) := by
  obtain ⟨ν, e⟩ := QuotientGroup.mk_out_eq_mul (unipotent n K) δ
  obtain ⟨x, hx⟩ := mem_unipotent_iff_exists.1 (inv_mem ν.2)
  rw [e, _root_.mul_inv_rev, map_mul, ← hx, show rat K (upper x) = _ from map_upper .., mul_assoc, hW, ← map_superSum,
    psi_rat, one_mul, lastRowCharacter, lastRow_unipotent_mul (upper_mem _), lastRowCharacter]

private theorem norm_fwdDiff_le (osc : HasOscillation N m M W) (hz : z ∈ near K n N) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {θ : A → G K n} {c : A → ℂ}
    {a : A} (hθ : ∀ b, θ (b + a) = θ b * z) (hc : ∀ b, c (b + a) = c b * ζ) (one : ‖c 0‖ = 1) :
    ‖(fwdDiff a)^[m] (fun b => c b * W (θ b)) 0‖ ≤ (N * displacement z + ‖ζ - 1‖) ^ m * M := by
  induction m generalizing M W with
  | zero => simpa [one] using osc _
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    convert ih (((osc.2 z hz).const_mul ζ).add ((osc.of_le m.le_succ).const_mul (ζ - 1))) using 1
    · refine congrArg (‖(fwdDiff a)^[m] · 0‖) (funext fun b => ?_)
      simp only [fwdDiff, hθ, hc]; ring
    · rw [hζ]; ring

theorem displacement_pow_le {k : ℕ} (hk : k * displacement z ≤ 1 / 2) : displacement (z ^ k) ≤ 2 * (k * displacement z) := by
  have := displacement_nonneg z
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast at hk ⊢
    have := ih (by linarith)
    rw [pow_succ]; nlinarith [displacement_mul_le (z ^ k) z]

theorem IsMinor.norm_series_le {C η : ℝ} (minor : IsMinor N ε h y) (hW : IsWhittaker W) (osc : HasOscillation N m M W)
    (few : HasBoundedTermCount C W h) (hN : 4 * m ≤ N) (hε : N * ε ≤ η) (hη : η ∈ Set.Icc 0 1)
    (slow : ∀ g u, W g ≠ 0 → IsTiny N ε u → ‖lastRowCharacter u g - 1‖ ≤ η) :
    ‖series W ((h⁻¹).val *ᵥ y) h‖ ≤ C * ((2 * η) ^ m * M) := by
  obtain ⟨A, _, S, B, sh⟩ := minor
  obtain ⟨s, card, zero⟩ := few
  have M0 := osc.nonneg; have η0 := hη.1
  have S0 : S 0 = 1 := by simpa using sh.add 0 0
  have step {c} (hc : displacement (h⁻¹ * S c * h) ≤ ε) : N * displacement (h⁻¹ * S c * h) ≤ η := by grw [hc, hε]
  have main := norm_tsum_le_of_antiperiodic (s := s) (m := m) (ε := (2 * η) ^ m * M)
    (φ := fun γ a => lastRowCharacter (y + B a) (rat K γ.out⁻¹) * W (rat K γ.out⁻¹ * (S a * h)))
    (D := {c | HasLevel N (h⁻¹ * S c * h) ∧ displacement (h⁻¹ * S c * h) ≤ ε ∧ IsTiny N ε ((h⁻¹).val *ᵥ B c)})
    (fun a => ?_) (fun γ => ?_) (fun c hc k hk γ hγ => ?_) fun c hc γ => ?_
  · simp only [map_zero, add_zero, S0, one_mul] at main
    grw [series_inv_mulVec, main, card]
  · obtain ⟨c, hc, γ, ξ, e, e'⟩ := sh.periods a
    refine ⟨c, hc, MulAction.toPerm γ⁻¹, fun i b => ?_⟩
    rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, term_out hW, smul_eq_mul, _root_.mul_inv_rev, inv_inv,
      map_mul, lastRowCharacter_mul, add_comm b, sh.add, map_add, ← add_assoc, e', mulVec_add, ← e, sh.fixes]
    simp only [lastRowCharacter_add, wave_rat_eq_one, mul_one, mul_assoc]
  · obtain ⟨a, x, e, e'⟩ := sh.anti γ.out⁻¹
    refine ⟨a, fun b => ?_⟩
    dsimp only
    rw [map_add, ← add_assoc, lastRowCharacter_add, add_comm b, sh.add, mul_assoc (S a), ← mul_assoc _ (S a), e, mul_assoc (upper x), hW]
    linear_combination (lastRowCharacter (y + B b) (rat K γ.out⁻¹) * W (rat K γ.out⁻¹ * (S b * h))) * e'
  · have pow (k : ℕ) : S (k • c) * h = h * (h⁻¹ * S c * h) ^ k := by
      induction k with
      | zero => simp [S0]
      | succ k ih => rw [succ_nsmul, sh.add, pow_succ, ← mul_assoc h, ← ih]; group
    have : k * displacement (h⁻¹ * S c * h) ≤ 1 / 4 := by
      have : (4 * k : ℝ) ≤ N := mod_cast (by omega)
      nlinarith [step hc.2.1, hη.2, displacement_nonneg (h⁻¹ * S c * h)]
    rw [pow, zero _ (HasLevel.mem_ball ((levelGroup K n N).pow_mem hc.1 k)
      (by linarith [displacement_pow_le (this.trans (by norm_num))]) le_rfl) γ hγ, mul_zero]
  · by_cases! none : ∀ b, W (rat K γ.out⁻¹ * (S b * h)) = 0
    · simp only [fwdDiff_iter_eq_sum_shift, none, mul_zero, smul_zero, Finset.sum_const_zero, norm_zero]; positivity
    obtain ⟨b, hb⟩ := none
    have near := slow _ _ hb hc.2.2
    rw [← lastRowCharacter_mul, ← mul_assoc, mul_inv_cancel_right, lastRowCharacter_mul, sh.fixes] at near
    refine (norm_fwdDiff_le (a := c) (θ := fun b => rat K γ.out⁻¹ * (S b * h)) (c := fun b => lastRowCharacter (y + B b) (rat K γ.out⁻¹))
      osc ⟨hc.1, (step hc.2.1).trans hη.2⟩ (norm_lastRowCharacter (B c) (rat K γ.out⁻¹))
      (fun b => by rw [sh.add]; group) (fun b => by rw [map_add, ← add_assoc, lastRowCharacter_add]) (norm_lastRowCharacter ..)).trans ?_
    have := displacement_nonneg (h⁻¹ * S c * h)
    gcongr; linarith [step hc.2.1]

end FontaineMazurTheory.Automorphy.MeanSquare
