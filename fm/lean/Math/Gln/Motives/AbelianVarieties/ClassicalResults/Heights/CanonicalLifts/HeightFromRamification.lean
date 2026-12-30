import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.WeilHeights

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
open ShtukaTheory.Abelian
open CanonicalThetaHeight (HasProjectiveHeightLe cst)
open SiegelFamily (sym siegel)

namespace ThetaConstantHeight

theorem ex_add (a b : ℂ) : ex (a + b) = ex a * ex b := by rw [ex, mul_add, Complex.exp_add]; rfl

theorem ex_pow {a : ℂ} {n : ℕ} {k : ℤ} (h : n * a = k) : ex a ^ n = 1 := by
  rw [ex, ← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I k, ← h]
  congr 1
  ring

theorem root_ex (q : ℚ) : CanonicalThetaHeight.Root (ex q) := .inr ⟨q.den, q.den_pos, ex_pow (k := q.num) (by exact_mod_cast q.den_mul_eq_num)⟩

theorem ht_four {g M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {τ : sym g} {b : ℝ} (h : HasProjectiveHeightLe (thetaConstantOfLevel M τ) b) :
    HasProjectiveHeightLe (fun a : HomologyBasisIndex g → Fin 4 => cst τ fun i => (a i : ℕ) / 4) b := by
  obtain ⟨r, rfl⟩ := h4
  have hr : 0 < r := by omega
  refine (CanonicalThetaHeight.lHt _ _ _ _ h).2.2.1 1 _ fun a => ⟨_, fun i => ⟨a i * r, Nat.mul_lt_mul_of_pos_right (a i).2 hr⟩,
    root_ex ((∑ i, (((a (.inl i) : ℕ) : ℚ) / 4) * (((a (.inr i) : ℕ) : ℚ) / 4)) / 2), ?_⟩
  have e : (fun i => (((a i * r : ℕ) : ℚ) / (4 * r : ℕ))) = fun i => ((a i : ℕ) : ℚ) / 4 := by
    funext i
    have : (r : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
  rw [thetaConstantOfLevel, e, SiegelHeight, one_mul, mul_left_comm, ← ex_add]
  simp [ex, neg_div]

theorem fixed {g M : ℕ} {τ : sym g} {σ : ℂ ≃+* ℂ} (h₁ : σ (ex (1 / (8 * M ^ 2))) = ex (1 / (8 * M ^ 2)))
    (h₂ : Par (σ ∘ thetaConstantOfLevel M τ) (thetaConstantOfLevel M τ)) : ∀ a ∈ fld M τ, σ a = a := by
  intro a ha
  obtain ⟨c, hc, h₂⟩ := h₂
  have h₃ (i) : σ (thetaConstantOfLevel M τ i) = c * thetaConstantOfLevel M τ i := congrFun h₂ i
  induction ha using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨_ | o, rfl⟩ := hx
    · exact h₁
    · simp only [Option.elim, map_div₀, h₃, mul_div_mul_left _ _ hc]
  | algebraMap x => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

theorem sum_le {s : Finset ℕ} {m : ℕ} {x : ℝ} (hm : 0 < m) (hs : s ⊆ m.primeFactors) (hx : 0 ≤ x) :
    ∑ q ∈ s, (Real.log q + x) ≤ Real.log m * (1 + 2 * x) := by
  have h₁ : ∑ q ∈ m.primeFactors, Real.log q ≤ Real.log m := by
    have pos : ∀ q ∈ m.primeFactors, 0 < (q : ℝ) := fun q hq => by exact_mod_cast Nat.pos_of_mem_primeFactors hq
    rw [← Real.log_prod fun q hq => (pos q hq).ne']
    refine Real.log_le_log (Finset.prod_pos pos) ?_
    exact (Nat.cast_prod _ _).ge.trans (Nat.cast_le.2 (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)))
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs fun q _ _ => add_nonneg (Real.log_natCast_nonneg q) hx).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun q hq => ?_
  have h₂ : Real.log 2 ≤ Real.log q :=
    Real.log_le_log two_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le)
  nlinarith [Real.log_two_gt_d9]

theorem log_le {n p C : ℕ} (hn : 0 < n) (h : n ≤ p ^ C) : Real.log n ≤ C * Real.log p := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast h)

theorem exists_bound (A C m : ℕ) : ∃ B : ℕ, ∀ l x y z : ℝ, 0 ≤ l → 0 ≤ x → x ≤ C * l → y ≤ m + C * l → z ≤ y * (1 + 2 * x) →
    A * ((1 + x) ^ A + z) ≤ B * (1 + l) ^ B := by
  refine ⟨A * ((1 + C) ^ A + (m + C) * (1 + 2 * C)) + A + 2, fun l x y z hl hx h₁ h₂ h₃ => ?_⟩
  have hC : (0 : ℝ) ≤ C := C.cast_nonneg
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  generalize hB : A * ((1 + C) ^ A + (m + C) * (1 + 2 * C)) + A + 2 = B
  have t : 1 ≤ 1 + l := by linarith
  have k₁ : (1 + x) ^ A ≤ (1 + C) ^ A * (1 + l) ^ B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t (show A ≤ B by omega)) (by positivity))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have k₂ : z ≤ (m + C) * (1 + 2 * C) * (1 + l) ^ B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t (show 2 ≤ B by omega)) (by positivity))
    have := mul_le_mul (show y ≤ (m + C) * (1 + l) by nlinarith) (show 1 + 2 * x ≤ (1 + 2 * C) * (1 + l) by nlinarith)
      (by positivity) (by positivity)
    refine (h₃.trans this).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (add_le_add k₁ k₂) A.cast_nonneg).trans ?_
  rw [← add_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast show A * ((1 + C) ^ A + (m + C) * (1 + 2 * C)) ≤ B by omega

end ThetaConstantHeight
open ThetaConstantHeight

theorem aHeight (he : AHensel) (un : AUnram) (ro : InertiaFixesRootsOfUnity₂) : AHeight := by
  rintro g M C hM h4 ⟨A, hA⟩
  obtain ⟨B, hB⟩ := exists_bound A C (30 * M)
  refine ⟨B, fun p n e τ hτ hp hn le fin deg inert => ht_four hM h4 ?_⟩
  have : NumberField (fld M τ) := ⟨⟩
  have hl := Real.log_natCast_nonneg p
  by_cases h0 : ∀ c, thetaConstantOfLevel M τ c = 0
  · refine ⟨fld M τ, this, 0, 0, fun c => by rw [h0, zero_mul], ?_⟩
    rw [Height.logHeight_zero]
    positivity
  obtain ⟨c₀, h0⟩ := not_forall.1 h0
  let y (c : HomologyBasisIndex g → Fin M) : fld M τ := ⟨thetaConstantOfLevel M τ c / thetaConstantOfLevel M τ c₀, IntermediateField.subset_adjoin _ _ ⟨some (c, c₀), rfl⟩⟩
  have hy (c) : thetaConstantOfLevel M τ c = thetaConstantOfLevel M τ c₀ * y c := (mul_div_cancel₀ _ h0).symm
  refine ⟨fld M τ, this, _, y, hy, (hA τ hτ _ y (IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩) ⟨_, h0, funext hy⟩).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  have hd : 0 < Module.finrank ℚ (fld M τ) := Module.finrank_pos
  have hM' : (0 : ℝ) < (30 * M : ℕ) := by positivity
  refine hB _ _ (Real.log (30 * M * n : ℕ)) _ hl (Real.log_natCast_nonneg _) (log_le hd deg) ?_ ?_
  · rw [Nat.cast_mul _ n, Real.log_mul hM'.ne' (by positivity)]
    exact add_le_add (Real.log_le_self hM'.le) (log_le hn le)
  · rw [div_le_iff₀' (by exact_mod_cast hd)]
    refine (he _).trans (mul_le_mul_of_nonneg_left (sum_le (by positivity) (fun q hq => ?_) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _))
    have pr := Nat.prime_of_mem_primeFactors hq
    refine Nat.mem_primeFactors.2 ⟨pr, ?_, by positivity⟩
    by_contra nd
    refine un _ e q pr (fun σ hσ => fixed (ro e q (8 * M ^ 2) σ _ hσ (fun h => nd ?_) (ex_pow (k := 1) ?_)) (inert q σ nd hσ))
      (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hq))
    · exact pr.dvd_of_dvd_pow (h.trans (show 8 * M ^ 2 ∣ (30 * M * n) ^ 3 from ⟨15 ^ 3 * M * n ^ 3, by ring⟩))
    · have : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      push_cast
      field_simp

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
