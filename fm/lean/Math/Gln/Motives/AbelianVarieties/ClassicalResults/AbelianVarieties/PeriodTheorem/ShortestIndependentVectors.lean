import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.MahlerCompactness

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.PeriodTheorem
open ShtukaTheory.Abelian Matrix
open AppellHumbert₂ (E Period lat Principal)
open SiegelFamily.MahlerCompactnessTori (box form_ext form_mul)

theorem short_le {ι : Type} [Fintype ι] [DecidableEq ι] {ε δ t : ℝ} (hδ : 0 < δ) (hδε : (Fintype.card ι + 1) * δ = ε)
    (ht : 1 ≤ t) (hδt : 1 < δ ^ Fintype.card ι * t) (M : Matrix ι ι ℝ) (hM : |M.det| = 1)
    (hl : ∀ a : ι → ℤ, a ≠ 0 → ε ≤ ‖M *ᵥ fun j => (a j : ℝ)‖) :
    ∃ N : Matrix ι ι ℤ, N.det ≠ 0 ∧ ∀ i j, |(M * intMat ℝ N) i j| ≤ δ * t := by
  have hε : 0 < ε := by
    rw [← hδε]
    positivity
  let S : Set (ι → ℝ) := {x | (∃ a : ι → ℤ, x = M *ᵥ fun j => (a j : ℝ)) ∧ ∀ i, |x i| ≤ δ * t}
  have hS : ⊤ ≤ Submodule.span ℝ S := by
    by_contra h
    obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 fun e => h e.ge)
    obtain ⟨c, hc⟩ : ∃ c : ι → ℝ, ∀ x, f x = ∑ j, x j * c j :=
      ⟨_, fun x => LinearMap.pi_apply_eq_sum_univ f x⟩
    obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
      by_contra! h
      exact f0 (LinearMap.ext fun x => by simp [hc, h])
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |c j|) ⟨k, Finset.mem_univ k⟩
    have ci : 0 < |c i| := (abs_pos.2 hk).trans_le (hi k (Finset.mem_univ k))
    obtain ⟨a, a0, ha⟩ := box M hM (fun j => δ * if j = i then t else 1)
      (fun j => mul_pos hδ (by split_ifs <;> linarith)) (by rw [Finset.prod_mul_distrib]; simpa using hδt)
    have h1 := hl a a0
    generalize hx : (M *ᵥ fun j => (a j : ℝ)) = x at ha h1
    have hxS : x ∈ S := ⟨⟨a, hx.symm⟩, fun j => (ha j).le.trans
      (mul_le_mul_of_nonneg_left (by split_ifs <;> linarith) hδ.le)⟩
    have h0 : f x = 0 := hf (Submodule.subset_span hxS)
    have hj : ∀ j, j ≠ i → |x j| < δ := fun j hj => by simpa [hj] using ha j
    rw [hc, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_eq_zero_iff_eq_neg] at h0
    have h2 : |x i| * |c i| ≤ Fintype.card ι * δ * |c i| := by
      rw [← abs_mul, h0, abs_neg]
      calc _ ≤ ∑ j ∈ Finset.univ.erase i, |x j * c j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.univ.erase i, δ * |c i| := Finset.sum_le_sum fun j h => by
          rw [abs_mul]
          exact mul_le_mul (hj j (Finset.ne_of_mem_erase h)).le (hi j (Finset.mem_univ j)) (abs_nonneg _) hδ.le
        _ ≤ ∑ j : ι, δ * |c i| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
        _ = _ := by simp [mul_assoc]
    have h3 := le_of_mul_le_mul_right h2 ci
    have h4 : (0 : ℝ) ≤ Fintype.card ι * δ := by positivity
    refine h1.not_gt ((pi_norm_lt_iff hε).2 fun j => ?_)
    rw [Real.norm_eq_abs]
    by_cases e : j = i
    · rw [e]
      linarith
    · linarith [hj j e]
  let b := (Module.Basis.ofSpan hS).reindex ((Module.Basis.ofSpan hS).indexEquiv (Pi.basisFun ℝ ι))
  have hb : ∀ j, b j ∈ S := fun j => Module.Basis.ofSpan_subset hS ⟨_, (Module.Basis.reindex_apply _ _ j).symm⟩
  choose a ha using fun j => (hb j).1
  have e : (M * intMat ℝ (Matrix.of fun i j => a j i)).col = ⇑b := by
    funext j
    rw [ha j]
    rfl
  refine ⟨Matrix.of fun i j => a j i, fun h => ?_, fun i j => ?_⟩
  · have u := linearIndependent_cols_iff_isUnit.1 (e ▸ b.linearIndependent)
    rw [isUnit_iff_isUnit_det, det_mul, ← Int.cast_det, h] at u
    simp at u
  · have := (hb j).2 i
    rwa [← e] at this

theorem lat_low {g : ℕ} (Ω : Period g) : ∃ C : ℝ, 0 < C ∧ ∀ a ≠ 0, 1 ≤ C * ‖lat Ω a‖ := by
  obtain ⟨C, hC, hL⟩ := (LinearMap.toContinuousLinearMap Ω.symm.toLinearMap).bound
  refine ⟨C, hC, fun a ha => le_trans ?_ (hL _)⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  have e : LinearMap.toContinuousLinearMap Ω.symm.toLinearMap (lat Ω a) = fun i => (a i : ℝ) := Ω.symm_apply_apply _
  rw [e]
  refine le_trans ?_ (norm_le_pi_norm _ i)
  rw [Real.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hi

theorem short : LShort := by
  intro g
  have long : ∀ Ω : Period g, ∃ X, Long Ω X := fun Ω => by
    obtain ⟨C, hC, h⟩ := lat_low Ω
    refine ⟨C ^ 2, by positivity, fun a ha => ?_⟩
    have h1 := h a ha
    have p : 0 < ‖lat Ω a‖ := pos_of_mul_pos_right (zero_lt_one.trans_le h1) hC.le
    rw [inv_le_iff_one_le_mul₀ (by positivity), ← mul_pow]
    exact one_le_pow₀ h1
  by_cases hex : ∃ Ω₀ : Period g, Principal Ω₀
  swap
  · exact ⟨0, fun Ω => ⟨long Ω, fun X h => absurd ⟨Ω, h⟩ hex⟩⟩
  obtain ⟨Ω₀, ψ₀, d₀, h₀⟩ := hex
  obtain ⟨C, hC, hL⟩ : ∃ C : ℝ, 1 ≤ C ∧ ∀ v, ‖Ω₀ v‖ ≤ C * ‖v‖ := by
    obtain ⟨C, hC, hL⟩ := (LinearMap.toContinuousLinearMap Ω₀.toLinearMap).bound
    exact ⟨C + 1, by linarith, fun v => (hL v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card (HomologyBasisIndex g) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C * (2 * ((n + 1) * C) ^ n)) (one_lt_two (α := ℝ))
  refine ⟨m + n, fun Ω => ⟨long Ω, ?_⟩⟩
  rintro X ⟨ψ, d₁, h₁⟩ ⟨hX, hl⟩
  let M : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℝ := LinearMap.toMatrix' (Ω.trans Ω₀.symm).toLinearMap
  have hM : ∀ a, Ω₀ (M *ᵥ a) = Ω a := fun a => by
    simp [M, LinearMap.toMatrix'_mulVec]
  have hF : Mᵀ * intMat ℝ ψ₀ * M = intMat ℝ ψ := form_ext fun a b => by
    rw [← form_mul, ← h₀, ← h₁, hM, hM]
  have hdet : |M.det| = 1 := by
    have := congrArg det hF
    rw [det_mul, det_mul, det_transpose, ← Int.cast_det, ← Int.cast_det, d₀, d₁, Int.cast_one, mul_one] at this
    rcases mul_self_eq_one_iff.1 this with h | h <;> simp [h]
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (n + 1) * C * (X + 2) := ⟨_, rfl⟩
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have C0 : 0 < C := by linarith
  have D1 : 1 ≤ D := hD ▸ one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hC) (by linarith)
  have D0 : 0 < D := by linarith
  have Dn : 1 ≤ D ^ n := one_le_pow₀ D1
  obtain ⟨N, N0, hN⟩ := short_le (ε := (C * (X + 2))⁻¹) (δ := D⁻¹) (t := 2 * D ^ n) (inv_pos.2 D0)
    (by rw [← hn, hD]; field_simp) (by linarith)
    (by rw [← hn, inv_pow, mul_comm 2, inv_mul_cancel_left₀ (by positivity)]; exact one_lt_two) M hdet fun a ha => by
      obtain ⟨C', hC', h⟩ := lat_low Ω
      have p : 0 < ‖lat Ω a‖ := pos_of_mul_pos_right (zero_lt_one.trans_le (h a ha)) hC'.le
      have h2 := hl a ha
      rw [inv_le_iff_one_le_mul₀ (by positivity)] at h2
      have h3 : 1 ≤ ‖lat Ω a‖ * (X + 2) := by
        refine (one_le_sq_iff₀ (by positivity)).1 (h2.trans ?_)
        rw [mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      have h4 : ‖lat Ω a‖ ≤ C * ‖M *ᵥ fun j => (a j : ℝ)‖ := le_of_eq_of_le (congrArg norm (hM _).symm) (hL _)
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      refine h3.trans ((mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq (by ring))
  refine ⟨N, N0, fun j => ?_⟩
  have h4 : ‖lat Ω fun i => N i j‖ ≤ C * ‖M *ᵥ fun i => (N i j : ℝ)‖ := le_of_eq_of_le (congrArg norm (hM _).symm) (hL _)
  have h5 : ‖M *ᵥ fun i => (N i j : ℝ)‖ ≤ 2 * D ^ n := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    (hN i j).trans (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ D1))
  calc _ ≤ C * (2 * D ^ n) := h4.trans (mul_le_mul_of_nonneg_left h5 C0.le)
    _ = C * (2 * ((n + 1) * C) ^ n) * (X + 2) ^ n := by rw [hD, mul_pow _ (X + 2)]; ring
    _ ≤ (X + 2) ^ m * (X + 2) ^ n :=
      mul_le_mul_of_nonneg_right (hm.le.trans (pow_le_pow_left₀ zero_le_two (by linarith) m)) (by positivity)
    _ = _ := (pow_add _ _ _).symm

end AbelianMotives.ClassicalResults₂.PeriodTheorem
