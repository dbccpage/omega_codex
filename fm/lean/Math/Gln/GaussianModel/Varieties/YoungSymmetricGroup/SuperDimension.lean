import Gln.GaussianModel.Varieties.YoungSymmetricGroup.CycleProducts

noncomputable section

namespace GaussianVarieties.Young
open Equiv Finset Module Submodule Filter
open scoped Nat

variable {α ι ι' M : Type*} [Fintype α] [Fintype ι] [Fintype ι'] [AddCommGroup M] [Module ℝ M] {m : ℕ}

theorem sq_trace_le (V : Submodule ℝ (EuclideanSpace ℝ α)) (v : α → V) : (∑ i, (v i).1 i) ^ 2 ≤ (∑ i, ∑ j, (v i).1 j ^ 2) * finrank ℝ V := by
  have b := stdOrthonormalBasis ℝ V
  convert sum_mul_sq_le_sq_mul_sq univ (fun p : α × _ => b.repr (v p.1) p.2) fun p => (b p.2).1 p.1 using 2
  · rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => by simpa using congr($(b.sum_repr (v i)).1 i).symm
  · simp [Fintype.sum_prod_type, ← EuclideanSpace.real_norm_sq_eq]
  · simp [Fintype.sum_prod_type_right, ← EuclideanSpace.real_norm_sq_eq, show ∀ i, ‖(b i).1‖ = 1 from b.norm_eq_one]

theorem sum_card_fixed [DecidableEq ι] (σ : Perm (Fin m)) :
    ∑ τ : Perm (Fin m), #{f : Fin m → ι | f ∘ σ = f ∘ τ} ≤ (m + 1) ^ Fintype.card ι * m ! := by
  let c (f : Fin m → ι) (i : ι) : Fin (m + 1) := ⟨Fintype.card {k // f k = i}, by simpa using Fintype.card_subtype_le (f · = i)⟩
  have (f : Fin m → ι) : ∃ π : Perm (Fin m), ∀ k, (Quotient.out (s := Setoid.ker c) ⟦f⟧) (π k) = f k :=
    ⟨_, ofFiberEquiv_map fun i => Fintype.equivOfCardEq congr($(Quotient.mk_out (s := Setoid.ker c) f) i |>.1).symm⟩
  choose π hπ using this
  rw [← card_sigma]
  refine (card_le_card_of_injOn (t := univ) (fun p => (c p.2, π p.2 * p.1)) (by simp) ?_).trans (by simp [Fintype.card_perm])
  rintro ⟨τ, f⟩ a ⟨τ', g⟩ b e
  simp only [Prod.mk.injEq, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_univ, mem_filter, true_and] at a b e
  obtain rfl : f = g := σ.surjective.injective_comp_right <| a.trans <| .trans (funext fun k => by
    rw [Function.comp_apply, Function.comp_apply, ← hπ f, ← hπ g, Quotient.sound (s := Setoid.ker c) e.1]
    exact congrArg _ congr($(e.2) k)) b.symm
  simpa using e.2

theorem pow_le_finrank [DecidableEq ι] (v : Perm (Fin m) → M) (K : Perm (Fin m) → Perm (Fin m) → ℝ)
    (rel : ∀ c : Perm (Fin m) → ℝ, ∑ σ, c σ • v σ = 0 → ∀ τ, ∑ σ, c σ * K σ τ = 0)
    (diag : ∀ σ, K σ σ = Fintype.card ι ^ m) (off : ∀ σ τ, |K σ τ| ≤ #{f : Fin m → ι | f ∘ σ = f ∘ τ}) :
    Fintype.card ι ^ (2 * m) ≤ (m + 1) ^ Fintype.card ι ^ 2 * finrank ℝ (span ℝ (.range v)) := by
  let T := Fintype.linearCombination ℝ fun σ => WithLp.toLp 2 (K σ)
  have r : finrank ℝ T.range ≤ finrank ℝ (span ℝ (.range v)) := by
    have := Submodule.finrank_mono (show (Fintype.linearCombination ℝ v).ker ≤ T.ker from fun c h => by
      rw [LinearMap.mem_ker]; ext τ; simpa [T, Fintype.linearCombination_apply] using rel c h τ)
    have a := T.finrank_range_add_finrank_ker
    have b := (Fintype.linearCombination ℝ v).finrank_range_add_finrank_ker
    rw [Fintype.range_linearCombination] at b; omega
  have s (σ) : ∑ τ, K σ τ ^ 2 ≤ ((m + 1) ^ Fintype.card (ι × ι) * m ! : ℕ) := by
    grw [← sum_card_fixed (ι := ι × ι) σ, Nat.cast_sum]
    gcongr with τ
    grw [← sq_abs, off, sq, ← Nat.cast_mul, ← card_product]
    exact Nat.cast_le.2 (card_equiv (arrowProdEquivProdArrow ..).symm (by simp [funext_iff, forall_and])).le
  have t := sq_trace_le T.range fun σ => ⟨.toLp 2 (K σ), by rw [Fintype.range_linearCombination]; exact subset_span ⟨σ, rfl⟩⟩
  simp only [diag] at t
  grw [r, sum_le_sum fun σ _ => s σ] at t
  simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, Fintype.card_prod, ← sq] at t
  rw [← Nat.cast_le (α := ℝ), ← mul_le_mul_iff_right₀ (a := (m ! : ℝ) ^ 2) (by positivity)]
  push_cast at t ⊢
  linear_combination t

theorem le_of_pow_le {n r C e : ℕ} (h : ∀ᶠ m in atTop, n ^ (2 * m) ≤ (m + 1) ^ e * (C * r ^ (2 * m))) : n ≤ r := by
  by_contra! l
  have o := (isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt (r₁ := (r : ℝ) ^ 2) (r₂ := n ^ 2) e
    (by simp only [norm_pow, Real.norm_natCast]; gcongr)).const_mul_left (2 ^ e * C)
  obtain ⟨m, a, b, c⟩ := (h.and ((o.bound one_half_pos).and (eventually_ge_atTop 1))).exists
  grw [show m + 1 ≤ 2 * m by omega, ← Nat.cast_le (α := ℝ)] at a
  have : (0 : ℝ) < n ^ (2 * m) := pow_pos (Nat.cast_pos.2 (by omega)) _
  simp [← pow_mul, mul_pow] at a b
  linarith

theorem exists_kills (w : ι → ℕ) {a b : ℕ} (h : Fintype.card ι < a + b) : ∃ m > 0, ∃ c : Perm (Fin m) → ℝ,
    (∀ f, Kills w c f) ∧ ∑ σ, c σ * cyc (fun n => (a - (-1) ^ n * b : ℝ)) σ ≠ 0 := by
  classical
  by_contra! H
  refine h.not_ge (le_of_pow_le (C := 1) (e := (a + b) ^ 2) ((eventually_gt_atTop 0).mono fun m m0 => ?_))
  let ρ (f : Fin m → ι) := Function.invFun fun σ : Perm (Fin m) => f ∘ σ
  have := pow_le_finrank (ι := Fin (a + b)) (fun σ f g => sign w f (ρ f g * σ)) (fun σ τ => cyc (fun n => (a - (-1) ^ n * b : ℝ)) (τ⁻¹ * σ))
    (fun c z τ => ?_) (by simp) fun σ τ => ?_
  · grw [Submodule.finrank_le] at this
    simpa [Module.finrank_pi_fintype, two_mul, pow_add] using this
  · rw [← Equiv.sum_comp (.mulLeft τ)]
    simp only [coe_mulLeft, inv_mul_cancel_left]
    refine H m m0 _ fun f σ => ?_
    obtain ⟨σ, rfl⟩ := mul_right_surjective τ σ
    have e : f ∘ ρ f (f ∘ σ) = f ∘ σ := Function.invFun_eq (f := fun σ : Perm (Fin m) => f ∘ σ) ⟨σ, rfl⟩
    have fix (k) : f ((σ * (ρ f (f ∘ σ))⁻¹) k) = f k := by simpa using congr($e ((ρ f (f ∘ σ))⁻¹ k)).symm
    have := congr($z f (f ∘ σ) * sign w f (σ * (ρ f (f ∘ σ))⁻¹))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_assoc (c _), ← sign_mul fix, ← sign_comm fix] at this
    rw [← Equiv.sum_comp (.mulLeft τ)] at this
    simpa [mul_assoc] using this
  · calc _ ≤ cyc (power (fun _ : Fin (a + b) => 0) fun _ => (1 : ℝ)) (τ⁻¹ * σ) := ?_
      _ = _ := ?_
    · refine (map_cyc (absHom (α := ℝ))).trans_le (Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => abs_nonneg _) fun n _ => (abs_sub ..).trans ?_)
      simp [power]
    · rw [cyc_comm, cyc_power, ← sum_boole]
      refine sum_congr rfl fun f _ => ?_
      simp only [pow_zero, mul_one, prod_const_one, smul_eq_mul]
      refine dite_congr (by rw [← τ.forall_congr_right]; simp [funext_iff]) (fun _ => ?_) fun _ => rfl
      rw [show Perm.subtypePerm _ _ = 1 from Equiv.ext fun x => absurd x.2 (by simp)]; simp

end GaussianVarieties.Young
