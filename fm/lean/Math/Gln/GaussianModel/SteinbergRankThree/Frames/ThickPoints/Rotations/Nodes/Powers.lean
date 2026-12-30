import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.HermiteInterpolation

namespace SteinbergRankThree.Rotations
open Half Polynomial Finset
open scoped NNReal

variable [Datum]

private theorem inv_nnnorm_natCast_le (n : ℕ) : ‖(n : Cl)‖₊⁻¹ ≤ n := by
  obtain rfl | z := eq_or_ne n 0
  · simp
  have p : ℓ.Prime := Fact.out
  obtain ⟨e, m, d, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd z ℓ p.ne_one
  have o : ‖(m : Cl)‖₊ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[ℓ] Cl), nnnorm_algebraMap']
    exact NNReal.eq (Padic.norm_natCast_eq_one_iff.2 (p.coprime_iff_not_dvd.2 d))
  refine le_of_eq_of_le (by simp [o]) (Nat.cast_le.2 (Nat.le_of_dvd z.bot_lt (dvd_mul_right (ℓ ^ e) m)))

private theorem coeff_linear_pow (x y : Cl) (n e : ℕ) : ((C y * X + C x) ^ n).coeff e = x ^ (n - e) * n.choose e * y ^ e := by
  rw [← coeff_X_add_C_pow, ← comp_C_mul_X_coeff]; simp only [pow_comp, add_comp, X_comp, C_comp]

theorem exists_powers {J : ℕ} (h : 0 < J) : ∃ c : ℕ, ∀ k a b : ℕ, a + b < J * k → ∃ u : Fin J → Fin k → ℚ,
    (∀ j e, ‖(u j e : Cl)‖₊ ≤ ℓ ^ (c * k)) ∧
      ∀ x y : Cl, x ^ a * y ^ b = ∑ j, ∑ e, u j e * (y ^ e.1 * (x + j.1 * y) ^ (a + b - e)) := by
  obtain ⟨N, z, H⟩ := Hermite.exists_combination (s := univ) ⟨⟨0, h⟩, mem_univ _⟩ (x := fun j : Fin J => (j.1 : ℤ))
    (Nat.cast_injective.comp Fin.val_injective)
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (‖(N : Cl)‖₊⁻¹ * 2 ^ J) one_lt_ell
  refine ⟨c, fun k a b l => ?_⟩
  let g := (∏ j : Fin J, (X - C (j.1 : ℤ))) ^ k
  have m : g.Monic := (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).pow k
  obtain ⟨u, -, H⟩ := H k (lcoeff _ b ∘ₗ modByMonicHom g) fun p d => by simp [(modByMonic_eq_zero_iff_dvd m).2 d]
  have low {i} (l : i < J * k) : X ^ i %ₘ g = X ^ i := (modByMonic_eq_self_iff m).2 <| degree_lt_degree <| by
    simp only [g, natDegree_pow, natDegree_X, natDegree_finsetProd_X_sub_C_eq_card, card_univ, Fintype.card_fin]; linarith
  have key (p : Cl[X]) (d : p.natDegree < J * k) : N ^ k * p.coeff b = ∑ j, ∑ e, u j e * (taylor (j.1 : Cl) p).coeff e := by
    rw [p.as_sum_range' _ d]
    refine sum_induction _ (fun p : Cl[X] => N ^ k * p.coeff b = ∑ j, ∑ e, u j e * (taylor (j.1 : Cl) p).coeff e)
      (fun p q s t => by simp only [map_add, coeff_add, mul_add, sum_add_distrib, s, t]) (by simp) fun i r => ?_
    have e := congrArg (Int.cast : ℤ → Cl) (H (X ^ i))
    simp only [LinearMap.comp_apply, modByMonicHom_apply, lcoeff_apply, taylor_X_pow, coeff_X_add_C_pow, low (mem_range.1 r), coeff_X_pow] at e
    push_cast at e
    simp only [← smul_X_eq_monomial, map_smul, coeff_smul, smul_eq_mul, taylor_X_pow, coeff_X_add_C_pow, coeff_X_pow]
    rw [mul_left_comm, e]; simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
  refine ⟨fun j e => u j e * (a + b).choose e * (N : ℚ)⁻¹ ^ k * ((a + b).choose b : ℚ)⁻¹, fun j e => ?_, fun x y => ?_⟩ <;> push_cast
  · simp only [nnnorm_mul, nnnorm_pow, nnnorm_inv]
    have t : ((a + b).choose b : ℝ≥0) ≤ 2 ^ (J * k) := mod_cast (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right two_pos l.le)
    grw [IsUltrametricDist.nnnorm_intCast_le_one Cl (u j e), inv_nnnorm_natCast_le, IsUltrametricDist.nnnorm_natCast_le_one Cl, t,
      one_mul, one_mul, pow_mul, pow_mul, ← mul_pow, hc.le]
  have e := key ((C y * X + C x) ^ (a + b)) ((natDegree_pow_le_of_le _ natDegree_linear_le).trans_lt (by omega))
  have t (j : Cl) : taylor j ((C y * X + C x) ^ (a + b)) = (C y * X + C (x + j * y)) ^ (a + b) := by
    rw [taylor_pow]; congr 1; simp; ring
  simp only [t, coeff_linear_pow, Nat.add_sub_cancel] at e
  have n : ((a + b).choose b : Cl) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_ne_zero (by omega))
  replace z : (N : Cl) ≠ 0 := Int.cast_ne_zero.2 z
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero k z) n) (.trans (by ring) (e.trans ?_))
  simp only [mul_sum, inv_pow]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by field_simp

end SteinbergRankThree.Rotations
