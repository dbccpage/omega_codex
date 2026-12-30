import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Rosati.WeilPairingDefs
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.WeilBound
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.LineBundleSections
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.TorsionPointsShort
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.RiemannForm
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.Pullback
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.RiemannFormFunctoriality
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.LatticeCoordinates
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.PowerSums

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Rosati
open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj Filter Matrix Polynomial MainClauses.AbelianCuspForms
open MainClauses.AbelianCuspForms.RosatiTraceWeilBound MainClauses.AbelianCuspForms.MPowers

theorem eq_one_of_forall_padicNorm (q : ℚ) (hq : 0 < q) (h : ∀ ℓ : ℕ, ℓ.Prime → padicNorm ℓ q = 1) : q = 1 := by
  have hn : 0 < q.num := Rat.num_pos.2 hq
  have ha : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hn.ne'
  have hv : ∀ ℓ : ℕ, ℓ.Prime → ¬(ℓ ∣ q.num.natAbs ∨ ℓ ∣ q.den) := fun ℓ hℓ hd => by
    have := Fact.mk hℓ
    have e := h ℓ hℓ
    rw [padicNorm.eq_zpow_of_nonzero hq.ne', zpow_eq_one_iff_right₀ (by positivity) (by exact_mod_cast hℓ.one_lt.ne'),
      neg_eq_zero, padicValRat_def, sub_eq_zero, padicValInt, Nat.cast_inj] at e
    have hi : ℓ ∣ q.num.natAbs ↔ ℓ ∣ q.den := by
      rw [dvd_iff_padicValNat_ne_zero ha, dvd_iff_padicValNat_ne_zero q.den_nz, e]
    have hb : ℓ ∣ q.num.natAbs ∧ ℓ ∣ q.den := by tauto
    exact hℓ.one_lt.ne' (Nat.eq_one_of_dvd_coprimes q.reduced hb.1 hb.2)
  have e₁ : q.num.natAbs = 1 := Nat.eq_one_iff_not_exists_prime_dvd.2 fun ℓ hℓ hd => hv ℓ hℓ (.inl hd)
  have e₂ : q.den = 1 := Nat.eq_one_iff_not_exists_prime_dvd.2 fun ℓ hℓ hd => hv ℓ hℓ (.inr hd)
  have e₃ : q.num = 1 := by omega
  rw [← Rat.num_div_den q, e₂, e₃]
  norm_num

theorem nextCoeff_nonneg_of_padicNorm (g h₁ : ℕ) (h : ℕ → ℕ) (U : ℚ[X]) (hh : 0 < h₁) (hU : U.Monic)
    (hd : U.natDegree = 2 * g) (H : ∀ n, 0 < n → n ^ g * h₁ ≤ h n ∧
      ∀ ℓ : ℕ, ℓ.Prime → padicNorm ℓ ((h n : ℚ) ^ 2) = padicNorm ℓ ((h₁ : ℚ) ^ 2 * U.eval (n : ℚ))) :
    0 ≤ U.nextCoeff := by
  refine nextCoeff_nonneg U hU (by omega) ?_
  have a := (ratio (X ^ (2 * g)) U (monic_X_pow _) hU (by simp [hd])).eventually
    (lt_mem_nhds (show (1 / 2 : ℚ) < 1 by norm_num))
  filter_upwards [a, eventually_gt_atTop 0] with n ha hn
  obtain ⟨l, hv⟩ := H n hn
  simp only [eval_pow, eval_X] at ha
  rw [hd]
  have hn' : (0 : ℚ) < (n : ℚ) ^ (2 * g) := by positivity
  have hu : 0 < U.eval (n : ℚ) := (div_pos_iff_of_pos_left hn').1 (by linarith)
  have hh' : (0 : ℚ) < (h₁ : ℚ) ^ 2 := by positivity
  have l' : (n : ℚ) ^ (2 * g) * (h₁ : ℚ) ^ 2 ≤ (h n : ℚ) ^ 2 := by
    rw [pow_mul', ← mul_pow]
    exact_mod_cast Nat.pow_le_pow_left l 2
  have hb0 := mul_pos hh' hu
  have e := eq_one_of_forall_padicNorm ((h n : ℚ) ^ 2 / ((h₁ : ℚ) ^ 2 * U.eval (n : ℚ)))
    (div_pos ((mul_pos hn' hh').trans_le l') hb0) fun ℓ hℓ => by
      have := Fact.mk hℓ
      rw [padicNorm.div, hv ℓ hℓ, div_self (padicNorm.nonzero hb0.ne')]
  rw [div_eq_one_iff_eq hb0.ne'] at e
  rw [e, mul_comm] at l'
  exact le_of_mul_le_mul_left l' hh'

theorem positive (h₂ : StFormSize) : StPositive := by
  intro k _ _ _ A 𝓛 x U hL hx H
  have h₃ : St_form_functor := form_functor pairing_pull form
  obtain ⟨g, hg, -⟩ := dimension k A
  have hU : U.Monic ∧ U.natDegree = 2 * g := by
    obtain ⟨m, S, ζ, Ψ, F, u, -, -, -, -, hU⟩ := H 2
    have inj := (algebraMap ℚ ℚ_[2]).injective
    refine ⟨Polynomial.monic_of_injective inj (hU ▸ Matrix.charpoly_monic _), ?_⟩
    rw [← Polynomial.natDegree_map_eq_of_injective inj, ← hU, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact rank_eq MainClauses.AbelianCuspForms.lift MainClauses.AbelianCuspForms.count A S hg (Nat.cast_ne_zero.2 two_ne_zero)
  refine nextCoeff_nonneg_of_padicNorm g (h0 A 𝓛) (fun n => h0 A (𝓛.tensorPow n ⊗ MainClauses.AbelianCuspForms.pull x 𝓛)) U
    (theta_kernel k A 𝓛 hL).1 hU.1 hU.2 fun n hn => ?_
  obtain ⟨hLn, hn0⟩ := riemann_roch k A g n 𝓛 _ hg hL hn ⟨Iso.refl _⟩
  obtain ⟨hxi, hM, s, hs⟩ := pull_sections k A x 𝓛 _ hL hLn
  refine ⟨hn0.symm.trans_le (h0_mono k A _ _ _ s hLn.1 hxi hs ⟨Iso.refl _⟩ (theta_kernel k A _ hM).1), fun ℓ hℓ => ?_⟩
  have := Fact.mk hℓ
  obtain ⟨m, S, ζ, Ψ, F, u, hζ, hΨ, hF, hu, hU⟩ := H ℓ
  have hk : (ℓ : k) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne_zero
  have f₁ := h₃ k A ℓ m S ζ 𝓛 Ψ hk hζ hL.1 hΨ
  have f₂ := (h₃ k A ℓ m S ζ _ _ hk hζ hLn.1 (f₁.2.1 n _ ⟨Iso.refl _⟩)).1 _ _ _ hxi (f₁.2.2 x F hx hF) ⟨Iso.refl _⟩
  have s₁ := (h₂ k A ℓ m S ζ _ _ hζ hL hΨ).2
  have s₂ := (h₂ k A ℓ m S ζ _ _ hζ hM f₂).2
  rw [hu, RosatiTraceWeilBound.det_add, hU, norm_mul, ← s₁, ← norm_mul, Polynomial.eval_natCast_map, eq_ratCast] at s₂
  apply Rat.cast_injective (α := ℝ)
  rw [← Padic.eq_padicNorm, ← Padic.eq_padicNorm]
  push_cast
  exact s₂

end AbelianMotives.ClassicalResults₂.Rosati
