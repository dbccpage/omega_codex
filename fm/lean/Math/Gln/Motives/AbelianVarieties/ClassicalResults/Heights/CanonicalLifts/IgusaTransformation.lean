import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.ThetaConstantPeriodicity
import Gln.ZilberPink.Siegel.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
open ShtukaTheory.Abelian Matrix
open ComplexMultiplication (Mx)
open CanonicalThetaHeight (cst)
open SiegelFamily (sym siegel pos)
open scoped Real

variable {g : ℕ}

theorem cong_iff {N : ℕ} {A B : Mx g ℤ} : Cong N A B ↔ SiegelZilberPink.Cong N A B := by
  refine ⟨fun ⟨w, h⟩ i j => ⟨w i j, by rw [h]; simp⟩, fun h => ?_⟩
  choose w hw using h
  exact ⟨Matrix.of w, by ext i j; rw [hw]; simp⟩

theorem th_eq (τ : sym g) (N : ℕ) (y : HomologyBasisIndex g → ℤ) :
    SiegelZilberPink.th (Matrix.of τ.1) (fun i => (y i : ℚ) / N) = SiegelHeight τ (frac N (J (Fin g) ℤ *ᵥ y)) := by
  have l (i : Fin g) : frac N (J (Fin g) ℤ *ᵥ y) (.inl i) = -((y (.inr i) : ℚ) / N) := by
    simp [frac, J, fromBlocks_mulVec, neg_mulVec, neg_div]
  have r (i : Fin g) : frac N (J (Fin g) ℤ *ᵥ y) (.inr i) = (y (.inl i) : ℚ) / N := by
    simp [frac, J, fromBlocks_mulVec]
  rw [SiegelZilberPink.th, SiegelHeight, cst, ← tsum_mul_right]
  refine tsum_congr fun ν => ?_
  simp only [l, r, ex, SiegelZilberPink.ex, ← Complex.exp_add, dotProduct, mulVec, of_apply, Rat.cast_neg]
  congr 1
  have q (v : Fin g → ℂ) : ∑ i, v i * ∑ j, τ.1 i j * v j = ∑ i, ∑ j, v i * τ.1 i j * v j := by
    simp only [Finset.mul_sum, mul_assoc]
  rw [q fun i => (ν i : ℂ) + -(((y (.inr i) : ℚ) / N : ℚ) : ℂ)]
  ring

theorem mk_of_mark {σ : ℂ ≃+* ℂ} {τ τ' : sym g} {u : ℕ → Mx g ℤ} (h : SiegelZilberPink.Mark σ (Matrix.of τ.1) (Matrix.of τ'.1) u) :
    ConjugatesThetaConstants σ τ τ' fun N => J (Fin g) ℤ * u N * -J (Fin g) ℤ where
  src := (siegel_iff τ).2 h.src
  tgt := (siegel_iff τ').2 h.tgt
  coh N N' p d := (cong_iff.2 (h.coh N N' p d)).conj _ _
  mul N p := by
    obtain ⟨k, a, b⟩ := h.mul N p
    refine ⟨k, a, ?_⟩
    have := (cong_iff.2 b).conj (J (Fin g) ℤ) (-J (Fin g) ℤ)
    rw [mul_smul_comm, smul_mul_assoc, mul_assoc (J (Fin g) ℤ) (J (Fin g) ℤ), J_mul_neg, mul_one] at this
    convert this using 1
    rw [transpose_mul, transpose_mul, transpose_neg, J_transpose, neg_neg, mul_assoc (J (Fin g) ℤ) _ (J (Fin g) ℤ),
      mul_assoc (u N)ᵀ _ (J (Fin g) ℤ), neg_J_mul, mul_one]
    simp only [mul_assoc]
  val := by
    obtain ⟨κ, hκ, H⟩ := h.val
    refine ⟨κ, hκ, fun N N' p d y => ?_⟩
    have := H N N' p d ((-J (Fin g) ℤ) *ᵥ y)
    rwa [th_eq, th_eq, mulVec_mulVec, J_mul_neg, one_mulVec, mulVec_mulVec, mulVec_mulVec] at this

theorem mK (h : SiegelZilberPink.GaloisMarkingExists) : CanonicalLiftSecondCondition := by
  intro g
  obtain ⟨M₀, p, H⟩ := h g
  refine ⟨M₀, p, fun M hM d σ hσ τ hτ => ?_⟩
  obtain ⟨τ', u, m, k, hu, hk⟩ := H M hM d σ _ ((siegel_iff τ).1 hτ)
  have m' := mk_of_mark (τ' := ⟨fun i j => τ' i j, fun i j => m.tgt.1.apply j i⟩) m
  have c : Cong (2 * M ^ 2) (J (Fin g) ℤ * u (2 * M ^ 2) * -J (Fin g) ℤ) 1 := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hk.symm.trans hσ)
    rw [mul_comm (n : ℂ), ← mul_add] at hn
    have h1 := mul_left_cancel₀ Complex.two_pi_I_ne_zero hn
    have h2 : (k : ℂ) = 1 + 2 * M ^ 2 * n := by
      field_simp at h1
      linear_combination h1
    have h3 : k = 1 + 2 * M ^ 2 * n := by exact_mod_cast h2
    have c : Cong (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
      refine ⟨fromBlocks (n • 1) 0 0 0, ?_⟩
      rw [hu, h3, sub_eq_iff_eq_add', ← fromBlocks_one, fromBlocks_smul, fromBlocks_add, add_smul, one_smul, mul_smul]
      simp only [smul_zero, add_zero]
      congr 2
    have := c.conj (J (Fin g) ℤ) (-J (Fin g) ℤ)
    rwa [mul_one, J_mul_neg] at this
  exact ⟨_, _, m', c, m'.par hM c⟩

theorem tR (h : SiegelZilberPink.GaloisMarkingComposition) : IgusaTransformationFormula := by
  intro g M τ τ' γ hM two s _ r c
  have sp : -J (Fin g) ℤ * γ * J (Fin g) ℤ ∈ symplecticGroup (Fin g) ℤ :=
    mul_mem (mul_mem (SymplecticGroup.neg_mem (SymplecticGroup.J_mem _ _)) (SymplecticGroup.mem_iff'.2 r.1))
      (SymplecticGroup.J_mem _ _)
  have c4 : SiegelZilberPink.Cong 4 (-J (Fin g) ℤ * γ * J (Fin g) ℤ) 1 := by
    have := c.conj (-J (Fin g) ℤ) (J (Fin g) ℤ)
    rw [mul_one, neg_J_mul] at this
    obtain ⟨m, rfl⟩ := two
    exact fun i j => Dvd.dvd.trans ⟨2 * m ^ 2, by push_cast; ring⟩ (cong_iff.1 this i j)
  have m := (h g).2 ⟨_, sp⟩ _ ((siegel_iff τ).1 s) (.inl c4)
  rw [show SiegelZilberPink.act (⟨_, sp⟩ : SiegelZilberPink.Sp g).1 (Matrix.of τ.1) = Matrix.of τ'.1 from act_of_rel r _ rfl] at m
  refine (mk_of_mark m).par hM ?_
  show Cong _ (J (Fin g) ℤ * (-J (Fin g) ℤ * γ * J (Fin g) ℤ) * -J (Fin g) ℤ) 1
  rwa [← mul_assoc, ← mul_assoc, J_mul_neg, one_mul, mul_assoc, J_mul_neg, mul_one]

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
