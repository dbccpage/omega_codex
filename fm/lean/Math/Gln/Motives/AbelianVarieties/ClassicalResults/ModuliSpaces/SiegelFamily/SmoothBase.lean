import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open ShtukaTheory.Abelian Matrix MvPolynomial
open AppellHumbert₂ (Period Principal)

namespace SiegelBaseSmooth

theorem exists_std (h : AppellHumbert₂.StSymplectic) {g : ℕ} {Ω : Period g} (hΩ : Principal Ω) : ∃ T, IsUnit T ∧ Std (chg Ω T) := by
  obtain ⟨ψ, hdet, hψ⟩ := hΩ
  have skew : ψᵀ = -ψ := by
    ext s t
    have h1 := hψ (Pi.single s 1) (Pi.single t 1)
    have h2 := hψ (Pi.single t 1) (Pi.single s 1)
    rw [← inner_conj_symm, Complex.conj_im, h1] at h2
    simp only [single_dotProduct, mulVec_single_one, one_mul, Matrix.col_apply, Matrix.map_apply] at h2
    simp only [Matrix.transpose_apply, Matrix.neg_apply]
    exact_mod_cast h2.symm
  obtain ⟨T, hT, hJ⟩ := h g ψ skew (by rw [hdet]; exact isUnit_one)
  refine ⟨T, (isUnit_iff_isUnit_det T).2 hT, fun a b => ?_⟩
  have e1 : intMat ℝ (Tᵀ * ψ * T) = (intMat ℝ T)ᵀ * intMat ℝ ψ * intMat ℝ T := by
    ext i j
    simp [Matrix.mul_apply]
  have e2 : intMat ℝ (J (Fin g) ℤ) = J (Fin g) ℝ := map_J (Fin g) (Int.castRingHom ℝ)
  rw [chg, chg, hψ, ← e2, ← hJ, e1, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]

theorem aeval_inl {σ κ : Type} (z : σ → ℂ) (w : κ → ℂ) (f : MvPolynomial σ ℚ) :
    aeval (Sum.elim z w) (aeval (fun i => (X (.inl i) : MvPolynomial (σ ⊕ κ) ℂ)) f) = aeval z f := by
  simpa using comp_aeval_apply (fun i => (X (.inl i) : MvPolynomial (σ ⊕ κ) ℂ))
    ((aeval (R := ℂ) (Sum.elim z w)).restrictScalars ℚ) f

end SiegelBaseSmooth
open SiegelBaseSmooth

theorem smooth : AppellHumbertInputs → StRealise → StPrime → StChart → StProj → StEtale → StSmooth := by
  intro ah re pr ch pj et ℓ _ g d X M
  have van (f : MvPolynomial (Fin X.m) ℚ) (hf : ∀ z : Pts X, aeval z.1 f = 0) : f ∈ X.base := by
    refine M.radical ?_
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    exact fun z hz => hf ⟨z, hz⟩
  rcases isEmpty_or_nonempty (Pts X) with h | h
  · have : Subsingleton (MvPolynomial (Fin X.m) ℚ ⧸ X.base) :=
      Ideal.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun f _ => van f h.elim)
    infer_instance
  have hp := pr ℓ g d X M h 0 Empty Empty.elim
  have e : X.base = (vanishingIdeal ℂ (M.level 0 (ι := Empty) Empty.elim)).comap
      (aeval (R := ℚ) fun i => MvPolynomial.X (.inl i)) := by
    ext f
    rw [Ideal.mem_comap, mem_vanishingIdeal_iff]
    constructor
    · rintro hf _ ⟨z, m, T, -, rfl⟩
      exact (aeval_inl _ _ f).trans (z.2 f hf)
    · refine fun hf => van f fun z => ?_
      obtain ⟨T, hT, hs⟩ := exists_std ah.2.2.2.2.1 (M.fr z).principal
      obtain ⟨m, -, hm, -⟩ := re g X.n d (M.fr z) T (lt_of_lt_of_le two_pos M.two) hT hs
      exact (aeval_inl _ _ f).symm.trans (hf _ ⟨z, m, T, hm, rfl⟩)
  have hb : X.base.IsPrime := e ▸ Ideal.comap_isPrime _ _
  exact et _ _ hb fun z hz => pj _ _ z hb (ch ℓ g d X M ⟨z, hz⟩)

end AbelianMotives.ClassicalResults₂.SiegelFamily
