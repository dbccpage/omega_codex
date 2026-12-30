import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.DirectSum

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open ShtukaTheory.Abelian Matrix NumberField SumWithHalfTwist
open SiegelFamily (siegel)

namespace SumWithHalfTwist

lemma det_ne_zero {n : Type} [Fintype n] [DecidableEq n] {ψ : Matrix n n ℚ} {j : Matrix n n ℝ} (H : Pol (rat ℝ ψ) j) : ψ.det ≠ 0 := by
  intro h
  have h' : (rat ℝ ψ).det = 0 := by
    have := (Rat.castHom ℝ).map_det ψ
    rw [h, map_zero] at this
    exact this.symm
  obtain ⟨v, hv, e⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h'
  have := H.pos v hv
  rw [dotProduct_mulVec, e, zero_dotProduct] at this
  exact lt_irrefl _ this

lemma exists_symplectic (h₂ : StSympQ) {A m : Type} [Fintype A] [DecidableEq A] [Fintype m] [DecidableEq m]
    (ψ : A → Matrix m m ℚ) (j : A → Matrix m m ℝ) (H : ∀ a, Pol (rat ℝ (ψ a)) (j a)) :
    ∃ (g : ℕ) (i : A → Matrix (HomologyBasisIndex g) m ℚ) (p : A → Matrix m (HomologyBasisIndex g) ℚ), IsSum i p ∧ ∑ a, (p a)ᵀ * ψ a * p a = J (Fin g) ℚ := by
  obtain ⟨I, P, h⟩ := exists_isSum (R := ℚ) (Equiv.refl (A × m))
  have hp := (h.map ℝ).pol H
  simp only [← rat_transpose, ← rat_mul, ← rat_sum] at hp
  obtain ⟨g, b, b', e₁, e₂, e₃⟩ := h₂ _ _ (rat_inj ℝ (by rw [rat_neg]; exact hp.alt)) (det_ne_zero hp)
  refine ⟨g, fun a => b * I a, fun a => P a * b', ⟨fun a c => ?_, ?_⟩, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc b', e₂, Matrix.one_mul, h.pi]
  · simp only [Matrix.mul_assoc, ← Matrix.mul_sum]
    simp only [← Matrix.mul_assoc, ← Matrix.sum_mul, h.ip, Matrix.one_mul, Matrix.mul_one, e₁]
  · calc _ = b'ᵀ * (∑ a, (P a)ᵀ * ψ a * P a) * b' := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, transpose_mul, Matrix.mul_assoc]
      _ = (b * b')ᵀ * J (Fin g) ℚ * (b * b') := by rw [← e₃]; simp only [transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [e₁]; simp

lemma rat_J (g : ℕ) : rat ℝ (J (Fin g) ℚ) = J (Fin g) ℝ := by
  ext (i | i) (j | j) <;> simp [J, Matrix.one_apply, apply_ite]

end SumWithHalfTwist

theorem stDatum (h₁ : SiegelSpaceComplexStructures) (h₂ : StSympQ) : StDatum := by
  intro F _ _ _ N z ψ ψ' j j' T ne
  let Ψ : Fin 2 → SquareMatrix₁₄ N ℚ := ![ψ, ψ']
  let K : Fin 2 → SquareMatrix₁₄ N ℝ := ![j, j']
  have herm : ∀ a, Herm z (Ψ a) (K a) := Fin.forall_fin_two.2 ⟨T.herm, T.herm'⟩
  have form : ∀ a b, ∃ δ, Ψ a = Ψ b * z δ := by
    obtain ⟨δ, hδ⟩ := T.form
    have h0 : δ ≠ 0 := by
      rintro rfl
      apply ne
      ext r s
      have := T.herm'.pol.pos (Pi.single r 1) (by simp)
      simp [hδ, rat_zero] at this
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨⟨1, by simp⟩, δ⁻¹, ?_⟩, Fin.forall_fin_two.2 ⟨⟨δ, hδ⟩, 1, by simp⟩⟩
    change ψ = ψ' * z δ⁻¹
    rw [hδ, mul_assoc, ← map_mul, mul_inv_cancel₀ h0, map_one, mul_one]
  have sub : ∀ a b, K a - K b ∈ Submodule.span ℝ (Set.range fun a => rat ℝ (z a)) :=
    Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨by simp, by rw [← neg_sub]; exact neg_mem T.sub⟩,
      Fin.forall_fin_two.2 ⟨T.sub, by simp⟩⟩
  obtain ⟨g, i, p, h, hJ⟩ := exists_symplectic h₂ Ψ K fun a => (herm a).pol
  have hr := h.map ℝ
  have point (K' : Fin 2 → SquareMatrix₁₄ N ℝ) (H : ∀ a, Pol (rat ℝ (Ψ a)) (K' a)) :
      ∃ τ ∈ siegel g, cx τ = ∑ a, rat ℝ (i a) * K' a * rat ℝ (p a) := by
    have hp := hr.pol H
    simp only [← rat_transpose, ← rat_mul, ← rat_sum, hJ, rat_J] at hp
    exact ((h₁ g).2.1 _ hp).exists
  obtain ⟨τ₀, m₀, e₀⟩ := point K fun a => (herm a).pol
  have iJ (a) : (i a)ᵀ * J (Fin g) ℚ = Ψ a * p a := hJ ▸ h.mul_form Ψ a
  have Ji (a) : J (Fin g) ℚ * i a = (p a)ᵀ * Ψ a := hJ ▸ h.form_mul Ψ a
  have ci (a) : cx τ₀ * rat ℝ (i a) = rat ℝ (i a) * K a := e₀ ▸ hr.diag_mul K a
  have pc (a) : rat ℝ (p a) * cx τ₀ = K a * rat ℝ (p a) := e₀ ▸ hr.mul_diag K a
  let 𝒜 : Submodule ℚ (Mx g ℚ) := Submodule.span ℚ {x | ∃ a b f, x = i a * z f * p b}
  have gen (a b f) : i a * z f * p b ∈ 𝒜 := Submodule.subset_span ⟨a, b, f, rfl⟩
  refine ⟨g, ⟨τ₀, m₀, 𝒜, fun f hf => ?_, fun f hf => ?_, fun v hv => ?_⟩, i, p, h.pi, h.ip, (ci 0).symm, (ci 1).symm,
    fun a b => by simpa using gen a b 1, fun j₁ H => ?_⟩
  · induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, b, f, rfl⟩ := hx
      obtain ⟨δ, hδ⟩ := form a b
      have : J (Fin g) ℚ * (i a * z f * p b)ᵀ * J (Fin g) ℚ = -(i b * z (δ * IsCMField.complexConj F f) * p a) := by
        calc _ = J (Fin g) ℚ * ((p b)ᵀ * ((z f)ᵀ * Ψ a) * p a) := by simp only [transpose_mul, Matrix.mul_assoc, iJ]
          _ = J (Fin g) ℚ * (J (Fin g) ℚ * i b) * z (δ * IsCMField.complexConj F f) * p a := by
            rw [(herm a).adj, Ji, hδ, map_mul]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [← Matrix.mul_assoc, J_squared]; simp
      rw [this]
      exact neg_mem (gen _ _ _)
    | zero => simp
    | add x y _ _ hx hy => rw [transpose_add, mul_add, add_mul]; exact add_mem hx hy
    | smul q x _ hx => rw [transpose_smul, mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  · induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, b, f, rfl⟩ := hx
      have : cx τ₀ * rat ℝ (i a * z f * p b) - rat ℝ (i a * z f * p b) * cx τ₀ =
          rat ℝ (i a) * ((K a - K b) * rat ℝ (z f)) * rat ℝ (p b) := by
        rw [rat_mul, rat_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ci, Matrix.mul_assoc _ (rat ℝ (p b)), pc, sub_mul,
          ((herm b).comm f).eq, Matrix.mul_sub, Matrix.sub_mul]
        simp only [Matrix.mul_assoc]
      rw [this]
      have hs := sub a b
      generalize K a - K b = x at hs
      induction hs using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨c, rfl⟩ := hx
        exact Submodule.subset_span ⟨_, gen a b (c * f), by simp only [map_mul, rat_mul]⟩
      | zero => simp
      | add x y _ _ hx hy => rw [add_mul, Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
      | smul q x _ hx => rw [smul_mul_assoc, Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx
    | zero => simp [rat_zero]
    | add x y _ _ hx hy => rw [rat_add, mul_add, add_mul, add_sub_add_comm]; exact add_mem hx hy
    | smul q x _ hx => rw [rat_smul, mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ _ hx
  · obtain ⟨c, hc⟩ := h.exists_ne hv
    obtain ⟨f, hf⟩ := T.cases.resolve_left ne _ hc
    obtain ⟨δ, hδ⟩ := form 0 c
    refine ⟨_, gen c c (δ * f), ?_⟩
    have : J (Fin g) ℚ * (i c * z (δ * f) * p c) = (p c)ᵀ * (ψ * (z f * p c)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Ji, map_mul, show ψ = Ψ c * z δ from hδ]
      simp only [Matrix.mul_assoc]
    rwa [mulVec_mulVec, this, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, ← mulVec_mulVec]
  · obtain ⟨j₁', H', e⟩ := T.along j₁ H
    obtain ⟨τ, mτ, eτ⟩ := point ![j₁, j₁'] (Fin.forall_fin_two.2 ⟨H.pol, H'.pol⟩)
    have e' : ∀ a, ![j₁, j₁'] a * K a = j₁ * j := Fin.forall_fin_two.2 ⟨rfl, e⟩
    have key : cx τ * cx τ₀ = ∑ a, rat ℝ (i a) * (j₁ * j) * rat ℝ (p a) := hr.ext_right fun a => by
      rw [hr.diag_mul (fun _ => j₁ * j), Matrix.mul_assoc, ci, ← Matrix.mul_assoc, eτ, hr.diag_mul, Matrix.mul_assoc, e']
    refine ⟨τ, ⟨mτ, fun f hf => ?_⟩, key⟩
    change Commute (cx τ * cx τ₀) _
    rw [key]
    replace hf : f ∈ 𝒜 := hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, b, f, rfl⟩ := hx
      have c := ((H.comm f).mul_left (T.herm.comm f)).eq
      change _ * _ = _ * _
      rw [rat_mul, rat_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hr.diag_mul (fun _ => j₁ * j), Matrix.mul_assoc _ (rat ℝ (p b)),
        hr.mul_diag (fun _ => j₁ * j), Matrix.mul_assoc (rat ℝ (i a)), c]
      simp only [Matrix.mul_assoc]
    | zero => rw [rat_zero]; exact Commute.zero_right _
    | add x y _ _ hx hy => rw [rat_add]; exact hx.add_right hy
    | smul q x _ hx => rw [rat_smul]; exact hx.smul_right _

end AbelianMotives.ClassicalResults₂.HalfTwist₂
