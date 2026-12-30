import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.SchemeStatements

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open CategoryTheory AlgebraicGeometry Matrix
open ShtukaTheory.Abelian (HomologyBasisIndex Same)
open VersalFamily (AV Unif)
open SiegelFamily (sym siegel pos)

namespace PolarisedToriAlgebraic

theorem rat_one (R : Type) [Field R] {n : Type} [DecidableEq n] : rat R (1 : Matrix n n ℚ) = 1 :=
  Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem rat_mul (R : Type) [Field R] [CharZero R] {l m n : Type} [Fintype m] (a : Matrix l m ℚ) (b : Matrix m n ℚ) :
    rat R (a * b) = rat R a * rat R b := Matrix.map_mul (f := Rat.castHom R)

theorem rat_J (g : ℕ) : rat ℝ (J (Fin g) ℚ) = J (Fin g) ℝ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [J, one_apply, apply_ite ((↑) : ℚ → ℝ)]

theorem pol_change {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {ψ j : Matrix n n ℝ} (h : Pol ψ j)
    {b : Matrix m n ℝ} {b' : Matrix n m ℝ} (h₁ : b * b' = 1) (h₂ : b' * b = 1) : Pol (b'ᵀ * ψ * b') (b * j * b') := by
  have c (x : Matrix n m ℝ) : b' * (b * x) = x := by rw [← Matrix.mul_assoc, h₂, Matrix.one_mul]
  have c' (x : Matrix n m ℝ) : bᵀ * (b'ᵀ * x) = x := by rw [← Matrix.mul_assoc, ← transpose_mul, h₂, transpose_one, Matrix.one_mul]
  refine ⟨?_, ?_, ?_, fun a ha => ?_⟩
  · simp only [Matrix.mul_assoc, c]
    rw [← Matrix.mul_assoc j, h.sq, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, h₁]
  · simp only [transpose_mul, transpose_transpose, h.alt, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · conv_rhs => rw [← h.inv]
    simp only [transpose_mul, Matrix.mul_assoc, c, c']
  · have := h.pos (b' *ᵥ a) fun h0 => ha (by rw [← one_mulVec a, ← h₁, ← mulVec_mulVec, h0, mulVec_zero])
    rw [← vecMul_transpose b' a, ← dotProduct_mulVec, vecMul_transpose] at this
    simpa only [mulVec_mulVec, Matrix.mul_assoc, c] using this

def tor {g : ℕ} {τ : sym g} {Y : AV ℂ} (u : Unif Y g) (hd : SmoothOfRelativeDimension g Y.X.hom) (hu : SiegelFamily.HasPeriod u.period τ)
    (hτ : ∀ a, pos τ (cx τ *ᵥ a) = Complex.I • pos τ a) (M : Model Y) {n : Type} [Fintype n] [DecidableEq n] {j : Matrix n n ℝ}
    (b : Matrix (HomologyBasisIndex g) n ℚ) (b' : Matrix n (HomologyBasisIndex g) ℚ) (h₁ : b' * b = 1) (h₂ : b * b' = 1) (hj : rat ℝ b * j = cx τ * rat ℝ b) : Tor j :=
  ⟨Y, g, hd, u, M, b, b', h₁, h₂, fun a => by
    obtain ⟨-, L, hL⟩ := hu
    rw [mulVec_mulVec, hj, ← mulVec_mulVec, hL, hL, hτ, map_smul]⟩

end PolarisedToriAlgebraic
open PolarisedToriAlgebraic

theorem stN (hR : StRiemann) (hM : StModel) (hV : StVal) (hG : StGal) (hL : LefschetzLevelFourInjective) (hC : SiegelSpaceComplexStructures) (hQ : StSympQ) : StN := by
  classical
  refine ⟨fun g τ hτ => ?_, fun N ψ j h => ?_⟩
  · obtain ⟨Y, u, hd, hu, hs⟩ := hR g τ hτ
    obtain ⟨M, -⟩ := hM Y Empty (·.elim) (·.elim)
    choose U s hs using hs
    choose t ht using fun c : (Fin g → Fin 4) × (Fin g → Fin 4) => hV Y M (U c.1 c.2) (s c.1 c.2)
    obtain ⟨t₀, ht₀⟩ := M.gen
    let T : Tor (cx τ) := tor u hd hu ((hC g).1 τ hτ).1 M 1 1 (mul_one _) (mul_one _) (by rw [rat_one, one_mul, mul_one])
    refine ⟨T, t₀ ∪ Finset.univ.biUnion t, fun σ hσ => ?_⟩
    have mono (r : Finset ℂ) (hr : r ⊆ t₀ ∪ Finset.univ.biUnion t) : σ ∈ fix (r : Set ℂ) :=
      fixingSubgroup_antitone _ _ (Finset.coe_subset.2 hr) hσ
    obtain ⟨-, -, -, -, h⟩ := hG _ _ T
    obtain ⟨w, hw⟩ : ∃ w : GL (HomologyBasisIndex g) ℤ_[2], T.Gal σ (rat ℚ_[2] (1 : Mx g ℚ) * up w * rat ℚ_[2] (1 : Mx g ℚ)) :=
      h σ (ht₀ σ (mono _ Finset.subset_union_left))
    rw [rat_one, one_mul, mul_one] at hw
    refine ⟨w, fun a b hab => ?_, hw⟩
    have hc : M.Conj σ (upt u (vec ℝ a)) (upt u (vec ℝ b)) := hw a b (by
      change ‖(rat ℚ_[2] (1 : Mx g ℚ) * up w * rat ℚ_[2] (1 : Mx g ℚ)) *ᵥ vec ℚ_[2] a - vec ℚ_[2] b‖ ≤ 1
      rwa [rat_one, one_mul, mul_one])
    obtain ⟨c', hc'⟩ := Function.ne_iff.1 ((hL g τ hτ (vec ℝ a) (vec ℝ a)).2 fun i => ⟨0, by simp⟩).1
    replace hc' : P τ (vec ℝ a) c' ≠ 0 := hc'
    have hσ' : σ (P τ (vec ℝ a) c') ≠ 0 := (map_ne_zero σ).2 hc'
    refine ⟨fun h0 => hσ' (congrFun h0 c'), σ (P τ (vec ℝ a) c') / P τ (vec ℝ b) c', funext fun c => ?_⟩
    obtain ⟨k₁, k₂⟩ := ht (c, c') σ (mono _ ((Finset.subset_biUnion_of_mem t (Finset.mem_univ _)).trans Finset.subset_union_right)) _ _ hc
    have hb := (hs c c' _).1.1 (k₁.2 ((hs c c' _).1.2 hc'))
    rw [(hs c c' _).2 hb, (hs c c' _).2 hc', map_div₀, eq_div_iff hσ'] at k₂
    change σ (P τ (vec ℝ a) c) = _ * P τ (vec ℝ b) c
    rw [← k₂]
    ring
  · have h1 : ψᵀ = -ψ := by
      ext a b
      have : (ψ b a : ℝ) = -(ψ a b : ℝ) := congrFun (congrFun h.alt a) b
      exact_mod_cast this
    have h2 : ψ.det ≠ 0 := fun h0 => by
      have : (rat ℝ ψ).det = 0 := ((Rat.castHom ℝ).map_det ψ).symm.trans (by rw [h0, map_zero])
      obtain ⟨v, hv, e⟩ := exists_vecMul_eq_zero_iff.2 this
      have := h.pos v hv
      rw [dotProduct_mulVec, e, zero_dotProduct] at this
      exact this.false
    obtain ⟨g, b, b', e₁, e₂, e₃⟩ := hQ _ ψ h1 h2
    have f₁ : rat ℝ b * rat ℝ b' = 1 := by rw [← rat_mul, e₁, rat_one]
    have f₂ : rat ℝ b' * rat ℝ b = 1 := by rw [← rat_mul, e₂, rat_one]
    have f₃ : (rat ℝ b')ᵀ * rat ℝ ψ * rat ℝ b' = J (Fin g) ℝ := by
      have : b'ᵀ * ψ * b' = J (Fin g) ℚ := by
        rw [← e₃, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, e₁, transpose_one, one_mul, mul_one]
      rw [← rat_J, ← this, rat_mul, rat_mul]
      rfl
    obtain ⟨τ, ⟨hτ, e⟩, -⟩ := (hC g).2.1 _ (f₃ ▸ pol_change h f₁ f₂)
    obtain ⟨Y, u, hd, hu, -⟩ := hR g τ hτ
    obtain ⟨M, -⟩ := hM Y Empty (·.elim) (·.elim)
    exact ⟨tor u hd hu ((hC g).1 τ hτ).1 M b b' e₂ e₁ (by rw [e, Matrix.mul_assoc, f₂, Matrix.mul_one])⟩

end AbelianMotives.ClassicalResults₂.HalfTwist₂
