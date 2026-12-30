import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.HermitianDomain.ThetaQuasiPeriodicity

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open ShtukaTheory.Abelian Matrix Complex
open SiegelFamily (sym siegel classicalThetaSeries pos)
open SiegelFamily.ThetaSeriesConvergence (expo vth_eq_tsum₂ summable_norm)
open scoped Real

namespace HtComb
open HtQuasi
variable {g : ℕ}

def ind (m : Fin g → ℤ) : ℂ := ∑ ε : Fin g → Fin 2, exp (π * I * ∑ i, (m i : ℂ) * (ε i : ℕ))

theorem ind_eq (m : Fin g → ℤ) : ind m = ∏ i, (1 + exp (π * I * m i)) := by
  have h := Fintype.prod_sum fun (i : Fin g) (e : Fin 2) => exp (π * I * ((m i : ℂ) * (e : ℕ)))
  simp only [ind, Finset.mul_sum, exp_sum, ← h]
  simp

theorem ind_even (m ν : Fin g → ℤ) (h : ∀ i, m i = 2 * ν i) : ind m = 2 ^ g := by
  have h1 (i) : 1 + exp (π * I * m i) = 2 := by
    rw [exp_eq_one_iff.2 ⟨ν i, by rw [h]; push_cast; ring⟩]
    norm_num
  simp [ind_eq, h1]

theorem even_of_ind (m : Fin g → ℤ) (h : ind m ≠ 0) (i : Fin g) : ∃ k, m i = 2 * k := by
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' (m i)
  · exact ⟨k, hk⟩
  refine (h ?_).elim
  rw [ind_eq]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [exp_eq_exp_iff_exists_int.2 ⟨k, show _ = π * I + _ by rw [hk]; push_cast; ring⟩, exp_pi_mul_I]
  norm_num

theorem tsum_class {F : (Fin g → ℤ) → ℂ} (hF : Summable fun ν => ‖F ν‖) (r : Fin g → ℤ) :
    ∑' ν : Fin g → ℤ, F (fun i => 2 * ν i + r i) =
      ∑ ε : Fin g → Fin 2, (2 ^ g)⁻¹ * ∑' μ, F μ * exp (π * I * ∑ i, ((μ i - r i : ℤ) : ℂ) * (ε i : ℕ)) := by
  have hi : Function.Injective fun (ν : Fin g → ℤ) i => 2 * ν i + r i := fun ν ν' h => funext fun i => by
    have : 2 * ν i + r i = 2 * ν' i + r i := congrFun h i
    omega
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum, ← hi.tsum_eq (f := fun μ => ∑ ε, _), ← tsum_mul_left]
  · refine tsum_congr fun ν => ?_
    have h := ind_even (fun i => 2 * ν i + r i - r i) ν fun i => by ring
    rw [← Finset.mul_sum]
    rw [ind] at h
    rw [h]
    field_simp
  · intro μ hμ
    rw [Function.mem_support, ← Finset.mul_sum] at hμ
    choose k hk using even_of_ind (fun i => μ i - r i) (right_ne_zero_of_mul hμ)
    exact ⟨k, funext fun i => by linarith [hk i]⟩
  · refine fun ε _ => hF.of_norm_bounded fun μ => le_of_eq ?_
    rw [norm_mul, show π * I * ∑ i, ((μ i - r i : ℤ) : ℂ) * (ε i : ℕ) =
      ((π * ∑ i, ((μ i - r i : ℤ) : ℝ) * (ε i : ℕ) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, mul_one]

def alt (x y : HomologyBasisIndex g → ℝ) : ℝ := ∑ i, (x (.inl i) * y (.inr i) - y (.inl i) * x (.inr i))

theorem alt_eq (x y : HomologyBasisIndex g → ℝ) : alt x y = y ⬝ᵥ J (Fin g) ℝ *ᵥ x := by
  simp only [alt, J, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [neg_mulVec]
  ring

theorem alt_symplectic_invariant {s : Mx g ℤ} (hs : s ∈ Sp g ℤ) (x y : HomologyBasisIndex g → ℝ) : alt (intMat ℝ s *ᵥ x) (intMat ℝ s *ᵥ y) = alt x y := by
  have h : (intMat ℝ s)ᵀ * J (Fin g) ℝ * intMat ℝ s = J (Fin g) ℝ :=
    SymplecticGroup.mem_iff'.1 (SymplecticGroup.map_mem hs (Int.castRingHom ℝ))
  rw [alt_eq, alt_eq, ← vecMul_transpose _ y, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h]

theorem P_comb (c : Fin g → Fin 4) : ∃ (η : (Fin g → Fin 2) → HomologyBasisIndex g → Fin 2) (k : (Fin g → Fin 2) → ℂ), ∀ τ ∈ siegel g, ∀ a,
    P τ a c = ∑ ε, k ε * exp (π * I * alt (half (η ε)) (2 • a)) * th τ (2 • a + half (η ε)) := by
  have hc (i) : ∃ (u : Fin 2) (r : ℤ), ((c i : ℕ) : ℤ) = (u : ℕ) + 2 * r :=
    ⟨⟨c i % 2, by omega⟩, (c i : ℕ) / 2, by push_cast; omega⟩
  choose u r hc using hc
  have hc' (i) : ((c i : ℕ) : ℝ) = (u i : ℕ) + 2 * r i := by exact_mod_cast hc i
  refine ⟨Sum.elim u, fun ε => (2 ^ g)⁻¹ * exp (-(π * I * ∑ i, ((r i : ℂ) + (u i : ℕ) / 4) * (ε i : ℕ))), fun τ hτ a => ?_⟩
  have h := tsum_class (F := fun μ => exp (expo 1 (fun i => μ i + (2 * a (.inl i) + (u i : ℕ) / 2)) τ fun i => 2 * a (.inr i)) *
    exp (-(π * I * 4 * ∑ i, (a (.inl i) : ℂ) * a (.inr i))))
    (by simpa only [norm_mul] using (summable_norm one_pos _ hτ _).mul_right _) r
  rw [P_eq]
  refine Eq.trans (tsum_congr fun ν => ?_) (h.trans (Finset.sum_congr rfl fun ε _ => ?_))
  · rw [← exp_add, sub_eq_add_neg]
    congr 2
    simp only [expo, Finset.mul_sum, hc']
    congr 1
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring
  · beta_reduce
    rw [th_eq, mul_assoc (2 ^ g)⁻¹, ← exp_add, mul_assoc (2 ^ g)⁻¹, ← tsum_mul_left (a := exp _)]
    refine congrArg _ (tsum_congr fun μ => ?_)
    simp only [← exp_add]
    have h1 (i) : (2 • a + half (Sum.elim u ε)) (.inl i) = 2 * a (.inl i) + (u i : ℕ) / 2 := by simp [half]
    have h2 (i) : (2 • a + half (Sum.elim u ε)) (.inr i) = 2 * a (.inr i) + (ε i : ℕ) / 2 := by simp [half]
    have h3 : alt (half (Sum.elim u ε)) (2 • a) = ∑ i, ((u i : ℕ) * a (.inr i) - a (.inl i) * (ε i : ℕ)) :=
      Finset.sum_congr rfl fun i _ => by simp [half]; ring
    simp only [h1, h2, h3, expo]
    have h4 : ∀ A B C D E F G H : ℂ, B - C + D + E - F - G + H = 0 → A + B + -C + D = -E + F + (A + G - H) :=
      fun A B C D E F G H h => by linear_combination h
    refine congrArg exp (h4 _ _ _ _ _ _ _ _ ?_)
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun i _ => by ring

theorem move (hq : StQuasi) {s : Mx g ℤ} (hs : s ∈ Sp g ℤ) {w : Mx g ℤ} (hw : s = 1 + 8 • w) {τ : sym g} (hτ : τ ∈ siegel g)
    (b : HomologyBasisIndex g → ℝ) (η : HomologyBasisIndex g → Fin 2) : exp (π * I * alt (half η) (intMat ℝ s *ᵥ b)) * th τ (intMat ℝ s *ᵥ b + half η) =
      exp (π * I * alt (half η) b) * th τ (intMat ℝ s *ᵥ (b + half η)) := by
  obtain ⟨m, hm⟩ : ∃ m : HomologyBasisIndex g → ℤ, intMat ℝ s *ᵥ half η = half η + fun i => ((4 * m i : ℤ) : ℝ) := by
    refine ⟨w *ᵥ fun j => ((η j : ℕ) : ℤ), funext fun i => ?_⟩
    have h (j) : intMat ℝ s i j = (1 : Mx g ℝ) i j + 8 * w i j := by
      rw [hw]
      change (((1 : Mx g ℤ) i j + 8 • w i j : ℤ) : ℝ) = _
      simp [one_apply]
    have h1 : ∑ j, (1 : Mx g ℝ) i j * half η j = half η i := congrFun (one_mulVec (half η)) i
    simp only [mulVec, dotProduct, h, add_mul, Finset.sum_add_distrib, h1, Pi.add_apply]
    push_cast
    rw [Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [half]; ring)
  rw [← alt_symplectic_invariant hs (half η) b, mulVec_add, hm, ← add_assoc, (hq g _).2 τ hτ, ← mul_assoc, ← exp_add]
  generalize intMat ℝ s *ᵥ b = y
  congr 1
  refine (exp_eq_exp_iff_exists_int.2 ⟨∑ i, (8 * m (.inl i) * m (.inr i) + (η (.inl i) : ℕ) * m (.inr i) -
    m (.inl i) * (η (.inr i) : ℕ)), ?_⟩).symm
  simp only [alt, Pi.add_apply, half]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end HtComb
open HtComb

theorem stComb : StQuasi → StComb := by
  refine fun hq g => ⟨fun a c => ?_, fun s hs ⟨w, hw⟩ τ hτ τ' hτ' l h a => funext fun c => ?_⟩
  · obtain ⟨η, k, h⟩ := P_comb c
    refine ⟨fun x => ∑ ε with η ε = x, k ε * exp (π * I * alt (half (η ε)) (2 • a)), fun τ hτ => ?_⟩
    rw [h τ hτ, ← Finset.sum_fiberwise _ η]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ε hε => by rw [(Finset.mem_filter.1 hε).2]
  · obtain ⟨η, k, e⟩ := P_comb c
    rw [Pi.smul_apply, e τ hτ, e τ' hτ', smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [← mulVec_smul, mul_assoc, move hq hs hw hτ', h]
    ring

end AbelianMotives.ClassicalResults₂.HalfTwist₂
