import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NormalGeneration.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.ThetaSeriesConvergence

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open Complex
open SiegelFamily (sym siegel)
open SiegelFamily.ThetaSeriesConvergence (expo summable_norm)
open scoped Real

namespace KoizumiMultiplicationFormula
variable {g : ℕ}

theorem th_eq {d : ℕ} (hd : 0 < d) (c : Fin g → ℤ) (τ : sym g) (z : Fin g → ℂ) :
    th d c τ z = ∑' ν : Fin g → ℤ, exp (expo d (fun i => (ν i : ℝ) + (c i : ℝ) / d) τ z) := by
  have h0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  refine tsum_congr fun ν => congrArg exp ?_
  simp only [expo, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    field_simp

theorem thetaExponent_add (e a b : ℕ) (hab : 0 < a + b) (X Y S D : Fin g → ℝ) (hX : ∀ i, X i = S i + b * D i)
    (hY : ∀ i, Y i = S i - a * D i) (τ : sym g) (x y : Fin g → ℂ) :
    expo (e * a) X τ x + expo (e * b) Y τ y = expo (e * (a + b)) S τ (fun i => (a * x i + b * y i) / (a + b)) +
      expo (e * a * b * (a + b)) D τ fun i => (x i - y i) / (a + b) := by
  have h0 : (a + b : ℂ) ≠ 0 := by exact_mod_cast hab.ne'
  simp only [expo, Finset.mul_sum, hX, hY]
  refine (add_add_add_comm ..).trans (Eq.trans (congrArg₂ (· + ·) ?_ ?_) (add_add_add_comm ..))
  · simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  · simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    field_simp
    ring

def reindex (a b : ℕ) (hab : 0 < a + b) :
    (Fin g → Fin (a + b)) × ((Fin g → ℤ) × (Fin g → ℤ)) ≃ (Fin g → ℤ) × (Fin g → ℤ) :=
  Equiv.ofBijective (fun r => (fun i => r.2.1 i + b * r.2.2 i + (r.1 i : ℕ), fun i => r.2.1 i - a * r.2.2 i)) <| by
    have hN : (0 : ℤ) < (a + b : ℕ) := by exact_mod_cast hab
    constructor
    · rintro ⟨μ, p, q⟩ ⟨μ', p', q'⟩ h
      have key : ∀ i, μ i = μ' i ∧ p i = p' i ∧ q i = q' i := fun i => by
        have h1 : p i + b * q i + (μ i : ℕ) = p' i + b * q' i + (μ' i : ℕ) := congrFun (congrArg Prod.fst h) i
        have h2 : p i - a * q i = p' i - a * q' i := congrFun (congrArg Prod.snd h) i
        have h3 : ((μ i : ℕ) : ℤ) + (a + b : ℕ) * q i = (μ' i : ℕ) + (a + b : ℕ) * q' i := by
          push_cast
          linear_combination h1 - h2
        have h4 := congrArg (· % ((a + b : ℕ) : ℤ)) h3
        simp only [Int.add_mul_emod_self_left] at h4
        rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (μ i).2),
          Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (μ' i).2)] at h4
        rw [h4] at h3
        have h5 : q i = q' i := mul_left_cancel₀ hN.ne' (add_left_cancel h3)
        rw [h5] at h2
        exact ⟨Fin.ext (by exact_mod_cast h4), sub_left_injective h2, h5⟩
      exact Prod.ext (funext fun i => (key i).1) (Prod.ext (funext fun i => (key i).2.1) (funext fun i => (key i).2.2))
    · rintro ⟨ν, ν'⟩
      have key : ∀ i, ∃ (μ : Fin (a + b)) (q : ℤ), ν i - ν' i = (a + b) * q + (μ : ℕ) := fun i => by
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (ν i - ν' i) hN.ne')
        have h1 := Int.emod_lt_of_pos (ν i - ν' i) hN
        have h2 := Int.mul_ediv_add_emod (ν i - ν' i) (a + b : ℕ)
        rw [hm] at h1 h2
        exact ⟨⟨m, by exact_mod_cast h1⟩, (ν i - ν' i) / (a + b : ℕ), by exact_mod_cast h2.symm⟩
      choose μ q h using key
      refine ⟨(μ, fun i => ν' i + a * q i, q), Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
      · change ν' i + a * q i + b * q i + (μ i : ℕ) = ν i
        linear_combination -h i
      · exact add_sub_cancel_right _ _

end KoizumiMultiplicationFormula
open KoizumiMultiplicationFormula

theorem kProduct_of : KProduct := by
  intro g e a b α β τ x y he ha hb hτ
  have hab : 0 < a + b := by omega
  have h1 : 0 < e * a := by positivity
  have h2 : 0 < e * b := by positivity
  have h3 : 0 < e * (a + b) := by positivity
  have h4 : 0 < e * a * b * (a + b) := by positivity
  have s1 := summable_norm h1 (fun i => (α i : ℝ) / (e * a : ℕ)) hτ x
  have s2 := summable_norm h2 (fun i => (β i : ℝ) / (e * b : ℕ)) hτ y
  have s3 := (reindex (g := g) a b hab).summable_iff.2 (summable_mul_of_summable_norm s1 s2)
  rw [th_eq h1, th_eq h2, tsum_mul_tsum_of_summable_norm s1 s2, ← (reindex (g := g) a b hab).tsum_eq]
  refine s3.tsum_prod.trans ((tsum_fintype _).trans (Finset.sum_congr rfl fun μ _ => ?_))
  rw [th_eq h3, th_eq h4, tsum_mul_tsum_of_summable_norm (summable_norm h3 _ hτ _) (summable_norm h4 _ hτ _)]
  refine tsum_congr fun r => ?_
  rw [Function.comp_apply, ← exp_add, ← exp_add]
  have e0 : (e : ℝ) ≠ 0 := by positivity
  have a0 : (a : ℝ) ≠ 0 := by positivity
  have b0 : (b : ℝ) ≠ 0 := by positivity
  have c0 : (a + b : ℝ) ≠ 0 := by positivity
  refine congrArg exp (thetaExponent_add e a b hab _ _ _ _ (fun i => ?_) (fun i => ?_) τ x y)
  · rw [show (reindex a b hab (μ, r)).1 i = r.1 i + b * r.2 i + (μ i : ℕ) from rfl]
    push_cast
    field_simp
    ring
  · rw [show (reindex a b hab (μ, r)).2 i = r.1 i - a * r.2 i from rfl]
    push_cast
    field_simp
    ring

end AbelianMotives.ClassicalResults₂.Cv
