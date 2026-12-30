import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.Mass.SectionCount
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Sections.Mass.SectionCount
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Sections.Mass.VolumeDecrease

namespace RankTwoForms.Hybrid.Origins₃.Small
open GaussianFoundations GaussianFoundations.Galois Maass Multi Filter Topology Finset Surf RescaledLength
variable {A : Multi} {n : ℕ} [NeZero n] {O : Origins₃ A} {u : ℕ → ℕ} {s : Finset (Fin n)} {B : Ball}
  (h : O.Small B) (ne : s.Nonempty) (pos : ∀ i, 0 < u i) (top : Tendsto u (hyperfilter ℕ) atTop)
include h ne pos top

theorem low_le_mass (R) : Stair.low (fun j : Fin n => weights₃ (O.of j) B R) s (R + 1) ≤ O.mass u s B := by
  have c (j k) : Tendsto (area₃ (O.of j) B k) (𝓝[>] 0) (𝓝 (area₃ (O.of j) B k 0)) := Continuous.continuousWithinAt (by unfold area₃ dot; fun_prop)
  have le := ge_of_tendsto (((tendsto_finsetProd s fun j _ => c j 2).sub_const _).mul (tendsto_finsetProd sᶜ fun j _ => c j 1))
    (eventually_nhdsWithin_of_forall fun _ p => vol_le₃ h ne pos top R p)
  let a (j : Fin n) := (if j ∈ s then 2 else 1 : ℝ) • (A.S j).cls ((O.of j).prod B.members)
  have x : ∑ j ∈ s, A.pullback u j (a j) = O.whole u s B + O.whole u s B := by simp +contextual [a, whole, ← sum_add_distrib, two_smul]
  have y : ∑ j, A.pullback u j (a j) = O.whole u univ B + O.whole u s B := by
    rw [← sum_add_sum_compl s, x, add_right_comm, whole, whole, ← sum_add_sum_compl s]
    congr 2; exact sum_congr rfl fun j m => by simp [a, mem_compl.1 m]
  have e := vol_sub_ball₃ pos top h ne (a := a) (fun j => (nef_cls _).smul (by positivity)) <| by
    rw [x, map_add, add_sub_assoc]
    exact ((A.diag _).nef_neronSeveri (hasVol_sum pos top (fun _ => nef_cls _) s).1.1).add (h.steady_rest ne pos top).nef
  have v (j : Fin n) : dot (a j) (a j) / 2 = area₃ (O.of j) B (if j ∈ s then 2 else 1) 0 := by simp only [area₃, zero_smul, zero_add]; rfl
  rw [y, map_add, add_sub_assoc] at e
  simp +contextual only [e, v, ↓reduceIte] at le
  rw [prod_congr (s₁ := sᶜ) rfl fun j m => by rw [ite_eq_right (mem_compl.1 m)]] at le
  refine (sub_le_sub_iff_left _).1 (le_of_mul_le_mul_right le (prod_pos fun j _ => ?_))
  have r := (h j).proper.nef_rest (A.point j)
  have := (r.dot_nonneg r).trans_eq ((h j).dot_sub_sq (A.point j) _)
  simp only [area₃, zero_smul, zero_add, one_smul]; linarith [(h j).weight_pos]

open PowerSeries in
theorem prod_le_mass : ∏ j ∈ s, (O.of j).weight (rung B s.card 0) ≤ O.mass u s B := by
  refine le_of_eq_of_le ?_ (h.low_le_mass ne pos top #s)
  have e (j : ℕ) : PowerSeries.mk (weights₃ (O.of j) B #s) = X * PowerSeries.mk fun t => (O.of j).weight (rung B #s t) := by ext (_ | t) <;> simp [weights₃]
  simp only [Stair.low, Stair.density, e, mul_left_comm _ X]
  rw [prod_mul_distrib, prod_const, sum_range_succ, sum_eq_zero fun k m => by simp [coeff_X_pow_mul', (mem_range.1 m).not_ge]]
  simp [coeff_X_pow_mul']

end RankTwoForms.Hybrid.Origins₃.Small
