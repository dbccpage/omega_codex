import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.HeightDescent.FieldChain
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.HeightDescent.Iteration
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Defs
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Main

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf RankTwoForms.Hybrid Filter Topology Steps

theorem Lowering.eq_zero {K F : RankTwoForms.Ground} {e : K.Hom F} {D} (h : Lowering e (1, D)) (t : IsTrue D) (towers : HasTowers K) (hard : Strong K.k)
    (copies : ∀ n, Nonempty (OrderedCopies e.emb n)) : D = 0 := by
  by_contra ne
  obtain ⟨_, plus, minus⟩ := t
  obtain ⟨s, range, plus, minus⟩ := ((eventually_mem_set.2 (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))).and ((eventually_nef plus).and (eventually_nef minus))).exists
  rw [smul_neg] at minus
  obtain ⟨ρ, ⟨ρ0, ρ1⟩, tower⟩ := towers e (smul_ne_zero range.1.ne' ne) plus minus
  obtain ⟨θ, one, small⟩ := exists_between (one_lt_one_div ρ0 ρ1)
  have pos := one_pos.trans one
  obtain ⟨c, tower⟩ := tower ((1 - θ⁻¹) / 16) (by simp [inv_lt_one_of_one_lt₀ one])
  obtain ⟨C, wide⟩ := exists_inv_le
  obtain ⟨a, two⟩ := pow_unbounded_of_one_lt ρ⁻¹ one_lt_two
  obtain ⟨b, count⟩ := eventually_atTop.1 ((eventually_count ⟨mul_pos pos ρ0, (lt_div_iff₀ ρ0).1 small⟩ (tower.and (eventually_gt_atTop 1)) a c).and
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop C))
  obtain ⟨𝓗, large, L⟩ := hard b
  obtain ⟨⟨n, ⟨tower, n1⟩, small, slow⟩, large⟩ := count _ large
  have : NeZero n := ⟨by omega⟩
  have b1 : (1 : ℝ) ≤ 𝓗.b := mod_cast one_le_two.trans 𝓗.two_le_b
  have L2 := 𝓗.two_le_b.trans 𝓗.b_le_L
  obtain ⟨I⟩ := copies n
  obtain ⟨lam, nef, near, ⟨T⟩⟩ := tower (Fin 𝓗.b × Fin 𝓗.b) (by
    rw [inv_pow, ← one_div, le_div_iff₀ (by positivity), Fintype.card_prod, Fintype.card_fin, ← sq, Nat.cast_pow]
    refine le_trans ?_ small
    gcongr
    exacts [by simp, le_mul_of_one_le_left ρ0.le one.le]) (Chain.toStage I n) (Chain.toFirst I) (Chain.last I)
    fun j => RankTwoForms.Ground.Hom.ext (Chain.copy_comp I (j.mod_lt (NeZero.pos n))).symm
  have norm : ‖((1, s • D) : F.S.SystemClass₂)‖ ≤ 1 := max_le (by simp) (plus.norm_snd_le.trans (by norm_num))
  have l : Nef lam ∧ ‖lam‖ ≤ 2 := ⟨nef, by linarith [norm_le_insert' lam (1, s • D), inv_pos.2 pos]⟩
  have wide : 1 / 𝓗.L ≤ C * 𝓗.b ^ 2 * _ := wide (𝓗.map (Chain.low I 0)) T (curve_mem T plus l (by linarith [inv_pos.2 pos]) n1) (by positivity) (one_le_pow₀ one.le)
    (narrows T plus l (fun j m => (Chain.nonempty_stair I m.2).some.lowers T h (Set.Ioc_subset_Icc_self range) plus l m) one.le near n1) <| calc
      _ ≤ ((2 : ℝ) ^ n ^ c * (2 ^ a) ^ n) ^ 2 := by rw [div_eq_mul_inv, ← inv_pow]; gcongr
      _ ≤ (𝓗.m : ℝ) := by rw [← pow_mul, ← pow_add, ← pow_mul]; exact mod_cast le_trans (by gcongr ?_ ^ ?_ <;> omega) 𝓗.le_m
  refine wide.not_gt ((lt_div_iff₀ (by positivity)).2 (lt_of_lt_of_le ?_ small))
  calc _ < 𝓗.b * 𝓗.b ^ 2 * (θ ^ (n - 1) * ρ ^ n) * 𝓗.L := by gcongr
    _ ≤ 𝓗.b * 𝓗.b ^ 2 * (θ ^ n * ρ ^ n) * 𝓗.b ^ 4 := by gcongr; exacts [one.le, by simp, mod_cast L]
    _ = _ := by ring

end SteinbergRankThree.Descent
