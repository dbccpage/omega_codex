import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02

namespace Maass.Yomdin
open GaussianFoundations Lin.Sub

variable {L : Lin} [World L] {B C J M K : L.Sub Unit} {S : Set Site} {t : ℝ}
  (c : Neutral C) (m : Neutral M) (k : Neutral K) (b : Bdl B) (j : Bdl J) (lB : B ≤ C) (lJ : J ≤ M) (lK : K ≤ C ⊓ M)
  (oC : On S C) (oB : On S B) (oM : On Sᶜ M) (oJ : On Sᶜ J)
include c m k b j lB lJ lK oC oB oM oJ

theorem potential_cut (s : SlopesGe 0 ⊥ J (-t)) (t0 : 0 ≤ t) (D : ℝ) :
    ht (K ⊓ B) + t * exc K B + D * exc (C ⊓ M) (K ⊔ (B ⊓ M ⊔ C ⊓ J)) ≤ rk M * (ht B + t * exc C B) + exc C B * h1 J M (-D) := by
  have q : IsSubbundlePair B C := ⟨b, c.1, lB⟩
  have q' : IsSubbundlePair J M := ⟨j, m.1, lJ⟩
  have a := adds_inf q (⟨Bdl.bot, j, bot_le⟩ : IsSubbundlePair ⊥ J)
  have a' := adds_inf q q'
  have g := slopesGe_neutral c B
  have b₁ : Bdl (B ⊓ M) := Bdl.inf b m.1
  have e₁ := (On.indep_compl oB oM).ht_inf b m.1
  have r₁ := (On.indep_compl oB oM).rk_inf
  have r₂ := (On.indep_compl oC oM).rk_inf
  have r₃ := rk_sup_add_inf (B ⊓ M) (C ⊓ J)
  rw [show B ⊓ M ⊓ (C ⊓ J) = B ⊓ J by order, (On.indep_compl oB oJ).rk_inf, (On.indep_compl oC oJ).rk_inf, r₁] at r₃
  have e₂ := ht_sup_add_inf k.1 b₁
  have e₃ : exc K B = rk (K ⊔ B ⊓ M) - rk (B ⊓ M) := by rw [← exc, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂ K, show K ⊓ (B ⊓ M) = K ⊓ B by order]
  rw [show K ⊓ (B ⊓ M) = K ⊓ B by order] at e₂
  set P := B ⊓ M ⊔ C ⊓ J with hP
  set Z := K ⊔ B ⊓ M with hZ
  have bP : Bdl P := a'.isSubbundlePair_tensor.1
  have bZ : Bdl Z := Bdl.sup k.1 b₁
  have le : Z ⊔ P ≤ C ⊓ M := by simp only [hZ, hP, sup_le_iff, le_inf_iff]; (repeat' constructor) <;> order
  have g' := slopesGe_zero.1 ((a.ge g s).of_sup a.isSubbundlePair_tensor b₁ (by simpa using inf_le_right.trans lJ) (sup_comm ..)) (Z ⊓ P) (Bdl.inf bZ bP)
    (le_inf le_sup_right le_sup_left) inf_le_right
  have u : h1 P (C ⊓ M) (-D) ≤ (rk C - rk B) * h1 J M (-D) := by
    have l := a'.h0_le_add 0 (-D)
    rw [g.h0_eq q (by simp), zero_add] at l
    linear_combination l - h0_sub_h1 P (C ⊓ M) (-D) + (rk C - rk B) * h0_sub_h1 J M (-D) - a'.ht_eq + D * r₂ - D * r₃
  have v := le_h1 a'.isSubbundlePair_tensor (Bdl.sup bZ bP) le_sup_right le (-D)
  rw [← hP] at g'
  rw [m.2] at e₁
  rw [show K ⊔ P = Z ⊔ P by rw [hZ, hP, sup_assoc, sup_left_idem], excess_of_ge₂ le, excess_of_ge₂ lB, e₃]
  linear_combination u + v + g' + ht_sup_add_inf bZ bP - t * rk_sup_add_inf Z P + mul_le_mul_of_nonneg_left (rk_mono le) t0 + e₁ + e₂ +
    t * r₂ - t * r₁ - (Neutral.inf c m).2 + k.2

end Maass.Yomdin
