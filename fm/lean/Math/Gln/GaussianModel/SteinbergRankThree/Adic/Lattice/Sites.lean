import Gln.GaussianModel.SteinbergRankThree.Adic.OperatorNorm
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms ValuedField Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {α β : Type} [Finite α] [Finite β] {S : Set Site} {I J : K.Mod Unit} {M Y Z : K.Mod α}
  {a : K.Map α β} {e : K.Map α α}

theorem act_smul (i : Lies S I) (o : On Sᶜ a.graph) (m : Lies Sᶜ M) : a.act (I • M) = I • a.act M := by
  have : a.image ((span I).pow α) ≤ (span I).pow β := Lin.Map.image_le_iff.2 fun x m => by
    obtain ⟨z, n, rfl⟩ := (map_inf_pow (show Indep a.graph (span I) by sites) .fst).ge (x := x) (by simpa using m)
    simpa [Lin.Map.mem_graph.1 n.1] using fun b => mem_pow.1 n.2 (.inr b)
  rw [act_eq_relImage a M, smul_relImage, ← act_eq_relImage, left_eq_inf]
  rw [← sub_le_sub_iff_le, ← act_sub] at this
  grw [smul_le_span_pow]; simpa using this

theorem act_pow (i : Lies S I) (o : On Sᶜ a.graph) : a.act (I.pow α) = I • a.act (ball 0) := by simpa using act_smul i o (lies_ball _ 0)

theorem act_pow_le (i : Lies S I) (o : On Sᶜ a.graph) {t} (h : a.act (ball 0) ≤ ball t) : a.act (I.pow α) ≤ (twist t I).pow β := by
  have := Lies.act (lies_ball Sᶜ 0) o
  rw [act_pow i o, ← smul_ball_eq]; exact smul_le_right h

theorem len_inf_pow {Q : K.Sub Unit} (y : Lies S Y) (z : Lies S Z) (w : Y ≲ Z) (o : On Sᶜ Q) : len (Y ⊓ (sub Q).pow α) Z = rk Q * len Y Z := by
  rw [← len_inf_of_le inf_le_right, ← lat_smul, ← lat_smul, len_smul_right _ _ _ w, fibreRank_lat]

theorem len_act_pow (i : Lies S I) (j : Lies S J) (w : I ≲ J) (o : On Sᶜ e.graph) (h : e.act (ball 0) ≤ ball 0) (p : e * e = e) :
    len (e.act (I.pow α)) (J.pow α) = rk e.range * len I J := by
  have : e.act (ball 0) = lat e.range := (le_lat_iff.2 ⟨by simp, h⟩).antisymm fun x m => (mem_act _).2 ⟨x, lat_le_ball _ m, by
    obtain ⟨y, -, rfl⟩ := (mem_act e).1 (act_sub e ⊤ ▸ lat_le_sub _ m)
    simpa using congr(sub.onMap $p y)⟩
  rw [act_pow i o, this, mul_comm, ← fibreRank_lat, ← len_smul_left _ _ _ w, smul_lat, smul_lat, inf_comm _ (J.pow α), len_inf_of_le inf_le_left]

theorem len_act_eq (a : K.Map α β) (M : K.Mod α) (Z : K.Mod β) (w : a.act M ≲ Z := by within) : len (a.act M) Z = len M (a.submodulePreimage Z) := by
  have k : a.submodulePreimage Z ⊔ sub a.ker = a.submodulePreimage Z := sup_eq_left.2 (by rw [← preact_sub]; gcongr; simp)
  rw [← k, ← len_act_act _ _ _ (k.symm ▸ w.imp fun t h => act_le_iff.1 (by simpa))]
  refine len_congr_right ?_
  rw [← top_inf_eq (a.submodulePreimage Z), act_inf_preact, ← inf_assoc, inf_of_le_left (act_mono a le_top)]

end SteinbergRankThree
