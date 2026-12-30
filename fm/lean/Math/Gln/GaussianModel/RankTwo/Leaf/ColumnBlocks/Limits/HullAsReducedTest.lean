import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HullBound
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Main

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology Weight

variable {K : Lin} {P : Type} (w : Weight P) {A : P → K.Sub Unit} {S : Set Site} {θ Λ ε : ℝ}

theorem hull_of_le_one [Ranked K] (N) (l : 0 ≤ Λ) (o : Λ ≤ 1) [w.IsMean] : w.hull Λ N A = Λ * w.share A N := by
  refine (w.hull_le_mul ..).antisymm (w.le_hull fun J => ?_)
  have : w.share A N ≤ w fun z => exc N J + exc J (A z) := by unfold share; gcongr; exact excess_triangle₄ ..
  simp only [share] at this ⊢; simp at this
  nlinarith [exc_nonneg N J]

variable [Tensor K] [ValuedField K]

theorem exists_hull_le_test [w.IsMean] (c : S.Countable) (a : ∀ z, On S (A z)) (p : 0 < θ) (o : 1 ≤ Λ) (e : 0 < ε) :
    ∃ (n : ℕ) (G : K.Sub (Fin n)), On Sᶜ G ∧ n / rk G = Λ ∧ (w.hull Λ (redMod θ ⊤) fun z => redMod θ (A z)) ≤
      (w.pow n fun y => excMod θ (tens ⊤ G) (kernels fun i => A (y i))) / rk G + 2 * ε := by
  obtain ⟨n, pos, small⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_const_div_atTop_nhds_zero_nat Λ).sqrt.const_mul 3).eventually_le_const (u := ε) (by simpa))).exists
  obtain ⟨G, -, g, r, hall⟩ := exists_hall_matrix_len (K := K) (r := n / Λ) (ε := n / Λ * ε) (Fin n) c (by simpa using div_le_self n.cast_nonneg o)
    (by positivity)
  refine ⟨n, G, g, by rw [r]; field_simp, ?_⟩
  have key (y : Fin n → P) : ((uniform _).hull Λ (redMod θ ⊤) fun i => redMod θ (A (y i))) ≤
      excMod θ (tens ⊤ G) (kernels fun i => A (y i)) / rk G + ε := by
    let B := vanish (ball 0) (fun i => A (y i)) fun _ => θ
    have E : kernels B = sub (kernels fun i => A (y i)) ⊔ ball θ := by
      simp [show B = _ from funext fun i => vanish_ball .., kernels, pi_sup, reindex_sup, sup_comm]
    have : On S (kernels fun i => A (y i)) := by unfold kernels; sites
    obtain ⟨Y, l, v, -, h⟩ := hall (X := ball 0) (Z := ball θ) (J := kernels B) (by within) (by simp [E]) (by sites) (by sites) (by rw [E]; sites)
    have u : ball 0 ≲ᵤ B := by unfold B; within_all
    have k := (uniform _).lenHull_le Λ B l
    have s : len (Y.left (Fin n)) (kernels B) = ∑ i, len Y (B i) := by
      have v (i) : Y ≲ B i := l.within.trans (u.within i)
      rw [← len_pi _ _ v, ← len_reindex (.prodComm ..) _ _ (by within)]; congr 1 <;> ext <;> simp [kernels]
    rw [lenHull_eq_hull _ θ Λ le_rfl, lenShare, uniform_apply, ← s, Fintype.card_fin] at k
    have t : (ball 0 : K.Mod Unit).tens (sub G) = lat (tens ⊤ G) := by simp [lat, tens, inf_comm]
    have b : len (ball 0 : K.Mod Unit) (ball θ) = θ := by simpa using len_lat_ball (⊤ : K.Sub Unit) p.le
    rw [excMod, ← E, ← t, r, ← fibMod_lat, lat_top]
    rw [b] at h
    field_simp at h k ⊢
    linarith
  have b : Bdd fun y : Fin n → P => excMod θ (tens ⊤ G) (kernels fun i => A (y i)) := by simp only [excMod_eq_excess _ _ p]; fun_prop
  grw [hull_le_mean_sample w _ _ pos, key, rk_le_one (redMod θ ⊤), small]
  simp; linarith

end RankTwoForms.Leaf.Near
