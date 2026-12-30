import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.ComparablePolarisationBound

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Hodge
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Grand.GradedComplexes FormsAsCovers.Language Transport Filter Topology Ranks Finset
open FormsAsCovers.Shear (tw twAdd twZero sec)
open Language.Thick (coh)
open Transport.Frame (irreg)

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] {A : Rich 𝔸} {g h q : G} {η : ℝ} {y : Form 𝒜}

theorem rankRow_le_irreg (y : Form 𝒜) (E : 𝔸.Mod R) (a) : rankRow y E a ≤ rank ((coh 0 E).act a (a + y.g) y.x) + irreg E a := by
  obtain ⟨K, i, s, -⟩ := Same.exists_model (s := .refl) 𝔸 E.obj
  have fin : ∑' j, Large.hrank (E.obj.times y.cen y.g) a j ≠ ⊤ := ofReal_rankRow E a ▸ ENNReal.ofReal_ne_top
  rw [rankRow, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top fin)]
  refine hasSum_le (fun j => ?_) (ENNReal.hasSum_toReal fin) ((hasSum_ite_eq 0 _).add (Frame.hasSum_irreg E a))
  rw [Large.hrank_times s i, ← Thick.rank_model i (s _) (s _)]
  obtain rfl | n := eq_or_ne j 0
  exacts [by simp, by simpa [n] using rank_le_src _]

theorem under_tw (d : Dom A h g) (E : 𝔸.Mod R) : Under A h (cost r 1) ((tw 𝔸 R g).obj E) E := by
  refine ⟨(cost_twist_constant_pos ..).le, ?_⟩
  rintro _ (_ | ⟨s, p⟩)
  · exact size_tw d.nef d.congr E
  dsimp only
  grw [size_tw d.nef (K := 1) d.congr, loss_tw d.nef (K := 1) d.congr]; linarith

theorem like_tw (d : Dom A h g) (E : 𝔸.Mod R) : Like A h q ((tw 𝔸 R g).obj E) E :=
  ⟨⟨_, under_tw d E⟩, fun _ _ => Tests.Mods.kills_twist_obj.2, fun _ _ k => k.twist g⟩

variable [NeZero r]

variable (r) in
irreducible_def boundaryConstantCost : ℝ := max (cost r 1 * ((1 + imageCostMassFactor r) * sliceCostConst r * cost r 1)) (cost r 1 * (scale r).C * 6 * ghostCostConstant r * factors r * (reach r + 1))

theorem exists_edge [Algebra ℚ R] (am : IsAmple A h) (small : Dom A h (factors r • y.g)) {E : 𝔸.Mod R} (p : 0 ≤ η)
    (l : ∀ k < factors r, ∀ n ≤ reach r, rankRow y E ((n + 1) • h + k • y.g) ≤ η) :
    ∃ I N, IsSplit A h h (boundaryConstantCost r) (y ^ factors r) E I N ∧ size h I ≤ boundaryConstantCost r * η := by
  obtain ⟨I, N, s, sz⟩ := exists_split am small ((tw 𝔸 R h).obj E)
  have d := Dom.refl am.nef
  have like {X : 𝔸.Mod R} (k : Like A h h X _) := (like_tw d.neg X).trans (k.trans (like_tw d E))
  have under {c} {X : 𝔸.Mod R} (k : Under A h c X _) := (under_tw d.neg X).trans (k.trans (under_tw d E))
  rw [boundaryConstantCost_def]
  refine ⟨_, _, ⟨like s.1, like s.2, (under s.3).mono (le_max_left ..), (under s.4).mono (le_max_left ..), Tests.Mods.kills_twist_obj.2 s.kills, fun t a =>
    (a.iso (twAdd (add_neg_cancel h) E ≪≫ twZero rfl E)).symm.trans (s.test (t := (t <| (tw 𝔸 R (-h)).obj ·)) fun _ _ _ e x y z => a (e.map _) (like x) (like y) (like z))⟩, ?_⟩
  have := cost_twist_constant_pos r 1; have := (scale r).one_le_C
  grw [(under_tw d.neg I).size, sz, ← le_max_right, sum_le_card_nsmul _ _ _ fun k a => sum_le_card_nsmul _ _ η fun n b => ?_]
  · simp [mul_assoc]
  refine le_of_eq_of_le (congrArg ENNReal.toReal (tsum_congr fun j => ?_)) (l k (mem_range.1 a) n (mem_range_succ_iff.1 b))
  rw [succ_nsmul, add_right_comm]
  exact (congrArg (Large.hrank · _ j) (Descent.map_times ..).symm).trans ((Large.hrank_comp_iso ..).trans (hrank_twist ..))

end

end FormsAsCovers.Summit.Robustness.Hodge
