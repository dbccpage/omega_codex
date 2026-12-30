import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.RegularModules.Basic
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.RegularModules.PolynomialFunctions
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Main

namespace SteinbergRankThree.Lam.Scalars

open GaussianFoundations Maass RankTwoForms Filter

variable {K : Lin} [Tensor K] [ValuedField K] {V : Type*} [AddCommGroup V] [Module (Bop K)ᵐᵒᵖ V] {Q : Scalars (Bop K)ᵐᵒᵖ V}
  {M : ℝ → Submodule (Bop K)ᵐᵒᵖ V} {v w : ℝ}

theorem Regular.dim_le (h : Q.Regular M) (p : 0 ≤ v) (l : v < w) : dim (M v) ≤ Q.m * dim (M w) := by
  obtain ⟨w, o, rfl⟩ := exists_pos_add_of_lt' l
  rw [← dim_map_eq (f := .pi (Q.q w)) fun x m z => h.eq_zero p o m (congr_fun z)]
  refine (dim_mono ?_).trans ((dim_pi fun _ => M (v + w)).trans (by simp)).le
  exact Submodule.map_le_iff_le_comap.2 fun x m c _ => h.graded v p w o c x m

theorem Regular.dim_ne_top (h : Q.Regular M) (f : ∃ᶠ w in atTop, dim (M w) ≠ ⊤) (p : 0 ≤ v) : dim (M v) ≠ ⊤ :=
  let ⟨_, l, f⟩ := frequently_atTop'.1 f v
  ne_top_of_le_ne_top (by finiteness) (h.dim_le p l)

theorem Regular.map_kosMap {R : Type*} [Ring R] {V : Type*} [AddCommGroup V] [Module R V] {Q : Scalars R V} {M} (h : Q.Regular M) (p : 0 ≤ v)
    (o : 0 < w) (a b : ℕ → Prop) [DecidablePred a] [DecidablePred b] (e : ∀ n, a n ↔ b (n + 1)) :
    (Submodule.pi .univ fun S => if a S.card then M (v + S.card * w) else ⊥ : Submodule R (Finset (Fin Q.m) → V)).map (kosMap (Q.q w)) =
      .pi .univ (fun S => if b S.card then M (v + S.card * w) else ⊥) ⊓ LinearMap.ker (kosMap (Q.q w)) := by
  have e {S : Finset (Fin Q.m)} {c} (m : c ∈ S) : a (S.erase c).card ↔ b S.card := by rw [e, Finset.card_erase_add_one m]
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun f m => ⟨fun S _ => kos_mem fun c k => ?_, kos_kos (Q.commute o) f⟩) fun f ⟨m, z⟩ => ?_
  · have m := m (S.erase c) trivial
    simp only [e k, ← degree_erase k v w] at m ⊢
    split_ifs at m ⊢
    exacts [h.graded _ (by positivity) w o c _ m, Graded.bot v p w o c _ m]
  · have m (S) := Submodule.mem_pi.1 m S trivial
    obtain ⟨g, k, rfl⟩ := h.exact v p w o f (fun S => (show _ ≤ M _ by split_ifs; exacts [le_rfl, bot_le]) (m S)) z
    refine ⟨fun S => if a S.card then g S else 0, fun S _ => by by_cases u : a S.card <;> simp [u, k], funext fun S => ?_⟩
    by_cases u : b S.card
    · exact Finset.sum_congr rfl fun c k => by simp only [e k, u, ite_true]
    · rw [show kos _ g S = 0 by simpa [u] using m S]
      exact Finset.sum_eq_zero fun c k => by simp only [e k, u, ite_false, map_zero, smul_zero]

theorem Regular.fwdDiff_iter_rdim_eq_zero (h : Q.Regular M) (f : ∃ᶠ w in atTop, dim (M w) ≠ ⊤) (p : 0 ≤ v) (o : 0 < w) :
    (fwdDiff w)^[Q.m] (fun v => realModuleDim₂ (M v)) v = 0 := by
  let C (k : ℕ) (S : Finset (Fin Q.m)) := if (Q.m + S.card) % 2 = k then M (v + S.card * w) else ⊥
  have e : dim (.pi .univ (C 0)) = dim (.pi .univ (C 1)) := by
    rw [← dim_map_add (kosMap (Q.q w)), ← dim_map_add (kosMap (Q.q w)) (.pi _ (C 1)),
      h.map_kosMap p o (fun n => (Q.m + n) % 2 = 0) (fun n => (Q.m + n) % 2 = 1) (by omega),
      h.map_kosMap p o (fun n => (Q.m + n) % 2 = 1) (fun n => (Q.m + n) % 2 = 0) (by omega), add_comm]
  have r (k) : realModuleDim₂ (.pi .univ (C k)) = ∑ S, realModuleDim₂ (C k S) := by
    rw [realModuleDim₂, dim_pi]
    refine ENNReal.toReal_sum fun S _ => dim_ne_top_of_le (h.dim_ne_top f (v := v + S.card * w) (by positivity)) ?_
    simp only [C]; split_ifs <;> simp
  rw [← sub_eq_zero.2 ((r 0).symm.trans ((congrArg ENNReal.toReal e).trans (r 1))), ← Finset.sum_sub_distrib]
  trans ∑ S ∈ (Finset.univ : Finset (Fin Q.m)).powerset, (-1) ^ (Q.m - S.card) * realModuleDim₂ (M (v + S.card * w))
  · rw [Finset.sum_powerset_apply_card fun n => (-1) ^ (Q.m - n) * realModuleDim₂ (M (v + n * w)), fwdDiff_iter_eq_sum_shift]
    simp [mul_assoc, mul_left_comm]
  · refine Finset.sum_congr Finset.powerset_univ fun S _ => ?_
    have := card_finset_fin_le S
    rw [neg_one_pow_eq_pow_mod_two, show (Q.m - S.card) % 2 = (Q.m + S.card) % 2 by omega]
    obtain k | k := (Q.m + S.card).mod_two_eq_zero_or_one <;> simp [C, k]

theorem Regular.polyOn (h : Q.Regular M) (f : ∃ᶠ w in atTop, dim (M w) ≠ ⊤) : PolyOn Q.m (Set.Ici 0) fun v => realModuleDim₂ (M v) :=
  (polySteps_of_fwdDiff fun _ p _ o => h.fwdDiff_iter_rdim_eq_zero f p o).polyOn fun a _ =>
    let ⟨w, l, f⟩ := frequently_atTop'.1 f a
    ⟨(Q.m * dim (M w)).toReal, fun _ m =>
      (abs_of_nonneg (realModuleDim_nonneg₂ _)).trans_le (ENNReal.toReal_mono (by finiteness) (h.dim_le m.1 (m.2.trans_lt l)))⟩

end SteinbergRankThree.Lam.Scalars
