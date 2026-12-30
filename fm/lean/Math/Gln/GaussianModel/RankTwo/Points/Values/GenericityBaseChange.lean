import Gln.GaussianModel.RankTwo.Points.Values.VanishingMeanDefect
import Gln.GaussianModel.RankTwo.Points.Values.Products

noncomputable section
namespace RankTwoForms.Points.Stable
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Lin.Sub Filter Topology Finset Equiv

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [Tensor L] {S : GenericSurface Ω} (f : SitedFieldEmbedding S.const.lin L) {α : Type} [Finite α] {k n : ℕ}
  {w : Weight (Pt L S)} (p : α → Perm Site) (m : α → Member)

abbrev Pt.block (x : Pt L S) : L.Sub (Σ _ : α, Unit) := blockOf x.value p m

omit [Complete Ω] in
theorem Pt.exc_ker_eq_exc_block (u : Fin k → Member) (x : Pt L S) (C) : exc (x.ker u) C = exc (x.block (place S) u) (C.comap (sumMat _)) := by
  rw [Pt.ker, prodKer_eq, excess_map_eq_comap]

theorem below_limitMean_block : Below (late f).ae (late f) (Pt.block p m) := fun ε e => ae_of_markov fun δ d => by
  have := Fintype.ofFinite α
  obtain ⟨k, n, c, pos, small, h⟩ := exists_total f p m (half_pos e) d
  unfold total at small h
  refine ⟨fun y => (late f).pow n (total m k · y), c, pos, by unfold total; fun_prop, fun y => Weight.nonneg _ (fun z => sum_nonneg (by simp)),
    le_trans (by simp [total, mean_excess_common, Weight.share]) small.le, fun y l C => ?_⟩
  obtain ⟨z, l, a⟩ := ((Weight.frequently_lt_const _ l (by unfold total; fun_prop)).and_eventually
    ((late f).ae_pow ((tendsto_late f fun x => exc (x.block p m) C).eventually_le_const (lt_add_of_pos_right _ (half_pos e))))).exists
  obtain ⟨i, h⟩ := h y z C l
  linarith [a i]

theorem below_of_share (h : ∀ k (u : Fin k → α) n (g : Fin n → ℕ), letI R := common (Pt.ker (m ∘ u)) fun i => fixedPt f (S.generic (g i))
    w.share (Pt.ker (m ∘ u)) R ≤ (late f).share (Pt.ker (m ∘ u)) R) : Below w.ae (late f) (Pt.block p m) := fun ε e => ae_of_markov fun δ d => by
  have := Fintype.ofFinite α
  obtain ⟨k, n, c, pos, small, key⟩ := exists_total f p m (half_pos e) d
  unfold total at small key
  have : ∀ᶠ x in (late f).ae, ∃ n, fixedPt f (S.generic n) = x := by simp [late]
  obtain ⟨z, l, a⟩ := ((Weight.frequently_lt_const _ small).and_eventually ((late f).ae_pow ((below_limitMean_block f p m _ (half_pos e)).and this))).exists
  choose a g eq using a
  obtain rfl := funext eq
  refine ⟨_, c, pos, by fun_prop, fun y => sum_nonneg (by simp), le_trans ?_ l.le, fun y l C => (key y _ C l).elim fun i h => h.le.trans ((add_le_add_left (a i C) _).trans (by linarith))⟩
  simp only [Weight.map_sum]; exact sum_le_sum fun u _ => h k u n g

variable [w.IsMean]

theorem le_of_common (b : ∀ k (u : Fin k → α), Below w.ae (late f) (Pt.block (place S) (m ∘ u)))
    (h : ∀ k (u : Fin k → α) n, (w.pow n fun z => rk (common (Pt.ker (m ∘ u)) z)) ≤ (late f).pow n fun z => rk (common (Pt.ker (m ∘ u)) z)) (C) :
    (late f fun x => exc (x.block p m) C) ≤ w fun x => exc (x.block p m) C := by
  have := Fintype.ofFinite α
  refine le_trans (by simp) (w.le_of_forall_pos (f := fun _ => late f fun x => exc (x.block p m) C) fun ε e => ?_)
  obtain ⟨k, n, c, pos, small, key⟩ := exists_total f p m (half_pos e) one_half_pos
  obtain ⟨η, t, lt⟩ := exists_pos_mul_lt (show 0 < c / 4 by positivity) (Fintype.card (Fin k → α))
  have b (u : Fin k → α) : Below (w.ae ⊔ (late f).ae) (late f) (Pt.ker (m ∘ u)) := fun ε e =>
    (eventually_sup.2 ⟨b k u ε e, below_limitMean_block f _ _ ε e⟩).mono fun x h C => by simpa only [Pt.exc_ker_eq_exc_block] using h _
  have j (u : Fin k → α) := isJoint_common (Pt.rk_ker (L := L) (S := S) (m ∘ u))
  obtain ⟨G, ⟨g, g'⟩, lo⟩ := (eventually_all.2 fun u => (b u).exists_le (j u (n + 1)) t).exists_mem_of_smallSets
  have hi (u) := (tendsto_of_le_mean (fun _ => Below.ae_le (w := w) (fun ε e => (b u ε e).1) (j u n)) (by simpa using h k u n)).eventually_const_le (sub_lt_self _ t)
  obtain ⟨y, near, y'⟩ := (((tendsto_late f fun x => exc (x.block p m) C).eventually_const_le (sub_lt_self _ (half_pos e))).and g').exists
  by_contra bad
  obtain ⟨z, bad, hi⟩ := ((frequently_pow ((not_eventually.1 bad).and_eventually g) n).and_eventually (eventually_all.2 hi)).exists
  refine (key y z C ?_).elim fun i h => (bad i).1 (by linarith)
  have := sum_le_sum fun u (_ : u ∈ univ) => show exc (common (Pt.ker (m ∘ u)) z) (y.ker (m ∘ u)) ≤
      ((late f).pow n fun z => (late f).share (Pt.ker (m ∘ u)) (common (Pt.ker (m ∘ u)) z)) + 2 * η by
    have lo := lo u (Fin.cons y z) (Fin.cases y' fun i => (bad i).2)
    have hi := hi u
    rw [Weight.map_neg] at lo hi
    rw [mean_share_common, excess_eq_rank_sub_rank_inf₂, ← common_cons (A := Pt.ker (m ∘ u))]; linarith
  unfold total at small ⊢
  simp only [Weight.map_sum] at small
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Weight.share] at this
  linarith

variable (w) in
def Generic : Prop := ∀ ⦃α : Type⦄ [Finite α] (p : α → Perm Site) m C, (w fun x => exc (x.block p m) C) = late f fun x => exc (x.block p m) C

variable {f}

theorem below_of_le (h : ∀ k (u : Fin k → Member) C, (w fun x => exc (x.ker u) (f C)) ≤ late f fun x => exc (x.ker u) (f C)) : Below w.ae (late f) (Pt.block p m) :=
  below_of_share f p m fun k u n g => by
    obtain ⟨C, e⟩ : ∃ C, f C = common (Pt.ker (m ∘ u)) fun i => fixedPt f (S.generic (g i)) :=
      ⟨univ.inf fun i => prodKer S (m ∘ u) fun m => S.const.toLin (S.value (S.generic (g i)) m), by simp only [Hom.map_finsetInf, map_prodKer]; rfl⟩
    simpa [← e, Weight.share, excess_swap₂ _ (f C), Pt.rk_ker] using h k (m ∘ u) C

theorem generic_of_products (le : ∀ k (u : Fin k → Member) C, (w fun x => exc (x.ker u) (f C)) ≤ late f fun x => exc (x.ker u) (f C))
    (ge : ∀ k (u : Fin k → Member) C, (late f fun x => exc (x.ker u) C) ≤ w fun x => exc (x.ker u) C) : Generic f w := fun α _ p m C =>
  ((below_of_le p m le).le C).antisymm <| le_of_common f p m (fun _ _ => below_of_le _ _ le) (fun k u n => by
    have : Below (late f).ae (late f) (Pt.ker (m ∘ u)) := fun ε e => (below_limitMean_block f _ _ ε e).mono fun x h C => by simpa only [Pt.exc_ker_eq_exc_block] using h _
    simpa using (this.trans (ge k _)).mean_le (isJoint_common (Pt.rk_ker _) n)) C

theorem limitMean_dist_value (u m : Member) : (late f fun x => dist (x.value u) (x.value m)) = dist (S.member u) (S.member m) :=
  ultrafilterLimitMean_eq (((S.tendsto.tendsto_dist (.gen u) (.gen m)).mono_left Nat.hyperfilter_le_atTop).congr fun n => by
    simp [S.const.toLin.dist_eq (S.const_value ..) (S.const_value ..)])

theorem generic_of_dense {D : Set Member} (d : Dense D) (c : ∀ m, ∀ ε > 0, ∀ᶠ u in 𝓝 m, (w fun x => dist (x.value u) (x.value m)) ≤ ε)
    (h : ∀ (α : Type) [Finite α] (p : α → Perm Site) m C, (∀ a, m a ∈ D) → (w fun x => exc (x.block p m) C) = late f fun x => exc (x.block p m) C) :
    Generic f w := fun α _ p m C => eq_of_forall_dist_le fun ε e => by
  have := Fintype.ofFinite α
  obtain ⟨η, t, lt⟩ := exists_pos_mul_lt (half_pos e) (Fintype.card α)
  choose u mem a b using fun a => d.inter_nhds_nonempty ((c (m a) η t).and (Metric.tendsto_nhds.1 (S.continuous_member.tendsto (m a)) η t))
  have k (v : Weight (Pt L S)) (l : ∀ a, (v fun x => dist (x.value (u a)) (x.value (m a))) ≤ η) :
      dist (v fun x => exc (x.block p u) C) (v fun x => exc (x.block p m) C) ≤ Fintype.card α * η := by
    refine (v.abs_sub_le).trans ((v.mono (g := fun x => dist (x.block p u) (x.block p m)) fun x => abs_sub_le_iff.2 ⟨?_, ?_⟩).trans ?_)
    · linarith [excess_triangle₄ (x.block p u) (x.block p m) C, excess_le_dist₂ (x.block p u) (x.block p m)]
    · linarith [excess_triangle₄ (x.block p m) (x.block p u) C, excess_le_dist₂ (x.block p m) (x.block p u), dist_comm (x.block p m) (x.block p u)]
    · simpa [dist_sigma] using sum_le_card_nsmul univ _ η fun a _ => l a
  have x := k w a
  rw [h α p u C mem] at x
  exact (dist_triangle_left ..).trans ((add_le_add x (k _ fun a => (limitMean_dist_value ..).trans_le (le_of_lt (b a)))).trans (by linarith))

namespace Generic
variable (h : Generic f w) {Φ : (Fin n → Pt L S) → ℝ}
include h

theorem below : Below w.ae (late f) (Pt.block p m) := below_of_le p m fun k u C => by simp only [Pt.exc_ker_eq_exc_block, h _ _ _, le_rfl]

theorem tendsto (C) : Tendsto (fun x => exc (x.block p m) C) w.ae (𝓝 (late f fun x => exc (x.block p m) C)) :=
  tendsto_of_le_mean (fun ε e => (h.below p m ε e).mono fun _ h => h C) (h p m C).ge

variable {p m} in
theorem pow_eq (j : IsJoint (Pt.block p m) Φ) : w.pow n Φ = (late f).pow n Φ :=
  ((h.below p m).mean_le j).antisymm (((below_limitMean_block f p m).trans fun C => (h p m C).ge).mean_le j)

end Generic

omit [Complete Ω] in
theorem isJoint_block {β : Type} (a : β → Member → L.Sub Unit) (x : α → (β ⊕ Fin n) × Member) (C) : IsJoint (Pt.block p (x · |>.2))
    fun z : Fin n → Pt L S => exc (blockOf (fun x : (β ⊕ Fin n) × Member => Sum.elim a (fun i => (z i).value) x.1 x.2) p x) C where
  bdd := by fun_prop
  eq z i := by
    classical
    have := Fintype.ofFinite α
    obtain ⟨D, c, h⟩ := exists_test_of_ite (fun b => (x b).1 = .inr i) (fun b => perm (p b) (Sum.elim a (fun i => (z i).value) (x b).1 (x b).2)) C
    refine ⟨D, ∑ b, (if (x b).1 = .inr i then 1 / 2 else rk (Sum.elim a (fun i => (z i).value) (x b).1 (x b).2)) - ∑ _ : α, 1 / 2 - c, fun y => ?_⟩
    have e : blockOf (fun x : (β ⊕ Fin n) × Member => Sum.elim a (fun j => (Function.update z i y j).value) x.1 x.2) p x = .sigma fun b =>
        if (x b).1 = .inr i then perm (p b) (y.value (x b).2) else perm (p b) (Sum.elim a (fun i => (z i).value) (x b).1 (x b).2) :=
      congrArg Lin.Sub.sigma (funext fun b => by rcases e : (x b).1 with _ | j; simp [e]; by_cases k : j = i <;> simp [e, k])
    rw [e, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, h]
    simp only [rk_sigma, apply_ite rk, (perm _).rk_eq, Pt.rk_value]; ring

end RankTwoForms.Points.Stable
