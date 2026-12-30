import Gln.GaussianModel.Foundations.Nullstellensatz.Spins.Power

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open GaussianFoundations.Flag Galois MeasureTheory Set Filter Topology Equiv

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y z y' z' : Flag α} {c : ℝ}

theorem IsWeight.comp (h : IsWeight y) {φ : ℝ → ℝ} (s : Score φ) (p : 0 ≤ φ 0) : IsWeight (y.comp φ s) :=
  ⟨_, h.choose_spec.comp s measurableSet_Icc fun _ m => ⟨p.trans (s.mono m.1), s.mono m.2⟩⟩

theorem IsWeight.smul (h : IsWeight y) (c : ℝ) : IsWeight (c • y) := h.comp _ (by simp)

theorem IsWeight.shift (h : IsWeight y) (p : 0 ≤ c) : IsWeight (y.shift c) := h.comp _ (by simpa)

theorem IsWeight.exists_finite (h : IsWeight y) (p : 0 < c) : ∃ w : Flag α, IsWeight w ∧ w.IsFinite ∧ (∀ p, IsLat p → y.In p → w.In p) ∧
    y ≤ w ∧ w ≤ y.shift c := by
  obtain ⟨b, b0, k⟩ := h.exists_pos
  have s := (Score.add c).comp (score_round_of_nonneg p.le b)
  have e {φ ψ} (s : Score φ) (s' : Score ψ) (l : ∀ x ∈ Icc 0 b, φ x ≤ ψ x) : y.comp φ s ≤ y.comp ψ s' := by
    have := s.mono.measurable; have := s'.mono.measurable
    rw [le_iff_ae, joint_comp, joint_self, Measure.map_map (by fun_prop) (by fun_prop)]
    exact (ae_map_iff (by fun_prop) (by measurability)).2 (Eventually.mono k l)
  refine ⟨y.comp _ s, h.comp s (by have := round_mem p b 0; grind),
    isFinite_comp y s (range_comp' (· + c) _ ▸ (finite_round p.le b).image _), fun _ l m => m.comp l s,
    (y.comp_id .id).ge.trans (e _ _ fun x m => ?_), e _ _ fun x m => ?_⟩
  all_goals have := round_mem p b x; grind

theorem IsWeight.pair_mono [CompleteSpace α] (hy : IsWeight y) (hz : IsWeight z) (hy' : IsWeight y') (hz' : IsWeight z') (l : y ≤ y') (l' : z ≤ z') :
    pair y z ≤ pair y' z' := by
  rw [← mean_times hy hz, ← mean_times hy' hz']; exact mean_mono (times_mono hy hz hy' hz' l l')

end

variable {L : Lin} [Tensor L] [Complete L] {S : Set Site} {y z y' z' : RankOneConstantFlag L} {A B Y Z : L.Sub Unit} {c s t : ℝ}

namespace Times

theorem inf_le (hy : IsWeight y) (hz : IsWeight z) (oy : ∀ t, On S (y t)) (oz : ∀ t, On S (z t)) (o : On Sᶜ Y) (t0 : 0 < t) (l : s < t)
    (h : ∀ a > 0, ∀ b > 0, s ≤ a * b → y a ⊓ z b ⊓ Y ≤ Z) : times y z t ⊓ Y ≤ Z :=
  (times_induction hy hz (p := fun X => On S X ∧ X ⊓ Y ≤ Z) ((On.closed _ _).inter (isClosed_le (f := (· ⊓ Y)) (by fun_prop) continuous_const))
    ⟨Class.bot _, by simp⟩ (fun _ _ x x' => ⟨Class.sup _ x.1 x'.1, ((On.indep_compl x.1 o).sup_inf (On.indep_compl x'.1 o)).trans_le (sup_le x.2 x'.2)⟩)
    t0 l fun a a0 b b0 m => ⟨Class.inf _ (oy a) (oz b), h a a0 b b0 m⟩).2

theorem induce_le (hy : IsWeight y) (hy' : IsWeight y') (oy : ∀ t, On S (y t)) (oy' : ∀ t, On Sᶜ (y' t)) (o : On Sᶜ B) (c0 : 0 < c)
    (h : y' c ⊓ B ≤ A) : (times y y').map (induce A B) ≤ (c • y).map (induce A B) := by
  refine le_of_lt_steps fun s t l => (le_or_gt s 0).elim (fun m => ((hy.smul c).map (induce A B)).eq_top m ▸ le_top) fun s0 => ?_
  refine ((induce A B).mono (times_le_sup hy hy' (div_pos s0 c0).le c0.le (by field_simp; exact l))).trans ?_
  have i := On.indep_compl (oy (s / c)) o; have i' := On.indep_compl (oy (s / c)) (oy' c)
  have e := isProduct_inf.layer_inf Indep.top_right i'.symm Indep.top_right i.symm le_top
  simp only [top_inf_eq, inf_top_eq] at e
  rw [Flag.map_apply, Flag.smul_apply _ c0, Between.le_def, val_induce, val_induce]
  refine sup_le ?_ le_sup_right
  rw [sup_comm _ (A ⊓ B), ← sup_inf_assoc_of_le _ inf_le_right, sup_comm (A ⊓ B)]
  exact le_inf (((inf_le_inf_left _ le_sup_right).trans e.ge).trans (sup_le_sup_left (le_inf h inf_le_right) _)) inf_le_right

omit [Complete L] in
theorem pair_induce (oy : ∀ t, On S (y t)) (oz : ∀ t, On S (z t)) (a : On Sᶜ A) (b : On Sᶜ B) (l : A ≤ B) :
    pair (y.map (induce A B)) (z.map (induce A B)) = (rk B - rk A) * pair y z := by
  have r {X} (o : On S X) : rk (induce A B X) = (rk B - rk A) * rk X := by
    rw [rk_induce l, (On.indep_compl o a).rk_inf, (On.indep_compl o b).rk_inf]; ring
  have p := sub_nonneg.2 (rk_mono l)
  rw [pair, joint_eq _ _ (J := (rk B - rk A).toNNReal • joint y z) fun s t => ?_]
  · simp [pair, NNReal.smul_def, p]
  have e : induce A B (y s) ⊔ induce A B (z t) = induce A B (y s ⊔ z t) := by
    ext1; simp only [Between.val_sup, val_induce, (On.indep_compl (oy s) b).sup_inf (On.indep_compl (oz t) b)]; exact (sup_sup_distrib_right ..).symm
  have := rk_sup_add_inf (induce A B (y s)) (induce A B (z t))
  rw [e, r (oy s), r (oz t), r (Class.sup _ (oy s) (oz t))] at this
  rw [measureReal_nnreal_smul_apply, joint_quadrant, Real.coe_toNNReal _ p, Flag.map_apply, Flag.map_apply]
  linear_combination (rk B - rk A) * rk_sup_add_inf (y s) (z t) - this

end Times

theorem pair_times (hy : IsWeight y) (hz : IsWeight z) (hy' : IsWeight y') (hz' : IsWeight z') (oy : ∀ t, On S (y t)) (oz : ∀ t, On S (z t))
    (oy' : ∀ t, On Sᶜ (y' t)) (oz' : ∀ t, On Sᶜ (z' t)) : pair (times y y') (times z z') = pair y z * pair y' z' := by
  have Y := hy.times hy'; have Z := hz.times hz'
  refine le_antisymm ?_ ?_
  · refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε => pair y z * pair (y'.shift (ε + ε)) (z'.shift (ε + ε)))
      ((Continuous.tendsto' (by simp only [pair_shift_left, pair_shift_right, mean_shift]; fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun ε (e0 : 0 < ε) => ?_)
    obtain ⟨u, hu, fu, ou, lu, lu'⟩ := hy'.exists_finite e0; obtain ⟨v, hv, fv, ov, lv, lv'⟩ := hz'.exists_finite e0
    obtain ⟨W, n, c, g, r⟩ := exists_graded (y := fun b => bif b then u else v) (isLat_class (On Sᶜ)) (Bool.forall_bool.2 ⟨fv, fu⟩)
      (Bool.forall_bool.2 ⟨ov _ (isLat_class _) oz', ou _ (isLat_class _) oy'⟩) true
    have e : pair (u.shift ε) (v.shift ε) = _ := (integral_joint_comp u v _ _ _).trans (g.integral_joint r false fun p => (p.1 + ε) * (p.2 + ε))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hu.shift e0.le).pair_mono (hv.shift e0.le) (hy'.shift (by positivity)) (hz'.shift (by positivity))
      ((comp_mono _ lu').trans (shift_shift ..).le) ((comp_mono _ lv').trans (shift_shift ..).le))
      (mean_times hy hz ▸ integral_nonneg_of_ae (hy.times hz).ae))
    rw [e, Finset.mul_sum]
    refine (g.toChain.grades.pair_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have key {a b} (a0 : 0 < a) (b0 : 0 < b) (l : c k true < a) (l' : c k false < b) := (Y.map _).pair_mono (Z.map _) ((hy.smul a).map _) ((hz.smul b).map _)
      (Times.induce_le hy hy' oy oy' (g.mem _) a0 ((inf_le_inf_right _ (lu a)).trans (g.inf_le l)))
      (Times.induce_le hz hz' oz oz' (g.mem _) b0 ((inf_le_inf_right _ (lv b)).trans (g.inf_le l')))
    simp only [Flag.map_smul] at key
    replace key {a b} a0 b0 l l' := (@key a b a0 b0 l l').trans_eq
      (by rw [pair_smul_left _ _ a0.le, pair_smul_right _ _ b0.le, Times.pair_induce oy oz (g.mem _) (g.mem _) (g.mono k.le_succ)])
    rw [one_mul]
    by_cases q : W k = W (k + 1)
    · exact (key (a := |c k true| + 1) (b := |c k false| + 1) (by positivity) (by positivity) (by grind) (by grind)).trans (by simp [q])
    exact (key (add_pos_of_nonneg_of_pos (g.mem_of_lawSupportedIn (b := true) hu.choose_spec q).1 e0)
      (add_pos_of_nonneg_of_pos (g.mem_of_lawSupportedIn (b := false) hv.choose_spec q).1 e0) (by simpa) (by simpa)).trans_eq (by simp only [Nat.succ_eq_add_one]; ring)
  rw [← mean_times hy hz, ← mean_times hy' hz', ← mean_times Y Z,
    ← mean_times_indep (hy.times hz) (hy'.times hz') fun s t => On.indep_compl (on_times hy hz oy oz s) (on_times hy' hz' oy' oz' t)]
  refine mean_mono (le_of_lt_steps fun s t l => (le_or_gt s 0).elim (fun m => (Y.times Z).eq_top m ▸ le_top) fun s0 => ?_)
  obtain ⟨r, l₁, l₂⟩ := exists_between l; obtain ⟨q, l₃, l₄⟩ := exists_between l₁
  refine times_induction (hy.times hz) (hy'.times hz') (p := (· ≤ _)) isClosed_Iic bot_le (fun _ _ => sup_le) (s0.trans l) l₂ fun u u0 v v0 m => ?_
  refine Times.inf_le hy hz oy oz (on_times hy' hz' oy' oz' v) u0 ((div_lt_iff₀ v0).2 (l₄.trans_le m)) fun a a0 b b0 m => ?_
  rw [inf_comm]; rw [div_le_iff₀' v0] at m
  refine Times.inf_le hy' hz' oy' oz' (by simpa using Class.inf _ (oy a) (oz b)) v0 ((div_lt_iff₀ (mul_pos a0 b0)).2 (l₃.trans_le m)) fun c c0 d d0 m => ?_
  rw [inf_comm, inf_inf_inf_comm]; rw [div_le_iff₀ (mul_pos a0 b0)] at m
  exact (inf_le_inf (inf_le_times hy hy' a0.le c0.le le_rfl) (inf_le_times hz hz' b0.le d0.le le_rfl)).trans
    (inf_le_times Y Z (by positivity) (by positivity) (by linarith))

theorem pair_times_left {a b} {C : RankOneConstantFlag L} (hy : IsWeight y) (h : IsState Sᶜ y') (c : C.LawSupportedIn (Icc a b)) (oy : ∀ t, On S (y t)) (o : ∀ t, On S (C t)) :
    pair (times y y') C = pair y C := by
  have w : IsWeight (C.shift (-a)) := ⟨b - a, c.comp _ measurableSet_Icc fun x => by grind⟩
  simpa [times_one w, pair_shift_right, h.mean, mean_times_indep hy h.bounded fun s t => On.indep_compl (oy s) (h.on t)] using
    pair_times hy w h.bounded (.const zero_le_one) oy (In.shift o _) h.on ((isLat_class (On Sᶜ)).const 1)

theorem Spins.pair_statePower (P : Spins) {ρ C : RankOneConstantFlag L} {d m : ℕ} (h : IsState (P.sites {0}) ρ) (c : P.IsTest d C) (l : d ≤ m) :
    pair (P.statePower ρ m) C = pair (P.statePower ρ d) C := by
  obtain ⟨a, b, k⟩ := c.bounded
  induction m, l using Nat.le_induction with
  | base => rfl
  | succ m l ih =>
    exact (pair_times_left (S := (P.sites {m})ᶜ) (P.isWeight_statePower h.bounded m)
      ⟨fun t => by simpa using P.on_copy (h.on t) m, IsWeight.map h.bounded _, ((Map.isEmb_ofEmb (P.copy m)).mean _).trans h.mean⟩ k
      (fun t => P.on_compl (P.on_statePower h.bounded h.on m t)) fun t => P.off_mono (c.on t)).trans ih

end GaussianFoundations.Nullstellensatz
