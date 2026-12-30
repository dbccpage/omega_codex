import Gln.GaussianModel.Foundations.Nullstellensatz.Constants.BaseConstants
import Gln.GaussianModel.Foundations.Nullstellensatz.Spins.Pairings
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Gibbs

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Constants
open _root_.GaussianFoundations.Flag Galois MeasureTheory Set Filter Topology

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {A B : α} {P : α → Prop} {ρ E : Flag α} {b : ℝ}

theorem meanOn_induce (l : A ≤ B) (y : Flag α) (Z : Between A B) : (y.map (induce A B)).meanOn Z = y.meanOn Z.1 - y.meanOn A := by
  refine (integrates_meanOn ..).unique ((y.integrates_meanOn _).sub (y.integrates_meanOn _)) fun s => ?_
  have := RankLattice.isModular (α := α)
  have a : A ≤ Z.1 := by simpa [l] using Z.ge
  have e := rk_induced A Z.1 (y s)
  simp only [Flag.map_apply, Between.rk_def, Between.val_inf, val_induce, inf_eq_left.2 l, inf_eq_left.2 a] at e ⊢
  rw [sup_comm, sup_inf_assoc_of_le _ a, inf_assoc, inf_eq_right.2 Z.le, sup_comm, e]; split <;> ring

end

variable {K L : Lin} [Tensor K] [Complete K] [Tensor L] [Complete L] {S : Set Site} {k : SubField L} {C : Class L} {y z w ρ E F : RankOneConstantFlag L}
  {A B : L.Sub Unit} {b : ℝ}

omit [Complete L] in
theorem entropy_le (h : IsShadow (C ·) ρ.meanOn E) (k : ρ.LawSupportedIn (Icc 0 b)) (m : ρ.mean = 1) : entropy ρ ≤ entropy E := by
  have e := h.lawSupportedIn_of_supermodular (isLat_class C) (supermodular_meanOn k)
  refine le_of_forall_pos_le_add fun ε p => ?_
  have s := Shadow.score_log_max p
  have z : (E.comp _ s).LawSupportedIn (Icc _ _) := e.comp _ measurableSet_Icc fun _ x => ⟨s.mono x.1, s.mono x.2⟩
  have u : Real.exp (logMeanExp (E.comp _ s)) ≤ (E.shift ε).mean := by
    rw [exp_logMeanExp z, law_comp, integral_map (by fun_prop) (by fun_prop), Flag.shift, mean_comp]
    simp only [Real.exp_log (lt_max_of_lt_right p)]
    exact integral_mono_ae (e.integrable (by fun_prop)) (e.integrable (by fun_prop)) (Eventually.mono e (by grind))
  have v : -entropy E ≤ pair ρ (E.comp _ s) := by
    rw [h.pair_comp, Flag.pair_comm, pair_comp, joint_self, integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop)), entropy, ← integral_neg]
    refine integral_mono_ae (e.integrable (by fun_prop)) (e.integrable (by fun_prop (disch := intro; positivity))) (Eventually.mono e fun x m => ?_)
    obtain rfl | l := m.1.eq_or_lt; · simp
    simpa [Real.negMulLog, mul_comm] using mul_le_mul_of_nonneg_left (Real.log_le_log l (le_max_left x ε)) l.le
  have q : (E.shift ε).mean = 1 + ε := by simp [mean_shift, h.mean_eq, m]
  linarith [gibbs_pinsker k m z, Real.add_one_le_exp (logMeanExp (E.comp _ s)), sq_nonneg (dist ρ (boltzmannNormalizedExp (E.comp _ s)))]

omit [Complete L] in
theorem meanOn_off (o : ∀ t, On S (y t)) (a : On Sᶜ A) : y.meanOn A = rk A * y.mean :=
  (y.integrates_meanOn A).unique (y.integrates_mean.mul _) fun s => by rw [(On.indep_compl (o s) a).rk_inf]; split <;> simp <;> ring

omit [Complete L] in
theorem isWeight_shadow (h : IsShadow (C ·) y.meanOn E) (hy : IsWeight y) : IsWeight E := hy.imp fun _ k => h.lawSupportedIn_of_supermodular (isLat_class C) (supermodular_meanOn k)

section
variable (off : On Sᶜ ≤ C) (h : IsShadow (C ·) y.meanOn E) (hy : IsWeight y) (hz : IsWeight z) (oy : ∀ t, On S (y t)) (oe : ∀ t, On S (E t))
  (oz : ∀ t, On Sᶜ (z t))
include off h hy hz oy oe oz

theorem pair_times_le (hw : IsWeight w) (m : ∀ t, C (w t)) : 2 * pair (times y z) w ≤ ‖E‖ ^ 2 * pair z z + ‖w‖ ^ 2 := by
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε => ‖E‖ ^ 2 * pair (z.shift (ε + ε)) (z.shift (ε + ε)) + ‖w‖ ^ 2)
    ((Continuous.tendsto' (by simp only [pair_shift_left, pair_shift_right, mean_shift]; fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun ε (e0 : 0 < ε) => ?_)
  obtain ⟨u, hu, fu, ou, lu, lu'⟩ := hz.exists_finite e0
  obtain ⟨W, n, c, g, r⟩ := exists_graded (y := fun _ : Unit => u) (isLat_class (On Sᶜ)) (fun _ => fu) (fun _ => ou _ (isLat_class _) oz) ()
  have e : pair (u.shift ε) (u.shift ε) = _ := (integral_joint_comp u u _ _ _).trans (g.integral_joint (b := ()) r () fun p => (p.1 + ε) * (p.2 + ε))
  have l : u.shift ε ≤ z.shift (ε + ε) := (comp_mono _ lu').trans (shift_shift ..).le
  grw [← (hu.shift e0.le).pair_mono (hu.shift e0.le) (hz.shift (by positivity)) (hz.shift (by positivity)) l l, g.toChain.grades.pair_le (times y z) w]
  rw [e, ← g.toChain.grades.norm_sq w, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have le : W i ≤ W (i + 1) := g.mono i.le_succ
  have piece : pair (y.map (induce (W i) (W (i + 1)))) (w.map (induce ..)) ≤ pair (E.map (induce (W i) (W (i + 1)))) (w.map (induce ..)) := by
    refine (integrates_pair ..).le (integrates_pair ..) fun t => ?_
    simp only [meanOn_induce le, mean_induce le, meanOn_off oy (g.mem _), meanOn_off oe (g.mem _), h.mean_eq]
    gcongr ?_ - _ - _
    exact h.le (C.sup (C.inf (m t) (off (g.mem _))) (C.inf (off (g.mem _)) (off (g.mem _))))
  have a0 : 0 < |c i ()| + ε := by positivity
  have up := ((hy.times hz).map _).pair_mono (hw.map _) ((hy.smul _).map _) (hw.map (induce (W i) (W (i + 1))))
    (Times.induce_le hy hz oy oz (g.mem _) a0 ((inf_le_inf_right _ (lu _)).trans (g.inf_le (b := ()) (by grind)))) le_rfl
  have sq := (sq_nonneg _).trans_eq (d2_sq ((|c i ()| + ε) • E.map (induce (W i) (W (i + 1)))) (w.map (induce ..)))
  rw [Flag.map_smul, pair_smul_left _ _ a0.le] at up
  rw [← pair_self, pair_smul_left _ _ a0.le, pair_smul_left _ _ a0.le, pair_smul_right _ _ a0.le, Times.pair_induce oe oe (g.mem _) (g.mem _) le,
    pair_self] at sq
  have : (rk (W (i + 1)) - rk (W i)) * (|c i ()| + ε) ^ 2 = (rk (W (i + 1)) - rk (W i)) * (c i () + ε) ^ 2 := by
    by_cases q : W i = W (i + 1); exacts [by simp [q], by rw [abs_of_nonneg (g.mem_of_lawSupportedIn (b := ()) hu.choose_spec q).1]]
  linear_combination 2 * up + sq + 2 * mul_le_mul_of_nonneg_left piece a0.le + ‖E‖ ^ 2 * this

theorem isShadow_times (cl : C.Closed) : IsShadow (C ·) (times y z).meanOn (times E z) := by
  obtain ⟨w, s⟩ := (supermodular_meanOn (hy.times hz).choose_spec).exists_shadow (isLat_class C) (cl _)
  have he := isWeight_shadow h hy
  have l := s.pair_le (times_in he hz (isLat_class C) (cl _) h.mem fun t => off (oz t))
  have e := pair_times he he hz hz oe oe oz oz
  rw [pair_times hy he hz hz oy oe oz oz, h.pair_self] at l; rw [pair_self, pair_self E] at e
  rwa [← eq_of_le_pair (y := w) (z := times E z) (by linarith [s.pair_self, pair_times_le off h hy hz oy oe oz (isWeight_shadow s (hy.times hz)) s.mem])]

end

theorem isShadow_follows (h : IsShadow (old k ·) y.meanOn E) (hy : IsWeight y) (c : S.Countable) (o : ∀ t, On S (y t)) :
    IsShadow (Follows k S ·) y.meanOn E ∧ ∀ t, On S (E t) := by
  obtain ⟨w, s⟩ := (supermodular_meanOn hy.choose_spec).exists_shadow (isLat_class (Follows k S)) (follows_closed _)
  have ow t : On S (w t) := (on_iff c).2 fun g f => DFunLike.congr_fun ((s.map (Map.isEmb_ofEmb (perm g)) (fun Y =>
    ⟨fun m => ⟨_, Site.image_of_fix (g := g⁻¹) (fun s m => g.symm_apply_eq.2 (f s m).symm) ▸ follows_perm m g⁻¹, perm_perm_inv g Y⟩,
      fun ⟨X, m, e⟩ => e ▸ Site.image_of_fix f ▸ follows_perm m g⟩) (Shadow.meanOn_perm o f)).unique s) t
  rw [h.unique (s.restrict (fun _ m => baseConstantPart_iff.1 m S c) fun t => baseConstant_of_on_of_follows c (ow t) (s.mem t))]; exact ⟨s, ow⟩

theorem isShadow_baseConstants_times {T : Set Site} (h : IsShadow (old k ·) y.meanOn E) (h' : IsShadow (old k ·) z.meanOn F) (hy : IsWeight y) (hz : IsWeight z)
    (c : S.Countable) (c' : T.Countable) (d : Disjoint S T) (oy : ∀ t, On S (y t)) (oz : ∀ t, On T (z t)) :
    IsShadow (old k ·) (times y z).meanOn (times E F) := by
  obtain ⟨w, s⟩ := (supermodular_meanOn (hy.times hz).choose_spec).exists_shadow (isLat_class (old k).toClass) ((old k).closed _)
  obtain ⟨a, oe⟩ := isShadow_follows h hy c oy; obtain ⟨b, of⟩ := isShadow_follows h' hz c' oz
  have he := isWeight_shadow h hy; have hf := isWeight_shadow h' hz
  have oz' t := On.compl (oz t) d; have of' t := On.compl (of t) d
  replace a := isShadow_times (fun _ _ _ => follows_of_on) a hy hz oy oe oz' follows_closed
  replace b := isShadow_times (fun _ _ _ => follows_of_on) b hz he oz of (fun t => On.compl (oe t) d.symm) follows_closed
  rw [times_comm hz he, times_comm hf he] at b
  rwa [s.eq_of_pair (times_in he hf (isLat_class _) ((old k).closed _) h.mem h'.mem)
    (fun _ m => (a.pair_le fun t => baseConstantPart_iff.1 (m t) S c).trans (b.pair_le fun t => baseConstantPart_iff.1 (m t) T c'))
    (by rw [pair_times hy he hz hf oy oe oz' of', pair_times he he hf hf oe oe of' of', h.pair_self, h'.pair_self, pair_self, pair_self])]

theorem isShadow_statePower (P : Spins) (h : IsShadow (old k ·) ρ.meanOn E) (s : IsState (P.sites {0}) ρ) :
    ∀ d, IsShadow (old k ·) (P.statePower ρ d).meanOn (P.statePower E d)
  | 0 => ⟨(isLat_class _).const 1, fun _ => le_rfl, fun _ => rfl, (meanOn_top _).symm⟩
  | d + 1 => isShadow_baseConstants_times (isShadow_statePower P h s d) (h.map (Map.isEmb_ofEmb (P.copy d))
      (fun Y => ⟨fun m => ⟨_, (old k).perm_mem _ m, perm_perm_inv _ Y⟩, fun ⟨_, m, e⟩ => e ▸ (old k).perm_mem _ m⟩) ((Map.isEmb_ofEmb _).meanOn ρ))
      (P.isWeight_statePower s.bounded d) (IsWeight.map s.bounded _) (P.countable_sites _) (P.countable_sites _) (P.disjoint_sites (by simp))
      (P.on_statePower s.bounded s.on d) fun t => P.on_copy (s.on t) d

theorem exists_state (rich : Rich K) (j : SitedFieldEmbedding K L) {P : Spins} (s : IsState (P.sites {0}) ρ) :
    ∃ (E : Extension K) (σ : SitedFieldEmbedding E.Ω L) (ρ' : RankOneConstantFlag E.Ω), σ.comp E.j = j ∧ HasNoNewConstants E.j ∧ IsState (P.sites {0}) ρ' ∧
      (∀ a b, ρ.LawSupportedIn (Icc a b) → ρ'.LawSupportedIn (Icc a b)) ∧ entropy ρ ≤ entropy ρ' ∧
      (∀ d C, pair (P.statePower ρ d) (img j.toEmb C) ≤ pair (P.statePower ρ' d) (img E.j.toEmb C)) := by
  obtain ⟨E, σ, rfl, r, same⟩ := exists_extension_hasNoNewConstants rich j
  obtain ⟨b, k⟩ := s.bounded
  have h := isShadow_shadowOver σ k
  have e := Map.isEmb_ofEmb (ι := Unit) σ.toEmb
  rw [r] at h
  refine ⟨E, σ, shadowOver σ ρ, rfl, same, ⟨shadowOver_on σ k s.on, ⟨b, lawSupportedIn_shadowOver σ k⟩, (mean_shadowOver σ k).trans s.mean⟩,
    fun _ _ => lawSupportedIn_shadowOver σ, by simpa only [entropy, e.law] using entropy_le h k s.mean, fun d C => ?_⟩
  refine ((isShadow_statePower P h s d).pair_le fun t => le_baseConstantPart ((σ.comp E.j).range_self (C t))).trans ?_
  rw [← P.img_statePower ⟨b, lawSupportedIn_shadowOver σ k⟩]; exact (e.pair _ (img E.j.toEmb C)).le

theorem exists_exact (rich : Rich K) {j : SitedFieldEmbedding K L} (f : FlatExt j) {P : Spins} {Θ} (h : ∀ X : K.Sub Unit, turn Θ X = P.copy 1 X) :
    ∃ (E : Extension K) (σ : SitedFieldEmbedding E.Ω L), σ.comp E.j = j ∧ E.IsFlat ∧ ∀ X : L.Sub Unit, On (P.sites {0}) X → σ.range X := by
  obtain ⟨E, σ, e, r, same⟩ := exists_extension_hasNoNewConstants rich j
  refine ⟨E, σ, e, ⟨.of_comp σ (e ▸ f), same⟩, fun X o => r ▸ baseConstant_of_on_of_follows (P.countable_sites _) o ?_⟩
  have := follows_turn (S := P.sites {0}) (j.range_self Θ) (P.on_compl (P.on_copy o 1))
  simpa [f.turn_eq (P.countable_sites univ) (P.move_fix_compl (by simp)) h, P.move_move] using this

end GaussianFoundations.Nullstellensatz.Constants
