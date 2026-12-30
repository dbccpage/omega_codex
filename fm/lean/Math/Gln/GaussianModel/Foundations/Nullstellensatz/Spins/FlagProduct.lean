import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.MeanField

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open GaussianFoundations.Flag MeasureTheory Set Filter Topology

variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β] {y z y' z' w : Flag α} {a b c s t : ℝ}

def IsWeight (y : Flag α) : Prop := ∃ b, y.LawSupportedIn (Icc 0 b)

namespace IsWeight

theorem exists_pos (h : IsWeight y) : ∃ b > 0, y.LawSupportedIn (Icc 0 b) :=
  let ⟨b, h⟩ := h; ⟨max b 1, by positivity, h.mono (Icc_subset_Icc_right (le_max_left ..))⟩

theorem eq_top (h : IsWeight y) (l : t ≤ 0) : y t = ⊤ := top_unique ((lawSupportedIn_Icc_iff.1 h.choose_spec).1 ▸ y.antitone l)

theorem map (h : IsWeight y) (f : Map α β) : IsWeight (y.map f) := h.imp fun _ h => h.map f

theorem ind (X : α) : IsWeight (ind X) := ⟨1, lawSupportedIn_Icc_iff.2 (by simp only [ind_apply]; grind)⟩

theorem const (h : 0 ≤ c) : IsWeight (const c : Flag α) := ⟨c, lawSupportedIn_Icc_iff.2 (by simp only [const_apply]; grind)⟩

theorem ae (h : IsWeight y) : ∀ᵐ x ∂y.law, 0 ≤ x := Eventually.mono h.choose_spec fun _ h => h.1

end IsWeight

namespace Times

theorem joint_stairs (y z : Flag α) {f g : ℚ → ℝ} (hf : Monotone f) (hg : Antitone g) (A : Finset ℚ) :
    (joint y z).real {p | ∃ a ∈ A, f a ≤ p.1 ∧ g a ≤ p.2} = rk (A.sup fun a => y (f a) ⊓ z (g a)) := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert a A lt ih =>
  obtain rfl | n := A.eq_empty_or_nonempty
  · simp only [insert_empty_eq, Finset.mem_singleton, exists_eq_left, joint_and, Finset.sup_singleton]
  obtain ⟨m, hm, le⟩ := A.exists_max_image (fun x => x) n
  have l := (lt m hm).le
  have h := measureReal_union_add_inter' (μ := joint y z) (s := {p | f a ≤ p.1 ∧ g a ≤ p.2}) (t := {p | ∃ a ∈ A, f a ≤ p.1 ∧ g a ≤ p.2}) (by measurability)
  have e : {p : ℝ × ℝ | f a ≤ p.1 ∧ g a ≤ p.2} ∩ {p | ∃ a ∈ A, f a ≤ p.1 ∧ g a ≤ p.2} = {p : ℝ × ℝ | f a ≤ p.1 ∧ g m ≤ p.2} := Set.ext fun p =>
    ⟨fun ⟨h, b, hb, h'⟩ => ⟨h.1, (hg (le b hb)).trans h'.2⟩, fun h => ⟨⟨h.1, (hg l).trans h.2⟩, m, hm, (hf l).trans h.1, h.2⟩⟩
  have e' : y (f a) ⊓ z (g a) ⊓ (A.sup fun a => y (f a) ⊓ z (g a)) = y (f a) ⊓ z (g m) :=
    le_antisymm (inf_le_inf inf_le_left (Finset.sup_le fun b hb => inf_le_of_right_le (z.antitone (hg (le b hb)))))
      (le_inf (inf_le_inf_left _ (z.antitone (hg l))) (Finset.le_sup_of_le hm (inf_le_inf_right _ (y.antitone (hf l)))))
  rw [e, ih, joint_and, joint_and, ← e'] at h
  simp only [Finset.exists_mem_insert, ofPred_or, Finset.sup_insert]
  linarith [rk_sup_add_inf (y (f a) ⊓ z (g a)) (A.sup fun a => y (f a) ⊓ z (g a))]

theorem exists_rat (s0 : 0 < s) (a0 : 0 ≤ a) (h : s < a * b) : ∃ q : ℚ, Real.exp q ≤ a ∧ s / Real.exp q ≤ b := by
  have b0 : 0 < b := pos_of_mul_pos_right (s0.trans h) a0
  have l : s / b < a := (div_lt_iff₀ b0).2 h
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (Real.log_lt_log (div_pos s0 b0) l)
  rw [Real.log_lt_iff_lt_exp (div_pos s0 b0)] at h₁
  exact ⟨q, ((Real.lt_log_iff_exp_lt ((div_pos s0 b0).trans l)).1 h₂).le, (div_le_comm₀ b0 (Real.exp_pos _)).1 h₁.le⟩

variable [CompleteSpace α]

def steps (y z : Flag α) (s : ℝ) : α := if s ≤ 0 then ⊤ else lub fun q : ℚ => y (Real.exp q) ⊓ z (s / Real.exp q)

theorem tame (hy : IsWeight y) (hz : IsWeight z) : Tame (steps y z) := by
  obtain ⟨a, a0, hy⟩ := hy.exists_pos; obtain ⟨b, b0, hz⟩ := hz.exists_pos
  refine .of_bounded (a := 0) (b := a * b + 1) (fun s t l => ?_) (ite_eq_left le_rfl) ((ite_eq_right (not_le.2 (by positivity))).trans (bot_unique (lub_le fun q => ?_)))
  · unfold steps; split_ifs
    exacts [le_rfl, by linarith, le_top, lub_le fun q => le_trans (by gcongr) (le_lub _ q)]
  obtain l | l := lt_or_ge a (Real.exp q)
  · simp [(lawSupportedIn_Icc_iff.1 hy).2 _ l]
  · simp [(lawSupportedIn_Icc_iff.1 hz).2 ((a * b + 1) / Real.exp q) ((lt_div_iff₀ (Real.exp_pos _)).2 (by nlinarith))]

theorem isLeast_reg (hy : IsWeight y) (hz : IsWeight z) :
    IsLeast {w : Flag α | ∀ a ≥ 0, ∀ b ≥ 0, y a ⊓ z b ≤ w (a * b)} (reg _ (tame hy hz)) := by
  refine ⟨fun a a0 b _ => ge_of_tendsto (tendsto_reg _ _) (eventually_nhdsWithin_of_forall fun s l => ?_), fun w h => le_of_lt_steps fun s t l => (reg_le _ l).trans ?_⟩
  all_goals unfold steps; split_ifs with s0
  · exact le_top
  · obtain ⟨q, _, _⟩ := exists_rat (not_le.1 s0) a0 l; exact le_trans (by gcongr) (le_lub _ q)
  · exact le_trans (by simpa [hy.eq_top, hz.eq_top] using h 0 le_rfl 0 le_rfl) (w.antitone s0)
  · exact lub_le fun q => (h _ (Real.exp_pos _).le _ (div_nonneg (not_le.1 s0).le (Real.exp_pos _).le)).trans (w.antitone (by field_simp; rfl))

end Times

variable [CompleteSpace α] [CompleteSpace β] (hy : IsWeight y) (hz : IsWeight z)
include hy hz

theorem isLeast_times : IsLeast {w : Flag α | ∀ a ≥ 0, ∀ b ≥ 0, y a ⊓ z b ≤ w (a * b)} (times y z) :=
  Classical.epsilon_spec ⟨_, Times.isLeast_reg hy hz⟩

theorem Times.tendsto (t) : Tendsto (steps y z) (𝓝[<] t) (𝓝 (times y z t)) := by
  rw [(isLeast_times hy hz).unique (isLeast_reg hy hz)]; exact tendsto_reg ..

theorem inf_le_times (a0 : 0 ≤ a) (b0 : 0 ≤ b) (l : c ≤ a * b) : y a ⊓ z b ≤ times y z c :=
  ((isLeast_times hy hz).1 a a0 b b0).trans (Flag.antitone _ l)

theorem times_le (h : ∀ a ≥ 0, ∀ b ≥ 0, y a ⊓ z b ≤ w (a * b)) : times y z ≤ w := (isLeast_times hy hz).2 h

theorem times_induction {p : α → Prop} (closed : IsClosed {X | p X}) (bot : p ⊥) (sup : ∀ X Y, p X → p Y → p (X ⊔ Y)) (t0 : 0 < t) (l : s < t)
    (h : ∀ a > 0, ∀ b > 0, s ≤ a * b → p (y a ⊓ z b)) : p (times y z t) := by
  refine closed.mem_of_tendsto (Times.tendsto hy hz t) ?_
  filter_upwards [Ioo_mem_nhdsLT t0, Ioo_mem_nhdsLT l] with r r0 l
  rw [Times.steps, ite_eq_right r0.1.not_ge]
  exact closed.mem_of_tendsto (tendsto_lub _) (.of_forall fun A => Finset.sup_induction (p := p) bot (fun X x Y => sup X Y x) fun q _ =>
    h _ (Real.exp_pos _) _ (div_pos r0.1 (Real.exp_pos _)) (by field_simp; exact l.1.le))

theorem rk_times (t) : rk (times y z t) = (joint y z).real {p | t ≤ p.1 * p.2} := by
  have pos := (ae_fst y z hy.ae).and (ae_snd y z hz.ae)
  obtain t0 | t0 := le_or_gt t 0
  · rw [show times y z t = ⊤ by simpa [hy.eq_top, hz.eq_top] using inf_le_times hy hz le_rfl le_rfl (c := t) (by simpa), ← joint_univ y z]
    exact measureReal_congr (pos.mono fun p h => propext (iff_of_true trivial (t0.trans (mul_nonneg h.1 h.2))))
  have e s (s0 : 0 < s) : (joint y z).real {p | ∃ q : ℚ, Real.exp q ≤ p.1 ∧ s / Real.exp q ≤ p.2} = rk (Times.steps y z s) := by
    rw [Times.steps, ite_eq_right s0.not_ge]
    refine tendsto_nhds_unique (Tendsto.congr (Times.joint_stairs y z (fun _ _ _ => by gcongr) fun _ _ _ => by gcongr) ?_)
      (tendsto_rk (tendsto_lub fun q : ℚ => y (Real.exp q) ⊓ z (s / Real.exp q)))
    refine tendsto_real _ (fun _ => by measurability) fun p => ?_
    by_cases h : ∃ q : ℚ, Real.exp q ≤ p.1 ∧ s / Real.exp q ≤ p.2
    · exact (eventually_mem_finset h.choose).mono fun A m => iff_of_true ⟨_, m, h.choose_spec⟩ h
    · exact .of_forall fun A => iff_of_false (fun ⟨q, _, k⟩ => h ⟨q, k⟩) h
  trans (joint y z).real {p | 0 ≤ p.1 ∧ t ≤ p.1 * p.2}
  swap; · exact measureReal_congr (pos.mono fun p h => propext (and_iff_right h.1))
  refine tendsto_nhds_unique (tendsto_rk (Times.tendsto hy hz t))
    (.congr' (mem_of_superset (Ioo_mem_nhdsLT t0) fun s h => e s h.1) (tendsto_real _ (fun _ => by measurability) fun p => ?_))
  by_cases h : 0 ≤ p.1 ∧ t ≤ p.1 * p.2
  · filter_upwards [Ioo_mem_nhdsLT t0] with s l using iff_of_true (Times.exists_rat l.1 h.1 (l.2.trans_le h.2)) h
  obtain p0 | p0 := lt_or_ge p.1 0
  · exact .of_forall fun s => iff_of_false (fun ⟨q, k, _⟩ => by linarith [Real.exp_pos q]) h
  filter_upwards [Ioo_mem_nhdsLT t0, Ioo_mem_nhdsLT (not_le.1 (not_and.1 h p0))] with s s0 l
  refine iff_of_false (fun ⟨q, k, k'⟩ => l.1.not_ge ?_) h
  exact le_trans (by field_simp; rfl) (mul_le_mul k k' (div_pos s0.1 (Real.exp_pos _)).le p0)

theorem law_times : (times y z).law = (joint y z).map fun p => p.1 * p.2 :=
  law_eq _ fun t => by rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, rk_times hy hz]; rfl

theorem integral_times (f : ℝ → ℝ) (m : Measurable f := by fun_prop) : ∫ x, f x ∂(times y z).law = ∫ p, f (p.1 * p.2) ∂joint y z := by
  rw [law_times hy hz, integral_map (by fun_prop) m.aestronglyMeasurable]

theorem mean_times : (times y z).mean = pair y z := integral_times hy hz _

omit hy hz in
theorem lawSupportedIn_times {a' b'} (hy : y.LawSupportedIn (Icc a b)) (hz : z.LawSupportedIn (Icc a' b')) (a0 : 0 ≤ a) (a0' : 0 ≤ a') :
    (times y z).LawSupportedIn (Icc (a * a') (b * b')) := by
  rw [LawSupportedIn, law_times ⟨_, hy.mono (Icc_subset_Icc_left a0)⟩ ⟨_, hz.mono (Icc_subset_Icc_left a0')⟩]
  refine (ae_map_iff (by fun_prop) measurableSet_Icc).2 ?_
  filter_upwards [ae_fst y z hy, ae_snd y z hz] with p h k
  exact ⟨mul_le_mul h.1 k.1 a0' (a0.trans h.1), mul_le_mul h.2 k.2 (a0'.trans k.1) (a0.trans (h.1.trans h.2))⟩

theorem IsWeight.times : IsWeight (times y z) := ⟨_, mul_zero (0 : ℝ) ▸ lawSupportedIn_times hy.choose_spec hz.choose_spec le_rfl le_rfl⟩

theorem times_eq (h : ∀ a ≥ 0, ∀ b ≥ 0, y a ⊓ z b ≤ w (a * b)) (m : w.mean ≤ pair y z) : times y z = w :=
  eq_of_le_of_mean_le (times_le hy hz h) (by rwa [mean_times hy hz])

theorem times_comm : times y z = times z y :=
  times_eq hy hz (fun a a0 b b0 => inf_comm (y a) _ ▸ inf_le_times hz hy b0 a0 (mul_comm ..).le) (by rw [mean_times hz hy, Flag.pair_comm])

theorem times_mono (hy' : IsWeight y') (hz' : IsWeight z') (l : y ≤ y') (l' : z ≤ z') : times y z ≤ times y' z' :=
  times_le hy hz fun a a0 b b0 => (inf_le_inf (l a) (l' b)).trans (inf_le_times hy' hz' a0 b0 le_rfl)

theorem times_le_sup (a0 : 0 ≤ a) (b0 : 0 ≤ b) (l : a * b < t) : times y z t ≤ y a ⊔ z b := by
  obtain ⟨s, l₁, l₂⟩ := exists_between l
  refine times_induction hy hz (p := (· ≤ _)) isClosed_Iic bot_le (fun _ _ => sup_le) ((mul_nonneg a0 b0).trans_lt l) l₂ fun a' _ b' _ h => ?_
  obtain k | k : a ≤ a' ∨ b ≤ b' := by by_contra! k; nlinarith
  exacts [le_sup_of_le_left (inf_le_of_left_le (y.antitone k)), le_sup_of_le_right (inf_le_of_right_le (z.antitone k))]

theorem times_in {p : α → Prop} (h : IsLat p) (c : IsClosed {X | p X}) (m : y.In p) (m' : z.In p) : (times y z).In p := fun t =>
  (le_or_gt t 0).elim (fun l => (hy.times hz).eq_top l ▸ h.top) fun l =>
    times_induction hy hz c h.bot (fun _ _ => h.sup) l l fun a _ b _ _ => h.inf (m a) (m' b)

theorem times_map_le {f : Map α β} (e : ∀ s t, f (y s ⊓ z t) = f (y s) ⊓ f (z t)) : times (y.map f) (z.map f) ≤ (times y z).map f :=
  times_le (hy.map f) (hz.map f) fun a a0 b b0 => (e a b).ge.trans (f.mono (inf_le_times hy hz a0 b0 le_rfl))

theorem map_times_of_isSpec {f : Map α β} (h : f.IsSpec) (e : ∀ s t, f (y s ⊓ z t) = f (y s) ⊓ f (z t)) :
    (times y z).map f = times (y.map f) (z.map f) :=
  (eq_of_le_of_mean_le (times_map_le hy hz e) (by rw [h.mean, mean_times hy hz, mean_times (hy.map f) (hz.map f), h.pair_eq e])).symm

theorem map_times {f : Map α β} (h : f.IsEmb) : (times y z).map f = times (y.map f) (z.map f) :=
  map_times_of_isSpec hy hz h.toIsSpec fun _ _ => h.inf ..

omit hz

theorem times_const (c0 : 0 < c) : times y (const c) = c • y := by
  refine times_eq hy (.const c0.le) (fun a a0 b _ => ?_) (by simp [mean_smul _ c0.le])
  rw [const_apply, Flag.smul_apply _ c0]; split_ifs with l
  exacts [inf_le_of_left_le (y.antitone ((div_le_iff₀ c0).2 (by gcongr))), by simp]

theorem times_one : times y (const 1) = y := by simpa using times_const hy one_pos

theorem one_times : times (const 1) y = y := by rw [times_comm (.const zero_le_one) hy, times_one hy]

theorem times_ind_apply (X : α) (t0 : 0 < t) : times y (ind X) t = y t ⊓ X := by
  refine le_antisymm (ge_of_tendsto ((y.tendsto_lt t).inf_nhds tendsto_const_nhds) (eventually_nhdsWithin_of_forall fun s l => ?_))
    (by simpa [ind_apply, zero_lt_one.not_ge] using inf_le_times hy (.ind X) t0.le zero_le_one le_rfl)
  refine times_induction hy (.ind X) (p := (· ≤ _)) isClosed_Iic bot_le (fun _ _ => sup_le) t0 l fun a _ b b0 h => ?_
  rw [ind_apply, ite_eq_right b0.not_ge]; split_ifs
  exacts [inf_le_inf_right _ (y.antitone (by nlinarith)), by simp]

end GaussianFoundations.Nullstellensatz
