import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.Modules
import Gln.GaussianModel.Foundations.Nullstellensatz.Spectral.Main

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Spectrum
open Set Filter Topology Galois MeasureTheory GaussianFoundations.Flag
variable {L : Lin} [Sited L] {c c' d : Multiset (Subquot L Unit)} {e e' : Subquot L Unit → ℝ}

def Finer : Multiset (Subquot L Unit) → Multiset (Subquot L Unit) → Prop := Relation.ReflTransGen (OneCut fun _ => True)

abbrev total (e : Subquot L Unit → ℝ) (c : Multiset (Subquot L Unit)) : ℝ := (c.map e).sum

def Falls (e : Subquot L Unit → ℝ) : Prop := ∀ (S : Subquot L Unit) Z h k, e ⟨S.bot, Z, h⟩ + e ⟨Z, S.top, k⟩ ≤ e S

section
omit [Sited L]

theorem Finer.add {d'} (h : Finer c c') (k : Finer d d') : Finer (c + d) (c' + d') := by
  have r {c c' : Multiset (Subquot L Unit)} (h : Finer c c') (d) : Finer (c + d) (c' + d) := by
    induction h with
    | refl => exact .refl
    | tail _ k ih => obtain ⟨S, c, h, k⟩ := k; simp only [Multiset.cons_add] at ih ⊢; exact ih.tail (.mk S _ h k trivial)
  exact (r h d).trans (by rw [add_comm, add_comm c']; exact r k c')

theorem Finer.total_le (h : Finer c c') (f : Falls e) : total e c' ≤ total e c := by
  induction h with
  | refl => rfl
  | tail _ k ih => obtain ⟨S, c, h, k⟩ := k; simp only [total, Multiset.map_cons, Multiset.sum_cons] at ih ⊢; linarith [f S _ h k]

theorem Finer.total_eq (h : Finer c c') (f : ∀ (S : Subquot L Unit) Z h k, e ⟨S.bot, Z, h⟩ + e ⟨Z, S.top, k⟩ = e S) : total e c' = total e c :=
  (h.total_le fun S Z h k => (f S Z h k).le).antisymm (by simpa [total] using h.total_le (e := (-e ·)) fun S Z h k => by linarith [f S Z h k])

def fine : Filter (Multiset (Subquot L Unit)) where
  sets := {s | ∀ c, ∃ c', Finer c c' ∧ ∀ c'', Finer c' c'' → c'' ∈ s}
  univ_sets c := ⟨c, .refl, by simp⟩
  sets_of_superset h l c := (h c).imp fun _ k => ⟨k.1, fun d f => l (k.2 d f)⟩
  inter_sets h k c := let ⟨c', f, a⟩ := h c; let ⟨d, g, b⟩ := k c'; ⟨d, f.trans g, fun e m => ⟨a e (g.trans m), b e m⟩⟩

theorem Falls.eventually (f : Falls e) (h : ∀ S, ∃ c, Finer {S} c ∧ total e c ≤ 0) : ∀ᶠ c in fine, total e c ≤ 0 := fun c => by
  suffices ∃ d, Finer c d ∧ total e d ≤ 0 from this.imp fun _ k => ⟨k.1, fun _ g => (g.total_le f).trans k.2⟩
  induction c using Multiset.induction with
  | empty => exact ⟨0, .refl, by simp [total]⟩
  | cons S c ih => obtain ⟨a, f, l⟩ := h S; obtain ⟨b, g, k⟩ := ih; exact ⟨_, f.add g, by simpa [total] using add_nonpos l k⟩

end

def Small (e : Subquot L Unit → ℝ) : Prop := ∀ ε > 0, ∀ᶠ c in fine, total e c ≤ ε * total Subquot.size c

theorem Small.add (h : Small e) (k : Small e') : Small fun S => e S + e' S := fun ε p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p)] with c a b; rw [total, Multiset.sum_map_add]; linarith

theorem Small.of_le (h : ∀ ε > 0, ∃ e', Small e' ∧ ∀ S, e S ≤ e' S + ε * S.size) : Small e := fun ε p => by
  obtain ⟨e', s, l⟩ := h _ (half_pos p)
  refine (s _ (half_pos p)).mono fun c k => (Multiset.sum_map_le_sum_map _ _ fun S _ => l S).trans ?_
  rw [Multiset.sum_map_add, Multiset.sum_map_mul_left]; linarith

theorem Small.mono (h : Small e') (l : ∀ S, e S ≤ e' S) : Small e :=
  .of_le fun _ p => ⟨e', h, fun S => le_add_of_le_of_nonneg (l S) (mul_pos p S.size_pos).le⟩

theorem Small.sum {J : Type*} {e : J → Subquot L Unit → ℝ} (h : ∀ j, Small (e j)) (s : Multiset J) : Small fun S => (s.map (e · S)).sum := by
  induction s using Multiset.induction with
  | empty =>
    refine fun ε p => .of_forall fun c => ?_
    simpa [total] using mul_nonneg p.le (Multiset.sum_nonneg (Multiset.forall_mem_map_iff.2 fun (S : Subquot L Unit) (_ : S ∈ c) => S.size_pos.le))
  | cons j s ih => simpa using (h j).add ih

theorem small_gap {G d} (cut : Cuts G) (h : IsMean G d) : Small fun S : Subquot L Unit => G S.bot S.top - (d S.top - d S.bot) := fun ε p => by
  let e (S : Subquot L Unit) := G S.bot S.top - (d S.top - d S.bot) - ε * S.size
  refine (Falls.eventually (e := e) (fun S Z h k => by simp only [e, Subquot.size]; linarith [cut.add h.le k.le]) fun S => ?_).mono fun c l => by
    rwa [total, Multiset.sum_map_sub, Multiset.sum_map_mul_left, sub_nonpos] at l
  classical
  let t (S : Subquot L Unit) := total e '' {c | Finer {S} c}
  have ne S : (t S).Nonempty := ⟨_, _, .refl, rfl⟩
  have bd S : BddBelow (t S) := ⟨total (-ε * ·.size) {S}, forall_mem_image.2 fun c f =>
    (Finer.total_eq f (by intros; simp only [Subquot.size]; ring)).ge.trans (Multiset.sum_map_le_sum_map _ _ fun S _ => by linarith [h.le S.lt.le])⟩
  have := h.greatest (fun X Y => (if l : X < Y then sInf (t ⟨X, Y, l⟩) else 0) + ε * (rk Y - rk X) + (d Y - d X)) (fun X Y Z l k => ?_) (fun X Y l => ?_) S.lt.le
  · obtain ⟨_, ⟨c, f, rfl⟩, l⟩ := exists_lt_of_csInf_lt (ne S) (b := 0) (by rw [dite_eq_left S.lt] at this; linarith [show 0 < ε * (rk S.top - rk S.bot) from mul_pos p S.size_pos])
    exact ⟨c, f, l.le⟩
  · obtain rfl | l := l.eq_or_lt; · simp
    obtain rfl | k := k.eq_or_lt; · simp
    have : sInf (t ⟨X, Z, l.trans k⟩) ≤ sInf (t ⟨X, Y, l⟩) + sInf (t ⟨Y, Z, k⟩) := by
      rw [← csInf_add (ne _) (bd _) (ne _) (bd _)]
      refine csInf_le_csInf (bd _) ((ne _).add (ne _)) ?_
      rintro _ ⟨_, ⟨a, f, rfl⟩, _, ⟨b, g, rfl⟩, rfl⟩
      exact ⟨a + b, .head (.mk ⟨X, Z, l.trans k⟩ 0 l k trivial) (Finer.add f g), by simp [total]⟩
    simp only [l, k, l.trans k, dite_true]; linarith
  split_ifs with k
  · have := csInf_le (bd ⟨X, Y, k⟩) ⟨_, .refl, rfl⟩; simp only [total, Multiset.map_singleton, Multiset.sum_singleton, e, Subquot.size] at this; linarith
  · obtain rfl := l.eq_of_not_lt k; simpa using cut.nonneg l

variable [Complete L] {W : Set (Stone L)} (S : Subquot L Unit)

theorem exists_law : ∃ ν : Measure (Stone L), ∀ W, MeasurableSet W → ν W = .ofReal (rk (S.top ⊓ stone L W) - rk (S.bot ⊓ stone L W)) := by
  have p W : 0 ≤ rk (S.top ⊓ stone L W) - rk (S.bot ⊓ stone L W) := sub_nonneg.2 (rk_mono (inf_le_inf_right _ S.lt.le))
  refine ⟨.ofMeasurable (fun W _ => .ofReal (rk (S.top ⊓ stone L W) - rk (S.bot ⊓ stone L W))) (by simp) fun W m d => ?_, Measure.ofMeasurable_apply⟩
  have k n : MeasurableSet (⋃ k < n, W k) := .iUnion fun _ => .iUnion fun _ => m _
  have s X : HasSum (fun n => rk (X ⊓ stone L (W n))) (rk (X ⊓ stone L (⋃ n, W n))) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (by simp) _).2 ((((show Continuous fun Z => rk (X ⊓ Z) by fun_prop).tendsto _).comp
      ((stone L).tendsto k (.iUnion m) fun x => ?_)).congr fun n => ?_)
    · by_cases h : ∃ n, x ∈ W n
      · obtain ⟨n, h⟩ := h; exact (eventually_gt_atTop n).mono fun _ l => by simp only [mem_iUnion]; grind
      · exact .of_forall fun _ => by simp only [mem_iUnion]; grind
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih, Function.comp_apply, ← (split_stone (m n)).symm.add, inf_assoc, inf_assoc, ← Label.inter _ (k _) (m n), ← Label.inter _ (k _) (m n).compl]
      have (a b) (h : a ≠ b) := disjoint_left.1 (d h)
      refine congrArg₂ _ ?_ ?_ <;> refine congrArg (fun W => rk (X ⊓ stone L W)) (Set.ext fun x => ?_) <;> simp only [mem_inter_iff, mem_iUnion, mem_compl_iff] <;> clear * - this <;> grind
  have := (s S.top).sub (s S.bot)
  exact (congrArg _ this.tsum_eq.symm).trans (ENNReal.ofReal_tsum_of_nonneg (fun _ => p _) this.summable)

def pieceLaw : Measure (Stone L) := (exists_law S).choose

instance : IsFiniteMeasure (pieceLaw S) := ⟨((exists_law S).choose_spec _ .univ).trans_lt ENNReal.ofReal_lt_top⟩

theorem pieceLaw_apply (m : MeasurableSet W) : (pieceLaw S).real W = rk (S.top ⊓ stone L W) - rk (S.bot ⊓ stone L W) :=
  (congrArg _ ((exists_law S).choose_spec W m)).trans (ENNReal.toReal_ofReal (sub_nonneg.2 (rk_mono (inf_le_inf_right _ S.lt.le))))

@[simp] theorem pieceLaw_univ : (pieceLaw S).real univ = S.size := by simp [pieceLaw_apply, Subquot.size]

theorem pieceLaw_add {Z} (h k) : pieceLaw ⟨S.bot, Z, h⟩ + pieceLaw ⟨Z, S.top, k⟩ = pieceLaw S :=
  Measure.ext fun W m => (measureReal_eq_measureReal_iff).1 (by rw [measureReal_add_apply]; simp [pieceLaw_apply, m])

theorem integrable_stone {f : Stone L → ℝ} (c : Continuous f := by fun_prop) (m : Measurable f := by fun_prop) : Integrable f (pieceLaw S) :=
  let ⟨b, h⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  .of_bound m.aestronglyMeasurable b (.of_forall fun x => h x trivial)

theorem eventually_pure (m : MeasurableSet W) : ∀ᶠ c in fine, ∀ S ∈ c, (∀ᵐ x ∂pieceLaw S, x ∉ W) ∨ ∀ᵐ x ∂pieceLaw S, x ∈ W := by
  let e (S : Subquot L Unit) := min ((pieceLaw S).real W) ((pieceLaw S).real Wᶜ)
  refine (Falls.eventually (e := e) (fun S Z h k => by simp only [e, pieceLaw_apply, m, m.compl]; grind) fun S => ?_).mono fun c l S h => ?_
  · have s := split_stone m
    have a : (S.bot ⊔ S.top ⊓ stone L W) ⊓ stone L W = S.top ⊓ stone L W := by simp [s.distrib, inf_le_of_left_le S.lt.le]
    have b : (S.bot ⊔ S.top ⊓ stone L W) ⊓ stone L Wᶜ = S.bot ⊓ stone L Wᶜ := by simp [s.symm.distrib, inf_assoc, s.isCompl.inf_eq_bot]
    obtain h | h := (le_sup_left : S.bot ≤ _ ⊔ S.top ⊓ stone L W).eq_or_lt
    · exact ⟨_, .refl, by rw [← h] at a; simp [total, e, pieceLaw_apply, m, a]⟩
    obtain k | k := (sup_le S.lt.le (inf_le_left (b := stone L W))).eq_or_lt
    · exact ⟨_, .refl, by rw [k] at b; simp [total, e, pieceLaw_apply, m, b]⟩
    exact ⟨_, .single (.mk S 0 h k trivial), add_nonpos (by simp [e, pieceLaw_apply, m, b]) (by simp [e, pieceLaw_apply, m, a])⟩
  have := (Multiset.single_le_sum (Multiset.forall_mem_map_iff.2 (by simp [e])) _ (Multiset.mem_map_of_mem e h)).trans l
  refine (min_le_iff.1 this).imp (fun h => ?_) fun h => ?_ <;> replace h := (measureReal_eq_zero_iff).1 (h.antisymm measureReal_nonneg)
  exacts [measure_eq_zero_iff_ae_notMem.1 h, h]

theorem IsLevelFunctionOf.continuous {θ} {y : Flag (L.Sub Unit)} (h : IsLevelFunctionOf θ y) : Continuous θ := by
  have o (Z : centre L) : IsOpen (basic Z) := isOpen_induced ((isOpen_discrete {true}).preimage (continuous_apply (A := fun _ => Bool) Z))
  have no {x : Stone L} {Z Z' t} (a : x ∈ basic Z) (b : x ∈ basic Z') (l : Z.1 ≤ y t) (d : Disjoint Z'.1 (y t)) : False := by
    simpa [show Z' ⊓ Z = ⊥ from Subtype.ext (d.mono_right l).eq_bot] using basic_inf.ge ⟨b, a⟩
  refine continuous_iff_continuousAt.2 fun x => (nhds_basis_Icc_pos _).tendsto_right_iff.2 fun ε p => ?_
  obtain ⟨Z, m, l, d⟩ := h.near x (sub_lt_self _ p) (lt_add_of_pos_right _ p)
  refine eventually_of_mem ((o Z).mem_nhds m) fun z m => ⟨le_of_not_gt fun k => ?_, le_of_not_gt fun k => ?_⟩
  · obtain ⟨_, m', -, d⟩ := h.near z (sub_one_lt _) k; exact no m m' l d
  · obtain ⟨_, m', l, -⟩ := h.near z k (lt_add_one _); exact no m' m l d

theorem IsLevelFunctionOf.integral {θ} {y : Flag (L.Sub Unit)} (h : IsLevelFunctionOf θ y) : ∫ x, θ x ∂pieceLaw S = y.meanOn S.top - y.meanOn S.bot := by
  have : (y.map (induce S.bot S.top)).law = (pieceLaw S).map θ := Measure.ext_of_Ici _ _ fun t => (measureReal_eq_measureReal_iff).1 (by
    rw [law_Ici, map_measureReal_apply h.1 measurableSet_Ici, pieceLaw_apply S (h.1 measurableSet_Ici), h.event, Flag.map_apply, rk_induce S.lt.le]
    simp only [inf_comm])
  rw [← mean_induce S.lt.le, mean, this, integral_map h.1.aemeasurable (by fun_prop)]

theorem small_theta {a b : L.Sub Unit} (ha : Free a) (hb : Free b) :
    Small fun S => ∫ x, |theta a b x - onPiece a b S.bot S.top / S.size| ∂pieceLaw S := fun ε p => by
  have sc := isLevelFunctionOf_theta_specFlag ha hb; have m := sc.1; have cont := sc.continuous; have mean := isMean (loose ha) (loose hb)
  obtain ⟨s, -, fin, cover⟩ := finite_cover_balls_of_compact (isCompact_range cont) (e := ε / 5) (by positivity)
  filter_upwards [small_gap (cuts (loose ha) (loose hb)) mean (ε / 5) (by positivity),
    fin.eventually_all.2 fun r _ => eventually_pure (m (measurableSet_ball (x := r) (ε := ε / 5)))] with c gap pure
  refine (Multiset.sum_map_le_sum_map _ (fun S : Subquot L Unit => onPiece a b S.bot S.top - (meanRk a b S.top - meanRk a b S.bot) + 4 * ε / 5 * S.size)
    fun S h => ?_).trans (by rw [Multiset.sum_map_add, Multiset.sum_map_mul_left]; linarith)
  have pos := S.size_pos
  obtain ⟨r, near⟩ : ∃ r, ∀ᵐ x ∂pieceLaw S, |theta a b x - r| < ε / 5 := by
    by_contra no
    have : ∀ᵐ x ∂pieceLaw S, False := (fin.eventually_all.2 fun r k => (pure r k S h).resolve_right fun h => no ⟨r, h⟩).mono fun x h =>
      let ⟨r, k, l⟩ := mem_iUnion₂.1 (cover ⟨x, rfl⟩); h r k l
    exact pos.ne' (by rw [← pieceLaw_univ, show pieceLaw S = 0 by simpa using this]; rfl)
  have e := sc.integral S; have l := mean.le S.lt.le
  simp only [meanOn_specFlag ha hb] at e
  obtain ⟨t, q⟩ : ∃ t, onPiece a b S.bot S.top = S.size * t := ⟨_, (mul_div_cancel₀ _ pos.ne').symm⟩
  rw [q, ← e] at l ⊢; rw [mul_div_cancel_left₀ _ pos.ne']
  have low : r - ε / 5 ≤ t := le_of_mul_le_mul_left (le_trans (by
    simpa using integral_mono_ae (integrable_const (r - ε / 5)) (integrable_stone S cont m) (near.mono fun x h => by linarith [abs_lt.1 h])) l) pos
  refine (integral_mono_ae (g := fun x => t + 4 * ε / 5 - theta a b x) (integrable_stone S) (integrable_stone S)
    (near.mono fun x h => abs_le.2 (by constructor <;> linarith [abs_lt.1 h]))).trans ?_
  rw [integral_sub (integrable_const _) (integrable_stone S)]; simp; linarith

end GaussianFoundations.Nullstellensatz.Spectrum
