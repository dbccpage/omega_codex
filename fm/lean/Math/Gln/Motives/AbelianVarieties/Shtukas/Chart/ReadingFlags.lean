import Gln.Motives.AbelianVarieties.Shtukas.Fibre.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Chart.Product
import Gln.Motives.AbelianVarieties.Shtukas.Chart.ReadingPartitions
import Gln.Motives.AbelianVarieties.Shtukas.Chart.Events
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory ProbabilityTheory

namespace Chart
variable (S : System) {Ω ι : Type} {q : ι → Setoid Ω} (h : IsChart q)

theorem two {X : Type} [AddCommGroup X] [Finite X] (A B : AddSubgroup X) :
    ∃ (ι : Type) (_ : Fintype ι) (q : ι → Setoid X), IsChart q ∧
      ∃ s t, QuotientAddGroup.leftRel A = joint q s ∧ QuotientAddGroup.leftRel B = joint q t := by
  obtain ⟨ι, _, q, h, k⟩ := exists_chart_of_chains (A := {A}) (B := {B}) .singleton .singleton
  obtain ⟨s, a⟩ := k A (.inl rfl)
  obtain ⟨t, b⟩ := k B (.inr rfl)
  exact ⟨ι, inferInstance, q, h, s, t, a, b⟩

instance [Fintype ι] : IsProbabilityMeasure (gauss q) := by unfold gauss; infer_instance

include h

theorem all_iff {P : ι → Prop} (p : ∀ k, P k) (x y : Ω) : (∀ k, P k → q k x y) ↔ x = y :=
  ⟨fun e => (isChart_iff.1 h).1 x y fun k => e k (p k), fun e k _ => e ▸ (q k).refl x⟩

variable [Finite Ω] [Nonempty Ω] [Fintype ι] (c c' : ι → ℝ)

theorem zero : S.chart q 0 = 0 := GaussianFoundations.Flag.ext fun t => by
  obtain ⟨ev, l, -, e⟩ := S.events h
  rw [e, GaussianFoundations.Flag.zero_apply]
  split_ifs with le
  · exact FiniteCoverTheory.Flags.eq_of_le_of_rk_eq (L := S.L Ω) le_top (by simpa [le, S.total_eq] using l .univ .univ)
  · exact (FiniteCoverTheory.Flags.eq_of_le_of_rk_eq (L := S.L Ω) bot_le (by simpa [le] using (l ∅ .empty).symm)).symm

theorem displ_eq : differenceLaw (S.chart q c) (S.chart q c') = gaussianReal 0 (∑ k, (c k - c' k) ^ 2 * ent (q k)).toNNReal := by
  obtain ⟨ev, l, hom, e⟩ := S.events h
  have m (c : ι → ℝ) : Measurable fun g : ι → ℝ => c ⬝ᵥ g := by unfold dotProduct; fun_prop
  have ms (c : ι → ℝ) (t : ℝ) : MeasurableSet {g : ι → ℝ | t ≤ c ⬝ᵥ g} := measurableSet_le measurable_const (m c)
  rw [displ_of_tails (μ := gauss q) (S.total_eq Ω) (m c) (m c') fun s t => by
    rw [e, e, ← l _ ((ms c s).inter (ms c' t)), (hom _ _ (ms c s) (ms c' t)).2]]
  simp only [← sub_dotProduct]
  rw [gauss, map_dot_gaussian]
  congr 2
  exact Finset.sum_congr rfl fun k _ => by rw [Real.coe_toNNReal _ (ent_nonneg _), Pi.sub_apply]; ring

theorem dist_sq : dist (S.chart q c) (S.chart q c') ^ 2 = ∑ k, (c k - c' k) ^ 2 * ent (q k) := by
  rw [← integral_displ_sq, displ_eq S h, integral_sq_gaussian,
    Real.coe_toNNReal _ (Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (ent_nonneg _))]

theorem size_sq : ‖S.chart q c‖ ^ 2 = ∑ k, c k ^ 2 * ent (q k) := by
  rw [FiniteCoverTheory.Flags.norm_eq_dist, ← zero S h, dist_sq S h]; simp

end Chart

namespace System
variable (S : System) {Ω Ω' ι : Type} [Finite Ω] [Nonempty Ω]

section Chart
variable [Fintype ι] {q : ι → Setoid Ω} (h : IsChart q) (c c' : ι → ℝ)
include h

theorem pair_chart : GaussianFoundations.Flag.pair (S.chart q c) (S.chart q c') = ∑ k, c k * c' k * ent (q k) := by
  rw [FiniteCoverTheory.Flags.pair_eq, Chart.size_sq S h, Chart.size_sq S h, Chart.dist_sq S h, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring
theorem size_chart_sq : ‖S.chart q c‖ ^ 2 = ∑ k, c k ^ 2 * ent (q k) := Chart.size_sq S h c
theorem dist_chart_sq : dist (S.chart q c) (S.chart q c') ^ 2 = ∑ k, (c k - c' k) ^ 2 * ent (q k) := Chart.dist_sq S h c c'
theorem chart_add_chart₂ : (S.chart q c + S.chart q c') = S.chart q (c + c') := by
  refine (eq_add_of_norm_sq_le_pair (le_of_eq ?_)).symm
  simp only [← GaussianFoundations.Flag.pair_self, S.pair_chart h, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun k _ => by ring
theorem dil_chart {t : ℝ} (ht : 0 ≤ t) : ((t : ℝ) • S.chart q c) = S.chart q (t • c) := by
  have e := GaussianFoundations.Flag.pair_smul_left (S.chart q c) (S.chart q (t • c)) ht
  rw [FiniteCoverTheory.Flags.pair_eq, GaussianFoundations.Flag.norm_smul _ ht, mul_pow, S.pair_chart h, S.size_chart_sq h, S.size_chart_sq h] at e
  have a : ∑ k, (t • c) k ^ 2 * ent (q k) = t ^ 2 * ∑ k, c k ^ 2 * ent (q k) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have b : ∑ k, c k * (t • c) k * ent (q k) = t * ∑ k, c k ^ 2 * ent (q k) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [a, b] at e
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (by linarith))
theorem chart_zero : S.chart q 0 = 0 := Chart.zero S h
theorem len_chart : GaussianFoundations.Flag.mean (S.chart q c) = 0 := by
  have := Chart.integral_displ_id (S.chart q 0) (S.chart q c)
  rw [Chart.displ_eq S h, S.chart_zero h] at this
  simpa using this.symm
theorem displ_chart : differenceLaw (S.chart q c) (S.chart q c') =
    gaussianReal 0 (dist (S.chart q c) (S.chart q c') ^ 2).toNNReal := by rw [Chart.displ_eq S h, S.dist_chart_sq h]
theorem displ_zero_chart : GaussianFoundations.Flag.law (S.chart q c) = gaussianReal 0 (‖S.chart q c‖ ^ 2).toNNReal := by
  rw [← FiniteCoverTheory.Flags.differenceLaw_zero_left, FiniteCoverTheory.Flags.norm_eq_dist, dist_comm, ← S.chart_zero h, S.displ_chart h]
theorem coneFlat_chart : ConeFlat (Set.range (S.chart q)) := by
  refine ⟨⟨0, S.chart_zero h⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩ t
    exact ⟨_, (S.dil_chart h c (le_max_right t 0)).symm.trans (GaussianFoundations.Flag.smul_max _ _)⟩
  · rintro _ _ ⟨c, rfl⟩ ⟨c', rfl⟩
    exact ⟨_, (S.chart_add_chart₂ h c c').symm⟩
  · rintro _ _ _ ⟨c, rfl⟩ ⟨c', rfl⟩ ⟨c'', rfl⟩
    simp only [S.chart_add_chart₂ h, S.pair_chart h, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem read_joint (s : Set ι) : S.read (joint q s) = S.chart q (s.indicator 1) := by
  have k := (h.isReading_joint s).isChart
  refine S.chart_congr k h fun t x y => ?_
  rcases le_or_gt t 0 with t0 | t0
  · exact (Chart.all_iff k (fun j => t0.trans (by fin_cases j <;> simp)) x y).trans
      (Chart.all_iff h (fun j => t0.trans (Set.indicator_nonneg (fun _ _ => zero_le_one) j)) x y).symm
  · have e (j) : t ≤ s.indicator (1 : ι → ℝ) j ↔ t ≤ 1 ∧ j ∈ s := by by_cases m : j ∈ s <;> simp [m, t0]
    by_cases t1 : t ≤ 1 <;> simp [Fin.forall_fin_two, t0.not_ge, e, t1]
theorem read_eq_chart [DecidableEq ι] (k : ι) : S.read (q k) = S.chart q (Pi.single k 1) := by
  have e : q k = joint q {k} := Setoid.ext fun x y => by simp
  rw [e, S.read_joint h]
  congr 1; ext j; by_cases m : j = k <;> simp [m]
theorem whole_eq_chart (b : ℝ) : S.whole Ω b = S.chart q fun _ => b := by
  refine S.chart_congr isChart_bot h fun t x y => ?_
  by_cases le : t ≤ b
  · exact (Chart.all_iff isChart_bot (fun _ => le) x y).trans (Chart.all_iff h (fun _ => le) x y).symm
  · simp [le]

end Chart

section Read
variable {q q' : Setoid Ω} (a b : ℝ)

@[simp] theorem whole_zero : S.whole Ω 0 = 0 := S.chart_zero isChart_bot
@[simp] theorem len_whole : GaussianFoundations.Flag.mean (S.whole Ω b) = 0 := S.len_chart isChart_bot _
theorem whole_add_whole₂ : (S.whole Ω a + S.whole Ω b) = S.whole Ω (a + b) := S.chart_add_chart₂ isChart_bot _ _
theorem dil_whole {t : ℝ} (ht : 0 ≤ t) : ((t : ℝ) • S.whole Ω b) = S.whole Ω (t * b) := S.dil_chart isChart_bot _ ht
theorem pair_whole : GaussianFoundations.Flag.pair (S.whole Ω a) (S.whole Ω b) = a * b * Real.log (Nat.card Ω) := (S.pair_chart isChart_bot _ _).trans (by simp)
theorem size_whole_sq : ‖S.whole Ω b‖ ^ 2 = b ^ 2 * Real.log (Nat.card Ω) := (S.size_chart_sq isChart_bot _).trans (by simp)
@[simp] theorem move_whole (e : Ω ≃ Ω') : S.move e (S.whole Ω b) = S.whole Ω' b := by
  have := Finite.of_equiv _ e; have := e.symm.nonempty
  exact (S.move_chart e _ isChart_bot).trans (S.whole_eq_chart (isChart_bot.comap e.symm) b).symm
@[simp] theorem oplus_whole [Finite Ω'] [Nonempty Ω'] : S.oplus (S.whole Ω b) (S.whole Ω' b) = S.whole (Ω × Ω') b := by
  rw [S.whole_eq_chart ((isChart_bot (Ω := Ω)).sum (isChart_bot (Ω := Ω'))) b]
  exact (S.oplus_chart _ _ isChart_bot isChart_bot).trans (congrArg _ (by ext (_ | _) <;> rfl))
@[simp] theorem read_bot : S.read (⊥ : Setoid Ω) = S.whole Ω 1 := (S.read_eq_chart (isChart_bot (Ω := Ω)) ()).trans (congrArg _ (by ext; simp))
@[simp] theorem read_top : S.read (⊤ : Setoid Ω) = 0 := by
  have : (⊤ : Setoid Ω) = joint (fun _ : Unit => ⊥) ∅ := Setoid.ext fun x y => by simp
  rw [this, S.read_joint isChart_bot, Set.indicator_empty', S.chart_zero isChart_bot]
theorem len_read (h : IsEquipartitionReading₂ q) : GaussianFoundations.Flag.mean (S.read q) = 0 := S.len_chart h.isChart _
theorem size_read_sq (h : IsEquipartitionReading₂ q) : ‖S.read q‖ ^ 2 = ent q := (S.size_chart_sq h.isChart _).trans (by simp [complete])
theorem pair_read_whole (h : IsEquipartitionReading₂ q) : GaussianFoundations.Flag.pair (S.read q) (S.whole Ω b) = b * ent q := by
  rw [S.whole_eq_chart h.isChart]; exact (S.pair_chart h.isChart _ _).trans (by simp [complete])
theorem pair_read_of_le (h : IsEquipartitionReading₂ q) (h' : IsEquipartitionReading₂ q') (le : q' ≤ q) : GaussianFoundations.Flag.pair (S.read q) (S.read q') = ent q := by
  obtain ⟨r, k, rfl, rfl⟩ := h.exists_chart h' le
  rw [S.read_eq_chart k, S.read_joint k, S.pair_chart k]; simp [Fin.sum_univ_three]
theorem move_read (e : Ω ≃ Ω') (h : IsEquipartitionReading₂ q) : S.move e (S.read q) = S.read (q.comap e.symm) := by
  have := Finite.of_equiv _ e; have := e.symm.nonempty
  exact ((congrArg _ (S.read_eq_chart h.isChart 0)).trans (S.move_chart e _ h.isChart)).trans
    (S.read_eq_chart (h.isChart.comap e.symm) 0).symm
theorem oplus_read [Finite Ω'] [Nonempty Ω'] {q' : Setoid Ω'} (h : IsEquipartitionReading₂ q) (h' : IsEquipartitionReading₂ q') :
    S.oplus (S.read q) (S.read q') = S.read (q.prod q') := by
  have k := h.isChart.sum h'.isChart
  refine (S.oplus_chart _ _ h.isChart h'.isChart).trans (Eq.symm ?_)
  convert S.read_joint k {.inl 0, .inr 0} using 2
  · exact Setoid.ext fun x y => by simp [Setoid.comap_rel]; rfl
  · ext (j | j) <;> fin_cases j <;> simp

end Read

section Quot
variable {X X' : Type} [AddCommGroup X] [Finite X] [AddCommGroup X'] (A B : AddSubgroup X)

@[simp] theorem quot_top : S.quot (⊤ : AddSubgroup X) = 0 := by
  rw [← S.read_top]; exact congrArg S.read (Setoid.ext fun x y => by simp [QuotientAddGroup.leftRel_apply])
@[simp] theorem quot_bot : S.quot (⊥ : AddSubgroup X) = S.whole X 1 := by
  rw [← S.read_bot]; exact congrArg S.read (Setoid.ext fun x y => by simp [QuotientAddGroup.leftRel_apply, neg_add_eq_zero])
@[simp] theorem len_quot : GaussianFoundations.Flag.mean (S.quot A) = 0 := S.len_read (isReading_leftRel A)
theorem size_quot_sq : ‖S.quot A‖ ^ 2 = Real.log A.index := (S.size_read_sq (isReading_leftRel A)).trans (ent_leftRel A)
theorem pair_quot_whole (b : ℝ) : GaussianFoundations.Flag.pair (S.quot A) (S.whole X b) = b * Real.log A.index := (S.pair_read_whole b (isReading_leftRel A)).trans (by rw [ent_leftRel])
theorem pair_quot : GaussianFoundations.Flag.pair (S.quot A) (S.quot B) = Real.log (A ⊔ B).index := by
  obtain ⟨ι, _, q, h, s, t, a, b⟩ := Chart.two A B
  rw [← ent_leftRel, Spaces.quot, Spaces.quot, h.leftRel_sup a b, a, b, S.read_joint h, S.read_joint h, S.pair_chart h,
    h.ent_joint, Set.inter_indicator_one]
  rfl
theorem dist_quot_sq : dist (S.quot A) (S.quot B) ^ 2 = Real.log (A ⊓ B).index - Real.log (A ⊔ B).index := by
  obtain ⟨ι, _, q, h, s, t, a, b⟩ := Chart.two A B
  rw [← ent_leftRel, ← ent_leftRel, Spaces.quot, Spaces.quot, h.leftRel_sup a b, leftRel_inf a b, a, b, S.read_joint h,
    S.read_joint h, S.dist_chart_sq h, h.ent_joint, h.ent_joint, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by by_cases m : k ∈ s <;> by_cases n : k ∈ t <;> simp [m, n]
theorem quot_add_quot₂ : (S.quot A + S.quot B) = (S.quot (A ⊓ B) + S.quot (A ⊔ B)) := by
  obtain ⟨ι, _, q, h, s, t, a, b⟩ := Chart.two A B
  unfold Spaces.quot
  rw [h.leftRel_sup a b, leftRel_inf a b, a, b]
  simp only [S.read_joint h, S.chart_add_chart₂ h, Set.indicator_union_add_inter]
theorem move_quot (e : X ≃+ X') : S.move e.toEquiv (S.quot A) = S.quot (A.map e.toAddMonoidHom) := by
  refine (S.move_read _ (isReading_leftRel A)).trans (congrArg S.read (Setoid.ext fun x y => ?_))
  rw [Setoid.comap_rel, QuotientAddGroup.leftRel_apply, QuotientAddGroup.leftRel_apply, AddSubgroup.mem_map_equiv, map_add, map_neg]
  rfl
theorem oplus_quot [Finite X'] (A' : AddSubgroup X') : S.oplus (S.quot A) (S.quot A') = S.quot (A.prod A') := (S.oplus_read (isReading_leftRel A) (isReading_leftRel A')).trans (congrArg S.read (QuotientAddGroup.leftRel_prod A A').symm)

theorem exists_chart_quot {A B : Set (AddSubgroup X)} (a : IsChain (· ≤ ·) A) (b : IsChain (· ≤ ·) B) :
    ∃ (ι : Type) (_ : Fintype ι) (q : ι → Setoid X), IsChart q ∧ (∀ b, S.whole X b ∈ Set.range (S.chart q)) ∧
      ∀ D ∈ A ∪ B, S.quot D ∈ Set.range (S.chart q) := by
  obtain ⟨ι, _, q, h, k⟩ := exists_chart_of_chains a b
  refine ⟨ι, inferInstance, q, h, fun b => ⟨_, (S.whole_eq_chart h b).symm⟩, fun D m => ?_⟩
  obtain ⟨s, e⟩ := k D m
  exact ⟨_, (S.read_joint h s).symm.trans (congrArg S.read e.symm)⟩

end Quot

namespace Hom
variable {S} {T : System} (f : S.Hom T)

theorem flag_chart [Finite ι] {q : ι → Setoid Ω} (h : IsChart q) (c) : f.flag (S.chart q c) = T.chart q c := f.push_chart c h
theorem flag_read {q : Setoid Ω} (h : IsEquipartitionReading₂ q) : f.flag (S.read q) = T.read q := f.push_chart _ h.isChart
@[simp] theorem flag_whole (b : ℝ) : f.flag (S.whole Ω b) = T.whole Ω b := f.push_chart _ isChart_bot
@[simp] theorem flag_quot {X : Type} [AddCommGroup X] [Finite X] (A : AddSubgroup X) : f.flag (S.quot A) = T.quot A := f.flag_read (isReading_leftRel A)
theorem flag_along {X X' : Type} [AddCommGroup X] [Finite X] [AddCommGroup X'] [Finite X'] (j : X →+ X') (y : S.Flag X) :
    f.flag (S.along j y) = T.along j (f.flag y) := by
  unfold Spaces.along
  split_ifs
  · rw [S.pushforward_inl_eq_map_inlFlagMap, T.pushforward_inl_eq_map_inlFlagMap, ← S.oplus_zero, ← T.oplus_zero, flag_move, flag_oplus_zero]
  · exact f.flag_zero

end Hom
end System

theorem exists_along {X X' : Type} [AddCommGroup X] [Finite X] [AddCommGroup X'] [Finite X'] (j : X →+ X') (r : X' →+ X)
    (h : ∀ x, r (j x) = x) : ∃ e : X × (X' ⧸ j.range) ≃+ X', (∀ x, e (x, 0) = j x) ∧
    ∀ (S : System) (y : S.Flag X), S.along j y = S.move e.toEquiv (S.oplus y 0) := by
  have k : ∃ e : X × (X' ⧸ j.range) ≃+ X', ∀ x, e (x, 0) = j x := by
    have b : Function.Bijective (r.prod (QuotientAddGroup.mk' j.range)) := by
      refine ⟨(injective_iff_map_eq_zero _).2 fun x e => ?_, ?_⟩
      · obtain ⟨y, rfl⟩ := (QuotientAddGroup.eq_zero_iff _).1 (congrArg Prod.snd e)
        rw [show y = 0 from (h y).symm.trans (congrArg Prod.fst e), map_zero]
      · rintro ⟨x, y⟩
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
        exact ⟨y + j (x - r y), Prod.ext (by simp [h]) (QuotientAddGroup.mk_add_of_mem y ⟨_, rfl⟩)⟩
    exact ⟨(AddEquiv.ofBijective _ b).symm, fun x => (AddEquiv.symm_apply_eq _).2
      (Prod.ext (h x).symm ((QuotientAddGroup.eq_zero_iff (N := j.range) (j x)).2 ⟨x, rfl⟩).symm)⟩
  exact ⟨k.choose, k.choose_spec, fun S y => by rw [Spaces.along, dite_eq_left k, S.oplus_zero, S.pushforward_inl_eq_map_inlFlagMap]⟩

end ShtukaTheory
