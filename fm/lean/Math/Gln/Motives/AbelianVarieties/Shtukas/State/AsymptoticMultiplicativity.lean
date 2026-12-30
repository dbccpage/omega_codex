import Gln.Motives.AbelianVarieties.Covers.Flags.Steps
import Gln.Motives.AbelianVarieties.Flags
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.State
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology MeasureTheory Cover Set
open AbelianMotives.Flags.U (cadd dil size pair len)

theorem pair_sub_le {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] (one : GaussianFoundations.rk (⊤ : L) = 1) {y z : GaussianFoundations.Flag L} {b ε : ℝ} (hb : 0 ≤ b)
    (hy : y ∈ Set.Icc (GaussianFoundations.Flag.const (-b)) (GaussianFoundations.Flag.const b)) (hz : z ∈ Set.Icc (GaussianFoundations.Flag.const (-b)) (GaussianFoundations.Flag.const b)) (sy : GaussianFoundations.Flag.IsFinite y) (sz : GaussianFoundations.Flag.IsFinite z)
    (h : ∀ s t, |GaussianFoundations.rk (step y s ⊓ step z t) - GaussianFoundations.rk (step y s) * GaussianFoundations.rk (step z t)| ≤ ε) :
    |GaussianFoundations.Flag.pair y z - GaussianFoundations.Flag.mean y * GaussianFoundations.Flag.mean z| ≤ ε * |b - -b| * |b - -b| := by
  have le := neg_le_self hb
  have int {y : GaussianFoundations.Flag L} (s : GaussianFoundations.Flag.IsFinite y) (f : L → ℝ) : IntervalIntegrable (fun t => f (step y t)) volume (-b) b :=
    ⟨FiniteCoverTheory.Flags.Simple.integrableOn s f, FiniteCoverTheory.Flags.Simple.integrableOn s f⟩
  have a (s) : |GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind (step y s)) z - GaussianFoundations.rk (step y s) * GaussianFoundations.Flag.mean z| ≤ ε * |b - -b| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -b) (b := b)
      (f := fun t => GaussianFoundations.rk (step y s ⊓ step z t) - GaussianFoundations.rk (step y s) * GaussianFoundations.rk (step z t)) fun t _ => h s t
    rw [intervalIntegral.integral_sub (int sz fun X => GaussianFoundations.rk (step y s ⊓ X)) (int sz fun X => GaussianFoundations.rk (step y s) * GaussianFoundations.rk X),
      intervalIntegral.integral_const_mul] at this
    rw [pair_indic hz le, len_eq_integral hz le, one]
    exact le_of_eq_of_le (congrArg abs (by ring)) this
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -b) (b := b)
    (f := fun s => GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind (step y s)) z - GaussianFoundations.rk (step y s) * GaussianFoundations.Flag.mean z) fun s _ => a s
  rw [intervalIntegral.integral_sub (int sy fun X => GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind X) z) (int sy fun X => GaussianFoundations.rk X * GaussianFoundations.Flag.mean z),
    intervalIntegral.integral_mul_const] at this
  rw [pair_eq_integral hy le, len_eq_integral hy le, one]
  exact le_of_eq_of_le (congrArg abs (by ring)) this

theorem add_mem_Icc_const_two_mul {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {y z : GaussianFoundations.Flag L} {b : ℝ} (hy : y ∈ Set.Icc (GaussianFoundations.Flag.const (-b)) (GaussianFoundations.Flag.const b)) (hz : z ∈ Set.Icc (GaussianFoundations.Flag.const (-b)) (GaussianFoundations.Flag.const b)) :
    (y + z) ∈ Set.Icc (GaussianFoundations.Flag.const (-(2 * b))) (GaussianFoundations.Flag.const (2 * b)) := by
  rw [two_mul, neg_add]
  exact ⟨by simpa only [GaussianFoundations.Flag.add_const, GaussianFoundations.Flag.shift_const] using add_le_add hy.1 hz.1,
    by simpa only [GaussianFoundations.Flag.add_const, GaussianFoundations.Flag.shift_const] using add_le_add hy.2 hz.2⟩

variable {J : Type} {𝒱 : Ultrafilter J} {M N : J → Type} [∀ j, CompleteLattice (M j)] [∀ j, GaussianFoundations.RankLattice (M j)] [∀ j, CompleteSpace (M j)] [∀ j, CompleteLattice (N j)] [∀ j, GaussianFoundations.RankLattice (N j)] [∀ j, CompleteSpace (N j)]

structure Lat (E : Set (∀ j, M j)) : Prop where
  bot : ⊥ ∈ E
  top : ⊤ ∈ E
  inf : InfClosed E
  sup : SupClosed E

def steps (y : ∀ j, GaussianFoundations.Flag (M j)) (t : ℝ) : ∀ j, M j := fun j => step (y j) t

structure Fin' (E : Set (∀ j, M j)) (y : ∀ j, GaussianFoundations.Flag (M j)) : Prop where
  cap : ∀ᶠ b in atTop, ∀ j, (y j ∈ Set.Icc (GaussianFoundations.Flag.const (-b)) (GaussianFoundations.Flag.const b))
  finite : (range (steps y)).Finite
  mem (t) : steps y t ∈ E

variable {E E' : Set (∀ j, M j)} {y z y' z' : ∀ j, GaussianFoundations.Flag (M j)}

theorem steps_add_eq_iInf_iSup (y z : ∀ j, GaussianFoundations.Flag (M j)) (t) :
    steps (fun j => (y j + z j)) t = ⨅ s : Iio t, ⨆ a, steps y a ⊓ steps z (s - a) := by
  funext j
  simp only [steps, iInf_apply, iSup_apply, Pi.inf_apply, iInf_subtype]
  exact flag_add_apply (y j) (z j) t

theorem steps_add_le_iSup (y z : ∀ j, GaussianFoundations.Flag (M j)) (t) {δ : ℝ} (hδ : 0 < δ) :
    steps (fun j => (y j + z j)) t ≤ ⨆ a, steps y a ⊓ steps z (t - δ - a) :=
  steps_add_eq_iInf_iSup y z t ▸ iInf_le_of_le ⟨t - δ, sub_lt_self _ hδ⟩ le_rfl

theorem Fin'.simple (h : Fin' E y) (j) : GaussianFoundations.Flag.IsFinite (y j) :=
  (h.finite.image fun X => X j).subset (range_subset_iff.2 fun t => ⟨_, ⟨t, rfl⟩, rfl⟩)

theorem Fin'.finite_inf (h : Fin' E y) (k : Fin' E' z) (s : ℝ) : (range fun a => steps y a ⊓ steps z (s - a)).Finite :=
  (h.finite.image2 (· ⊓ ·) k.finite).subset (range_subset_iff.2 fun _ => mem_image2_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩)

theorem Fin'.add (l : Lat E) (h : Fin' E y) (k : Fin' E z) : Fin' E fun j => (y j + z j) := by
  have A : (range fun s => ⨆ a, steps y a ⊓ steps z (s - a)).Finite :=
    ((h.finite.image2 (· ⊓ ·) k.finite).powerset.image sSup).subset (range_subset_iff.2 fun s =>
      ⟨_, range_subset_iff.2 fun _ => mem_image2_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩, rfl⟩)
  have B (t : ℝ) : (range fun s : Iio t => ⨆ a, steps y a ⊓ steps z (s - a)) ⊆
    range fun s => ⨆ a, steps y a ⊓ steps z (s - a) := range_subset_iff.2 fun s => ⟨s, rfl⟩
  refine ⟨?_, (A.powerset.image sInf).subset (range_subset_iff.2 fun t => ⟨_, B t, (steps_add_eq_iInf_iSup y z t).symm⟩), fun t => ?_⟩
  · obtain ⟨b, h, k⟩ := (h.cap.and k.cap).exists
    exact (eventually_ge_atTop (2 * b)).mono fun c le j => FiniteCoverTheory.Flags.InCap.mono (add_mem_Icc_const_two_mul (h j) (k j)) (neg_le_neg le) le
  · rw [steps_add_eq_iInf_iSup]
    exact l.inf.sInf_mem (A.subset (B t)) l.top (range_subset_iff.2 fun s =>
      l.sup.sSup_mem (h.finite_inf k s) l.bot (range_subset_iff.2 fun a => l.inf (h.mem _) (k.mem _)))

variable (𝒱) in
structure Ind (E E' : Set (∀ j, M j)) : Prop where
  one (j) : GaussianFoundations.rk (⊤ : M j) = 1
  left : Lat E
  right : Lat E'
  mul : ∀ X ∈ E, ∀ Y ∈ E', Tendsto (fun j => GaussianFoundations.rk (X j ⊓ Y j) - GaussianFoundations.rk (X j) * GaussianFoundations.rk (Y j)) 𝒱 (𝓝 0)

theorem Ind.symm (h : Ind 𝒱 E E') : Ind 𝒱 E' E :=
  ⟨h.one, h.right, h.left, fun X x Y y => by simpa only [inf_comm, mul_comm] using h.mul Y y X x⟩

theorem tendsto_zero_of_le {f : J → ℝ} (C : ℝ) (h : ∀ ε > 0, ∀ᶠ j in 𝒱, |f j| ≤ ε * C) : Tendsto f 𝒱 (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, lt⟩ := exists_pos_mul_lt hε C
  exact (h δ hδ).mono fun j h => by rw [Real.dist_eq, sub_zero]; linarith

theorem Ind.tendsto_pair (i : Ind 𝒱 E E') (h : Fin' E y) (k : Fin' E' z) :
    Tendsto (fun j => GaussianFoundations.Flag.pair (y j) (z j) - GaussianFoundations.Flag.mean (y j) * GaussianFoundations.Flag.mean (z j)) 𝒱 (𝓝 0) := by
  obtain ⟨b, hb, cy, cz⟩ := ((eventually_ge_atTop 0).and (h.cap.and k.cap)).exists
  refine tendsto_zero_of_le (|b - -b| * |b - -b|) fun ε hε => ?_
  have : ∀ᶠ j in 𝒱, ∀ X ∈ range (steps y), ∀ Y ∈ range (steps z), |GaussianFoundations.rk (X j ⊓ Y j) - GaussianFoundations.rk (X j) * GaussianFoundations.rk (Y j)| ≤ ε :=
    h.finite.eventually_all.2 (forall_mem_range.2 fun s => k.finite.eventually_all.2 (forall_mem_range.2 fun t =>
      (i.mul _ (h.mem s) _ (k.mem t)).abs.eventually (ge_mem_nhds (by simpa))))
  exact this.mono fun j e => (pair_sub_le (i.one j) hb (cy j) (cz j) (h.simple j) (k.simple j)
    fun s t => e _ ⟨s, rfl⟩ _ ⟨t, rfl⟩).trans_eq (mul_assoc ..)

variable (𝒱) in
def Below (X Y : ∀ j, M j) : Prop := Tendsto (fun j => GaussianFoundations.exc (X j) (Y j)) 𝒱 (𝓝 0)

section
variable {X X' Y Z : ∀ j, M j}

theorem Below.of_le (h : X ≤ Y) : Below 𝒱 X Y := tendsto_const_nhds.congr fun j => (FiniteCoverTheory.Flags.exc_eq_zero_of_le (h j)).symm

theorem Below.trans (h : Below 𝒱 X Y) (k : Below 𝒱 Y Z) : Below 𝒱 X Z :=
  squeeze_zero (fun _ => GaussianFoundations.exc_nonneg ..) (fun j => GaussianFoundations.excess_triangle₄ _ (Y j) _) (by simpa using Tendsto.add h k)

theorem Below.sup (h : Below 𝒱 X Z) (k : Below 𝒱 Y Z) : Below 𝒱 (X ⊔ Y) Z :=
  squeeze_zero (g := fun j => GaussianFoundations.exc (X j) (Z j) + GaussianFoundations.exc (Y j) (Z j)) (fun _ => GaussianFoundations.exc_nonneg ..)
    (fun j => by simpa using GaussianFoundations.excess_sup_sup (X j) (Y j) (Z j) (Z j)) (by simpa using Tendsto.add h k)

theorem Ind.distrib (i : Ind 𝒱 E E') (x : X ∈ E) (x' : X' ∈ E) (y : Y ∈ E') :
    Below 𝒱 ((X ⊔ X') ⊓ Y) (X ⊓ Y ⊔ X' ⊓ Y) := by
  have := (((i.mul _ (i.left.sup x x') _ y).add (i.mul _ (i.left.inf x x') _ y)).sub (i.mul _ x _ y)).sub (i.mul _ x' _ y)
  simp only [add_zero, sub_zero] at this
  refine this.congr fun j => ?_
  simp only [Pi.inf_apply, Pi.sup_apply, GaussianFoundations.excess_eq_rank_sub_rank_inf₂]
  rw [inf_of_le_right (sup_le (inf_le_inf_right (Y j) le_sup_left) (inf_le_inf_right (Y j) le_sup_right))]
  have a := GaussianFoundations.rk_sup_add_inf (X j ⊓ Y j) (X' j ⊓ Y j)
  rw [← inf_inf_distrib_right] at a
  linear_combination a - GaussianFoundations.rk (Y j) * GaussianFoundations.rk_sup_add_inf (X j) (X' j)

theorem Ind.iSup (i : Ind 𝒱 E E') {X : ℝ → ∀ j, M j} (f : (range X).Finite) (x : ∀ a, X a ∈ E) (y : Y ∈ E')
    (h : ∀ a, Below 𝒱 (X a ⊓ Y) Z) : Below 𝒱 ((⨆ a, X a) ⊓ Y) Z :=
  (SupClosed.sSup_mem (s := {X | X ∈ E ∧ Below 𝒱 (X ⊓ Y) Z})
    (fun _ a _ b => ⟨i.left.sup a.1 b.1, (i.distrib a.1 b.1 y).trans (a.2.sup b.2)⟩) f
    ⟨i.left.bot, .of_le (by simp)⟩ (range_subset_iff.2 fun a => ⟨x a, h a⟩)).2

theorem Ind.below (i : Ind 𝒱 E E') (h : Fin' E y) (k : Fin' E z) (m : Y ∈ E') {t δ : ℝ} (hδ : 0 < δ)
    (b : ∀ a, Below 𝒱 (Y ⊓ (steps y a ⊓ steps z (t - δ - a))) Z) :
    Below 𝒱 (steps (fun j => (y j + z j)) t ⊓ Y) Z :=
  (Below.of_le (inf_le_inf_right _ (steps_add_le_iSup y z t hδ))).trans
    (i.iSup (h.finite_inf k _) (fun _ => i.left.inf (h.mem _) (k.mem _)) m fun a => inf_comm Y _ ▸ b a)

end

theorem Ind.tendsto_dist (i : Ind 𝒱 E E') (h : Fin' E y) (k : Fin' E z) (h' : Fin' E' y') (k' : Fin' E' z') :
    Tendsto (fun j => dist ((y j + z j : GaussianFoundations.Flag _) + (y' j + z' j) : GaussianFoundations.Flag _)
      ((y j + y' j : GaussianFoundations.Flag _) + (z j + z' j) : GaussianFoundations.Flag _)) 𝒱 (𝓝 0) := by
  let A j := ((y j + z j : GaussianFoundations.Flag _) + (y' j + z' j) : GaussianFoundations.Flag _)
  let B j := ((y j + y' j : GaussianFoundations.Flag _) + (z j + z' j) : GaussianFoundations.Flag _)
  have U : Lat (univ : Set (∀ j, M j)) := ⟨trivial, trivial, infClosed_univ, supClosed_univ⟩
  have u {E y} (h : Fin' (M := M) E y) : Fin' univ y := ⟨h.cap, h.finite, fun _ => trivial⟩
  have fA : Fin' univ A := ((u h).add U (u k)).add U ((u h').add U (u k'))
  have fB : Fin' univ B := ((u h).add U (u h')).add U ((u k).add U (u k'))
  have key (t) {δ : ℝ} (hδ : 0 < δ) : Below 𝒱 (steps A t) (steps B (t - 3 * δ)) := by
    refine (Below.of_le (steps_add_le_iSup _ _ t hδ)).trans (SupClosed.sSup_mem (s := {X | Below 𝒱 X _})
      (fun _ a _ b => Below.sup a b) ((h.add i.left k).finite_inf (h'.add i.right k') _) (Below.of_le bot_le)
      (range_subset_iff.2 fun a => ?_))
    refine i.below h k ((h'.add i.right k').mem _) hδ fun c => i.symm.below h' k' (i.left.inf (h.mem _) (k.mem _)) hδ
      fun d => .of_le fun j => ?_
    refine le_trans ?_ ((inf_le_inf (le_step_add₂ (y j) (y' j) c d)
      (le_step_add₂ (z j) (z' j) (a - δ - c) (t - δ - a - δ - d))).trans
      ((le_step_add₂ ..).trans (step_anti _ (by linarith))))
    simp only [Pi.inf_apply, steps]
    exact le_of_eq (by ac_rfl)
  obtain ⟨b, hb, cA, cB⟩ := ((eventually_ge_atTop 0).and (fA.cap.and fB.cap)).exists
  suffices Tendsto (fun j => dist (A j) (B j) ^ 2) 𝒱 (𝓝 0) by simpa using this.sqrt
  refine tendsto_zero_of_le (2 * b * (2 * (2 * b + 3))) fun δ hδ => ?_
  have : ∀ᶠ j in 𝒱, ∀ X ∈ range (steps A), ∀ Y ∈ range (steps B), Below 𝒱 X Y → GaussianFoundations.exc (X j) (Y j) ≤ δ :=
    fA.finite.eventually_all.2 fun _ _ => fB.finite.eventually_all.2 fun _ _ => eventually_imp_distrib_left.2
      fun h => Tendsto.eventually h (ge_mem_nhds hδ)
  refine this.mono fun j e => ?_
  have g1 : GaussianFoundations.Flag.excess (A j) (GaussianFoundations.Flag.shift (B j) (3 * δ)) 0 ≤ 2 * b * δ := by
    rw [gap_eq_integral, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-b) b)]
    · refine (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const (C := δ) (E := ℝ) measure_Ioc_lt_top fun t _ => ?_).trans ?_)
      · rw [Real.norm_of_nonneg (GaussianFoundations.exc_nonneg ..), step_shift]; exact e _ ⟨t, rfl⟩ _ ⟨_, rfl⟩ (key t hδ)
      · rw [Real.volume_real_Ioc_of_le (by linarith)]; linarith
    · intro t ht
      rcases le_or_gt t (-b) with l | l
      · rw [step_shift, step_eq_top (cB j) (by linarith)]; exact FiniteCoverTheory.Flags.exc_eq_zero_of_le le_top
      · rw [step_eq_bot (cA j) (not_le.1 fun r => ht ⟨l, r⟩)]; exact FiniteCoverTheory.Flags.exc_eq_zero_of_le bot_le
  have g2 := gap_sub_rev (GaussianFoundations.Flag.shift (B j) (3 * δ)) (B j)
  rw [gap_of_le (x := B j) (by simpa using monotone_shift (B j) (show 0 ≤ 3 * δ by linarith)), GaussianFoundations.Flag.mean_shift, i.one] at g2
  have g3 := gap_triangle (A j) (GaussianFoundations.Flag.shift (B j) (3 * δ)) (B j)
  have g4 : GaussianFoundations.Flag.excess (A j) (B j) 0 - GaussianFoundations.Flag.excess (B j) (A j) 0 = 0 := by rw [gap_sub_rev]; simp only [A, B, GaussianFoundations.Flag.mean_add]; ring
  have g5 : dist₁ (A j) (B j) ≤ δ * (2 * (2 * b + 3)) := by simp -failIfUnchanged only [FiniteCoverTheory.Flags.d1_eq]; linarith
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [dist_sq_cap (cA j) (cB j)]

variable (𝒱) in
def Made (E : Set (∀ j, M j)) : Set (Ultra 𝒱 fun j => GaussianFoundations.Flag (M j)) := closure {a | ∃ y, Fin' E y ∧ MetricUltralimit₃.Lim y a}

theorem Made.ind {P : Ultra 𝒱 (fun j => GaussianFoundations.Flag (M j)) → Prop} {a} (m : a ∈ Made 𝒱 E) (c : IsClosed {a | P a})
    (h : ∀ a y, Fin' E y → MetricUltralimit₃.Lim y a → P a) : P a := closure_minimal (s := {a | ∃ y, Fin' E y ∧ MetricUltralimit₃.Lim y a}) (t := {a | P a}) (fun _ ⟨_, f, l⟩ => h _ _ f l) c m

variable [MetricUltralimit₃.Free 𝒱] {a b a' b' : Ultra 𝒱 fun j => GaussianFoundations.Flag (M j)}

theorem Made.add (l : Lat E) (ha : a ∈ Made 𝒱 E) (hb : b ∈ Made 𝒱 E) : cadd a b ∈ Made 𝒱 E :=
  map_mem_closure₂ U.continuous_coneAdd ha hb fun _ ⟨_, f, p⟩ _ ⟨_, g, q⟩ => ⟨_, f.add l g, p.cadd q⟩

theorem Fin'.zero (l : Lat E) : Fin' E fun _ => 0 := by
  have e (t) : steps (M := M) (fun _ => 0) t ∈ ({⊤, ⊥} : Set _) := by
    by_cases h : t ≤ 0
    · exact .inl (funext fun j => by simp [steps, step_zero, h])
    · exact .inr (funext fun j => by simp [steps, step_zero, h])
  exact ⟨(eventually_ge_atTop 0).mono fun b h j => InCap.mono (a := 0) (b := 0) ⟨by simp, by simp⟩ (by linarith) h,
    (toFinite _).subset (range_subset_iff.2 e), fun t => pair_subset l.top l.bot (e t)⟩

theorem Made.smul (l : Lat E) (ha : a ∈ Made 𝒱 E) (c : ℝ) : dil c a ∈ Made 𝒱 E := by
  rcases le_or_gt c 0 with h | h
  · rw [U.dil_nonpos h]; exact subset_closure ⟨_, .zero l, MetricUltralimit₃.lim_zero⟩
  refine map_mem_closure (by fun_prop) ha fun _ ⟨y, f, p⟩ => ⟨_, ?_, p.dilConst c⟩
  have e (t) : steps y (t / c) = steps (fun j => ((c : ℝ) • y j : GaussianFoundations.Flag _)) t := funext fun j => (step_dil h ..).symm
  obtain ⟨b, hb⟩ := f.cap.exists
  exact ⟨(eventually_ge_atTop (c * b)).mono fun d le j => FiniteCoverTheory.Flags.InCap.mono (FiniteCoverTheory.Flags.InCap.dil (hb j) h.le) (by linarith) le,
    f.finite.subset (range_subset_iff.2 fun t => ⟨_, e t⟩), fun t => e t ▸ f.mem _⟩

theorem Ind.interchange (i : Ind 𝒱 E E') (ha : a ∈ Made 𝒱 E) (hb : b ∈ Made 𝒱 E) (ha' : a' ∈ Made 𝒱 E')
    (hb' : b' ∈ Made 𝒱 E') : cadd (cadd a b) (cadd a' b') = cadd (cadd a a') (cadd b b') := by
  refine Made.ind (P := fun a => cadd (cadd a b) (cadd a' b') = cadd (cadd a a') (cadd b b')) ha
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a y h p => ?_
  refine Made.ind (P := fun b => cadd (cadd a b) (cadd a' b') = cadd (cadd a a') (cadd b b')) hb
    (isClosed_eq (by fun_prop) (by fun_prop)) fun b z k q => ?_
  refine Made.ind (P := fun a' => cadd (cadd a b) (cadd a' b') = cadd (cadd a a') (cadd b b')) ha'
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a' y' h' p' => ?_
  refine Made.ind (P := fun b' => cadd (cadd a b) (cadd a' b') = cadd (cadd a a') (cadd b b')) hb'
    (isClosed_eq (by fun_prop) (by fun_prop)) fun b' z' k' q' => ?_
  exact (((p.cadd q).cadd (p'.cadd q')).eq_iff ((p.cadd p').cadd (q.cadd q'))).2 (i.tendsto_dist h k h' k')

theorem continuous_len' {X : Type*} [AxialCone X] : Continuous (U.len : X → ℝ) :=
  U.continuous_len

theorem Ind.pair_eq [RateBound 𝒱 fun j => M j] (i : Ind 𝒱 E E') (ha : a ∈ Made 𝒱 E) (hb : b ∈ Made 𝒱 E') :
    pair a b = len a * len b := by
  refine Made.ind (P := fun a => pair a b = len a * len b) ha
    (isClosed_eq (by fun_prop) (continuous_len'.mul continuous_const)) fun a y h p => ?_
  refine Made.ind (P := fun b => pair a b = len a * len b) hb
    (isClosed_eq (by fun_prop) (continuous_const.mul continuous_len')) fun b z k q => ?_
  exact sub_eq_zero.1 (tendsto_nhds_unique ((p.pair q).sub (p.len.mul q.len)) (i.tendsto_pair h k))

variable {f : ∀ j, GaussianFoundations.Flag.Map (M j) (N j)}

def up (f : ∀ j, M j → N j) (a : Ultra 𝒱 fun j => GaussianFoundations.Flag (M j)) : Ultra 𝒱 fun j => GaussianFoundations.Flag (N j) :=
  MetricUltralimit₃.map (fun j => flagImage₂ (f j)) a

omit [MetricUltralimit₃.Free 𝒱] in
theorem lim_up (e : ∀ j, GaussianFoundations.Flag.Map.IsEmb (f j)) (p : MetricUltralimit₃.Lim y a) : MetricUltralimit₃.Lim (fun j => GaussianFoundations.Flag.map (y j) (f j)) (up (fun j => ⇑(f j)) a) := by
  have h : (fun j => flagImage₂ ⇑(f j)) = fun j (y : GaussianFoundations.Flag (M j)) => GaussianFoundations.Flag.map y (f j) :=
    funext fun j => funext fun y => FiniteCoverTheory.Flags.flagImage_eq_map y (f j)
  show MetricUltralimit₃.Lim _ (MetricUltralimit₃.map (fun j => flagImage₂ ⇑(f j)) a)
  rw [h]
  exact p.map_one (fun j => (GaussianFoundations.Flag.map · (f j))) ⟨0, .of_forall fun j => (dist_eq_zero.2 (GaussianFoundations.Flag.map_zero (f j))).le⟩
    (.of_forall fun j x y => ((e j).dist_map x y).le)

omit [MetricUltralimit₃.Free 𝒱] in
theorem isometry_up (e : ∀ j, GaussianFoundations.Flag.Map.IsEmb (f j)) : Isometry (up (𝒱 := 𝒱) fun j => ⇑(f j)) := .of_dist_eq fun a b =>
  MetricUltralimit₃.unique_real ((lim_up e a.lim_rep).dist (lim_up e b.lim_rep)) (a.lim_rep.dist b.lim_rep) fun j =>
    (e j).dist_map (a.rep j) (b.rep j)

omit [MetricUltralimit₃.Free 𝒱] in
theorem Made.up (e : ∀ j, GaussianFoundations.Flag.Map.IsEmb (f j)) {G : Set (∀ j, N j)} (m : ∀ X ∈ E, (fun j => f j (X j)) ∈ G)
    (ha : a ∈ Made 𝒱 E) : up (fun j => ⇑(f j)) a ∈ Made 𝒱 G := by
  refine map_mem_closure (isometry_up e).continuous ha fun _ ⟨y, h, p⟩ => ⟨_, ?_, lim_up e p⟩
  have s (t) : (fun j => f j (steps y t j)) = steps (fun j => GaussianFoundations.Flag.map (y j) (f j)) t :=
    funext fun j => (step_push (f j) ..).symm
  refine ⟨h.cap.mono fun b c j => ?_, (h.finite.image fun X j => f j (X j)).subset
    (range_subset_iff.2 fun t => ⟨_, ⟨t, rfl⟩, s t⟩), fun t => s t ▸ m _ (h.mem t)⟩
  exact inCap_map (f j) (c j)

theorem Lat.image (l : Lat E) (e : ∀ j, GaussianFoundations.Flag.Map.IsEmb (f j)) : Lat ((fun X j => f j (X j)) '' E) :=
  ⟨⟨⊥, l.bot, funext fun j => (f j).bot⟩, ⟨⊤, l.top, funext fun j => (f j).top⟩,
    by rintro _ ⟨X, x, rfl⟩ _ ⟨Y, y, rfl⟩; exact ⟨_, l.inf x y, funext fun j => (e j).inf ..⟩,
    by rintro _ ⟨X, x, rfl⟩ _ ⟨Y, y, rfl⟩; exact ⟨_, l.sup x y, funext fun j => (e j).sup ..⟩⟩

omit [MetricUltralimit₃.Free 𝒱] in
theorem Made.of_tame (l : Lat E) (one : ∀ j, GaussianFoundations.rk (⊤ : M j) = 1) (p : MetricUltralimit₃.Lim y a) (m : ∀ t, steps y t ∈ E)
    (tame : ∀ ε > 0, ∃ b > 0, ∀ᶠ j in 𝒱, dist (y j) (clip (y j) (-b) b) ≤ ε) : a ∈ Made 𝒱 E := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨b, hb, t⟩ := tame (ε / 3) (by positivity)
  obtain ⟨g, lo, hi, mesh⟩ := LTSeries.exists_fine (neg_le_self hb.le) (show 0 < ε / 3 by positivity)
  have d : ∀ᶠ j in 𝒱, dist (g.round (y j)) (y j) ≤ 2 * ε / 3 := t.mono fun j t => by
    have := g.dist_round_clip_le_mesh (y j)
    rw [lo, hi, one, Real.sqrt_one] at this
    linarith [dist_triangle_right (g.round (y j)) (y j) (clip (y j) (-b) b)]
  obtain ⟨c, q⟩ := (MetricUltralimit₃.Near.of_le_lim p tendsto_const_nhds d).lim
  have s (t) : steps (fun j => g.round (y j)) t ∈ insert ⊤ (insert ⊥ (range fun k : Fin g.length => steps y (g k.succ))) := by
    induction t using g.cases with
    | lo h => exact .inl (funext fun j => (g.supports_round (y j)).lo h)
    | hi h => exact .inr (.inl (funext fun j => (g.supports_round (y j)).hi h))
    | gap k u v => exact .inr (.inr ⟨k, funext fun j => (((g.supports_round (y j)).gap k u v).trans (g.cut_round ..)).symm⟩)
  refine ⟨c, ⟨_, ⟨(eventually_ge_atTop b).mono fun d le j => FiniteCoverTheory.Flags.InCap.mono (g.supports_round (y j)).cap (by linarith) (by linarith),
    (toFinite _).subset (range_subset_iff.2 s),
    fun t => insert_subset l.top (insert_subset l.bot (range_subset_iff.2 fun _ => m _)) (s t)⟩, q⟩, ?_⟩
  rw [dist_comm]; linarith [le_of_tendsto (q.dist p) d]

end ShtukaTheory.State
