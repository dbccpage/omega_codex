import Mathlib
import Gln.Motives.AbelianVarieties.Flags
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Cover
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter

universe u v
variable {L : Type u} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {L' : Type v} [CompleteLattice L'] [GaussianFoundations.RankLattice L'] [CompleteSpace L'] {g : ℝ → L} {a b c θ η t : ℝ} {y z : GaussianFoundations.Flag L}

def step (y : GaussianFoundations.Flag L) (t : ℝ) : L := y t

theorem step_anti (y : GaussianFoundations.Flag L) : Antitone (step y) :=
  y.antitone
theorem le_iff_step : y ≤ z ↔ ∀ t, step y t ≤ step z t := GaussianFoundations.Flag.le_def
theorem step_ext (h : ∀ t, step y t = step z t) : y = z := GaussianFoundations.Flag.ext h
@[simp] theorem step_inf (y z : GaussianFoundations.Flag L) (t : ℝ) : step (y ⊓ z) t = step y t ⊓ step z t := GaussianFoundations.Flag.inf_apply y z t
@[simp] theorem step_sup (y z : GaussianFoundations.Flag L) (t : ℝ) : step (y ⊔ z) t = step y t ⊔ step z t := GaussianFoundations.Flag.sup_apply y z t
@[simp] theorem step_shift (y : GaussianFoundations.Flag L) (s t : ℝ) : step (GaussianFoundations.Flag.shift y s) t = step y (t - s) := GaussianFoundations.Flag.shift_apply y s t
theorem step_dil (hc : 0 < c) (y : GaussianFoundations.Flag L) (t : ℝ) : step ((c : ℝ) • y) t = step y (t / c) := GaussianFoundations.Flag.smul_apply y hc t
theorem step_anchor (a t : ℝ) : step (GaussianFoundations.Flag.const a : GaussianFoundations.Flag L) t = if t ≤ a then ⊤ else ⊥ := GaussianFoundations.Flag.const_apply a t
theorem step_zero (t : ℝ) : step (0 : GaussianFoundations.Flag L) t = if t ≤ 0 then ⊤ else ⊥ := GaussianFoundations.Flag.zero_apply t
theorem step_indic (X : L) (t : ℝ) : step (GaussianFoundations.Flag.ind X) t = if t ≤ 0 then ⊤ else if t ≤ 1 then X else ⊥ :=
  GaussianFoundations.Flag.ind_apply X t
theorem step_clip (y : GaussianFoundations.Flag L) (a b t : ℝ) :
    step (clip y a b) t = if t ≤ a then ⊤ else if t ≤ b then step y t else ⊥ := by
  unfold FiniteCoverTheory.Flags.clip
  rw [step_sup, step_inf, step_anchor, step_anchor]
  split_ifs
  exacts [sup_top_eq _, (sup_bot_eq _).trans (inf_top_eq _), sup_top_eq _, (sup_bot_eq _).trans (inf_bot_eq _)]
theorem step_push (f : GaussianFoundations.Flag.Map L L') (y : GaussianFoundations.Flag L) (t : ℝ) : step (GaussianFoundations.Flag.map y f) t = f (step y t) :=
  GaussianFoundations.Flag.map_apply y f t
theorem step_eq_top (h : y ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) (ht : t ≤ a) : step y t = ⊤ := FiniteCoverTheory.Flags.InCap.cut_top h ht
theorem step_eq_bot (h : y ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) (ht : b < t) : step y t = ⊥ := FiniteCoverTheory.Flags.InCap.cut_bot h ht
theorem le_step_add₂ (y z : GaussianFoundations.Flag L) (a b : ℝ) : step y a ⊓ step z b ≤ step (y + z) (a + b) :=
  GaussianFoundations.Flag.add_le_iff.1 le_rfl a b

structure Steps {V : Type*} [PartialOrder V] [BoundedOrder V] (a b : ℝ) (g : ℝ → V) : Prop where
  anti : Antitone g
  top : ∀ t < a, g t = ⊤
  bot : ∀ t > b, g t = ⊥

private theorem le_of_lt_step (h : ∀ s t, s < t → step y t ≤ step z s) : y ≤ z :=
  GaussianFoundations.Flag.le_of_lt_steps h

namespace Steps
theorem tame (h : Steps a b g) : GaussianFoundations.Flag.Tame g :=
  .of_bounded h.anti (h.top (a - 1) (sub_one_lt a)) (h.bot (b + 1) (lt_add_one b))
theorem le_step (h : Steps a b g) (t : ℝ) : g t ≤ step (GaussianFoundations.Flag.reg g h.tame) t := GaussianFoundations.Flag.le_reg h.tame t
theorem step_le (h : Steps a b g) {s : ℝ} (hs : s < t) : step (GaussianFoundations.Flag.reg g h.tame) t ≤ g s := GaussianFoundations.Flag.reg_le h.tame hs
theorem step_eq (h : Steps a b g) (t : ℝ) : step (GaussianFoundations.Flag.reg g h.tame) t = ⨅ s < t, g s :=
  le_antisymm (le_iInf₂ fun _ => h.step_le) (FiniteCoverTheory.Flags.le_cut_of_forall_lt fun s p => (iInf₂_le s p).trans (h.le_step s))
theorem countable (h : Steps a b g) : {t | step (GaussianFoundations.Flag.reg g h.tame) t ≠ g t}.Countable := by
  refine (FiniteCoverTheory.Flags.rk_monotone.comp_antitone h.anti).countable_not_continuousAt.mono ?_
  intro t ne c
  apply ne
  have e := tendsto_nhds_unique (GaussianFoundations.Flag.tendsto_rk (GaussianFoundations.Flag.tendsto_reg h.tame t)) (c.tendsto.mono_left nhdsWithin_le_nhds)
  exact (GaussianFoundations.eq_of_le_of_rk_le (h.le_step t) e.le).symm
theorem ae_eq (h : Steps a b g) : ∀ᵐ t, step (GaussianFoundations.Flag.reg g h.tame) t = g t :=
  GaussianFoundations.Flag.reg_ae h.tame
theorem inCap (h : Steps a b g) : GaussianFoundations.Flag.reg g h.tame ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b) :=
  FiniteCoverTheory.Flags.Steps.inCap ⟨h.anti, h.top, h.bot⟩
theorem comp (h : Steps a b g) (f : GaussianFoundations.Flag.Map L L') : Steps a b (f ∘ g) :=
  ⟨fun _ _ l => f.mono (h.anti l), fun t p => (congrArg f (h.top t p)).trans f.top, fun t p => (congrArg f (h.bot t p)).trans f.bot⟩
theorem push (h : Steps a b g) (f : GaussianFoundations.Flag.Map L L') :
    GaussianFoundations.Flag.map (GaussianFoundations.Flag.reg g h.tame) f = GaussianFoundations.Flag.reg (f ∘ g) (h.comp f).tame :=
  GaussianFoundations.Flag.Near.eq (Z := f ∘ g) (fun _ _ l => ⟨f.mono (GaussianFoundations.Flag.near_reg h.tame l).1, f.mono (GaussianFoundations.Flag.near_reg h.tame l).2⟩)
    (GaussianFoundations.Flag.near_reg _)
end Steps

@[simp] theorem ofSteps_step (y : GaussianFoundations.Flag L) (h : GaussianFoundations.Flag.Tame (step y)) : GaussianFoundations.Flag.reg (step y) h = y :=
  GaussianFoundations.Flag.ext_ae (GaussianFoundations.Flag.reg_ae h)
theorem steps_step (h : y ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) : Steps a b (step y) :=
  ⟨step_anti y, fun _ p => step_eq_top h p.le, fun _ p => step_eq_bot h p⟩
theorem le_of_step_le (h : ∀ s t, s < t → step y t ≤ step z s) : y ≤ z :=
  le_of_lt_step h

private theorem spread_cap {f : L → ℝ} (h0 : f ⊥ = 0) (hi : MeasureTheory.Integrable (layer f y))
    (h : y ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) (hab : a ≤ b) : spread f y = a * f ⊤ + ∫ t in a..b, f (step y t) := by
  have k := (GaussianFoundations.Flag.Integrates.mk hi rfl).sub (Lovasz.integrates_const h0 a)
  have e := (k.on (S := Set.Ioc a b) (g := fun t => f (step y t)) measurableSet_Ioc fun t => by
    rw [layer, Lovasz.lay, sub_sub_sub_cancel_right, GaussianFoundations.Flag.const_apply]
    change f (step y t) - _ = _
    by_cases p : t ≤ a
    · simp [p, step_eq_top h p]
    · by_cases q : t ≤ b
      · simp [p, h0, Set.indicator_of_mem (show t ∈ Set.Ioc a b from ⟨not_le.1 p, q⟩)]
      · simp [p, q, step_eq_bot h (not_le.1 q)]).2
  rw [intervalIntegral.integral_of_le hab, e, spread]
  ring

theorem len_eq_integral (h : y ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) (hab : a ≤ b) :
    GaussianFoundations.Flag.mean y = a * GaussianFoundations.rk (⊤ : L) + ∫ t in a..b, GaussianFoundations.rk (step y t) :=
  FiniteCoverTheory.Flags.len_eq_integral h hab
theorem gap_eq_integral (y z : GaussianFoundations.Flag L) : GaussianFoundations.Flag.excess y z 0 = ∫ t, GaussianFoundations.exc (step y t) (step z t) :=
  (y.integrates_excess₂ z).eq.symm ▸ by simp only [GaussianFoundations.Flag.excess, sub_zero]
theorem d1_eq_integral (y z : GaussianFoundations.Flag L) : dist₁ y z = ∫ t, dist (step y t) (step z t) :=
  (y.integrates_dist z).eq.symm
theorem pair_eq_integral (h : y ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) (hab : a ≤ b) (z : GaussianFoundations.Flag L) :
    GaussianFoundations.Flag.pair y z = a * GaussianFoundations.Flag.mean z + ∫ t in a..b, GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind (step y t)) z :=
  FiniteCoverTheory.Flags.pair_eq_integral h hab z
theorem pair_indic (h : y ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) (hab : a ≤ b) (X : L) :
    GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind X) y = a * GaussianFoundations.rk X + ∫ t in a..b, GaussianFoundations.rk (X ⊓ step y t) :=
  FiniteCoverTheory.Flags.pair_indic h hab X

private theorem le_grid (hη : 0 < η) (θ t : ℝ) : t ≤ θ + ⌈(t - θ) / η⌉ * η := by
  have l := (div_le_iff₀ hη).1 (Int.le_ceil ((t - θ) / η))
  linarith

private theorem grid_lt (hη : 0 < η) (θ t : ℝ) : θ + ⌈(t - θ) / η⌉ * η < t + η := by
  have l := (lt_div_iff₀ hη).1 (sub_lt_iff_lt_add.2 (Int.ceil_lt_add_one ((t - θ) / η)))
  linarith

theorem tame_grid (hη : 0 < η) (y : GaussianFoundations.Flag L) (θ : ℝ) : GaussianFoundations.Flag.Tame fun t => step y (θ + ⌈(t - θ) / η⌉ * η) := by
  have sum (w : GaussianFoundations.Flag L) : Summable fun k : ℕ => k * GaussianFoundations.Flag.tails w k :=
    summable_of_sum_range_le (fun k => mul_nonneg k.cast_nonneg (GaussianFoundations.Flag.tails_nonneg _ _)) fun n =>
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono n.le_succ) fun k _ _ =>
        mul_nonneg k.cast_nonneg (GaussianFoundations.Flag.tails_nonneg _ _)).trans (w.sum_tails_le n)
  refine .of_le (g := fun k => GaussianFoundations.Flag.tails y k + GaussianFoundations.Flag.tails (y.shift (-η)) k) (fun s t l => step_anti y (by gcongr))
    (by simpa only [mul_add] using (sum y).add (sum _)) (.of_forall fun k => ?_)
  have u := GaussianFoundations.rk_mono (step_anti y (le_grid hη θ k))
  have v := GaussianFoundations.rk_mono (step_anti y (grid_lt hη θ (-k)).le)
  have w := GaussianFoundations.Flag.rk_le_top (y (-k))
  have o := GaussianFoundations.rk_nonneg (y (k + η))
  simp only [GaussianFoundations.Flag.tails, GaussianFoundations.Flag.shift_apply, sub_neg_eq_add, step] at *
  linarith

def floorF (y : GaussianFoundations.Flag L) (θ : ℝ) (hη : 0 < η) : GaussianFoundations.Flag L := .reg (fun t => step y (θ + ⌈(t - θ) / η⌉ * η)) (tame_grid hη y θ)

theorem step_floorF (hη : 0 < η) (y : GaussianFoundations.Flag L) (θ t : ℝ) :
    step (floorF y θ hη) t = step y (θ + ⌈(t - θ) / η⌉ * η) := by
  refine le_antisymm ?_ (GaussianFoundations.Flag.le_reg (tame_grid hη y θ) t)
  obtain ⟨s, u, v⟩ := exists_between (sub_lt_iff_lt_add.2 (grid_lt hη θ t))
  refine (GaussianFoundations.Flag.reg_le (tame_grid hη y θ) v).trans (step_anti y ?_)
  have l : ⌈(t - θ) / η⌉ - 1 < ⌈(s - θ) / η⌉ := Int.lt_ceil.2 ((lt_div_iff₀ hη).2 (by push_cast; linarith))
  have m : (⌈(t - θ) / η⌉ : ℝ) ≤ ⌈(s - θ) / η⌉ := by exact_mod_cast Int.le_of_sub_one_lt l
  gcongr
theorem floorF_le (hη : 0 < η) (y : GaussianFoundations.Flag L) (θ : ℝ) : floorF y θ hη ≤ y :=
  le_iff_step.2 fun t => (step_floorF hη y θ t).le.trans (step_anti y (le_grid hη θ t))
theorem le_floorF (hη : 0 < η) (y : GaussianFoundations.Flag L) (θ : ℝ) : y ≤ GaussianFoundations.Flag.shift (floorF y θ hη) η := by
  refine le_iff_step.2 fun t => ?_
  rw [step_shift, step_floorF]
  exact step_anti y ((grid_lt hη θ (t - η)).trans_eq (sub_add_cancel t η)).le
theorem simple_floorF (hη : 0 < η) (h : Capped y) (θ : ℝ) : GaussianFoundations.Flag.IsFinite (floorF y θ hη) := by
  obtain ⟨a, b, k⟩ := h
  refine ((((Set.finite_Icc ⌈(a - η - θ) / η⌉ ⌈(b - θ) / η⌉).image fun n : ℤ => step y (θ + n * η)).insert ⊤).insert ⊥).subset ?_
  rintro _ ⟨t, rfl⟩
  have e := step_floorF hη y θ t
  rcases lt_or_ge b t with p | p
  · exact .inl (e.trans (step_eq_bot k (p.trans_le (le_grid hη θ t))))
  rcases le_total t (a - η) with q | q
  · exact .inr (.inl (e.trans (step_eq_top k (by linarith [grid_lt hη θ t]))))
  · exact .inr (.inr ⟨_, ⟨Int.ceil_mono (by gcongr), Int.ceil_mono (by gcongr)⟩, e.symm⟩)

end Cover
