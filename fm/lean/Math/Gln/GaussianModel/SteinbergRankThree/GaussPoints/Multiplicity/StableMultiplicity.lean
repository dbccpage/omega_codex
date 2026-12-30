import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Defs
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.VarietyTheory

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hodge Hulls

variable {F : Lin} [Tensor F] {V : Hodge.Variety F} {X Y Z : Sys F} {P : Stage F → Prop} {Λ δ : ℝ}

theorem eventually_of_forall_finite (h : ∀ Z, V.Finite Z → ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ m : ℕ in hyperfilter ℕ, ∀ᶠ p in V.pads (η * m), P ⟨m, p, Z⟩) :
    ∀ᶠ s in late V, P s :=
  eventually_bind.2 <| mem_iInf_of_mem ⟨1, .one⟩ fun _ ⟨_, y, e⟩ => h _ (e ▸ y.mul .one)

theorem eventually_extra_eq_mul (z : V.Finite Z) : ∀ᶠ s in late V, ∃ Y, V.Finite Y ∧ s.extra = Y * Z :=
  eventually_bind.2 <| mem_iInf_of_mem ⟨Z, z⟩ fun X (h : ∃ _, _) => by simp [h]

variable (V) in
theorem tendsto_stage_index_atTop : Tendsto Stage.m (late V) atTop := tendsto_atTop.2 fun n => eventually_of_forall_finite fun _ _ => .of_forall fun _ =>
  ((eventually_ge_atTop n).filter_mono Nat.hyperfilter_le_atTop).mono fun _ h => .of_forall fun _ => h

variable (V) in
theorem eventually_pad_extra_over : ∀ᶠ s in late V, s.pad.1.Over V.const V.field ∧ s.extra.Over V.const V.field ∧ 0 < s.unit := eventually_of_forall_finite fun Z z => by
  filter_upwards [self_mem_nhdsWithin] with η (p : 0 < η)
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_gt_atTop 0)] with m (q : 0 < m)
  obtain ⟨C, h⟩ := V.pad_width
  exact (h (η * m) (by positivity)).mono fun p h => ⟨V.width_over h.1, z.over, mul_pos h.2 (by positivity)⟩

variable [Complete F]

theorem tendsto_hull (x : V.Finite X) (j : ℕ) {f : Sys F → Sys F} (y : ∀ Z, V.Finite Z → V.Finite (f Z)) (l : 0 ≤ Λ) :
    Tendsto (fun s : Stage F => (s.pad.1 * f s.extra * X ^ (s.m - j)).hull V.const (s.unit * Λ) / s.unit) (late V)
      (𝓝 (min (V.cls X ⬝ V.cls X) Λ)) := fun U u => eventually_of_forall_finite fun Z z => by
  let 𝓕 := Family.ofUnit V (fun n => max n 1) (fun _ => by positivity) (tendsto_atTop_mono (fun _ => le_max_left ..) tendsto_natCast_atTop_atTop)
  have e : ∀ᶠ n : ℕ in 𝓕.𝒰, 𝓕.unit n = n := 𝓕.le_atTop ((eventually_ge_atTop 1).mono fun n h => max_eq_left (mod_cast h))
  have t (c : ℝ) : Tendsto (c / 𝓕.unit ·) 𝓕.𝒰 (𝓝 0) := tendsto_const_nhds.div_atTop 𝓕.large
  obtain ⟨p, v⟩ := Family.pure_pow (𝓕 := 𝓕) (m := (· - j)) x (Variety.hasVolume x) <| ((t j).const_sub 1).congr' <| by
    filter_upwards [e, 𝓕.le_atTop (eventually_ge_atTop j)] with n e (h : j ≤ n)
    rw [Nat.cast_sub h, ← e, sub_div, div_self (𝓕.unit_pos n).ne']
  have n := Power.null_pow (𝓕 := 𝓕) (m := fun _ => 1) (y Z z) (t _)
  have := Family.tendsto_term (Family.Over.mul (X := fun _ => f Z ^ 1) (.of_forall fun _ => (y Z z).over.pow 1) p.rational.over).sourced l
  rw [n.mul_hull p.rational.over l, p.hull_eq l, v, sub_zero, one_pow, one_mul] at this
  refine (𝓕.eventually_iff_eventually_pads.1 (this u)).mono fun η h => (h.and e).mono fun n ⟨h, e⟩ => ?_
  simpa only [Family.term, e, Stage.unit, Pi.mul_apply, pow_one, mul_assoc] using h

theorem Whole.tendsto_hull (W : Whole V) (x : V.Finite X) (j : ℕ) {f : Sys F → Sys F} (z : ∀ Z, V.Finite (f Z)) (y : Y.Over V.const ⊤) (l : 0 ≤ Λ) :
    Tendsto (fun s : Stage F => (s.pad.1 * f s.extra * X ^ (s.m - j) * Y).hull V.const (s.unit * Λ) / s.unit) (late V)
      (𝓝 (min (V.cls X ⬝ V.cls X) Λ)) := by
  obtain ⟨N, A, rfl⟩ := Y.exists_rep
  have n := Sys.source_mem_sys.1 y.source
  have r : 0 < exc N A := by simpa using y.pos
  let g (A) (s : Stage F) := exc N A * ((s.pad.1 * f s.extra * X ^ (s.m - j) * sys N A).hull V.const (s.unit * Λ) / s.unit)
  suffices Tendsto (g A) (late V) (𝓝 (exc N A * min (V.cls X ⬝ V.cls X) Λ)) by simpa [g, r.ne'] using this.div_const (exc N A)
  have le (A A') : ∀ᶠ s in late V, g A s ≤ g A' s + Λ * exc A' A := (eventually_pad_extra_over V).mono fun s ⟨p, _, u⟩ => by
    have o := (p.mul (z s.extra).over).mul (x.over.pow (s.m - j))
    have := o.pos
    simp only [g, ← mul_div_assoc, mul_comm _ (sys ..), Sys.excess_mul_hull_mul n o (mul_nonneg u.le l)]
    grw [Sys.mul_le_add_inf n o.source (mul_nonneg u.le l) A A', inf_le_right]
    exact le_of_eq (by field_simp)
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  obtain ⟨A', a, p, h⟩ := W.dense.inter_nhds_nonempty (x := A) <| (continuousAt_const.eventually_lt (g := (exc N ·)) (by fun_prop) r).and <|
    ContinuousAt.eventually_lt (f := fun A' => Λ * exc A' A + Λ * exc A A' + |(exc N A' - exc N A) * min (V.cls X ⬝ V.cls X) Λ|) (by fun_prop)
      (continuousAt_const (y := ε / 2)) (by simpa)
  replace a : V.Finite (sys N A') := by simpa using Polarised.Finite.piece a n V.const.bot le_top le_top (by rwa [sup_bot_eq])
  have : Tendsto (g A') _ _ := ((Gauss.tendsto_hull x j (fun Z _ => (z Z).mul a) l).const_mul (exc N A')).congr fun s => by
    simp only [g]; congr 3; ac_rfl
  filter_upwards [Metric.tendsto_nhds.1 this _ (half_pos e), le A A', le A' A] with s d h₁ h₂
  rw [Real.dist_eq] at d ⊢
  have := mul_nonneg l (exc_nonneg A A'); have := mul_nonneg l (exc_nonneg A' A)
  generalize min (V.cls X ⬝ V.cls X) Λ = c at *
  grind

theorem Whole.level (W : Whole V) (x : V.Finite X) (v : 0 < V.cls X ⬝ V.cls X) (z : V.Finite Z) (j : ℕ) {𝒴 : Finset (Sys F)}
    (y : ∀ Y ∈ 𝒴, Y.Over V.const ⊤) (d : 0 < δ) : ∀ᶠ s in late V, ∃ P : Sys F, P.Over V.const ⊤ ∧ s.pad.1 * s.extra = P * Z ∧
      ∀ Y ∈ 𝒴, IsLevel V.const (s.unit * (V.cls X ⬝ V.cls X)) δ (P * X ^ (s.m - j) * Y) := by
  have (M : Sys F) : ∃ Y, V.Finite Y ∧ ((∃ Y, V.Finite Y ∧ M = Y * Z) → M = Y * Z) := by
    have := Polarised.Finite.one (V := V.toPolarised); grind
  choose f fin e using this
  have (Y) (m : Y ∈ 𝒴) : ∀ᶠ s in late V, IsLevel V.const (s.unit * (V.cls X ⬝ V.cls X)) δ (s.pad.1 * f s.extra * X ^ (s.m - j) * Y) := by
    filter_upwards [eventually_pad_extra_over V, (W.tendsto_hull x j fin (y Y m) v.le).eventually_const_le (u := (1 - δ) * (V.cls X ⬝ V.cls X)) (by simp; nlinarith),
      (W.tendsto_hull x j fin (y Y m) (div_pos v d).le).eventually_le_const (u := (1 + δ) * (V.cls X ⬝ V.cls X)) (min_lt_of_left_lt (by nlinarith))]
      with s ⟨_, _, u⟩ a b
    rw [le_div_iff₀ u] at a; rw [div_le_iff₀ u, ← mul_div_assoc] at b
    constructor <;> linarith
  filter_upwards [𝒴.eventually_all.2 this, eventually_extra_eq_mul z, eventually_pad_extra_over V] with s h z o
  exact ⟨_, W.top ▸ o.1.mul (fin _).over, by rw [mul_assoc, ← e _ z], h⟩

end SteinbergRankThree.Gauss
