import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.BezoutInFibre
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Existence

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations Maass Lattices Planes Filter Topology Finset RankTwoForms.Integers.Orbits
open GaussianFoundations.Motives (Qbar)
open Angle (Jordan tile node jordan_tile jordan_univ volume_tile)
open MeasureTheory (volume)

theorem tendsto_sum_steps {f : Adele → ℝ} (c : Continuous f) : Tendsto (fun d : ℕ => ∑ r ∈ range d, f (node d r) / d) atTop (𝓝 (∫ θ in Adele.cell 1, f θ)) := by
  simpa only [sum_div] using Angle.tendsto_nodes c

theorem cell_subset_ball : Adele.cell 1 ⊆ Metric.closedBall 0 Adele.cellSize := fun _ m => by simpa using Adele.norm_le_of_mem_cell le_rfl m

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} [Sheaves L] [Places L] {F : Far W} [F.Principal] [Countable F.I] {α : Type}
  {ε η M c σ : ℝ} {A : F.Pt → F.K.Sub Unit} {g : G} {P : F.Chart} {w : α → F.I → Qbar} {D : α →₀ ℝ} {B : Bounds}

namespace Chart

theorem Collision.count_le {x : Row α P.low} {A a} (h : P.Collision w D A x) (z : 0 ≤ a) : x.count A D a ≤ mass D := by
  refine (Acts.count_mono _ le_rfl (le_max_left a (mass D))).trans ((x.count_of_mass_le h.on h.nonneg (le_max_right ..)).trans_le ?_)
  exact sum_le_sum fun k _ => mul_le_of_le_one_right (h.nonneg k) (by simp)

theorem Collision.exists_count {x : Row α P.low} {A} (h : P.Collision w D A x) (z : 0 ≤ σ) (l : c < x.torsion A D σ) :
    ∃ a ∈ Set.Icc 0 (mass D), c + σ * a ≤ x.count A D a := by
  obtain ⟨⟨a, p⟩, l⟩ := exists_lt_of_lt_ciSup l
  obtain k | k := le_total a (mass D)
  · exact ⟨a, ⟨p, k⟩, by linarith⟩
  refine ⟨_, ⟨mass_nonneg h.nonneg, le_rfl⟩, ?_⟩
  rw [x.count_of_mass_le h.on h.nonneg le_rfl, ← x.count_of_mass_le h.on h.nonneg k]; grw [k]; linarith

theorem sum_steps_mem {d : ℕ} {a : ℕ → ℝ} (h : ∀ r, a r ∈ Set.Icc 0 M) : ∑ r ∈ range d, a r / d ∈ Set.Icc 0 M :=
  ⟨sum_nonneg fun r _ => div_nonneg (h r).1 d.cast_nonneg, by
    rw [← sum_div]; exact div_le_of_le_mul₀ d.cast_nonneg ((h 0).1.trans (h 0).2) (by simpa [mul_comm] using sum_le_sum (s := range d) fun r _ => (h r).2)⟩

theorem integral_le_of_torsion (off : ∀ z, On P.low.sitesᶜ (A z)) (z : 0 ≤ σ) (z' : 0 ≤ ε) (h : ∀ V ∈ Set.Icc 0 M, P.RankLe A g V M (σ * V + c) ε)
    {e : Adele → ℝ} (cont : Continuous e) (k : ∀ θ, ∀ c < e θ, ∃ (x : Row α P.low) (w D : _), P.Collision w D (onLeaf A g w θ) x ∧ Thin ε D ∧ mass D ≤ M ∧
      c < x.torsion (onLeaf A g w θ) D σ) : ∫ θ in Adele.cell 1, e θ ≤ c := by
  refine le_of_forall_pos_le_add fun η p => le_of_tendsto (tendsto_sum_steps cont) ?_
  filter_upwards [P.eventually_forall_bound off le_rfl (half_pos p) h, eventually_gt_atTop 0] with d h pos
  choose x w D col thin m lt using fun r : ℕ => k (node d r) _ (sub_lt_self _ (half_pos p))
  choose a i l using fun r => (col r).exists_count z (lt r)
  have := ArcOrbitConfiguration.sum_le (𝔸 := Empty) (P := P) (A := A) (g := g) (d := d) (ε := ε) (M := M) ⟨x, w, D, nofun, ∅, 0, 0, col, thin, nofun, nofun, ⟨le_rfl, z'⟩, by simpa⟩
    (fun r => (i r).1) (fun r => (i r).2.trans (m r)) (h _ (sum_steps_mem fun r => ⟨(i r).1, (i r).2.trans (m r)⟩))
  have := (sum_le_sum fun r _ => div_le_div_of_nonneg_right (l r) d.cast_nonneg).trans this
  simp only [add_div, sub_div, sum_add_distrib, sum_sub_distrib, mul_div_assoc, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
    mul_div_cancel₀ _ (show (d : ℝ) ≠ 0 by positivity)] at this
  linarith

variable (P α ε M A g) in
def torsion : ℝ := ⨆ y : {y : Row α P.low × (α → F.I → Qbar) × (α →₀ ℝ) // P.Collision y.2.1 y.2.2 (fun k => A (F.dir g (y.2.1 k))) y.1 ∧ Thin ε y.2.2 ∧ mass y.2.2 ≤ M},
  y.1.1.torsion (fun k => A (F.dir g (y.1.2.1 k))) y.1.2.2 (rank A g)

variable (h : P.System A B)
include h

theorem system_off (z) : On P.low.sitesᶜ (A z) := have ⟨_, _, d, o⟩ := h.on; On.compl (o z) d

theorem system_rk (g) : Tendsto (fun k => rk (A (F.fixed g k))) cofinite (𝓝 (1 - rank A g)) := by simpa using h.tendsto_rk g 0

theorem rank_nonneg (g) : 0 ≤ rank A g := by simpa using le_of_tendsto' (system_rk h g) fun _ => rk_le_one _

theorem rank_lower (g) (θ : Adele) : rank A (g * slide θ) = rank A g := by simpa using tendsto_nhds_unique (system_rk h _) (h.tendsto_rk g θ)

theorem system_near (g) (p : 0 < η) : ∃ δ > 0, ∀ θ θ' : Adele, ‖θ - θ'‖ ≤ δ → ∀ z, dist (A (F.dir (g * slide θ) z)) (A (F.dir (g * slide θ') z)) ≤ η := by
  obtain ⟨δ, q, k⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Continuous.tendsto' (f := fun θ : Adele => g * slide θ * g⁻¹) (by fun_prop) 0 1 (by simp) (B.moves_mem p))
  refine ⟨δ, q, fun θ θ' l z => ?_⟩
  simpa [mul_assoc, ← slide_add] using h.near (g * slide θ') z p (@k (θ - θ') (by simpa))

theorem le_torsion {x : Row α P.low} (c : P.Collision w D (fun k => A (F.dir g (w k))) x) (t : Thin ε D) (m : mass D ≤ M) :
    x.torsion (fun k => A (F.dir g (w k))) D (rank A g) ≤ P.torsion α ε M A g :=
  le_ciSup_of_le ⟨M, Set.forall_mem_range.2 fun y => Row.torsion_le _ fun _ z =>
    le_add_of_nonneg_of_le (mul_nonneg (rank_nonneg h g) z) ((y.2.1.count_le z).trans y.2.2.2)⟩ ⟨(x, w, D), c, t, m⟩ le_rfl

theorem torsion_nonneg : 0 ≤ P.torsion α ε M A g := Real.iSup_nonneg fun _ => Row.torsion_nonneg _ (rank_nonneg h g)

theorem torsion_le (z : 0 ≤ M) : P.torsion α ε M A g ≤ M := Real.iSup_le (fun y => Row.torsion_le _ fun _ z =>
  le_add_of_nonneg_of_le (mul_nonneg (rank_nonneg h g) z) ((y.2.1.count_le z).trans y.2.2.2)) z

theorem continuous_torsion (z : 0 ≤ M) : Continuous (P.torsion α ε M A) := by
  have key {g g' ω} (n : ∀ z, dist (A (F.dir g z)) (A (F.dir g' z)) ≤ ω) : P.torsion α ε M A g' ≤ P.torsion α ε M A g + 2 * M * ω := by
    have p := dist_nonneg.trans (n 0)
    have r := le_of_tendsto' ((system_rk h g').sub (system_rk h g)) fun _ => (abs_sub_le_iff.1 ((abs_rk_sub_le ..).trans (n _))).2
    refine Real.iSup_le (fun ⟨(x, w, D), c, t, m⟩ => le_of_forall_lt_imp_le_of_dense fun b l => ?_) (add_nonneg (torsion_nonneg h) (by positivity))
    dsimp only at c t m l
    obtain ⟨a, i, l⟩ := c.exists_count (rank_nonneg h _) l
    have c' : P.Collision w D (fun k => A (F.dir g (w k))) x := ⟨c.int, c.pt, fun _ => system_off h _, c.nonneg⟩
    have := x.count_le_add c'.on c.nonneg c.on (fun k _ => (excess_le_dist₂ ..).trans (n _)) a
    nlinarith [x.count_le (A := fun k => A (F.dir g (w k))) (D := D) (rank_nonneg h g) i.1, le_torsion h c' t m, i.1, i.2]
  refine continuous_iff_continuousAt.2 fun g => Metric.tendsto_nhds.2 fun η p => ?_
  obtain ⟨ω, p, l⟩ := exists_pos_mul_lt p (2 * M)
  filter_upwards [(continuous_mul_const g⁻¹).tendsto' g 1 (by simp) (B.moves_mem p)] with g' m
  have n z : dist (A (F.dir g' z)) (A (F.dir g z)) ≤ ω := by simpa using h.near g z p m
  exact abs_sub_lt_iff.2 ⟨by linarith [key fun z => (dist_comm ..).trans_le (n z)], by linarith [key n]⟩

theorem integral_torsion (z : 0 ≤ M) (p : 0 < η) (g) (θ₀ : Adele) : ∫ θ in Adele.cell 1, P.torsion α (B.order M η) M A (g * slide (θ₀ + θ)) ≤ B.b + η := by
  have := integral_le_of_torsion (α := α) (g := g * slide θ₀) (c := B.b + η) (system_off h) (rank_nonneg h (g * slide θ₀)) (B.order_pos M p).le
    (fun V m => add_assoc (_ * V) .. ▸ h.rankLe _ p m) (e := fun θ => P.torsion α (B.order M η) M A (g * slide θ₀ * slide θ)) ((continuous_torsion h z).comp (by fun_prop))
  obtain e | e := isEmpty_or_nonempty {y : Row α P.low × (α → F.I → Qbar) // P.Collision y.2 0 ⊥ y.1}
  · have e g : P.torsion α (B.order M η) M A g = 0 := @Real.iSup_of_isEmpty _ ⟨fun y => e.1 ⟨(y.1.1, y.1.2.1), y.2.1.int, y.2.1.pt, fun _ => Class.bot _, le_rfl⟩⟩ _
    simpa [e] using add_nonneg B.b_nonneg p.le
  obtain ⟨⟨x, w⟩, c⟩ := e
  refine le_of_eq_of_le ?_ <| this fun θ b l =>
    have ⟨y, l⟩ := @exists_lt_of_lt_ciSup _ _ _ _ ⟨(x, w, 0), ⟨c.int, c.pt, fun _ => system_off h _, le_rfl⟩, fun _ => ⟨le_rfl, (B.order_pos M p).le⟩, z⟩ _ l
    ⟨_, _, _, y.2.1, y.2.2.1, y.2.2.2, by rwa [rank_lower h _ θ] at l⟩
  simp only [mul_assoc, ← slide_add]

theorem Collision.integral_le {x : Row α P.low} {A'} (c : P.Collision w 0 A' x) (p : 0 < η) (t : Thin (B.order M η) D) (m : mass D ≤ M) (g) (θ₀ : Adele) :
    ∫ θ in Adele.cell 1, x.torsion (onLeaf A g w (θ₀ + θ)) D (rank A g) ≤ B.b + η := by
  have z := (mass_nonneg t.nonneg).trans m
  refine le_trans ?_ (integral_torsion (α := α) h z p g θ₀)
  exact MeasureTheory.integral_mono_of_nonneg (.of_forall fun _ => x.torsion_nonneg (rank_nonneg h g)) ((continuous_torsion h z).comp (by fun_prop)).onCell
    (.of_forall fun θ => by simpa only [rank_lower h] using! le_torsion (g := g * slide (θ₀ + θ)) h ⟨c.int, c.pt, fun _ => system_off h _, t.nonneg⟩ t m)

theorem Collision.circle {x : Row α P.low} {A'} (c : P.Collision w 0 A' x) (t : ∀ θ, Tendsto (fun k => rk (onLeaf A g w θ k)) cofinite (𝓝 (1 - rank A g))) :
    x.Circle (onLeaf A g w) (rank A g) B.b where
  on _ _ := system_off h _
  tendsto_rk := t
  near _ p := (system_near h g p).imp fun _ => And.imp_right fun h _ _ l _ => h _ _ l _
  bound M θ₀ _ p := (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (B.order_pos M p))).mono fun _ l _ t m => c.integral_le h p (t.mono l) m g θ₀

variable {x : Row ℕ P.low} (pt : ∀ k i, x.pt k i = k * intEmb (F.p i.1).gen / P.c i.1)
include pt

theorem collision_fixed {D' : ℕ →₀ ℝ} (z : 0 ≤ D') (g) : P.Collision (fun (k : ℕ) i => k * intEmb (F.p i).gen) D' (fun k => A (F.fixed g k)) x :=
  ⟨fun k => mul_mem (F.const_mem k) F.gen_mem, fun k i => by rw [pt, inv_mul_eq_div], fun _ => system_off h _, z⟩

theorem integral_fixed {D : ℕ →₀ ℝ} (p : 0 < η) (t : Thin (B.order M η) D) (m : mass D ≤ M) (g) (θ₀ : Adele) :
    ∫ θ in Adele.cell 1, x.torsion (fun k => A (F.fixed (g * slide (θ₀ + θ)) k)) D (rank A g) ≤ B.b + η :=
  (collision_fixed h pt le_rfl g).integral_le h p t m g θ₀

theorem circle (g) : x.Circle (fun θ k => A (F.fixed (g * slide θ) k)) (rank A g) B.b := (collision_fixed h pt le_rfl g).circle h (h.tendsto_rk g)

end Chart
end RankTwoForms.Points.Far
