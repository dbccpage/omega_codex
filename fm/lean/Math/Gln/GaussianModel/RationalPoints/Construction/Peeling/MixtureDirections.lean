import Gln.GaussianModel.RationalPoints.Construction.Peeling.ProbeDirection
import Gln.GaussianModel.RationalPoints.Construction.Peeling.PieceSections

noncomputable section
namespace GaussianFoundations.Points.Construction.Peel
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} {α : Type} [Lattice α] [OrderBot α] [RankLattice α]
  [c.Spectral] [c.spectrum.Growth] {𝔣 : Fibres ι c α} {s : Finset (Axis c)} {V : Vars c} {S : Set Site} {T X Y Y' : α} {F G : Axis c}
  {x : Axis c → c.spectrum.N} {D : Axis c → Z → ℝ} {Q : L.Sub Unit} {b : Pole c} {a w δ μ t h h' K : ℝ}
open Peel.Fibres

@[ext] theorem Deg.ext {D E : Deg α} (c : D.C = E.C) (d : D.d = E.d) : D = E := by cases D; congr

namespace Direction
variable [𝔣.Gridded] {v : Axis c → c.spectrum.N} {φ : c.spectrum.N} {σ : Type*} [Fintype σ] {p : σ → ℝ} {pos : ∀ i, 0 < p i} {R : σ → Direction 𝔣 s} {r : ℕ → ℝ}

theorem probe_D_eq_of_axes_subset (e : V.axes ⊆ s) : (probe 𝔣 s v φ).D V = 𝔣.probe V v := 𝔣.testMap_congr fun _ m => ite_eq_left (e m)

theorem probe_D_newVars_eq_update (n : V.New F w) (e : s = V.axes) : (probe 𝔣 s v φ).D n.vars = 𝔣.probe n.vars (Function.update v F φ) :=
  𝔣.testMap_congr fun G m => by have := n.notMem; rw [n.vars_axes] at m; grind [twist]

theorem Finite.general (k : (probe 𝔣 s v φ).Finite V X w) (e : s = V.axes) (h : 𝔣.Mov V X) (z : 0 < w) : ∀ᶠ p in 𝔣.l,
    (∃ (F : Axis c) (n : V.New F w), On F.sitesᶜ (𝔣.fib X p) ∧ n.vars.Fin (Function.update v F φ) (F.Γ (𝔣.fib X p) ⊓ (F.T w).pow ι)) ∧
      V.q (𝔣.fib X p) w v φ = (probe 𝔣 s v φ).degree V X w := by
  obtain ⟨S, m, o⟩ := 𝔣.exists_on X
  obtain ⟨F, d, l, n⟩ := V.exists_new m w
  have n := n w z l; have o := on_mono o d.subset_compl_right
  have C := k n o
  rw [(degree_eq e.le n h o C).2]; rw [probe_D_newVars_eq_update n e] at C ⊢
  filter_upwards [h, o, C, deg_general C, (is_sec h o w).1] with _ h o C a e
  rw [e] at C a
  exact ⟨⟨F, n, o, C.1⟩, (n.q_eq h.1 o h.2.1 h.2.2 C.1).symm.trans (congrArg _ a)⟩

theorem Finite.twist (k : ∀ w, (probe 𝔣 s v 0).Finite V X w) (e : s = V.axes) (h : 𝔣.Mov V X) (φ w) : (probe 𝔣 s v φ).Finite V X w := fun F n o => by
  have d := n.vars.lifts (Function.update v F φ)
  generalize n.vars.lift _ = D at d
  have m : V.New F (w + Rules.mass (D F)) := ⟨n.1, n.2, add_pos_of_pos_of_nonneg n.pos (d.fits.smooth (by simp)).profile.mass_nonneg, by simpa using d.lt (F := F) (by simp)⟩
  have d' : m.vars.Lifts (Function.update v F 0) (Function.update D F 0) := by
    constructor <;> intro G i <;> by_cases e : G = F
    exacts [by simpa [e] using .zero, by simpa [e] using d.1 i, by simp [e], by simpa [e] using d.2 i, by simpa [e] using m.lt, by simpa [e] using d.3 i]
  have C := k _ m o
  rw [probe_D_newVars_eq_update _ e] at C ⊢
  refine (is_sec h o w).all (P := fun A => n.vars.Fin _ A ∧ A ≤ _) ?_
  filter_upwards [(is_sec h o _).of_all (show 𝔣.Fin m.vars (Function.update v F 0) _ from C), h, o] with _ C h o
  rw [d.fin_iff (n.sh_sections h.1 o h.2.1) (n.Γ_le_ambient_pow h.2.2), n.ev_sections h.1 o h.2.1 d.fits m]
  exact ⟨Class.inf _ ((d'.fin_iff (Vars.sh_of_fin C.1) C.2).1 C.1) (Class.pow _ (F.bundle_kernel (d.fits.smooth (by simp)))), n.Γ_le_ambient_pow h.2.2⟩

def Untwisted (R : Direction 𝔣 s) (V : Vars c) : Prop :=
  ∀ ⦃x D⦄ (d : V.Lifts x D), ∃ B, ∀ᶠ a in atTop, B ≤ R.q d.fits (𝔣.const (V.amb.pow ι)) a - a * (R.D V).d (𝔣.const (V.amb.pow ι))

def chi (R : Direction 𝔣 s) (f : V.Fits D) (Y : α) : ℝ := limUnder atTop fun a => R.q f Y a - a * (R.D V).d Y

theorem Moderate.congr {R R' : Direction 𝔣 s} (m : R.Moderate V x Y r) (e : R'.D V = R.D V) : R'.Moderate V x Y r := ⟨m.1, e ▸ m.2, m.3, m.4⟩

variable [CompleteSpace α]

theorem finite_of_bounded {R : Direction 𝔣 s} (sub : s ⊆ V.axes) (d : V.Lifts x D) (y : (R.D V).Bounded Y) (f : 𝔣.Fin V x Y) (w) :
    R.Finite d.fits.wide (𝔣.ev V D Y) w := y.elim fun _ p => (Moderate.price_moderate_of_slopeTailBound p f).finite sub d w

theorem untwisted_probe_zero : (probe 𝔣 V.axes v 0).Untwisted V := fun x D d => by
  obtain ⟨χ, h⟩ := Vars.exists_riemannRoch_ambient (V := V) (ι := ι)
  use χ x v - 1
  filter_upwards [h.out d v one_pos, eventually_gt_atTop (-V.ν D)] with a l z
  refine 𝔣.general ?_
  filter_upwards [(finite_of_bounded le_rfl d ((probe 𝔣 V.axes v 0).bounded V) finite_const_ambient_pow (a + V.ν D)).general rfl (moving_ev d finite_const_ambient_pow) (by linarith),
    (is_ev (sh_of_fin (finite_const_ambient_pow (𝔣 := 𝔣) (V := V) (x := x))) D).1, (𝔣.is_const (V.amb.pow ι)).1, deg_general (finite_const_ambient_pow (𝔣 := 𝔣) (V := V) (x := v))] with _ q e k g
  rw [probe_D_eq_of_axes_subset le_rfl, Fibres.probe_d_eq_deg, Direction.q, ← q.2, ← g, e, k]
  rw [show d.fits.q (⊥ : L.Sub ι) a v 0 = 0 by simp [Vars.Fits.q, Vars.q, Vars.New.q], Vars.deg_bot, Vars.Fits.q] at l; linarith

variable (sub : s ⊆ V.axes) (d : V.Lifts x D)
include sub

theorem Moderate.tendsto_chi {R : Direction 𝔣 s} (m : R.Moderate V x Y r) (u : R.Untwisted V) :
    Tendsto (fun a => R.q d.fits Y a - a * (R.D V).d Y) atTop (𝓝 (R.chi d.fits Y)) := tendsto_nhds_limUnder (m.exists_chi sub d (u d))

theorem q_mix (f : 𝔣.Fin V x Y) (k : ∀ i w, (R i).Finite d.fits.wide (𝔣.ev V D Y) w) (z : 0 < a) : (mix p pos R).q d.fits Y a = ∑ i, p i * (R i).q d.fits Y a :=
  (degree_mix (V := d.fits.wide) sub (moving_ev d f) (add_pos_of_pos_of_nonneg z (ν_nonneg d.fits)) (k · _)).2

theorem untwisted_mix (u : ∀ i, (R i).Untwisted V) : (mix p pos R).Untwisted V := fun x D d => by
  choose B h using (u · d)
  use ∑ i, p i * B i
  filter_upwards [eventually_all.2 h, eventually_gt_atTop 0] with a h z
  rw [q_mix sub d finite_const_ambient_pow (fun i => finite_of_bounded sub d ((R i).bounded V) finite_const_ambient_pow) z, mix_D, Fibres.mix_d, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => by linarith [mul_le_mul_of_nonneg_left (h i) (pos i).le]

theorem Moderate.tendsto_increment {χ} (m : (mix p pos R).Moderate V x Y r)
    (t : Tendsto (fun a => (mix p pos R).q d.fits Y a - a * ((mix p pos R).D V).d Y) atTop (𝓝 χ)) (i) (μ : ℝ) :
    Tendsto (fun a => (R i).q d.fits Y a - (R i).q d.fits Y (a - μ)) atTop (𝓝 (μ * ((R i).D V).d Y)) := by
  have J (μ : ℝ) : Tendsto (· - μ) atTop atTop := tendsto_atTop_add_const_right _ (-μ) tendsto_id
  wlog z : 0 ≤ μ generalizing μ with H
  · simpa using ((H (-μ) (by linarith)).comp (J μ)).neg
  have k (i w) := (m.finite sub d w).of_mix i
  refine tendsto_of_sum (g := fun i a => (R i).q d.fits Y a - (R i).q d.fits Y (a - μ)) (d := fun i => μ * ((R i).D V).d Y) pos ?_ (fun i ε p =>
    ((J μ).eventually (eventually_sub_le sub d m.fin (m.price.mem.2 i) (k i) μ p)).mono fun a h => by simpa using h a (by simpa)) i
  simp only [mul_left_comm _ μ, ← Finset.mul_sum]
  exact (Peel.tendsto_increment t μ).congr' <| (eventually_gt_atTop μ).mono fun a l => by
    simp only [q_mix sub d m.fin k (z.trans_lt l), q_mix sub d m.fin k (sub_pos.2 l), mul_sub, Finset.sum_sub_distrib]

variable {B : ℝ} (y : (mix p pos R).Moderate V x Y r) (y' : (mix p pos R).Moderate V x Y' r) (le : Y ≤ Y')
  (fin : ∀ b : Pole c, 0 ≤ b.order → 𝔣.Off b V Y Y' → ∀ w, (mix p pos R).Finite d.fits.wide (𝔣.moving V D b.B Y Y') w)
include y y' le fin

theorem quot_mix (z : 0 ≤ b.order) (o : 𝔣.Off b V Y Y') (l : 0 < a + b.order) (p pos) : (mix p pos R).quot d.fits b Y Y' a = ∑ i, p i * (R i).quot d.fits b Y Y' a := by
  obtain ⟨S, M⟩ := o.moving d y.fin y'.fin le
  rw [quot, q_mix sub d y.fin (fun i w => (y.finite sub d w).of_mix i) l,
    (degree_mix (V := d.fits.wide) sub M.moving_grid (by linarith [ν_nonneg d.fits]) (fin b z o _).of_mix).2, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [quot]; ring

theorem sum_quot_sub_le {u : σ → ℝ} (h : ∀ i, 0 < u i) (m : 0 ≤ μ)
    (lim : ∀ i, Tendsto (fun a => (R i).q d.fits Y a - (R i).q d.fits Y (a - μ)) atTop (𝓝 (μ * ((R i).D V).d Y)))
    (k : ∀ S, ((mix p pos R).D V).C S → Y ≤ S → S ≤ Y' → ∑ i, u i * (((R i).D V).d S - ((R i).D V).d Y) + t * (rk S - rk Y) ≤ B) (a : ℝ) (z : 0 < δ) :
    ∀ᶠ b : Pole c in comap Pole.order atTop, 𝔣.Off b V Y Y' →
      ∑ i, u i * ((R i).quot d.fits b Y Y' a - (R i).quot d.fits b Y Y' (a - μ)) + t * (𝔣.h0 V x Y Y' a - 𝔣.h0 V x Y Y' (a - μ)) ≤ μ * B + δ := by
  filter_upwards [tendsto_comap.eventually_ge_atTop 0, tendsto_comap.eventually_gt_atTop (μ - a),
    quot_sub_le (R := mix u h R) sub d le y.fin y'.fin y.price.mem y'.price.mem m fin (by
      simp only [mix_D, Fibres.mix_d, Finset.mul_sum, mul_left_comm μ]
      refine (tendsto_finsetSum _ fun i _ => (lim i).const_mul (u i)).congr' ((eventually_gt_atTop μ).mono fun a l => ?_)
      have k (i w) := (y.finite sub d w).of_mix i
      simp only [q_mix sub d y.fin k (m.trans_lt l), q_mix sub d y.fin k (sub_pos.2 l), mul_sub, Finset.sum_sub_distrib]) a t z] with b z l H o
  have H := H o
  grw [Deg.h0_le (h := B) ((mix u h R).D V) y.price.mem y'.price.mem le fun S c a b => by simpa [mul_sub] using k S c a b,
    quot_mix sub d y y' le fin z o (by linarith), quot_mix sub d y y' le fin z o (by linarith)] at H
  simpa only [mul_sub, Finset.sum_sub_distrib] using H

end Direction
end GaussianFoundations.Points.Construction.Peel
