import Gln.GaussianModel.RationalPoints.Construction.Peeling.WidthLowering
import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.AmbientSheaf

noncomputable section
namespace GaussianFoundations.Points.Construction.Peel
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} {α : Type} [Lattice α] [OrderBot α] [RankLattice α]
  [c.Spectral] [c.spectrum.Growth] {𝔣 : Fibres ι c α} {s : Finset (Axis c)} {V : Vars c} {S : Set Site} {T X Y Y' : α} {F G : Axis c}
  {x : Axis c → c.spectrum.N} {D : Axis c → Z → ℝ} {Q : L.Sub Unit} {b : Pole c} {a w δ μ t h h' K : ℝ}
open Peel.Fibres

theorem Moving.exists_axis (M : Moving 𝔣 V S Y Y' x D Q) (w : ℝ) : ∃ F : Axis c, Disjoint S F.sites ∧ ∀ {a}, 0 < a → a ≤ w → M.lifts.fits.wide.New F a :=
  (M.lifts.fits.wide.exists_new M.countable w).imp fun _ h => ⟨h.1, fun p l => h.2.2 _ p (l.trans_lt h.2.1)⟩

theorem ν_nonneg (f : V.Fits D) : 0 ≤ V.ν D := Finset.sum_nonneg fun _ m => (f.smooth m).profile.comass_nonneg

namespace Direction
variable (R : Direction 𝔣 s)

protected def Finite (V : Vars c) (X : α) (w : ℝ) : Prop := ∀ ⦃F⦄ (n : V.New F w), 𝔣.LiesOnSites₂ F.sitesᶜ X → (R.D n.vars).C (𝔣.sec F w X)

open Classical in
@[irreducible] def degree (V : Vars c) (X : α) (w : ℝ) : ℝ :=
  if h : ∃ F, V.New F w ∧ 𝔣.LiesOnSites₂ F.sitesᶜ X then h.choose.width * (R.D h.choose_spec.1.vars).d (𝔣.sec h.choose w X) else 0

def q (f : V.Fits D) (Y : α) (a : ℝ) : ℝ := R.degree f.wide (𝔣.ev V D Y) (a + V.ν D)

structure Moderate (V : Vars c) (x : Axis c → c.spectrum.N) (Y : α) (r : ℕ → ℝ) : Prop where
  fin : 𝔣.Fin V x Y
  price : (R.D V).Moderate r Y
  below : Tail r fun i => 𝔣.h1 V x ⊥ Y i
  above : Tail r fun i => 𝔣.h0 V x Y (𝔣.const (V.amb.pow ι)) (-i)

variable {R} (sub : s ⊆ V.axes)
include sub

theorem axis_le (n : V.New F w) (m : V.New G w) (h : 𝔣.Mov V X) (o : 𝔣.LiesOnSites₂ F.sitesᶜ X) (o' : 𝔣.LiesOnSites₂ G.sitesᶜ X) (k : (R.D m.vars).C (𝔣.sec G w X)) :
    (R.D n.vars).C (𝔣.sec F w X) ∧ G.width * (R.D m.vars).d (𝔣.sec G w X) ≤ F.width * (R.D n.vars).d (𝔣.sec F w X) := by
  rw [← div_le_iff₀' F.width_pos]
  refine Deg.of_near _ fun ε p => ⟨𝔣.sec F w X, and_assoc.1 ⟨?_, by simpa using p.le⟩⟩
  by_contra! e
  obtain ⟨K, l⟩ := R.axis n sub h o e
  have := l m o' k le_rfl
  rw [mul_sub, mul_div_cancel₀ _ F.width_pos.ne'] at this; linarith [mul_pos F.width_pos p]

theorem degree_eq (n : V.New F w) (h : 𝔣.Mov V X) (o : 𝔣.LiesOnSites₂ F.sitesᶜ X) (k : (R.D n.vars).C (𝔣.sec F w X)) :
    R.Finite V X w ∧ R.degree V X w = F.width * (R.D n.vars).d (𝔣.sec F w X) := ⟨fun _ m o' => (axis_le sub m n h o' o k).1, by
  have e : ∃ F, V.New F w ∧ 𝔣.LiesOnSites₂ F.sitesᶜ X := ⟨F, n, o⟩
  have a := axis_le sub e.choose_spec.1 n h e.choose_spec.2 o k
  rw [degree, dite_eq_left e]; exact (axis_le sub n _ h o e.choose_spec.2 a.1).2.antisymm a.2⟩

theorem degree_mix {σ : Type*} [Fintype σ] {p : σ → ℝ} {pos} {R : σ → Direction 𝔣 s} (h : 𝔣.Mov V X) (z : 0 < w) (k : ∀ i, (R i).Finite V X w) :
    (mix p pos R).Finite V X w ∧ (mix p pos R).degree V X w = ∑ i, p i * (R i).degree V X w := by
  obtain ⟨S, m, o⟩ := 𝔣.exists_on X
  obtain ⟨F, d, l, n⟩ := V.exists_new m w
  have n := n w z l; have o := on_mono o d.subset_compl_right
  exact (degree_eq (R := mix p pos R) sub n h o ⟨sh_sec n h o, fun i => k i n o⟩).imp_right fun e => by
    simp [e, (degree_eq sub n h o (k _ n o)).2, Finset.mul_sum, mul_left_comm]

omit sub in
theorem Finite.of_mix {σ : Type*} [Fintype σ] {p : σ → ℝ} {pos} {R : σ → Direction 𝔣 s} (k : (mix p pos R).Finite V X w) (i) : (R i).Finite V X w :=
  fun _ n o => (k n o).2 i

variable [𝔣.Gridded] [CompleteSpace α]

theorem down (M : Moving 𝔣 V S Y Y' x D Q) (N : M.Near t h K R) (d : Disjoint S F.sites) (n : M.lifts.fits.wide.New F w) (z : 0 < a) (l : a ≤ w)
    (k : R.Finite M.lifts.fits.wide (𝔣.moving V D Q Y Y') w) : R.Finite M.lifts.fits.wide (𝔣.moving V D Q Y Y') a ∧
    R.degree M.lifts.fits.wide (𝔣.moving V D Q Y Y') w - R.degree M.lifts.fits.wide (𝔣.moving V D Q Y Y') a +
      t * (F.width * rk (𝔣.sec F w (𝔣.moving V D Q Y Y')) - F.width * rk (𝔣.sec F a (𝔣.moving V D Q Y Y'))) +
        K * (𝔣.h0 V x ⊥ Y (w - V.ν D) - 𝔣.h0 V x ⊥ Y (a - V.ν D)) ≤ (w - a) * ((R.D V).d Y + (t + K) * rk Y + h) := by
  obtain rfl | l := l.eq_or_lt
  · simpa
  have m : M.lifts.fits.wide.New F a := ⟨n.disjoint, n.notMem, z, l.trans n.lt⟩
  have H {δ} (p : 0 < δ) := M.down sub N d n m l (k n (M.off d)) (M.sec_le d) le_rfl p
  have E {U : α} (l : U ≤ 𝔣.sec F a (𝔣.moving V D Q Y Y')) {r : ℝ} (h : rk (𝔣.sec F a (𝔣.moving V D Q Y Y')) - rk U ≤ r - r) := eq_of_le_of_rk_le l (by linarith)
  obtain ⟨U, u, -, le, r, -⟩ := H one_pos
  refine (degree_eq (V := M.lifts.fits.wide) sub m M.moving_grid (M.off d) (E le r ▸ u)).imp_right fun e => le_of_forall_pos_le_add fun δ p => ?_
  obtain ⟨U, -, -, le, r, H⟩ := H p
  have o := on_mono M.on_left d.subset_compl_right
  rw [E le r] at H
  rw [e, (degree_eq (V := M.lifts.fits.wide) sub n M.moving_grid (M.off d) (k n (M.off d))).2, ← rk_sec M.lifts M.left n o, ← rk_sec M.lifts M.left m o]; linarith

theorem Finite.of_le (M : Moving 𝔣 V S Y Y' x D Q) (N : M.Near t h K R) (k : R.Finite M.lifts.fits.wide (𝔣.moving V D Q Y Y') w) (l : a ≤ w) :
    R.Finite M.lifts.fits.wide (𝔣.moving V D Q Y Y') a := fun _ m =>
  let ⟨_, d, n⟩ := M.exists_axis w; (down sub M N d (n (m.pos.trans_le l) le_rfl) m.pos l k).1 m

theorem q_sub_le (d : V.Lifts x D) (f : 𝔣.Fin V x Y) (p : (R.D V).ApproxSlopeBoundPrice Y δ K) (k : R.Finite d.fits.wide (𝔣.ev V D Y) (w + V.ν D)) (z : 0 < a) (l : a ≤ w) :
    R.q d.fits Y w - R.q d.fits Y a + K * (𝔣.h1 V x ⊥ Y w - 𝔣.h1 V x ⊥ Y a) ≤ (w - a) * ((R.D V).d Y + δ) := by
  obtain ⟨S, M⟩ := exists_moving d f
  obtain ⟨F, o, n⟩ := M.exists_axis (w + V.ν D)
  have := ν_nonneg d.fits
  have := (down (a := a + V.ν D) sub M (M.near_self (t := 0) (h := δ) (K := K) sub ⟨p.mem, p.mem, by simpa using p.nonneg, fun X x => by
    rw [← dist_eq_excess_add_excess, dist_comm]; linarith [p.le x]⟩) o (n (by linarith) le_rfl) (by linarith) (by linarith) (by rwa [moving_self])).2
  simp only [moving_self, add_sub_cancel_right, q, h1_bot] at this ⊢; linarith

theorem eventually_sub_le (d : V.Lifts x D) (f : 𝔣.Fin V x Y) (y : (R.D V).C Y) (k : ∀ w, R.Finite d.fits.wide (𝔣.ev V D Y) w) (μ : ℝ) (pos : 0 < δ) :
    ∀ᶠ a in atTop, ∀ w ∈ Set.Icc a (a + μ), R.q d.fits Y w - R.q d.fits Y a ≤ (w - a) * (R.D V).d Y + δ := by
  obtain ⟨η, z, e⟩ := exists_pos (eventually_mul_le μ (half_pos pos))
  obtain ⟨K, p⟩ := Deg.exists_approxSlopeBoundPrice _ y z
  filter_upwards [eventually_gt_atTop 0, ((Fibres.tendsto_h1 fin_bot f bot_le).const_mul K).eventually_le_const (lt_add_of_pos_right _ (half_pos pos))] with a l h w m
  linear_combination q_sub_le sub d f p (k _) l m.1 + h + e + η * m.2 + mul_nonneg p.nonneg (Fibres.h1_nonneg fin_bot f bot_le w)

namespace Moderate
variable {r : ℕ → ℝ}

omit sub in
theorem price_moderate_of_slopeTailBound (p : (R.D V).ApproxSlopeBoundPrice Y 0 K) (f : 𝔣.Fin V x Y) : R.Moderate V x Y fun _ => K :=
  ⟨f, p.moderate, .const ((Fibres.tendsto_h1 fin_bot f bot_le).comp tendsto_natCast_atTop_atTop),
    .const ((Fibres.tendsto_h0 f finite_const_ambient_pow (le_ambient_pow (sh_of_fin f))).comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))⟩

variable (m : R.Moderate V x Y r) (d : V.Lifts x D)
include m

theorem lower : ∃ B, ∀ a : ℕ, 0 < a → R.Finite d.fits.wide (𝔣.ev V D Y) (a + V.ν D) ∧
    R.q d.fits (𝔣.const (V.amb.pow ι)) a - R.q d.fits Y a ≤ a * ((R.D V).d (𝔣.const (V.amb.pow ι)) - (R.D V).d Y) + B := by
  obtain ⟨S, M⟩ := exists_moving d m.fin
  have B : Base 𝔣 s V S [] := ⟨sub, M.countable, M.sites, by simp⟩
  have A := Moving.plain (𝔣 := 𝔣) d M.countable M.sites finite_const_ambient_pow finite_const_ambient_pow le_rfl (all_const B.on_ambient_pow) (all_const B.on_ambient_pow)
  have P {Y δ K} (o : 𝔣.LiesOnSites₂ S Y) (p : (R.D V).ApproxSlopeBoundPrice Y δ K) : (R.within V S).ApproxSlopeBoundPrice Y δ K := ⟨⟨p.mem, o⟩, p.nonneg, fun x => p.le x.1⟩
  refine (Grids.exists_lower (X := 𝔣.along V S x) (m.price.imp fun _ h => ⟨h.1, fun i => P M.on_left (h.2 i)⟩) (by simpa using m.above)
    ((R.bounded V).imp fun _ => P A.on_left) ⟨M.left, M.on_left⟩ ⟨A.left, A.on_left⟩ (le_ambient_pow (sh_of_fin m.fin))).imp fun _ H a z => ?_
  obtain ⟨F, o, n⟩ := M.exists_axis (a + V.ν D)
  have n := n (add_pos_of_pos_of_nonneg (Nat.cast_pos.2 z) (ν_nonneg d.fits)) le_rfl
  have C : (R.D n.vars).C (𝔣.sec F (a + V.ν D) (𝔣.ev V D (𝔣.const (V.amb.pow ι)))) := by
    have I := ((𝔣.is_const _).ev (.of_forall fun _ => Class.pow (κ := ι) _ V.subsheaf_ambient) D).sec (((𝔣.is_const _).of_all (A.ready o)).mono fun _ => And.right) (a + V.ν D)
    rw [I.eq (𝔣.is_const _) (.of_forall fun _ => rfl)]
    exact R.const (d.finite_sections_ambient_pow n) (𝔣.general (I.of_all (sh_sec n (moving_ev d finite_const_ambient_pow) (A.off_ev o)))).2
  obtain ⟨k, l⟩ := H (B.grids R d o n) C
  exact (degree_eq (V := d.fits.wide) sub n (moving_ev d m.fin) (M.off_ev o) k).imp_right fun e => by
    rw [q, q, e, (degree_eq (V := d.fits.wide) sub n (moving_ev d finite_const_ambient_pow) (A.off_ev o) C).2]; simpa [mul_comm F.width] using l

theorem finite (w) : R.Finite d.fits.wide (𝔣.ev V D Y) w := by
  obtain ⟨S, M⟩ := exists_moving d m.fin
  obtain ⟨_, -, p⟩ := m.price
  obtain ⟨_, h⟩ := m.lower sub d
  simpa only [moving_self] using Finite.of_le (a := w) sub M (M.near_self sub ((p 0).near m.price.mem le_rfl))
    (moving_self (𝔣 := 𝔣).symm ▸ (h _ ⌊w⌋₊.succ_pos).1) (le_add_of_le_of_nonneg (Nat.lt_succ_floor w).le (ν_nonneg d.fits))

theorem exists_chi (A : ∃ B, ∀ᶠ a in atTop, B ≤ R.q d.fits (𝔣.const (V.amb.pow ι)) a - a * (R.D V).d (𝔣.const (V.amb.pow ι))) :
    ∃ χ, Tendsto (fun a => R.q d.fits Y a - a * (R.D V).d Y) atTop (𝓝 χ) := by
  obtain ⟨B, A⟩ := A
  obtain ⟨B', low⟩ := m.lower sub d
  obtain ⟨δ, sum, p⟩ := m.price
  obtain ⟨χ, t⟩ := Tail.exists_tendsto (s := fun i => r (i + 1)) (e := fun i => 𝔣.h1 V x ⊥ Y (i + 1 : ℕ)) (B := B - B')
    (f := fun i => R.q d.fits Y (i + 1 : ℕ) - (i + 1 : ℕ) * (R.D V).d Y)
    ⟨fun _ _ l => m.below.mono (by omega), (summable_nat_add_iff 1).2 m.below.sum, m.below.small.comp (tendsto_add_atTop_nat 1)⟩ ((summable_nat_add_iff 1).2 sum)
    (fun i => by push_cast; linarith [q_sub_le sub d m.fin (p (i + 1)) (m.finite sub d _) i.cast_add_one_pos (lt_add_one _).le])
    (((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).eventually A).mono fun i h => by dsimp only [Function.comp] at h; linarith [(low (i + 1) i.succ_pos).2])
  have t' := (tendsto_add_atTop_iff_nat (f := fun i : ℕ => R.q d.fits Y i - i * (R.D V).d Y) 1).1 t
  refine ⟨χ, Metric.tendsto_nhds.2 fun ε z => ?_⟩
  have z' : 0 < ε / 2 := half_pos z
  have E := eventually_sub_le sub d m.fin m.price.mem (m.finite sub d) 1 z'
  filter_upwards [E, eventually_ge_atTop 0, tendsto_nat_floor_atTop.eventually ((tendsto_natCast_atTop_atTop.eventually E).and <|
    (Metric.tendsto_nhds.1 t _ z').and (Metric.tendsto_nhds.1 t' _ z'))] with a e z ⟨e', u, v⟩
  have i := Nat.floor_le z; have j := (Nat.lt_floor_add_one a).le
  have e := e _ ⟨j, by linarith⟩; have e' := e' a ⟨i, j⟩
  simp only [Real.dist_eq, abs_lt, Nat.cast_succ] at u v ⊢; constructor <;> linarith

end Moderate

theorem windows (R : Direction 𝔣 s) (d : V.Lifts x D) (fin : ∀ ⦃Y⦄, (R.D V).C Y → 𝔣.Fin V x Y) {a : ℕ} (z : 0 < a) :
    Windows (R.D V) (𝔣.h0 V x ⊥ · a) (R.q d.fits · a) := fun w Y Y' t i y y' l k => by
  obtain ⟨S, m, s₁, o, o', ow⟩ := Site.exists_large <| (Site.eventually_subset V.countable).and <| (𝔣.eventually_on Y).and <| (𝔣.eventually_on Y').and <|
    w.finite_toSet.eventually_all.2 fun p _ => 𝔣.eventually_on p.2
  have M := Moving.plain d m s₁ (fin y.mem) (fin y'.mem) l o o'
  obtain ⟨F, e, n⟩ := M.exists_axis (a + V.ν D)
  have n := n (add_pos_of_pos_of_nonneg (Nat.cast_pos.2 z) (ν_nonneg d.fits)) le_rfl
  have B : Base 𝔣 s V S [] := ⟨sub, m, s₁, by simp⟩
  have C {Y} (y : (R.D V).Bounded Y) := y.elim fun _ p => (Moderate.price_moderate_of_slopeTailBound p (fin y.mem)).finite sub d _ n
  have P {Y} (o : 𝔣.LiesOnSites₂ S Y) (p : (R.D V).Bounded Y) : (R.within V S).Bounded Y := p.imp fun _ p => ⟨⟨p.mem, o⟩, p.nonneg, fun x => p.le x.1⟩
  have := (B.grids R d e n).window (fun _ h => ⟨fin h.1, h.2⟩) (C y' (M.upper.off_ev e)) (fun p m => ⟨i p m, ow p m⟩) (P o y) (P o' y') l fun S m => k S m.1
  simp only [q, (degree_eq (V := d.fits.wide) sub n (moving_ev d M.left) (M.off_ev e) (C y (M.off_ev e))).2,
    (degree_eq (V := d.fits.wide) sub n (moving_ev d M.right) (M.upper.off_ev e) (C y' (M.upper.off_ev e))).2]
  simpa [mul_comm F.width] using this

end Direction
end GaussianFoundations.Points.Construction.Peel
