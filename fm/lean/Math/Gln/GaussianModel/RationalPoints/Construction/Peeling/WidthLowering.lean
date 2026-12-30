import Gln.GaussianModel.RationalPoints.Construction.Peeling.Grid

noncomputable section
namespace GaussianFoundations.Points.Construction.Peel
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} {α : Type} [Lattice α] [OrderBot α] [RankLattice α]
  [c.Spectral] [c.spectrum.Growth] {𝔣 : Fibres ι c α} {s : Finset (Axis c)} {V : Vars c} {S : Set Site} {T X Y Y' : α} {F G : Axis c}
  {x : Axis c → c.spectrum.N} {D : Axis c → Z → ℝ} {Q : L.Sub Unit} {b : Pole c} {a w δ μ t h h' K : ℝ}
open Peel.Fibres

theorem _root_.GaussianFoundations.Points.Construction.Pole.h0_of_adds {A A' B B' : L.Sub ι} (b : Pole c) (p : Adds A A' ⊥ b.B B B') (w) : h0 B B' w = 2⁻¹ * h0 A A' (w - b.order) := by
  rw [p.symm.h0_eq, slopes_eq (isSubbundlePair_bot b.bdl) (m := (2⁻¹ : NNReal) • .dirac (-b.order)) (MeasureTheory.integrable_dirac (by simp)).smul_measure_nnreal] <;>
    simp [b.h0_eq, neg_add_eq_sub, NNReal.smul_def]

theorem adds_moving {A A' : L.Sub ι} {B : L.Sub Unit} (q : IsSubbundlePair A A') (b : Bdl B) (i : Indep (A.prod A') B) : Adds A A' ⊥ B A (A ⊔ A' ⊓ B.pow ι) :=
  (adds_pow_sub q b i).alike <| alike_of_sup_inf (adds_pow_sub q b i).isSubbundlePair_tensor ⟨q.left, (adds_pow_quot q b i).isSubbundlePair_tensor.left, le_sup_left⟩ (sup_comm ..)
    (by have := q.le; order) (by have x := (adds_pow_sub q b i).ht_eq; have y := (adds_pow_quot q b i).ht_eq; simp [rk_bot] at x y; linarith)

namespace Fibres
variable (𝔣)

def Off (b : Pole c) (V : Vars c) (Y Y' : α) : Prop := ∃ S, V.sites ⊆ S ∧ 𝔣.LiesOnSites₂ S Y ∧ 𝔣.LiesOnSites₂ S Y' ∧ On Sᶜ b.B

variable {𝔣}

theorem Off.moving (o : 𝔣.Off b V Y Y') (d : V.Lifts x D) (h : 𝔣.Fin V x Y) (k : 𝔣.Fin V x Y') (l : Y ≤ Y') : ∃ S, Moving 𝔣 V S Y Y' x D b.B :=
  (Site.exists_large ((Site.eventually_subset V.countable).and <| (𝔣.eventually_on Y).and <| (𝔣.eventually_on Y').and (GaussianFoundations.eventually_on b.B))).imp
    fun _ ⟨n, s, a, a', e⟩ => ⟨d, n, s, h, k, l, a, a', ⟨b.alg, o.elim fun _ o => On.mono o.2.2.2 (Set.compl_subset_compl.2 o.1)⟩, b.bdl, e⟩

theorem exists_moving (d : V.Lifts x D) (h : 𝔣.Fin V x Y) : ∃ S, Moving 𝔣 V S Y Y x D ⊤ :=
  (Site.exists_large ((Site.eventually_subset V.countable).and (𝔣.eventually_on Y))).imp fun _ ⟨n, s, a⟩ => .plain d n s h h le_rfl a a

theorem Off.indep (o : 𝔣.Off b V Y Y') (f : V.Fits D) (h : 𝔣.IsAmbientSubsheaf V Y) (k : 𝔣.IsAmbientSubsheaf V Y') :
    ∀ᶠ p in 𝔣.l, Indep ((V.ev D (𝔣.fib Y p)).prod (V.ev D (𝔣.fib Y' p))) b.B := by
  obtain ⟨S, l, o, o', e⟩ := o
  filter_upwards [h, k, o, o'] with _ h k o o' using On.indep_compl (Class.prod _ (f.on_ev (V.moving_of_subsheaf h.1) l o) (f.on_ev (V.moving_of_subsheaf k.1) l o')) e

theorem Off.h0_eq [𝔣.Gridded] (o : 𝔣.Off b V Y Y') (M : Moving 𝔣 V S Y Y' x D b.B) : ∀ᶠ p in 𝔣.l,
    h0 (V.ev D (𝔣.fib Y p)) (V.ev D (𝔣.fib Y p) ⊔ V.ev D (𝔣.fib Y' p) ⊓ b.B.pow ι) = fun w => 2⁻¹ * 𝔣.h0 V x Y Y' (w - V.ν D - b.order) := by
  filter_upwards [o.indep M.lifts.fits (sh_of_fin M.left) (sh_of_fin M.right), eventually_subquotient_fibre M.left M.right M.le, h0_general M.left M.right M.le] with _ i q e
  ext w; rw [b.h0_of_adds (adds_moving (M.lifts.isFiniteDegreeSubquotient_eval q) b.bdl i), ← e, M.lifts.h0_eq q]; congr 2; ring

theorem Off.rk_mem [𝔣.Gridded] (o : 𝔣.Off b V Y Y') (M : Moving 𝔣 V S Y Y' x D b.B) (d : Disjoint S F.sites) (n : M.lifts.fits.wide.New F (a + b.order + V.ν D)) :
    F.width * rk (𝔣.sec F (a + b.order + V.ν D) (𝔣.moving V D b.B Y Y')) - 𝔣.h0 V x ⊥ Y (a + b.order) - 2⁻¹ * 𝔣.h0 V x Y Y' a ∈
      Set.Icc (-𝔣.h1 V x ⊥ Y (a + b.order)) 0 := 𝔣.general <| by
  filter_upwards [o.h0_eq M, (M.is_sec d (a + b.order + V.ν D)).rk, M.is.of_all M.moving_grid, M.is.of_all (M.off d), eventually_subquotient_fibre fin_bot M.left bot_le,
    h0_general fin_bot M.left bot_le, h1_general fin_bot M.left bot_le, 𝔣.is_bot.1] with p e r m o q e₀ e₁ z
  rw [r, F.rk_Γ_T ⟨Vars.alg_of_moving m.1, o⟩ n.lt.le, ← e₀, ← e₁, M.lifts.h0_eq q, M.lifts.h1_eq q, z, (V.ev D).map_bot]
  have B := (M.lifts.isFiniteDegreeSubquotient_eval q).right
  have e := congrFun e (a + b.order + V.ν D)
  simp only [add_sub_cancel_right] at e
  generalize a + b.order + V.ν D = w at e
  have l := h0_le (w := w) (C := h0 ⊥ _ w - (h0 ⊥ (V.ev D (𝔣.fib Y p)) w - h1 ⊥ (V.ev D (𝔣.fib Y p)) w)) ⟨B, m.2.1, le_sup_left⟩ fun X x _ l =>
    le_sub_iff_add_le.2 (le_of_eq_of_le (by rw [h0_sub_h1]; ring) (le_h0 (isSubbundlePair_bot m.2.1) x bot_le l w))
  exact ⟨by linarith, by linarith [h0_subadd (isSubbundlePair_bot B) ⟨B, m.2.1, le_sup_left⟩ w]⟩

end Fibres

theorem Deg.Near.tr {D E : Deg α} {φ} (n : D.Near Y Y' t h K) (p : Point D E 1 φ) (z : φ ⊥ = ⊥) : E.Near (φ Y) (φ Y') t h K :=
  ⟨p.mem n.left, p.mem n.right, n.big, fun _ m => by simpa using p.near n m (z.trans_le bot_le)⟩

theorem Deg.ApproxSlopeBoundPrice.near {D : Deg α} (p : D.ApproxSlopeBoundPrice Y' δ K) (y : D.C Y) (l : Y ≤ Y') : D.Near Y Y' K (D.d Y' - D.d Y + K * (rk Y' - rk Y) + δ) (2 * K) :=
  ⟨y, p.mem, by linarith [abs_of_nonneg p.nonneg, p.nonneg], fun X x => by
    have := p.le x; rw [dist_eq_two_mul_excess] at this; linarith [mul_nonneg p.nonneg (exc_nonneg Y X)]⟩

theorem Point.vanish {D E : Deg α} {φ ε} (p : Point D E ε φ) (n : D.Near Y Y' t h K) (Lo Hi : α) : (E.weigh [(K.toNNReal, Lo)]).Drops Hi (φ ⊥) t
    (ε * (D.d Y + (t + K) * rk Y + h) + K * (exc Lo (φ Y) + exc Hi (φ Y'))) := ⟨(E.inf · (p.mem D.bot)), fun {T} m l => by
  have z := (abs_nonneg t).trans n.big
  have a := p.near n (E.sup m (p.mem D.bot)) le_sup_right
  grw [excess_sup_le₂, excess_eq_zero₂.2 (p.mono D.bot n.right bot_le), excess_mono₃ l le_rfl, excess_eq_rank_sub_rank_inf₂ (φ Y), inf_comm, p.d_eq n.left, p.rk_eq n.left] at a
  have b := excess_triangle₄ (T ⊓ Lo) ((T ⊔ φ ⊥) ⊓ φ Y) (φ ⊥)
  grw [excess_inf_inf, excess_eq_zero₂.2 le_sup_left, excess_eq_rank_sub_rank_inf₂, excess_of_ge₂ (le_inf le_sup_right (p.mono D.bot n.left bot_le)), inf_right_comm T] at b
  simp only [Deg.weigh, Weights.sum_cons, Weights.sum_nil, Real.coe_toNNReal _ z, exc.eq_def T]
  linear_combination a + K * b + E.super m (p.mem D.bot)⟩

namespace Moving
variable [CompleteSpace α] {R : Direction 𝔣 s} (M : Moving 𝔣 V S Y Y' x D Q) (sub : s ⊆ V.axes)

variable (R t h K) in
def Near : Prop := ∀ᶠ g in Grid.thin c, ∀ k, (R.within M.lifts.fits.wide S).Near (𝔣.tr V g.y (Grid.list k D) Y) (𝔣.value V D Q Y Y' g k) t h K

include sub

theorem near_self (M : Moving 𝔣 V S Y Y x D Q) (n : (R.D V).Near Y Y t h K) : M.Near t h K R := Grid.eventually_good.mono fun g good k => by
  rw [value_self]
  exact Deg.Near.tr (D := R.within V S) ⟨⟨n.left, M.on_left⟩, ⟨n.left, M.on_left⟩, n.big, fun X x => n.le X x.1⟩
    (Direction.Base.point_list R ⟨sub, M.countable, M.sites, by simp⟩ M.lifts.fits good k) tr_bot

theorem near_pole (M : Moving 𝔣 V S Y Y' x D b.B) (o : 𝔣.Off b V Y Y') (n : (R.D V).Near Y Y' t h K) (n' : (R.D V).Near Y Y t h' K) :
    M.Near t ((h + h') / 2) K R := by
  obtain ⟨U, l, o, o', e⟩ := o
  have B : Direction.Base 𝔣 s V (S ∩ U) [] := ⟨sub, M.countable.mono Set.inter_subset_left, Set.subset_inter M.sites l, by simp⟩
  have y : (R.within V (S ∩ U)).C Y := ⟨n.left, by filter_upwards [M.on_left, o] with _ using On.inter⟩
  have y' : (R.within V (S ∩ U)).C Y' := ⟨n.right, by filter_upwards [M.on_right, o'] with _ using On.inter⟩
  filter_upwards [Grid.eventually_good, eventually_val b.alg M.on, eventually_val b.alg e] with g good v v' k
  have P := B.point_list R M.lifts.fits good k
  have N := (B.wide M.lifts.fits).near_pole (v k).1 (On.mono (v' k).2.1 (by simp)) ((v k).2.2.trans b.rk_eq) M.tr_le
    (Deg.Near.tr ⟨y, y', n.big, fun X x => n.le X x.1⟩ P tr_bot) (Deg.Near.tr ⟨y, y, n.big, fun X x => n'.le X x.1⟩ P tr_bot)
  have O {Y} (y) := on_mono (P.mem (Y := Y) y).2 Set.inter_subset_left
  exact ⟨⟨N.left, O y⟩, ⟨N.right, on_sup (O y) (on_inf (O y') (all_const (Class.pow _ (v k).2.1)))⟩, N.big, fun X x => N.le X x.1⟩

theorem down [𝔣.Gridded] (N : M.Near t h K R) (d : Disjoint S F.sites) (n : M.lifts.fits.wide.New F w) (m : M.lifts.fits.wide.New F a) (lt : a < w)
    (mem : (R.D n.vars).C T) (lo : 𝔣.sec F w (𝔣.ev V D Y) ≤ T) (hi : T ≤ 𝔣.sec F w (𝔣.moving V D Q Y Y')) (pos : 0 < δ) :
    ∃ U, (R.D m.vars).C U ∧ 𝔣.sec F a (𝔣.ev V D Y) ≤ U ∧ U ≤ 𝔣.sec F a (𝔣.moving V D Q Y Y') ∧
      rk (𝔣.sec F a (𝔣.moving V D Q Y Y')) - rk U ≤ rk (𝔣.sec F w (𝔣.moving V D Q Y Y')) - rk T ∧
      F.width * ((R.D n.vars).d T - (R.D m.vars).d U + t * (rk T - rk U) + K * (rk (𝔣.sec F w (𝔣.ev V D Y)) - rk (𝔣.sec F a (𝔣.ev V D Y)))) ≤
        (w - a) * ((R.D V).d Y + (t + K) * rk Y + h) + δ := by
  have z := F.width_pos
  obtain ⟨η, p, small⟩ := exists_pos (eventually_mul_le (2 * K * (w - a) * F.width) pos)
  obtain ⟨g, ⟨_ | j, j0, ε⟩, good, thin, N, E, E'⟩ := ((frequently_ε c (sub_pos.2 lt)).and_eventually <| Grid.eventually_good.and <|
    (Grid.tendsto_ε.eventually_lt_const n.pos).and <| N.and <| (M.lower.eventually_excess_atPoint_le d n p).and (M.eventually_excess_atPoint_le d n p)).exists
  · omega
  have k0 := (abs_nonneg t).trans (N 0).big
  simp only [moving_self, value_self] at E
  obtain ⟨J, drops, -, le⟩ := Deg.Drops.block (X := ⊥) (δ := 0) j (fun k _ =>
    ((Direction.Base.point_at R (V := M.lifts.fits.wide) ⟨sub, M.countable, M.sites, by simp⟩ n d good thin k).vanish (N k) (𝔣.sec F w (𝔣.ev V D Y)) _).mono hi
      (h' := g.ε / F.width * ((R.D V).d Y + (t + K) * rk Y + h) + K * (η * g.ε + η * g.ε)) (by
        have := R.tr (M.lifts.fits.shift (Grid.offset Z k)) good.general (sh_of_fin M.left)
        rw [M.lifts.fits.wide_shift] at this
        grw [E k, E' k, rk_tr (sh_of_fin M.left), ← this.2 (this.1.1 (N k).left.1)]; rfl)) fun _ _ => (excess_eq_zero₂.2 bot_le).le
  let ψ := ∑ k ∈ .range (j + 1), g.point k
  have mass : Rules.mass ψ = w - a := by
    rw [show Rules.mass ψ = ∑ k ∈ .range (j + 1), Rules.mass (g.point k) by
      simpa only [Rules.mass, ψ, Finset.sum_apply] using MeasureTheory.integral_finsetSum _ fun k _ => (good.smooth_point k).profile.integrable]
    simp [ε]; field
  have zero {G} (h : G ∈ M.lifts.fits.wide.axes) : (Pi.single F ψ : Axis c → Z → ℝ) G = 0 := Pi.single_eq_of_ne (ne_of_mem_of_not_mem h n.notMem) _
  have f₀ : M.lifts.fits.wide.Fits (Pi.single F ψ) := ⟨fun h => zero h ▸ (Vars.fits_zero _).smooth h, fun h => zero h ▸ (Vars.fits_zero _).lt h⟩
  have f : m.vars.Fits (Pi.single F ψ) := by
    constructor <;> intro G h <;> rcases Finset.mem_insert.1 h with rfl | h
    exacts [by simpa using Smooth.sum fun k _ => good.smooth_point k, f₀.smooth h, by simpa [mass] using n.lt, by simpa [ne_of_mem_of_not_mem h n.notMem] using f₀.lt h]
  have wide : f.wide = n.vars := Vars.ext rfl fun G h => by
    rw [f.wide_w h]; by_cases e : G = F <;> simp [e, mass]
  have S' {X} (h : 𝔣.Mov M.lifts.fits.wide X) (o : 𝔣.LiesOnSites₂ F.sitesᶜ X) : 𝔣.tr m.vars g.y (Pi.single F ψ) (𝔣.sec F a X) = 𝔣.sec F w X ⊓ J := by
    have I := (Fibres.is_sec h o a).tr ((Fibres.is_sec h o a).of_all (sh_sec m h o) |>.mono fun _ => And.left) g.y (Pi.single F ψ)
    rw [I.eq ((Fibres.is_sec h o w).inf (𝔣.is_const ((F.value g.y ψ).pow ι))) (by
      filter_upwards [h, o] with _ h o
      rw [m.tr_sections h.1 o h.2.1 f good.general, f₀.tr_freeze good.general (V' := ∅) (fun _ h => (Finset.notMem_empty _ h).elim) (fun _ h _ => zero h) h.1,
        Vars.tr_rat ⟨Vars.alg_of_moving h.1, by simp [Vars.sites, show (∅ : Vars c).axes = ∅ from rfl]⟩, Pi.single_eq_same, mass, add_sub_cancel, pow_inf]; ac_rfl)]
    refine eq_of_forall_le_iff fun U => le_inf_iff.trans ((and_congr_right fun l => ?_).trans le_inf_iff.symm)
    have l := le_const.1 (l.trans (le_ambient_pow (sh_sec n h o)))
    simp only [le, atPoint, bot_inf_eq, bot_sup_eq, le_const, ← Finset.mem_range_succ_iff, ← Finset.eventually_all]
    refine eventually_congr (l.mono fun _ l => ?_)
    simp only [n.newVars_ambient, pow_inf, le_inf_iff] at l ⊢
    simp only [l, true_and, and_true, ψ, ← good.inf_J]; simp only [pow_finsetInf, Finset.le_inf_iff]
  have sh := sh_sec m M.moving_grid (M.off d)
  have Hi := S' M.moving_grid (M.off d)
  obtain ⟨U, u, e⟩ := exists_tr_eq (T := T ⊓ J) f good.general (wide ▸ R.sh (drops.mem mem))
    (((inf_le_inf_right J hi).trans Hi.ge).trans (tr_le_const sh))
  have r := R.tr f good.general u
  rw [wide, e] at r
  have C := r.1.1 (drops.mem mem)
  have sh' := sh_sec m (moving_ev M.lifts M.left) (M.off_ev d)
  have Lo := S' (moving_ev M.lifts M.left) (M.off_ev d)
  refine ⟨U, C, le_of_tr sh' u (Lo.trans_le (e ▸ inf_le_inf_right J lo)), le_of_tr u sh (e.trans_le (Hi ▸ inf_le_inf_right J hi)), ?_, ?_⟩
  · have := excess_inf_right_le (𝔣.sec F w (𝔣.moving V D Q Y Y')) T J
    rwa [excess_of_ge₂ hi, excess_of_ge₂ (inf_le_inf_right J hi), ← Hi, ← e, rk_tr sh, rk_tr u] at this
  have A := drops.le mem le_rfl
  simp only [Deg.weigh, Weights.sum_cons, Weights.sum_nil, Real.coe_toNNReal _ k0, excess_eq_rank_sub_rank_inf₂ T] at A
  rw [inf_right_comm T, inf_eq_right.2 lo, ← Lo, ← e, rk_tr sh', rk_tr u, e, r.2 C, ε] at A
  grw [← small]
  exact ((mul_le_mul_of_nonneg_left A z.le).trans_eq (by push_cast; field)).trans_eq' (by ring)

end Moving
end GaussianFoundations.Points.Construction.Peel
