import Gln.GaussianModel.RationalPoints.Construction.Peeling.EulerCharacteristicExistence

noncomputable section
namespace GaussianFoundations.Points.Construction.Peel
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} {α : Type} [Lattice α] [OrderBot α] [RankLattice α]
  [c.Spectral] [c.spectrum.Growth] {𝔣 : Fibres ι c α} {s : Finset (Axis c)} {V : Vars c} {S : Set Site} {T X Y Y' : α} {F G : Axis c}
  {x : Axis c → c.spectrum.N} {D : Axis c → Z → ℝ} {Q : L.Sub Unit} {b : Pole c} {a w δ μ t h h' K : ℝ}
open Peel.Fibres

namespace Direction
variable [𝔣.Gridded] [CompleteSpace α] {R : Direction 𝔣 s} {r σ : ℕ → ℝ} {B χ χ' : ℝ}

variable (R) in
def quot (f : V.Fits D) (b : Pole c) (Y Y' : α) (a : ℝ) : ℝ := 2 * (R.degree f.wide (𝔣.moving V D b.B Y Y') (a + b.order + V.ν D) - R.q f Y (a + b.order))

theorem _root_.GaussianFoundations.Points.Construction.Peel.Deg.exists_near {D : Deg α} (y : D.C Y) (y' : D.C Y') (l : Y ≤ Y') (t : ℝ) (p : 0 < δ) :
    ∃ K, D.Near Y Y' t (D.h0 Y Y' t + δ) K ∧ D.Near Y Y t δ K :=
  let ⟨K, a, b⟩ := ((Deg.price_eventually_slopeTailBound y (half_pos p)).and (Deg.price_eventually_slopeTailBound y' (half_pos p))).exists
  ⟨K + |t|, ⟨y, y', le_add_of_nonneg_left a.nonneg, fun _ x => by linarith [a.between b l x t]⟩, y, y, le_add_of_nonneg_left a.nonneg, fun _ x => by
    linarith [a.between a le_rfl x t, show D.h0 Y Y t = 0 from D.hn.h0_self y t]⟩

theorem _root_.GaussianFoundations.Points.Construction.Peel.Moving.frequently_grid (M : Moving 𝔣 V S Y Y' x D b.B) (o : 𝔣.Off b V Y Y') (d : Disjoint S F.sites)
    (n : M.lifts.fits.wide.New F w) (e : w = a + b.order + V.ν D) (N : ℕ) (p : 0 < δ) : ∃ᶠ g in Grid.thin c, ∃ m : ℕ, 0 < m ∧ g.ε = 1 / (m : ℝ) ∧ g.Good ∧ g.ε < w ∧
      (∀ k, exc (𝔣.sec F w (𝔣.ev V D Y)) (𝔣.atPoint M.lifts.fits.wide F w g k (𝔣.tr V g.y (Grid.list k D) Y)) ≤ δ / m) ∧
      (∀ k, exc (𝔣.sec F w (𝔣.moving V D b.B Y Y')) (𝔣.atPoint M.lifts.fits.wide F w g k (𝔣.value V D b.B Y Y' g k)) ≤ δ / m) ∧
      ∀ i ≤ N, ∀ T ≤ 𝔣.sec F w (𝔣.moving V D b.B Y Y'), (∀ k < i * m, T ≤ 𝔣.atPoint M.lifts.fits.wide F w g k (𝔣.tr V g.y (Grid.list k D) Y)) →
        rk T ≤ rk (𝔣.sec F w (𝔣.ev V D Y)) + 𝔣.h0 V x Y Y' (a - i) / (2 * F.width) + δ := by
  refine (frequently_ε c one_pos).mp ?_
  filter_upwards [Grid.eventually_good, Grid.tendsto_ε.eventually_lt_const n.pos, M.lower.eventually_excess_atPoint_le d n p, M.eventually_excess_atPoint_le d n p, M.rk_le d n p (o.h0_eq M) N]
    with g good thin E E' K ⟨m, z, ε⟩
  have I (i : ℕ) : (i * m : ℕ) * g.ε = i := by rw [ε]; push_cast; field
  refine ⟨m, z, ε, good, thin, by simpa [ε, div_eq_mul_inv] using E, by simpa [ε, div_eq_mul_inv] using E', fun i l T u v =>
    (K _ (by rwa [I, Nat.cast_le]) T u v).trans_eq ?_⟩
  rw [I, show w - i - V.ν D - b.order = a - i by linarith]; ring

theorem _root_.GaussianFoundations.Points.Construction.Peel.Series.blocks {E : Deg α} {h n : ℝ → ℝ} {u : ℝ} (k : Series σ h n B) (z : 0 < u) (small : Tendsto n atTop (𝓝 0))
    (H : E.Blocks Y Y' σ (fun i => h (σ i) / u) fun i => n i / u) (m : E.C T) (lo : Y ≤ T) (hi : T ≤ Y') :
    E.C Y ∧ u * (E.d T - E.d Y) ≤ σ 0 * (u * (rk T - rk Y)) + B :=
  (H.le (B := B / u) k.mono (by simpa using (small.comp tendsto_natCast_atTop_atTop).div_const u)
    (k.le.mono fun N l => by grw [← l]; simp [Finset.sum_div, add_div, mul_div_assoc]) m lo hi).imp_right fun l =>
      (mul_le_mul_of_nonneg_left l z.le).trans_eq (by field)

variable (sub : s ⊆ V.axes)
include sub

theorem deg_le (M : Moving 𝔣 V S Y Y' x D b.B) (o : 𝔣.Off b V Y Y') (d : Disjoint S F.sites) (n : M.lifts.fits.wide.New F w) (e : w = a + b.order + V.ν D)
    (y : (R.D V).C Y) (y' : (R.D V).C Y') (k : Series σ (fun s => (R.D V).h0 Y Y' (-s)) (fun i => 𝔣.h0 V x Y Y' (a - i)) B)
    (m : (R.D n.vars).C T) (lo : 𝔣.sec F w (𝔣.ev V D Y) ≤ T) (hi : T ≤ 𝔣.sec F w (𝔣.moving V D b.B Y Y')) : (R.D n.vars).C (𝔣.sec F w (𝔣.ev V D Y)) ∧
    2 * F.width * ((R.D n.vars).d T - (R.D n.vars).d (𝔣.sec F w (𝔣.ev V D Y))) ≤ σ 0 * (2 * F.width * (rk T - rk (𝔣.sec F w (𝔣.ev V D Y)))) + B := by
  have z := F.width_pos
  refine k.blocks (by positivity) ((Fibres.tendsto_h0 M.left M.right M.le).comp (tendsto_atBot_add_const_left _ a tendsto_neg_atTop_atBot))
    (.of_points fun N δ p => ?_) m lo hi
  choose K N₁ N₂ using fun i => Deg.exists_near y y' M.le (-σ i) (show 0 < F.width * δ / 2 by positivity)
  obtain ⟨η, q, e₁, e₂⟩ := exists_pos ((eventually_mul_le 1 p).and ((Finset.range N).eventually_all.2 fun i _ => eventually_mul_le (K i) (half_pos p)))
  obtain ⟨g, ⟨m, m0, ε, good, thin, E, E', H⟩, near⟩ := ((M.frequently_grid o d n e N q).and_eventually
    ((Finset.range N).eventually_all.2 fun i _ => M.near_pole sub o (N₁ i) (N₂ i))).exists
  refine ⟨m, _, m0, fun k l => ⟨?_, (E k).trans (by gcongr; linarith)⟩, fun i l T u v => (H i l T u v).trans (by linarith)⟩
  have i := Finset.mem_range.2 ((Nat.div_lt_iff_lt_mul m0).2 l)
  have N := near _ i k
  have := (abs_nonneg _).trans N.big
  refine ((Base.point_at R (V := M.lifts.fits.wide) ⟨sub, M.countable, M.sites, by simp⟩ n d good thin k).drops N.left N.right le_sup_left N.big N.le _).mono le_rfl ?_
  grw [E' k, ε, ← mul_div_assoc (K _), e₂ _ i]; exact le_of_eq (by field)

theorem exists_start (M : Moving 𝔣 V S Y Y' x D b.B) (o : 𝔣.Off b V Y Y') (d : Disjoint S F.sites) (z : 0 ≤ b.order) (n : M.lifts.fits.wide.New F (a + V.ν D))
    (m : M.lifts.fits.wide.New F w) (e : w = a + V.ν D + b.order) (f : ∀ w, R.Finite M.lifts.fits.wide (𝔣.ev V D Y) w) (f' : ∀ w, R.Finite M.lifts.fits.wide (𝔣.ev V D Y') w) :
    ∃ T, (R.D m.vars).C T ∧ 𝔣.sec F w (𝔣.ev V D Y) ≤ T ∧ T ≤ 𝔣.sec F w (𝔣.moving V D b.B Y Y') ∧
      F.width * rk T = 𝔣.h0 V x ⊥ Y (a + b.order) + (𝔣.h0 V x ⊥ Y' a - 𝔣.h0 V x ⊥ Y a) / 2 ∧
      R.q M.lifts.fits Y (a + b.order) + (R.q M.lifts.fits Y' a - R.q M.lifts.fits Y a) / 2 ≤ F.width * (R.D m.vars).d T := by
  subst e
  obtain ⟨U, l, o, o', oB⟩ := o
  have u := F.width_pos
  have oF := On.compl M.on d.symm
  let P (Y) := 𝔣.ev V D Y ⊓ 𝔣.const (b.B.pow ι)
  have H {Y} (M : Moving 𝔣 V S Y Y x D b.B) (o : 𝔣.LiesOnSites₂ U Y) (f : ∀ w, R.Finite M.lifts.fits.wide (𝔣.ev V D Y) w) :
      𝔣.Mov M.lifts.fits.wide (P Y) ∧ 𝔣.LiesOnSites₂ F.sitesᶜ (P Y) ∧ (R.D m.vars).C (𝔣.sec F (a + V.ν D + b.order) (P Y)) ∧
      F.width * rk (𝔣.sec F (a + V.ν D + b.order) (P Y)) = 𝔣.h0 V x ⊥ Y a / 2 ∧
      F.width * (R.D m.vars).d (𝔣.sec F (a + V.ν D + b.order) (P Y)) = R.q M.lifts.fits Y a / 2 := by
    have h := moving_ev M.lifts M.left
    have O := on_inf (M.off_ev d) (all_const (Class.pow _ oF))
    obtain ⟨C, e⟩ := R.pole n m z h l (on_ev M.lifts.fits (sh_of_fin M.left) l o) oB (M.off_ev d) oF (f _ m (M.off_ev d))
    refine ⟨moving_inf_pole h l oB, O, C, 𝔣.general ?_, by rw [q, (degree_eq (V := M.lifts.fits.wide) sub n h (M.off_ev d) (f _ n (M.off_ev d))).2, ← e]; ring⟩
    filter_upwards [(is_sec (moving_inf_pole h l oB) O (a + V.ν D + b.order)).rk, ((is_ev (sh_of_fin M.left) D).inf (𝔣.is_const (b.B.pow ι))).1, M.ready d, o,
      h0_general fin_bot M.left bot_le, 𝔣.is_bot.1, M.left] with p r e y o N z h
    have A := adds_pow_sub (isSubbundlePair_bot y.2.2) b.bdl (On.indep_compl (Class.prod _ (Class.bot _) (M.lifts.fits.on_ev (V.moving_of_subsheaf y.1) l o)) oB)
    rw [bot_inf_eq] at A
    rw [r, e, F.rk_Γ_T (Class.inf _ y.2.1 (Class.pow F.Off ⟨b.alg, oF⟩)) m.lt.le, b.h0_of_adds A, ← N, z, M.lifts.h0_bot_eq y.1 h.2, add_sub_cancel_right]; ring
  obtain ⟨h₁, o₁, C₁, r₁, d₁⟩ := H M.lower o f
  obtain ⟨h₂, o₂, C₂, r₂, d₂⟩ := H M.upper o' f'
  have h₀ := moving_ev M.lifts M.left
  have C := f _ m (M.off_ev d)
  have i := (R.D m.vars).super C C₂
  have j := rk_sup_add_inf (𝔣.sec F (a + V.ν D + b.order) (𝔣.ev V D Y)) (𝔣.sec F (a + V.ν D + b.order) (P Y'))
  rw [← sec_inf h₀ h₂ (M.off_ev d) o₂, ← inf_assoc, inf_eq_left.2 M.ev_le] at i j
  refine ⟨_, Deg.sup _ C C₂, le_sup_left, sup_le (M.sec_le d) (sec_mono h₂ M.moving_grid o₂ (M.off d) le_sup_right), ?_, ?_⟩
  · have := rk_sec M.lifts M.left m (on_mono M.on_left d.subset_compl_right)
    rw [show a + V.ν D + b.order - V.ν D = a + b.order by ring] at this; linear_combination F.width * j + this + r₂ - r₁
  · rw [q, add_right_comm a, (degree_eq (V := M.lifts.fits.wide) sub m h₀ (M.off_ev d) C).2]; linear_combination F.width * i + d₁ - d₂

variable (d : V.Lifts x D) (y : R.Moderate V x Y r) (y' : R.Moderate V x Y' r) (le : Y ≤ Y')
include y y' le

theorem exists_peeled : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ {b : Pole c} {S F} {θ : ℝ} {i j : ℕ} (_ : Moving 𝔣 V S Y Y' x D b.B) (n : d.fits.wide.New F (i + θ + b.order + V.ν D)),
    𝔣.Off b V Y Y' → Disjoint S F.sites → 0 ≤ b.order → 0 ≤ θ → 0 < i → i ≤ j → j + θ + b.order + V.ν D < F.width →
      ∃ T, (R.D n.vars).C T ∧ T ≤ 𝔣.sec F (i + θ + b.order + V.ν D) (𝔣.moving V D b.B Y Y') ∧
        F.width * (rk (𝔣.sec F (i + θ + b.order + V.ν D) (𝔣.moving V D b.B Y Y')) - rk T) ≤ e j ∧
        R.q d.fits Y (j + θ + b.order) + (R.q d.fits Y' (j + θ) - R.q d.fits Y (j + θ)) / 2 - (j - i) * ((R.D V).d Y + (R.D V).d Y') / 2 - e i - e j ≤
          F.width * (R.D n.vars).d T := by
  obtain ⟨δ, s₁, p⟩ := y.price; obtain ⟨δ', s₂, p'⟩ := y'.price
  let G (i : ℕ) := 3 * 𝔣.h1 V x ⊥ Y i + 𝔣.h1 V x ⊥ Y' i
  have tail : Tail r G := by convert ((y.below.add y.below).add y.below).add y'.below using 2; ring
  let Ψ (N) := ∑ i ∈ .range N, ((δ' i + δ i) / 2 + (r (i + 1) - r i) * G (i + 1))
  obtain ⟨Ω, lim⟩ : ∃ Ω, Tendsto Ψ atTop (𝓝 Ω) := ⟨_, (((s₂.add s₁).div_const 2).add tail.sum).tendsto_sum_tsum_nat⟩
  have G0 := (((Fibres.tendsto_h1 fin_bot y.fin bot_le).const_mul 3).add (Fibres.tendsto_h1 fin_bot y'.fin bot_le)).comp tendsto_natCast_atTop_atTop
  refine ⟨fun i => G i + r i * G i + |Ψ i - Ω| + (i : ℝ)⁻¹, by simpa using ((G0.add tail.small).add (lim.sub_const Ω).abs).add tendsto_inv_atTop_nhds_zero_nat, ?_⟩
  intro b S F θ i j M n o dis z θ0 i0 ij lt
  have u := F.width_pos; have ν0 := ν_nonneg d.fits; have j0 := i0.trans_le ij
  have N {k : ℕ} (a : 0 < k) (l : k ≤ j) : d.fits.wide.New F (k + θ + b.order + V.ν D) := ⟨n.disjoint, n.notMem, by positivity, by grw [l]; exact lt⟩
  have e₁ := Fibres.h1_nonneg fin_bot y.fin bot_le; have e₂ := Fibres.h1_nonneg fin_bot y'.fin bot_le
  let t (k : ℕ) (T : α) := F.width * rk T + 3 * 𝔣.h1 V x ⊥ Y (k + θ + b.order) - 𝔣.h0 V x ⊥ Y (k + θ + b.order) - (𝔣.deg V x Y' - 𝔣.deg V x Y + (k + θ) * (rk Y' - rk Y)) / 2
  have up {k} (a : 0 < k) (l : k ≤ j) : t k (𝔣.sec F (k + θ + b.order + V.ν D) (𝔣.moving V D b.B Y Y')) ≤ 3 * 𝔣.h1 V x ⊥ Y (k + θ + b.order) + 𝔣.h1 V x ⊥ Y' (k + θ) / 2 := by
    have := Fibres.h1_quot_le y.fin y'.fin le (k + θ)
    rw [Fibres.h1] at this; simp only [t]; linarith [(o.rk_mem M dis (N a l)).2]
  have anti (k : ℕ) := And.intro (Fibres.h1_anti fin_bot y.fin bot_le (show (k : ℝ) ≤ k + θ + b.order by linarith)) <|
    And.intro (Fibres.h1_anti fin_bot y.fin bot_le (le_add_of_nonneg_right (a := (k : ℝ)) θ0)) (Fibres.h1_anti fin_bot y'.fin bot_le (le_add_of_nonneg_right (a := (k : ℝ)) θ0))
  have up' {k T} (a : 0 < k) (l : k ≤ j) (h : T ≤ 𝔣.sec F (k + θ + b.order + V.ν D) (𝔣.moving V D b.B Y Y')) : t k T ≤ G k := by
    refine le_trans (by simp only [t]; gcongr) ((up a l).trans ?_); simp only [G]; linarith [anti k, e₂ k]
  obtain ⟨η, η0, small⟩ := exists_pos (eventually_mul_le (j - i) (show 0 < (i : ℝ)⁻¹ by positivity))
  suffices ∃ T, (R.D (N i0 ij).vars).C T ∧ 𝔣.sec F (i + θ + b.order + V.ν D) (𝔣.ev V D Y) ≤ T ∧ T ≤ 𝔣.sec F (i + θ + b.order + V.ν D) (𝔣.moving V D b.B Y Y') ∧
      F.width * (rk (𝔣.sec F (i + θ + b.order + V.ν D) (𝔣.moving V D b.B Y Y')) - rk T) ≤ G j ∧
      R.q d.fits Y (j + θ + b.order) + (R.q d.fits Y' (j + θ) - R.q d.fits Y (j + θ)) / 2 - (j - i) * (((R.D V).d Y + (R.D V).d Y') / 2 + η) - r j * G j - Ψ j ≤
        F.width * (R.D (N i0 ij).vars).d T + r i * t i T - Ψ i from this.imp fun T ⟨C, _, hi, a, h⟩ => by
    have g (k) : 0 ≤ G k := by simp only [G]; linarith [e₁ k, e₂ k]
    have := inv_nonneg.2 (j.cast_nonneg (α := ℝ))
    exact ⟨C, hi, by linarith [mul_nonneg (p j).nonneg (g j), abs_nonneg (Ψ j - Ω)],
      by linarith [mul_le_mul_of_nonneg_left (up' i0 ij hi) (p i).nonneg, g i, g j, le_abs_self (Ψ j - Ω), neg_le_abs (Ψ i - Ω)]⟩
  clear n small
  induction ij using Nat.decreasingInduction with
  | self =>
    obtain ⟨T, C, lo, hi, e, h⟩ := exists_start sub (a := j + θ) M o dis z ⟨(N j0 le_rfl).disjoint, (N j0 le_rfl).notMem, by positivity, by linarith⟩ (N j0 le_rfl)
      (by ring) (y.finite sub d) (y'.finite sub d)
    have E : t j T = 3 * 𝔣.h1 V x ⊥ Y (j + θ + b.order) + (𝔣.h1 V x ⊥ Y' (j + θ) - 𝔣.h1 V x ⊥ Y (j + θ)) / 2 := by simp only [t, e, h1_bot]; ring
    have a := up j0 le_rfl
    refine ⟨T, C, lo, hi, by simp only [t, G] at a E ⊢; linarith [anti j, e₁ j, e₂ j], ?_⟩
    linarith [mul_le_mul_of_nonneg_left (show -G j ≤ t j T by simp only [G]; linarith [anti j, e₁ j, e₂ j, e₂ (j + θ), e₁ (j + θ + b.order)]) (p j).nonneg]
  | of_succ k l H =>
    obtain ⟨T, C, lo, hi, e, h⟩ := H k.succ_pos
    obtain ⟨U, C', lo', hi', e', h'⟩ := M.down sub (M.near_pole sub o ((p' k).near y.price.mem le) ((p k).near y.price.mem le_rfl)) dis (N k.succ_pos l) (N i0 l.le)
      (by simp) C lo hi η0
    refine ⟨U, C', lo', hi', by grw [e', e], ?_⟩
    have A := mul_le_mul_of_nonneg_left (up' k.succ_pos l hi) (sub_nonneg.2 (tail.mono (k.le_add_right 1)))
    have r₁ := rk_sec d y.fin (N k.succ_pos l) (on_mono M.on_left dis.subset_compl_right)
    have r₂ := rk_sec d y.fin (N i0 l.le) (on_mono M.on_left dis.subset_compl_right)
    generalize (R.D (N k.succ_pos l).vars).d T = v at h h'
    simp only [Ψ, Finset.sum_range_succ, t, h1_bot, add_sub_cancel_right, Nat.cast_succ, Nat.succ_eq_add_one] at h h' A r₁ r₂ ⊢
    linear_combination h + h' + A - 2 * r k * (r₁ - r₂)

theorem eventually_le_degree (t : Tendsto (fun a => R.q d.fits Y a - a * (R.D V).d Y) atTop (𝓝 χ))
    (t' : Tendsto (fun a => R.q d.fits Y' a - a * (R.D V).d Y') atTop (𝓝 χ')) (pos : 0 < δ) : ∀ᶠ a in atTop, ∀ b : Pole c, 0 ≤ b.order → 𝔣.Off b V Y Y' →
      R.Finite d.fits.wide (𝔣.moving V D b.B Y Y') (a + b.order + V.ν D) ∧
        (a + b.order) * (R.D V).d Y + χ + (a * ((R.D V).d Y' - (R.D V).d Y) + χ' - χ) / 2 - δ ≤ R.degree d.fits.wide (𝔣.moving V D b.B Y Y') (a + b.order + V.ν D) := by
  obtain ⟨e, lim, H⟩ := exists_peeled sub d y y' le
  filter_upwards [eventually_ge_atTop 0, tendsto_nat_floor_atTop.eventually ((lim.eventually_le_const pos).and (eventually_gt_atTop 0))] with a a0 h b z o
  obtain ⟨i, θ, ⟨small, i0⟩, θ0, rfl⟩ : ∃ (i : ℕ) (θ : ℝ), (e i ≤ δ ∧ 0 < i) ∧ 0 ≤ θ ∧ a = i + θ := ⟨_, _, h, sub_nonneg.2 (Nat.floor_le a0), by ring⟩
  obtain ⟨S, M⟩ := o.moving d y.fin y'.fin le
  have := ν_nonneg d.fits
  obtain ⟨F, dis, n⟩ := M.exists_axis (i + θ + b.order + V.ν D)
  have n := n (by positivity) le_rfl
  refine (fun {v : ℝ} (h : _ ∧ v / F.width ≤ _) => (degree_eq (V := d.fits.wide) sub n M.moving_grid (M.off dis) h.1).imp_right
    fun e => ((div_le_iff₀' F.width_pos).1 h.2).trans e.ge) (Deg.of_near _ fun ε p => ⟨_, and_assoc.1 ⟨?_, (dist_self _).trans_le p.le⟩⟩)
  by_contra! bad
  obtain ⟨K, k⟩ := R.axis n sub M.moving_grid (M.off dis) bad
  have J := tendsto_atTop_add_const_right _ θ (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨j, l, big⟩ := ((eventually_ge_atTop i).and <| (((t.comp (tendsto_atTop_add_const_right _ b.order J)).add (((t'.sub t).comp J).div_const 2)).sub
    (lim.const_mul (1 + |K|))).eventually_const_lt (sub_lt_self _ (mul_pos F.width_pos p))).exists
  obtain ⟨G, dis', m⟩ := M.exists_axis (j + θ + b.order + V.ν D)
  have := i0.trans_le l
  obtain ⟨T, C, hi, r, h⟩ := H M (m n.pos (by grw [l])) o dis' z θ0 i0 l (m (by positivity) le_rfl).lt
  have k := k _ (M.off dis') C hi
  rw [mul_sub F.width, mul_div_cancel₀ _ F.width_pos.ne'] at k
  dsimp only [Function.comp] at big
  linarith [mul_le_mul (le_abs_self K) r (mul_nonneg G.width_pos.le (sub_nonneg.2 (rk_mono hi))) (abs_nonneg K)]

theorem finite_moving (t : Tendsto (fun a => R.q d.fits Y a - a * (R.D V).d Y) atTop (𝓝 χ)) (t' : Tendsto (fun a => R.q d.fits Y' a - a * (R.D V).d Y') atTop (𝓝 χ'))
    (z : 0 ≤ b.order) (o : 𝔣.Off b V Y Y') (w) : R.Finite d.fits.wide (𝔣.moving V D b.B Y Y') w := by
  obtain ⟨a, h, l⟩ := ((eventually_le_degree sub d y y' le t t' one_pos).and (eventually_ge_atTop w)).exists
  obtain ⟨S, M⟩ := o.moving d y.fin y'.fin le
  obtain ⟨K, n, n'⟩ := Deg.exists_near y.price.mem y'.price.mem le 0 one_pos
  exact (h b z o).1.of_le sub M (M.near_pole sub o n n') (by linarith [ν_nonneg d.fits])

omit y y' in
theorem quot_sub_le (f : 𝔣.Fin V x Y) (f' : 𝔣.Fin V x Y') (y : (R.D V).C Y) (y' : (R.D V).C Y') (m : 0 ≤ μ)
    (fin : ∀ b : Pole c, 0 ≤ b.order → 𝔣.Off b V Y Y' → ∀ w, R.Finite d.fits.wide (𝔣.moving V D b.B Y Y') w)
    (lim : Tendsto (fun a => R.q d.fits Y a - R.q d.fits Y (a - μ)) atTop (𝓝 (μ * (R.D V).d Y))) (a t : ℝ) (pos : 0 < δ) :
    ∀ᶠ b : Pole c in comap Pole.order atTop, 𝔣.Off b V Y Y' →
      R.quot d.fits b Y Y' a - R.quot d.fits b Y Y' (a - μ) + t * (𝔣.h0 V x Y Y' a - 𝔣.h0 V x Y Y' (a - μ)) ≤ μ * (R.D V).h0 Y Y' t + δ := by
  obtain ⟨η, p, small⟩ := exists_pos (eventually_mul_le (2 * μ + 6) pos)
  obtain ⟨K, N, N'⟩ := Deg.exists_near y y' le t p
  have J (a : ℝ) := tendsto_atTop_add_const_left _ a (tendsto_comap (f := Pole.order (c := c)))
  have E := ((Fibres.tendsto_h1 fin_bot f bot_le).const_mul (2 * K)).eventually_le_const (lt_add_of_pos_right _ p)
  filter_upwards [tendsto_comap.eventually_ge_atTop 0, (J a).eventually (E.and (lim.eventually_const_le (sub_lt_self _ p))),
    (J (a - μ)).eventually (E.and (eventually_gt_atTop 0))] with b z ⟨e₁, l⟩ ⟨e₂, w0⟩ o
  obtain ⟨S, M⟩ := o.moving d f f' le
  have := ν_nonneg d.fits
  obtain ⟨F, dis, n⟩ := M.exists_axis (a + b.order + V.ν D)
  have n₁ := n (by linarith) le_rfl; have n₂ := @n (a - μ + b.order + V.ν D) (by linarith) (by linarith)
  have H := (down sub M (M.near_pole sub o N N') dis n₁ n₂.pos (by linarith) (fin b z o _)).2
  have A {v e : ℝ} (h : v ∈ Set.Icc (-e) 0) : |t * (v + e)| ≤ K * e := by grw [abs_mul, N.big]; exact mul_le_mul_of_nonneg_left (by grind) ((abs_nonneg t).trans N.big)
  have r₁ := abs_le.1 (A (o.rk_mem M dis n₁)); have r₂ := abs_le.1 (A (o.rk_mem M dis n₂))
  rw [add_sub_right_comm] at l
  simp only [add_sub_cancel_right, h1_bot, quot] at H r₁ r₂ e₁ e₂ ⊢; linarith

theorem le_quot (t : Tendsto (fun a => R.q d.fits Y a - a * (R.D V).d Y) atTop (𝓝 χ)) (t' : Tendsto (fun a => R.q d.fits Y' a - a * (R.D V).d Y') atTop (𝓝 χ'))
    (k : Series σ ((R.D V).h1 Y Y') (fun i => 𝔣.h1 V x Y Y' (a + i)) B) (pos : 0 < δ) : ∀ᶠ b : Pole c in comap Pole.order atTop, 𝔣.Off b V Y Y' →
      a * ((R.D V).d Y' - (R.D V).d Y) + (χ' - χ) - (σ 0 * 𝔣.h1 V x Y Y' a + B) - δ ≤ R.quot d.fits b Y Y' a := by
  have p : 0 < δ / 6 := by positivity
  obtain ⟨N, sum, A, e⟩ := (k.le.and <| (tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop).eventually <| (eventually_le_degree sub d y y' le t t' p).and
    (((Fibres.tendsto_h1 y.fin y'.fin le).const_mul (σ 0)).eventually_const_le (sub_lt_self _ p))).exists
  obtain ⟨η, z, small⟩ := exists_pos (eventually_mul_le N p)
  filter_upwards [tendsto_comap.eventually_ge_atTop 0, (tendsto_atTop_add_const_left _ (a + N) tendsto_comap).eventually (t.eventually_le_const (lt_add_of_pos_right _ p)),
    (Finset.range N).eventually_all.2 fun i _ => quot_sub_le sub d le y.fin y'.fin y.price.mem y'.price.mem zero_le_one (fun _ => finite_moving sub d y y' le t t')
      (tendsto_increment t 1) (a + (i + 1)) (σ i) z] with b z l H o
  have H := Finset.sum_le_sum (s := .range N) (f := fun i =>
      (fun i : ℕ => R.quot d.fits b Y Y' (a + i) - i * ((R.D V).d Y' - (R.D V).d Y + η) + σ i * 𝔣.h1 V x Y Y' (a + i)) (i + 1) -
        (R.quot d.fits b Y Y' (a + i) - i * ((R.D V).d Y' - (R.D V).d Y + η) + σ i * 𝔣.h1 V x Y Y' (a + i)))
    (g := fun i => (R.D V).h1 Y Y' (σ i) + (σ (i + 1) - σ i) * 𝔣.h1 V x Y Y' (a + (i + 1))) fun i m => by
      have := H i m o
      rw [show a + (i + 1) - 1 = a + i by ring] at this; simp only [Fibres.h1, Deg.h1_eq, Nat.cast_succ]; linarith
  rw [Finset.sum_range_sub fun i : ℕ => R.quot d.fits b Y Y' (a + i) - i * ((R.D V).d Y' - (R.D V).d Y + η) + σ i * 𝔣.h1 V x Y Y' (a + i), quot, Nat.cast_zero, add_zero] at H
  linarith [(A b z o).2, mul_le_mul_of_nonneg_right (k.mono N.zero_le) (Fibres.h1_nonneg y.fin y'.fin le (a + N))]

omit y y' in
theorem quot_le (f : 𝔣.Fin V x Y) (f' : 𝔣.Fin V x Y') (y : (R.D V).ApproxSlopeBoundPrice Y 0 K) (y' : (R.D V).C Y') (o : 𝔣.Off b V Y Y')
    (fin : R.Finite d.fits.wide (𝔣.moving V D b.B Y Y') (a + b.order + V.ν D)) (z : 0 < a + b.order) : R.quot d.fits b Y Y' a ≤ K * 𝔣.h0 V x Y Y' a := by
  obtain ⟨S, M⟩ := o.moving d f f' le
  obtain ⟨F, dis, n⟩ := M.exists_axis (a + b.order + V.ν D)
  have n := n (by linarith [ν_nonneg d.fits]) le_rfl
  have C := fin n (M.off dis)
  obtain ⟨C', h⟩ := deg_le sub M o dis n rfl y.mem y' (.const (B := K) (y.h0_le y' le)) C (M.sec_le dis) le_rfl
  have := y.nonneg
  rw [quot, q, (degree_eq (V := d.fits.wide) sub n M.moving_grid (M.off dis) C).2, (degree_eq (V := d.fits.wide) sub n (moving_ev d f) (M.off_ev dis) C').2]
  have e := rk_sec d f n (on_mono M.on_left dis.subset_compl_right)
  rw [add_sub_cancel_right] at e; linear_combination h + 2 * K * (o.rk_mem M dis n).2 - 2 * K * e

end Direction
end GaussianFoundations.Points.Construction.Peel
