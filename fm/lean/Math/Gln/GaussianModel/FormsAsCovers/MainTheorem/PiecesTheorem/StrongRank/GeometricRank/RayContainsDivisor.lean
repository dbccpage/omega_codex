import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.BaseDivisorRoot
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Poles.MixedPolytopes

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open GaussianFoundations.Laurent Grand.Variety Filter Topology Model Model.Over Yoneda Yoneda.Sites
open Summit.Main (Given Choices)
open Grand.Limit (Divisors majorant)
open FormsAsCovers.Graph (graph)
open FormsAsCovers.Period.Over (extra)

local notation "Cvx" => Grand.Limit.IsConvex

variable {G : Given} {C : Choices G} {s θ : ℝ} {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {π : P → C.T.P} {u : C.T.P → ℝ}

section
variable {Y : GaussianFoundations.Flow} {τ : C.T.P → (Y → ℝ) →ₗ[ℝ] ℝ} (lies : Summit.Cover.Lies (C.pr · |>.det) τ)
include lies

theorem order_le {φ} {W : ℝ → ℝ} {p σ} (mem : φ ∈ Summit.Cover.mild Y) (cont : Continuous W) (le : ∀ y, |Y.pos y - s| ≤ 1 / 2 → φ y ≤ W (Y.pos y)) (near : |σ - -s| ≤ 1 / 10)
    (only : ∀ t, graph (C.pr p).det t ≠ 0 → t = σ) : τ p φ ≤ graph (C.pr p).det σ * (Grand.fdeg (Graph.base G.n) * Real.exp σ * W (-σ)) := by
  obtain ⟨M₀, -, top⟩ := Summit.Cover.exists_mild mem
  let e (x : ℝ) := Real.exp (x / 2 - |x|); have e0 (x) : 0 < e x := Real.exp_pos _
  obtain ⟨M, M0, large, low⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop M₀).and (eventually_ge_atTop (-(W (-σ) / e (-σ)))))).exists
  let g (x) := max (min (W x / e x) M) (M * min (5 * |x - s| - 3 / 2) 1)
  have tame : (g * e) ∘ Y.pos ∈ Summit.Cover.mild Y := ⟨2 * M, fun y => (abs_mul ..).trans_le (mul_le_mul (abs_le.2 ⟨le_max_of_le_right (by
    grw [← le_min (c := (-2 : ℝ)) (by linarith only [abs_nonneg (Y.pos y - s)] : _ ≤ 5 * |Y.pos y - s| - 3 / 2) (by norm_num : _ ≤ (1 : ℝ))]; linarith only),
      (max_le (min_le_right ..) (mul_le_of_le_one_right M0 (min_le_right ..))).trans (by linarith only [M0])⟩) (abs_of_pos (e0 _)).le (abs_nonneg _) (by positivity))⟩
  refine ((lies.mono mem tame fun y => (div_le_iff₀ (e0 _)).1 ?_).trans_eq ((lies.plain p (.mul (((cont.div (by fun_prop) (e0 · |>.ne')).min continuous_const).max (by fun_prop)) (by fun_prop)) tame).trans
    (tsum_eq_single σ fun t ne => mul_eq_zero_of_left (not_imp_comm.1 (only t) ne) _))).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((le_div_iff₀ (e0 _)).1 (max_le (min_le_left ..) ?_)) (by positivity)) (Graph.graph_nonneg ..))
  · have most : φ y / e (Y.pos y) ≤ M := ((div_le_iff₀ (e0 _)).2 (le_of_abs_le (top y))).trans large
    obtain l | l := le_total |Y.pos y - s| (1 / 2)
    exacts [le_max_of_le_left (le_min (div_le_div_of_nonneg_right (le y l) (e0 _).le) most), le_max_of_le_right (by rwa [min_eq_right (by linarith only [l]), mul_one])]
  grw [min_le_left, show |-σ - s| ≤ 1 / 10 by clear * - near; grind]; linarith only [low]

variable (C s) in
omit lies in
def ApproximatesThetaUnit : Prop := ∀ δ > 0, ∃ χ, ∀ p σ, Cancel.IsPlain (C.pr p).det → |σ - -s| ≤ 1 / 10 → graph (C.pr p).det σ ≠ 0 →
  |extra (C.T.place p).2 χ - Cancel.positiveProfileUnit (C.pr · |>.det) p| ≤ δ * Cancel.positiveProfileUnit (C.pr · |>.det) p

theorem hasBeams {good} (belts : Summit.Cover.HasUnitProfiles (C.pr · |>.det) τ good) (unit : ∀ ψ u, good ψ u → ∃ χ, u = fun p => extra (C.T.place p).2 χ) (s : ℚ) : ApproximatesThetaUnit C s := fun δ pos => by
  obtain ⟨𝒩, all, thetas, -⟩ := belts
  have d0 := FormsAsCovers.Cover.Link.field_degree_pos (n := Graph.base G.n)
  have cont : Continuous (Summit.Cover.thetaUnitProfile (Graph.base G.n)) := by have := (Graph.GraphBandOrders.decays_profile (Graph.base G.n) 0).choose_spec.continuous; unfold Summit.Cover.thetaUnitProfile; fun_prop
  obtain ⟨x, x0, low⟩ := (isCompact_closedBall (-s : ℝ) (1 / 10)).exists_forall_le' (cont.comp continuous_neg).continuousOn fun σ _ =>
    div_pos (mul_pos (Graph.GraphBandOrders.profile_pos (Graph.GraphBandOrders.le_two _) _) (Real.exp_pos _)) d0
  obtain ⟨k, small⟩ := ((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (10 : ℝ) tendsto_natCast_atTop_atTop)).eventually_le_const (mul_pos pos x0)).exists
  obtain ⟨_, -, _, -, -, -, φ, mild, near, w, mem, eq⟩ := thetas s k
  obtain ⟨χ, rfl⟩ := unit _ w (all _ mem _ le_rfl)
  refine ⟨χ, fun p σ plain close on => ?_⟩
  obtain ⟨only, value⟩ := Cancel.beam_eq_graph_mul_profile (c := (C.pr · |>.det)) (lies.fixed p) plain on
  have a := order_le lies mild (cont.add_const (k + 10 : ℝ)⁻¹) (fun y l => by linarith only [(abs_le.1 (near y l)).2]) close only
  have b := order_le lies (neg_mem mild) (W := fun x => (k + 10 : ℝ)⁻¹ - _) (continuous_const.sub cont) (fun y l => by dsimp; linarith only [(abs_le.1 (near y l)).1]) close only
  have c := mul_le_mul_of_nonneg_left (small.trans (mul_le_mul_of_nonneg_left (low σ close) pos.le)) (mul_nonneg (Graph.graph_nonneg (C.pr p).det σ) (mul_pos d0 (Real.exp_pos σ)).le)
  replace eq := eq p (Graph.isFinite_of_graph (lies.fixed p) on)
  rw [value, show Graph.GraphBandOrders.profile (Graph.base G.n) σ = Grand.fdeg (Graph.base G.n) * Real.exp σ * Summit.Cover.thetaUnitProfile (Graph.base G.n) (-σ) by
    rw [Summit.Cover.thetaUnitProfile, neg_neg, Real.exp_neg]; field_simp]
  rw [map_neg] at b; dsimp only [Function.comp_apply] at c eq
  exact abs_le.2 ⟨by linarith only [b, c, eq], by linarith only [a, c, eq]⟩

end

def further (C : Choices G) (π : P → C.T.P) : Submodule ℚ (P → ℝ) := .span ℚ (.range fun i p => extra (C.T.place (π p)).2 (.single i 1))

theorem exists_small (pulls : Summit.Exact.Pulls π) (cv : Cvx u) (pos : 0 < θ) : ∃ δ > 0, ∀ p, δ * |u (π p)| ≤ θ * majorant p := by
  obtain ⟨m, size⟩ := Divisors.exists_le (pulls cv)
  exact (exists_pos_mul_lt pos m).imp fun δ k => ⟨k.1, fun p => by nlinarith only [show |u (π p)| ≤ _ from size p, k.1, k.2, Grand.Limit.majorant_pos p]⟩

theorem exists_rational (pulls : Summit.Exact.Pulls π) (χ) : ∀ θ > 0, ∃ v ∈ Grand.Limit.units C.T.P, v ∘ π ∈ further C π ∧ ∀ p, |extra (C.T.place (π p)).2 χ - v (π p)| ≤ θ * majorant p := by
  induction χ using Finsupp.induction_linear with intro θ pos
  | zero => exact ⟨0, zero_mem _, (further C π).zero_mem, fun p => by simpa using (mul_pos pos (Grand.Limit.majorant_pos p)).le⟩
  | add _ _ a b =>
    obtain ⟨⟨u, a, x, k⟩, v, b, y, l⟩ := And.intro (a _ (half_pos pos)) (b _ (half_pos pos))
    exact ⟨_, add_mem a b, (further C π).add_mem x y, fun p => by grw [map_add, Pi.add_apply, add_sub_add_comm, abs_add_le]; linarith only [k p, l p]⟩
  | single i t =>
    have unit := (extra_mem C (.single i 1)).1
    obtain ⟨δ, δ0, small⟩ := exists_small pulls (.of_unit unit) pos
    obtain ⟨q, near⟩ := exists_rat_near t δ0
    refine ⟨_, Submodule.smul_of_tower_mem _ q unit, (further C π).smul_mem q (Submodule.subset_span ⟨i, rfl⟩), fun p => ?_⟩
    grw [show extra (C.T.place (π p)).2 (.single i t) = t * extra (C.T.place (π p)).2 (.single i 1) by simp [extra], Pi.smul_apply, Rat.smul_def, ← sub_mul, abs_mul, near]; exact small p

variable (C u) in
def IsMixed : Prop := ∀ θ > 0, ∃ Δ, Grand.IsPolytope Δ ∧ ∀ p, |u p - Δ (C.base.val p)| ≤ θ * majorant p

theorem IsMixed.fits (k : IsMixed C u) (theta_unit_approx : ApproximatesThetaUnit C s) (pulls : Summit.Exact.Pulls π) {K : Set C.T.P}
    (zone : ∀ p ∈ K, Cancel.IsPlain (C.pr p).det ∧ ∃ σ, |σ - -s| ≤ 1 / 10 ∧ graph (C.pr p).det σ ≠ 0) (j : ℕ) : Cancel.Fits π K (further C π) ((j : ℝ) • u ∘ π) := by
  have diff {u} (k : u ∈ Grand.Limit.units C.T.P) := Cancel.isDiff_of (.of_unit k)
  refine Cancel.fits_of_max C.family.dets pulls zone (fun θ pos => ?_) fun θ pos => ?_
  · have unit : Cancel.positiveProfileUnit (C.pr · |>.det) ∈ Grand.Limit.units C.T.P := C.family.dets.unit _
    obtain ⟨δ, δ0, small⟩ := exists_small pulls (.of_unit unit) (half_pos pos)
    obtain ⟨χ, near⟩ := theta_unit_approx δ δ0
    obtain ⟨v, mem, own, close⟩ := exists_rational pulls χ _ (half_pos pos)
    have gap := sub_mem (extra_mem C χ).1 mem
    refine ⟨v, mem, own, _, ((diff gap).sup (diff (neg_mem gap))).sub (diff (neg_mem (Submodule.smul_mem _ δ unit))), fun p => ?_, fun p m => ?_⟩ <;> rw [sub_neg_eq_add]
    · exact (add_le_add (close p) ((mul_le_mul_of_nonneg_left (le_abs_self _) δ0.le).trans (small p))).trans_eq (by ring)
    obtain ⟨plain, σ, l, on⟩ := zone p m
    exact (abs_sub_le ..).trans (add_le_add (abs_sub_comm ..).le (near p σ plain l on))
  obtain ⟨δ, δ0, small⟩ := exists_small pulls (Grand.Limit.IsConvex.const_mul Divisors.majorant_mem j.cast_nonneg) (half_pos pos)
  obtain ⟨_, ⟨t, ne, rfl⟩, near⟩ := k δ δ0
  have := ne.to_subtype
  choose φ χ eq using fun i : t => C.T.exists_lowExp C.target.square.full (j • i.1)
  choose v mem own close using fun i => exists_rational pulls (χ i) _ (half_pos pos)
  obtain ⟨Q, -, top⟩ := Cancel.isHull_sup fun i => Robustness.Polytopes.IsHull.of_unit (add_mem (C.family.dets.unit (φ i).1) (mem i))
  refine ⟨Q, ⟨t, inferInstance, _, fun i => ⟨(φ i).1, v i, mem i, own i, rfl⟩, top⟩, fun p => (abs_sub_le _ (j * t.sup' ne (C.base.val (π p))) _).trans
    ((add_le_add (le_trans ?_ (small p)) (Cancel.abs_top_le (u := fun i : t => j * C.base.val (π p) i) (e := θ / 2 * majorant p) ?_ (top _) fun i => ?_)).trans_eq (by ring))⟩
  · grw [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, Function.comp_apply, near, abs_mul, ← le_abs_self (majorant (π p)), mul_left_comm]
  · exact ⟨(t.exists_mem_eq_sup' ne _).elim fun i k => ⟨⟨i, k.1⟩, congrArg (_ * ·) k.2.symm⟩, Set.forall_mem_range.2 fun i => mul_le_mul_of_nonneg_left (t.le_sup' _ i.2) j.cast_nonneg⟩
  rw [← nsmul_eq_mul, ← map_nsmul, show C.base.val (π p) (j • i.1) = _ from eq i _]
  exact (congrArg abs (add_sub_add_left_eq_sub ..)).trans_le (close i p)

variable [NeZero d]

variable (X π) in
def ConcaveBand.Fills (b : ConcaveBand C s) {H : (convex P).Convex} (z W Φ : Deg H) : Prop := ∀ {F : Type} [OpField F] {Y : X.Over} {B : Ground} {A : B.Tame tripleUltrafilter} [Consts Y.C F] [Serves Y.C F]
  {S : Exchange Y.C F} {T : NearSectionPair H S} {N : Sites T A} {E : Y.Sheaf H} {L : Flat fun _ => E.M} {ν : Deg H → ℕ} {o} {R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (ν a)} {𝓑},
  B.Cell tripleUltrafilter → IsBaseLattice R → (Sites.inner R).IsLean 𝓑 → Cancel.HasFurther 𝓑 (further C π) →
  (∀ i, b.wanted i ∘ π ⊔ 0 ∈ Deg H ∧ -(b.wanted i ∘ π) ⊔ 0 ∈ Deg H → IsPositive N (b.wanted i ∘ π)) →
  Below X (T.deg 1) ((C.fast + C.slow) ∘ π) → ∃ᶠ β in atTop, ∀ ⦃e : Deg H⦄ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → e.1 = x • C.fast ∘ π + y • C.slow ∘ π → IsSuited z W (Φ + e) R β ∧
    ∃ w : Subring.center X.self.Ring, (IsUnit w ∧ w.1 ∈ X.self.all.sec ↑(Φ + e - z)) ∧ ((Sites.inner R).allPoles N.splits).Mem (Φ + e - z) (rooted Y w)

set_option maxHeartbeats 1600000 in
theorem ConcaveBand.eventually_inert (b : ConcaveBand C s) (theta_unit_approx : ApproximatesThetaUnit C s) (lift : Fibres.Lifting C.total X π) (low : Below C.total (C.fast + C.slow) u) (mixed : IsMixed C u) (cv : Cvx u) (pos : 0 ≤ u) :
    ∀ᶠ H in Fibres.polars P, (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) → ∀ ⦃V : Deg H⦄ ⦃c : ℝ⦄, Cvx V.1 ∧ 0 ≤ V.1 → Cvx (c • u ∘ π - V.1) ∧ V.1 ≤ c • u ∘ π → ∀ {F : Type} [OpField F] {Y : X.Over}
      {B : Ground} {A : B.Tame tripleUltrafilter} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {N : Sites T A} {E : Y.Sheaf H} {L : Flat fun _ => E.M} {ν : Deg H → ℕ} {o}
      {R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (ν a)} {𝓑}, IsBaseLattice R → (Sites.inner R).IsLean 𝓑 → Cancel.HasFurther 𝓑 (further C π) →
      (∀ i, b.wanted i ∘ π ⊔ 0 ∈ Deg H ∧ -(b.wanted i ∘ π) ⊔ 0 ∈ Deg H → IsPositive N (b.wanted i ∘ π)) → Below X (T.deg 1) ((C.fast + C.slow) ∘ π) →
        Cancel.IsInert (Sites.inner R) N.splits V ∧ Below X (T.deg 1) V := by
  obtain ⟨f⟩ := lift.hom
  have plus {u} (k : u ∈ Grand.Limit.units C.T.P) : Cvx (u ∘ π ⊔ 0) := .max (.of_unit (lift.unit u k)) .zero
  have diff {u} (k : u ∈ Grand.Limit.units C.T.P) := Cancel.isDiff_of (.of_unit k)
  filter_upwards [Cancel.eventually_cancels (X₀ := C.total) (Z := u ∘ π) (E := 0) (g := (b.u - b.v) ∘ π ⊔ 0) C.family.dets f rfl ((diff b.unit.1).inf (diff b.unit.2.1)) b.unit.1
    (by rw [inf_eq_sub_posPart_sub, sub_sub_cancel, posPart_eq_self.2 (posPart_nonneg _)]; rfl)
    (𝒰 := further C π) (by rw [sub_zero]; exact mixed.fits theta_unit_approx (fun _ => f.isPull.convex) fun p k => ⟨k.1, b.zone p k.1.sharp k.2⟩)
    le_rfl (Cancel.fades_of_le (i := 0) (n := 0) (zero_nsmul _).ge)
    (f.isPull.convex cv), eventually_countable_forall.2 fun N => eventually_deg (plus (b.unit.2.2 N)),
    eventually_countable_forall.2 fun i => (eventually_deg (plus (b.wanted_mem i))).and (eventually_deg (plus (neg_mem (b.wanted_mem i))))]
    with H cancels mη mem large V c cV le F _ Y B A _ _ S T N E L ν o R 𝓑 bed lean own good base
  replace good (i) := good i (mem i)
  have zeros : IsPositive N (b.u ∘ π) := good (.inl true)
  have fibre (n) : Sites.IsOpen ⟨_, mη n⟩ R := zeros.isOpen_of (η := b.η n ∘ π) bed (fun t p => good (.inr (n, ⟨t, p⟩))) (plus (b.unit.2.2 n)) rfl
  have k := Cancel.isLoose (G := (Cancel.fibres ((C.pr · |>.det) ∘ π) · + (b.u - b.v) ∘ π ⊔ 0)) lean large fun n => ⟨_, funext fun p => ?_,
    ((fibre 0).add (fibre n.factorial)).add ((good (.inl false)).isOpen bed)⟩
  swap; · simp [b.fibre, fibreAt, n.factorial_ne_zero, Cancel.fibres, ConcaveBand.wanted]
  have under := (base.trans (v := u ∘ π) (low.imp fun _ e => e.pull f)).mono (fun _ => pos _) c le.2
  exact ⟨under.elim fun _ e => Cancel.isInert bed k cV (fun θ z => (Model.Effective.of_nonneg (bed.big.smul z).nonneg).add e) zeros own ((cancels large).mono (f.isPull.convex cv) le.1), under⟩

set_option maxHeartbeats 1600000 in
theorem ConcaveBand.eventually_fills (b : ConcaveBand C s) (theta_unit_approx : ApproximatesThetaUnit C s) (lift : Fibres.Lifting C.total X π) (low : Below C.total (C.fast + C.slow) u) (mixed : IsMixed C u) (cv : Cvx u) (pos : 0 ≤ u) :
    ∀ᶠ H in Fibres.polars P, (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) → ∀ ⦃z W Φ V : Deg H⦄ ⦃c : ℝ⦄, Cvx V.1 ∧ 0 ≤ V.1 → Cvx (c • u ∘ π - V.1) ∧ V.1 ≤ c • u ∘ π →
      b.Suits X π z W Φ → b.Fills X π z W (Φ + V) := by
  filter_upwards [b.eventually_inert theta_unit_approx lift low mixed cv pos] with H inert large z W Φ V c cV le suits F _ Y B A _ _ S T N E L ν o R 𝓑 cell bed lean own good base
  replace inert {r : ℝ} (r0 : 0 ≤ r) := inert large (V := r • V) (c := r * c) ⟨cV.1.const_mul r0, smul_nonneg r0 cV.2⟩
    (by rw [mul_smul, Submodule.coe_smul, ← smul_sub]; exact ⟨le.1.const_mul r0, smul_le_smul_of_nonneg_left le.2 r0⟩) bed lean own good base
  have root {r : ℝ} (r0 : 0 ≤ r) := zero_add (r • V) ▸ (inert r0).1.exists_root cell lean (cV.1.const_mul r0) .zero
  refine (suits cell bed lean good base).mono fun β k e x y x0 y0 ee => ?_
  obtain ⟨⟨suit, v, first, p⟩, w, second, q⟩ := And.intro (k x0 y0 ee) (one_smul ℝ V ▸ root zero_le_one)
  rw [add_right_comm Φ, add_sub_right_comm]
  exact ⟨suit.add cV (fun r r0 => (root r0).elim fun _ k => ⟨_, k.1.1.map (rooted Y), k.2⟩) (Below.add suit.base (one_smul ℝ V ▸ (inert zero_le_one).2)),
    w * v, ⟨second.1.mul first.1, add_comm V _ ▸ X.self.all.mul second.2 first.2⟩, map_mul (rooted Y) w v ▸ ((Sites.inner R).allPoles N.splits).mul p q⟩

end FormsAsCovers.Summit.Prime.Strong
