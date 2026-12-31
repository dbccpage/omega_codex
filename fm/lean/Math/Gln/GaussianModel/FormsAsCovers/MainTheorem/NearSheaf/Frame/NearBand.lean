import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Frame.Existence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FirstMoment.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.TwoPositions

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Near.Top

open Grand Grand.Limit Filter Topology Main Fibres

variable {G : Given} (C : Choices G) (i : Fin 2)

abbrev strip : C.T.P → ℝ := C.classes.V' ∘ Exact.place C.k 0

abbrev nearBand : C.Top → ℝ := strip C ∘ C.place 0

abbrev pairs (q : C.Top) := C.pr (C.place i q)

open Classical in
def nearClass (a : ℂ) : Exact.Class C.Top := (C.classes.near.ζ (a = 1)).pull (Exact.place C.k 0 <| C.place i ·)

abbrev dot : C.Top → ℝ := Exact.point (nearBand C) (C.nearLine i)

abbrev nearTest (a : ℂ) (H) := hilbertTest H C.dim (nearClass C i a) (dot C i)

theorem strip_place : strip C ∘ C.place i = nearBand C := funext fun _ => band_eq_of_det_eq C.classes.inner (C.T.det_twin _ i 0) 0

theorem isStrip : IsStrip (pairs C 0) C.S C.bandData.ψ 0 (nearBand C) :=
  C.classes.class_params_eq.1 ▸ (isStrip_place G.bases.hi G.bases.two C.family C.classes.inner C.classes.good 0).pull (lifting C 0).pulls

theorem isBell : IsBell C.η C.bandData.ψ := have h := C.classes.bell
  C.classes.class_params_eq.1 ▸ IsBell.eighth ⟨h.smooth.div_const 2, fun t => by linarith [h.nonneg t], fun t => by linarith [h.le t], half_pos h.pos, fun ne => h.near (div_ne_zero_iff.1 ne).1⟩

theorem good (𝔭) (out : 𝔭 ∉ C.S) : ↑C.N ∉ 𝔭.asIdeal ∧ RamanujanBound.Statement.HasSatake 𝔭 G.φ (G.α 𝔭) ∧ ∀ i, ‖G.α 𝔭 i‖ = 1 :=
  have k := Finset.notMem_mono C.classes.bad out; ⟨(C.classes.good 𝔭 out).1, G.form.satake 𝔭 k, G.ramanujan 𝔭 k⟩

theorem isTrunk : IsBandOffFiniteFibres (pairs C 0) (nearBand C) (nearBand C) := ⟨⟨(isStrip C).div, fun _ => le_rfl, fun p => by
  simpa only [Exact.place, Total.moved, Exact.moved, Exact.scale_zero, (Infinity.Pole.legs_det _).1, (Infinity.Pole.legs_det _).2] using C.classes.inner.legs _ p⟩, (isStrip C).concave, fun _ => ⟨0, by simp⟩⟩

structure IsReady : Prop where
  constantLeKappaCost : Exact.modelConstantsCost C.dim ≤ C.κ
  classes (i : Fin 2) : AreClasses C.N G.φ (pairs C i) C.classes.ρ 0 (nearBand C) (nearClass C i)
  charts : ∀ z ∈ [C.fast, C.slow], ∃ u, C.total.InChart u ∧ u ⊔ 0 = legUnit • z
  base : ∃ A, IsPlus A ∧ ∃ k > (0 : ℝ), C.total.Pseudo (k • (C.fast + C.slow) - A) ∧ |strip C| ≤ A ∧ ∃ c > (0 : ℝ), ∀ x, wall C x ≤ A x.1 + c * |x.2|

theorem eventually_inChart {J : Scene G → Type} [∀ X, Countable (J X)] (u : ∀ X : Scene G, J X → X.T.P → ℝ) (m : ∀ X j, u X j ∈ units X.T.P) : ∀ᶠ C in choices G, ∀ j, C.total.InChart (u C.toScene j) :=
  eventually_choices.2 fun X => by
    filter_upwards with k; filter_upwards with o; filter_upwards with N; filter_upwards with ε A; filter_upwards with S; filter_upwards with η; filter_upwards with κ K B
    exact ((eventually_countable_forall.2 fun j => X.T.eventually_inChart (m X j)).filter_mono X.T.counted.aligned_le).mono fun _ h => .of_forall fun _ _ _ => h

variable (G) in
theorem eventually_ready : ∀ᶠ C in choices G, IsReady C := eventually_choices.2 fun X => by
  classical
  have dets := X.T.places.dets
  have leg {c : X.T.P → _} (m : ∀ φ, (fun p => Chain.G (n := Graph.base G.n) (c p) φ) ∈ units X.T.P) :
      ∀ᶠ A in X.T.counted.models, ∃ u, A.model.InChart u ∧ u ⊔ 0 = legUnit • fun p => (c p).z :=
    (X.T.eventually_inChart (Submodule.smul_mem _ 2 (neg_mem (show (fun p => (c p).anomaly 2) ∈ _ from m _)))).mono fun _ h =>
      ⟨_, h, funext fun p => by
        rw [Pi.smul_apply, smul_eq_mul, Chain.z, mul_assoc, mul_div_cancel₀ _ (by positivity), mul_max_of_nonneg _ _ zero_le_two, mul_zero]; rfl⟩
  filter_upwards with k; filter_upwards [X.T.eventually_numbers] with o numbers; filter_upwards with N
  filter_upwards [eventually_imp_distrib_left.2 fun fam => eventually_imp_distrib_left.2 (eventually_near (k := k) (N := N) (φ := G.φ) (pr := X.pr) fam (Nat.le_of_succ_le G.rank))] with ε near A
  filter_upwards with S; filter_upwards with η
  filter_upwards [eventually_ge_atTop (Exact.modelConstantsCost (2 * frank G.n - 1 + (2 * frank G.n - 2) + 7))] with κ costs K B
  filter_upwards [X.T.counted.aligned_le ((leg dets.unit).and (leg (FormsAsCovers.Boundary.Good.units_mirror ⟨dets.unit, dets.bound⟩).1))] with one legs
  filter_upwards with two above spare
  let C : Choices G := ⟨X, k, o, N, ε, A, η, κ, S, K, B, one, two, above, spare⟩
  obtain ⟨⟨_, a, pa, h⟩, c, b, pb, h'⟩ := And.intro (numbers K.inner.base) (numbers K.near.base)
  obtain ⟨⟨U, u, x⟩, V, v, y⟩ := And.intro (h 0) (h' 0)
  refine ⟨costs, fun i => ?_, List.forall_iff_forall_mem.1 legs, U + V, .add ⟨u.1, u.2⟩ ⟨v.1, v.2⟩, 4 * a + 4 * b, by positivity,
    ((Total.pseudo_of_numbers u pa one).add (Total.pseudo_of_numbers v pb one)).mono fun p => le_of_eq (by simp [Total.bandClass, Choices.fast, Choices.slow]; ring),
    fun p => le_add_of_le_of_nonneg (by simpa using x (Exact.place k (-0) p) p rfl) (v.2 p), |c| + 1, by positivity, fun p => ?_⟩
  · have := (near C.family K.family K.near (a := (· = 1)) (ρ := K.ρ) K.inner (by simp [show Complex.I ≠ 1 by simp [Complex.ext_iff]])).pull (lifting C i).pulls ((lifting C i).family C.family)
    simp only [Exact.Class.pull_pull] at this; exact strip_place C i ▸ this
  have := le_of_abs_le (by simpa using y (Exact.place k (-0) p.1, p.2) p.1 rfl)
  exact this.trans (add_le_add (le_add_of_nonneg_left (u.2 _)) (mul_le_mul_of_nonneg_right ((le_abs_self c).trans (by simp)) (abs_nonneg _)))

def weight : ℝ := slack C.dim / C.classes.near.B

theorem weight_pos : 0 < weight C := div_pos (liftMargin_pos _) C.classes.near.pos

def sign (σ : Bool) : ℝ := cond σ 1 (-1)

abbrev signed (a : ℂ) (N : ℝ) (σ : Bool) (H) := sign σ • (weight C * N) • nearTest C i a H

variable {C}

theorem IsReady.hasNorm (ready : IsReady C) (a) : ∀ᶠ H in polars C.Top, ∀ ⦃h : (convex C.Top).Convex⦄ (e : Deg h = Deg H), ∀ N ≥ 1, IsConvex (h.1 - lens C i N) →
    ∃ γ : Deg h, 0 ≤ γ.1 ∧ ∀ σ (Y : C.top.Over), HasNorm Y γ (regradedTest e (signed C i a N σ H)) (slack C.dim) := by
  classical
  filter_upwards [polars_exact (suite_hasNorm C.classes.near ready.constantLeKappaCost (frame_pulls C i) (a = 1))] with H k h e N one more
  obtain ⟨γ, pos, k⟩ := k H rfl
  have pN := one_pos.trans_le one; have round := (exists_round C).choose_spec
  refine ⟨Submodule.inclusion e.ge γ, pos, fun σ Y => ?_⟩
  rw [signed, smul_smul, nearTest, dot, ← strip_place C i]
  refine k e 1 le_rfl ?_ N one ?_ _ (le_of_eq ?_) Y
  · exact (congrArg IsConvex (funext fun _ => by dsimp [lens]; ring)).mp (Divisors.add_mem more (frame_pulls C i (Divisors.add_mem round.2 ((plus_wall C).smul pN.le).1)))
  · exact (congrArg IsConvex (funext fun _ => by dsimp [lens]; ring)).mp (Divisors.add_mem more (frame_pulls C i round.1.1))
  have := C.classes.near.pos
  rw [abs_mul, abs_of_pos (mul_pos (weight_pos C) pN), show |sign σ| = 1 by cases σ <;> simp [sign], one_pow, weight]; field_simp

def positions (A : C.FilterPositions) (L : ℕ) : Finset ℝ := ({A.y₀, A.y₁} ×ˢ Finset.univ).image fun x : ℝ × Fin A.weights.m => x.1 + ↑((x.2.1 + 1) * (2 * L))

theorem mem_positions {A : C.FilterPositions} {y} (m : y ∈ [A.y₀, A.y₁]) (j : Fin A.weights.m) (L) : y + ↑((j.1 + 1) * (2 * L)) ∈ positions A L := Finset.mem_image.2 ⟨(y, j), by simpa using m, rfl⟩

theorem tendsto_multiple (j : ℕ) : Tendsto (fun L => (j + 1) * (2 * L)) atTop atTop := (tendsto_id.const_mul_atTop' two_pos).const_mul_atTop' j.succ_pos

theorem tendsto_position (y : ℝ) (j : ℕ) : Tendsto (fun L => y + ↑((j + 1) * (2 * L))) atTop atTop :=
  tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.comp (tendsto_multiple j))

theorem avoids_position {A : C.FilterPositions} {y} (m : y ∈ [A.y₀, A.y₁]) (j : ℕ) {c} (lt : c < 4) : ∀ᶠ L in periodic C.S, Avoids C.S (c * C.η) (y + ↑((j + 1) * (2 * L))) := by
  simpa only [mul_assoc] using eventually_avoids (A.avoids y m) (mul_lt_mul_of_pos_right lt C.classes.small.1) ((j + 1) * 2)

structure Support (A : C.FilterPositions) where
  (W R g : ℕ → C.Top → ℝ)
  trimmed : ∀ᶠ L in atTop, ∀ s ∈ positions A L, IsTrimmed (pairs C 0) (nearBand C) (W L) C.η (2 + |A.y₀|) s
  core (L : ℕ) : IsCore (pairs C 0) (nearBand C) (R L) (C.nearLine 0) (C.nearLine 1)
  le (L : ℕ) : R L ≤ W L ⊔ 0 ∧ W L ≤ nearBand C
  plus (L : ℕ) : IsPlus (g L) ∧ IsConvex (g L - R L)
  concave (L : ℕ) : IsConvex (-W L)
  twist (L : ℕ) : g L ≤ -W L ⊔ 0 + C.nearLine 0 ⊔ 0 + C.nearLine 1 ⊔ 0
  bounded : ∃ k > (0 : ℝ), ∀ L, C.top.Pseudo (-nearBand C ⊔ 0 + k • legs C - -W L ⊔ 0)

theorem IsReady.exists_edge (ready : IsReady C) {A : C.FilterPositions} (S : Support A) :
    ∃ K > (0 : ℝ), ∀ L, ∃ E, (IsPlus E ∧ C.top.Pseudo (K • legs C - E)) ∧ (convex C.Top).Dominates E (S.W L ⊔ 0) := by
  obtain ⟨⟨B, plus, k, pk, pseudo, le, -⟩, r, pr, bound⟩ := And.intro ready.base S.bounded
  replace plus := plus.pull (lifting C 0).pulls
  refine ⟨3 * k + 2 * r, by positivity, fun L => ?_⟩
  have a := S.concave L; have b : IsConvex (-S.W L ⊔ 0) := Divisors.sup_mem a IsConvex.zero
  refine ⟨-S.W L ⊔ 0 + -S.W L + B ∘ C.place 0, ⟨⟨(b.add a).add plus.1, fun q => ?_⟩, (((pseudo.pull (lifting C 0).hom.some).smul zero_le_three).add ((bound L).smul zero_le_two)).mono fun q => ?_⟩,
    ((b.add b).add plus.1).congr fun q => ?_, ((a.add a).add plus.1).congr fun q => ?_⟩
  all_goals
    have x := max_le ((neg_le_abs _).trans (le (C.place 0 q))) (plus.2 q)
    have y := ((S.le L).2 q).trans (le_of_abs_le (le (C.place 0 q)))
    dsimp at x y ⊢; linarith [le_max_left (-S.W L q) 0, le_max_right (-S.W L q) 0, max_zero_sub_max_neg_zero_eq_self (S.W L q)]

instance (A : C.FilterPositions) : Nonempty (Support A) := by
  obtain ⟨c, L₀, h⟩ := (isTrunk C).exists_support ((Choices.FilterPositions.towerLevels C 0).X 0).toGraphs ((lifting C 0).family C.family) (isStrip C) (isBell C) (by linarith [C.classes.small.2])
    (unit_near C 0) (unit_near C 1) (2 + |A.y₀|)
  choose W R g trim core x y plus cv concavity twist w unit le using fun L => h ((positions A L).filter (L₀ ≤ ·)) (by simp)
  obtain ⟨m, card⟩ : ∃ m, ∀ L, ((positions A L).filter (L₀ ≤ ·)).card ≤ m := ⟨_, fun _ => (Finset.card_filter_le ..).trans Finset.card_image_le⟩
  refine ⟨W, R, g, ?_, core, fun L => ⟨x L, y L⟩, fun L => ⟨plus L, cv L⟩, concavity, twist,
    m * |c| + 1, by positivity, fun L => (pseudo_of_convex (Divisors.unit_mem (neg_mem (unit L)))).mono fun q => ?_⟩
  · filter_upwards [(Finset.eventually_all ({A.y₀, A.y₁} ×ˢ Finset.univ)).2 fun (x : ℝ × Fin A.weights.m) _ => (tendsto_position x.1 x.2).eventually_ge_atTop L₀] with L k s m
    exact trim L s (Finset.mem_filter.2 ⟨m, (Finset.forall_mem_image (p := (L₀ ≤ ·))).2 k s m⟩)
  have a := (plus_legs C).1.2 q; have b := (plus_legs C).2.2 q
  have := mul_le_mul ((mul_le_mul_of_nonneg (Nat.cast_le.2 (card L)) (le_abs_self c) (Nat.cast_nonneg _) (abs_nonneg c)).trans (le_add_of_nonneg_right zero_le_one))
    ((div_le_self a (by simp [G.bases.two] : (1 : ℝ) ≤ fdeg G.n)).trans (le_add_of_nonneg_right b)) (div_nonneg a (Nat.cast_nonneg _)) (by positivity)
  exact le_sub_iff_add_le.2 ((neg_add_eq_sub ..).trans_le ((le L q).trans (add_le_add_right this _)))

end FormsAsCovers.Summit.Near.Top
