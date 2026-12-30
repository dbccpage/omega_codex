import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.QuotientReading
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.BoundsToHypotheses

noncomputable section

namespace FormsAsCovers.Summit.Prime

open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Powers Closed
open FormsAsCovers.Close (flow)

variable {𝕃 : Lin} [World 𝕃] [Arith 𝕃] {n₀ : ℕ} [HasField n₀] [NeZero n₀] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n₀))] [FormsAsCovers.Graph.IsGauss (Fld n₀)] {Z : GaussianFoundations.Flow}
  {𝓦 : Integers.Cover (thetaCode 𝕃) Z} {Λ : LanglandsGroupTheory.Labels 𝓦 (Fld n₀)}

variable (Λ) in
theorem Weight.exists_flat {ψ : ℝ → ℝ} (cont : Continuous ψ) {u τ : ℝ} (pos : 0 < ψ u) (τ0 : 0 < τ) : ∃ r ∈ Set.Icc (ψ u) (2 * ψ u), ∃ U ∈ 𝓝 u, ∀ w : Weight Λ,
    (flow Λ).pos '' tsupport w.ψ ⊆ U → ∃ ρ : C(w.zone.Space, ℝ), (∀ v, ψ (GaussianFoundations.Flow.pos _ (w.graph v)) = r * ρ v) ∧ ∀ v, |ρ v| ≤ 1 ∧ |ρ v - 1| ≤ τ := by
  obtain ⟨e, e0, lt⟩ := exists_between (lt_min pos (half_pos (mul_pos τ0 pos)))
  rw [lt_min_iff] at lt
  have r0 := add_pos pos e0
  refine ⟨ψ u + e, ⟨by linarith, by linarith⟩, _, (cont.tendsto u).eventually (eventually_abs_sub_lt _ e0), fun w sub =>
    ⟨⟨_, (cont.comp ((show Continuous (flow Λ).pos by fun_prop).comp w.graph.2)).div_const (ψ u + e)⟩, fun v => (mul_div_cancel₀ _ r0.ne').symm, fun v => ?_⟩⟩
  have near := abs_lt.1 (show |ψ ((flow Λ).pos (w.graph v)) - ψ u| < e from sub ⟨_, w.graph_mem (isClosed_tsupport w.ψ) (fun _ h => subset_tsupport _ h) v, rfl⟩)
  change |ψ ((flow Λ).pos (w.graph v)) / _| ≤ 1 ∧ |ψ ((flow Λ).pos (w.graph v)) / _ - 1| ≤ τ
  simp only [div_sub_one r0.ne', abs_div, abs_of_pos r0, div_le_iff₀ r0, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [near, lt, e0, mul_pos τ0 e0]

namespace Term

variable {d : ℕ} [NeZero d]

namespace TestConstants

variable {r : ℕ} (π : TestConstants d r) (K A : ℝ)

abbrev stiff : ℝ := cost ⟨π.count, 0, 0, 0⟩ (π.Δ.C * 2 ^ (r + 5)) K

def bulk : ℝ := K ^ 2 * (1 + 1) + 4 * max (π.stiff K * ((A + 1 + 1 + π.stiff K) * 1 + 5 * (2 * π.rows))) 1

structure Reads (C ε : ℝ) : Prop where
  pos : 0 ≤ A ∧ quotientValueConstCost d ≤ C
  small : ε ≤ 1 ∧ 384 * quotientValueConstCost d * (π.stiff K * ((A + 1 + 1 + π.stiff K) * (ε * (2 * π.Λ)))) ≤ π.α

variable {A} in
theorem eventually_reads {C} (pos : 0 ≤ A) (le : quotientValueConstCost d ≤ C) : ∀ᶠ ε in 𝓝[>] 0, π.Reads K A C ε :=
  nhdsWithin_le_nhds (((eventually_le_nhds one_pos).and ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_le_const π.pos.2.2.1)).mono fun _ => .mk ⟨pos, le⟩)

end TestConstants

variable {P ι : Type} [Limit.Divisors P] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Products.Lat.Stage F}
  {P₀ : Type} [FormsAsCovers.Graph.Meets 1 P₀] {W : Counted P₀} {𝔸 : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ} {towerLevels : ℕ → LieCover Λ} {i₀ : Op (Far.Const 𝕃) →ₒ X.k} {κ₀} {S : Settled i₀ κ₀ E}

theorem Job.bulk_mem {h : Ends.Ready E} {ν ν'} (J : Job h ν ν') {A r} (le : J.level ≤ A + 1) (pos : 0 ≤ A) (one : J.M.ε ≤ 1) :
    J.bulk r ∈ Set.Icc 0 (J.M.C ^ 2 * (1 + 1) + 4 * max (J.K * ((A + 1 + 1 + J.K) * 1 + 5 * r)) 1) := by
  have ε0 := J.margins.2.1.1.trans_le J.margins.2.1.2; have K0 : 0 ≤ J.K := by linarith only [J.le_K, J.margins.1]
  unfold bulk worst; exact ⟨by positivity, by gcongr⟩

theorem whole_le {K A l ε u Λ e : ℝ} (one : 1 ≤ K) (A0 : 0 ≤ A) (ε0 : 0 ≤ ε) (mem : u ∈ Set.Icc 0 Λ) (le : l ≤ A + 1) (top : e ≤ (l + 1) * (ε * u)) :
    letI x := K * ((A + 1 + 1 + K) * (ε * Λ)); K * (e + K * (ε * u)) ≤ x ∧ ε * u ≤ x := by
  obtain ⟨u0, hi⟩ := mem
  grw [← hi]
  exact ⟨by grw [top, le, ← add_mul], (le_mul_of_one_le_left (by positivity) (by linarith)).trans (le_mul_of_one_le_left (by positivity) one)⟩

theorem rest_le {k u Λ g g' τ B B' α : ℝ} (k0 : 0 ≤ k) (mem : u ∈ Set.Icc 0 Λ) (gap : g ∈ Set.Icc 0 g') (bulk : B ∈ Set.Icc 0 B') (τ0 : 0 ≤ τ) (small : 32 * k * Λ * (3 + B') * τ ≤ α) :
    k * u * (g + 3 * τ + τ * B) ≤ k * Λ * g' + α / 32 := by
  obtain ⟨⟨u0, a⟩, ⟨g0, b⟩, B0, c⟩ := And.intro mem (And.intro gap bulk)
  have := u0.trans a
  grw [a, b, c]; linarith only [small]

def Job.Data.IsRead {h : Ends.Ready E} {ν ν'} {J : Job h ν ν'} {low : 𝔸.model.Lower X pull} {𝔽 : CoverField 𝕃} [IsCover 𝔽] {w : Weight Λ} {rows shared : Set Site}
    {count : (rows ∪ shared).Countable} {apart inf} {letters : ℕ} {θ γ D steps b n} {i : Op (Far.Const 𝕃) →ₒ (E.Y n).C} {home : Yoneda.ClosureSquareData i} {Φ : Floor H low home 𝔽}
    (T : J.Data w.zone count apart inf (Fin letters) θ γ D steps b n Φ) (towerLevels : ℕ → LieCover Λ) {C} (test : (T.V.tuple T.V.poles).Test C) (j : ℕ)
    (f : (((h.stage.pow ν').pow ν).Y n).Cx H → flow (towerLevels j).labels → ℝ) (k e τ B : ℝ) (V : (((h.stage.pow ν').pow ν).Y n).Cx H) : Prop :=
  ∀ ⦃δ⦄, (T.V.plain T.V.poles).irr ⊤ + e ≤ δ → ∀ ⦃c : (home.ground w.zone count apart).Cell tripleUltrafilter⦄, c.IsPower → ∃ dividingLine, ∀ ⦃U⦄, (T.V.tuple T.V.poles).IsSub U →
    home.hosts.isGeneric.inner 𝔽 tripleUltrafilter ((home.hosts.isGeneric.whole tripleUltrafilter).incl U) → letI gap := k * T.m' * (w.gapAt home.hosts towerLevels B j c.slow + 3 * τ + τ * B)
    letI y (V) := k * T.m' * (w.mean home.hosts (f V ∘ (towerLevels j).q) c.slow / J.m)
    (∀ z, U = ⊤ → (T.V.tuple T.V.poles).irr U ≤ z → J.M.ε * T.m' ≤ z → |test.val c U - y V| ≤ 2 * quotientValueConstCost d * (z + δ) + gap) ∧
      ∀ g Q, T.Rounds dividingLine U g Q → |test.val c U - (y V - y Q)| ≤ 2 * quotientValueConstCost d * (T.error U + δ) + 2 * gap

attribute [local instance] Settled.field

namespace Stand

variable {𝒮 : Stand 𝔸 pull towerLevels S} {place : ∀ x : 𝒮.𝒬.Spot, x.Place 𝒮.π} {w : Weight Λ} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared}

variable (𝒮 w) in
theorem gapAt_mem {D D'} (le : D ≤ D') (j N) : w.gapAt 𝒮.home.hosts towerLevels D j N ∈ Set.Icc 0 (w.gapAt 𝒮.home.hosts towerLevels D' j N) := by
  have pos D : 0 ≤ w.gapAt 𝒮.home.hosts towerLevels D j N := Real.sSup_nonneg (by rintro _ ⟨_, _, _, rfl⟩; exact abs_nonneg _)
  exact ⟨pos D, Real.sSup_le (fun _ ⟨f, u, h, e⟩ => le_csSup ⟨D' + D', by rintro _ ⟨f, u, h, rfl⟩; exact Banded.abs_mean_le (f - u) fun _ => Banded.abs_integral_le _ h.2.1 _⟩
    ⟨f, u, ⟨h.1, (h.2.1 · |>.trans (add_le_add le le)), h.2.2⟩, e⟩) (pos D')⟩

variable (𝒮 w) in
def gap (D : ℝ) (j : ℕ) (N : ℕ → (𝒮.home.hosts.banded w.zone).ring → ℝ) : ℝ := 2 * (𝒮.π.k * (2 * 𝒮.π.Λ) * w.gapAt 𝒮.home.hosts towerLevels D j N)

theorem gap_nonneg (D j N) : 0 ≤ 𝒮.gap w D j N := by
  obtain ⟨⟨_, _, -⟩, _, -⟩ := And.intro 𝒮.π.pos (𝒮.gapAt_mem w (le_refl D) j N)
  unfold gap; positivity

theorem tendsto_gap (nested : ∀ i, ∀ᶠ j in atTop, towerLevels i ≤ towerLevels j) (D) {j : ℕ → ℕ} (le : ∀ l, l ≤ j l) (c : (𝒮.home.ground w.zone count apart).Cell tripleUltrafilter) :
    Tendsto (fun l => 𝒮.gap w D (j l) c.slow) atTop (𝓝 0) := by
  simpa only [mul_zero] using! (((w.tendsto_gapAt 𝒮.home.hosts nested c D).comp (tendsto_atTop_mono le tendsto_id)).const_mul (𝒮.π.k * (2 * 𝒮.π.Λ))).const_mul 2

namespace TestedTerm

variable {x : Query.Task place} {r : ℕ} (t : 𝒮.TestedTerm w count apart x r) (fixed : 𝒮.Fixed w) (pos : 0 ≤ 𝒮.C) (j : ℕ)

theorem mass_mem : t.T.m' ∈ Set.Icc 0 (2 * 𝒮.π.Λ) ∧ 1 ≤ 2 * 𝒮.π.rows * t.T.m' :=
  ⟨⟨t.T.mass_pos.le, t.T.mem.2.trans (place x.toSpot).unit.2.2⟩, (inv_le_iff_one_le_mul₀' (by positivity)).1 ((place x.toSpot).unit.2.1.trans t.T.mem.1)⟩

theorem _root_.FormsAsCovers.Summit.Prime.Tuple.isSub_whole {B : Ground} {A : B.Tame tripleUltrafilter} (V : Tuple A) : V.IsSub ⊤ := ⟨∅, Set.countable_empty, Set.disjoint_empty _, by simp, fun _ _ _ => le_top⟩

theorem exists_shadow {B : Ground} {A : B.Tame tripleUltrafilter} {V : Tuple A} {E : Frame V} {κ : Type} [Fintype κ] {a : κ → _} {mem R c θ γ ζ δ} (h : Decided E a mem R c θ γ ζ δ) :
    ∃ Y, IsShallow R c ζ Y ∧ E.excess (E.j Y) ≤ E.excess ⊤ + ζ ∧ V.IsSub (E.j Y) ∧ V.irr ⊤ ≤ V.irr (E.j Y) + ζ := by
  obtain ⟨U, top⟩ := (isModule_iff (E := E) (a := a) (mem := mem)).2 (show V.IsSub (E.j ⊤) by simpa using V.isSub_whole)
  have k := (h U ⊤ top).shadow
  simp only [isModule_iff, rise_withLetters, ← Frame.irr_eq] at k; simpa using k

theorem _root_.FormsAsCovers.Summit.Prime.Tuple.SharedSiteConstants.irr_whole {B : Ground} {A : B.Tame tripleUltrafilter} {V : Tuple A} {n} (D : V.SharedSiteConstants n) {x} (le : D.tuple.irr ⊤ ≤ x) (pos : 0 ≤ x) : V.irr ⊤ ≤ 2 * x := by
  rw [D.irr_eq V.isSub_whole] at le
  have half : (n + 2 : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by simp)
  nlinarith only [le, half, pos, mul_nonneg (show 0 ≤ (n + 2 : ℝ)⁻¹ by positivity) (rk_nonneg (⊤ : A.L.Sub Unit))]

set_option maxHeartbeats 1600000 in
include fixed in
theorem irr_whole : (t.T.V.tuple t.T.V.poles).irr ⊤ ≤ t.T.error ⊤ ∧ 0 ≤ t.T.error ⊤ := by
  obtain ⟨a, letters, -⟩ := t.decide _ le_rfl
  obtain ⟨_, -, R, decided, good⟩ := t.T.storey 𝒮.closed fixed a letters
  have K0 : 0 ≤ (x.job 𝒮.late).K := by linarith only [(x.job 𝒮.late).le_K, (x.job 𝒮.late).margins.1]
  obtain ⟨Y, shallow, rise, sub, irr⟩ := exists_shadow decided
  have both := (good t.dividingLine Y sub shallow).1
  replace rise := sub_le_iff_le_add.2 rise
  exact ⟨(irr.trans both.2).trans (mul_le_mul_of_nonneg_left (add_le_add rise le_rfl) K0), mul_nonneg K0 (neg_le_iff_add_nonneg.1 (both.1.trans rise))⟩

set_option maxHeartbeats 3200000 in
theorem ties_and_tops_of_near {V A D e τ} (nums : 𝒮.π.Reads 𝒮.𝒬.M.C A 𝒮.C 𝒮.𝒬.M.ε) (level : x.A ≤ A) (D0 : 0 ≤ D) (fine : 128 * quotientValueConstCost d * e ≤ 𝒮.π.α)
    (flat : 0 ≤ τ ∧ 32 * 𝒮.π.k * (2 * 𝒮.π.Λ) * (3 + (D * 𝒮.π.bulk 𝒮.𝒬.M.C A + 1)) * τ ≤ 𝒮.π.α)
    (cont : ∀ Q, Continuous (𝒮.𝒟.first ((x.job 𝒮.late).site.add (Products.Lat.Dir.one.by (place x.toSpot).offset)) j t.n Q))
    (near : letI J := x.job 𝒮.late; letI B := D * J.bulk (2 * 𝒮.π.rows) + 1; ∀ ⦃δ⦄, (t.T.V.plain t.T.V.poles).irr ⊤ + e ≤ δ →
      ∀ ⦃c : (𝒮.home.ground w.zone count apart).Cell tripleUltrafilter⦄, c.IsPower → ∃ dividingLine, ∀ ⦃U⦄, (t.T.V.tuple t.T.V.poles).IsSub U →
      𝒮.home.hosts.isGeneric.inner 𝒮.𝔽 tripleUltrafilter ((𝒮.home.hosts.isGeneric.whole tripleUltrafilter).incl U) → letI gap := 𝒮.π.k * t.T.m' * (w.gapAt 𝒮.home.hosts towerLevels B j c.slow + 3 * τ + τ * B)
      (∀ z, U = ⊤ → (t.T.V.tuple t.T.V.poles).irr U ≤ z → J.M.ε * t.T.m' ≤ z → |(t.test pos).val c U - t.label j V c.slow| ≤ 2 * quotientValueConstCost d * (z + δ) + gap) ∧
        ∀ g Q, t.T.Rounds dividingLine U g Q → |(t.test pos).val c U - (t.label j V c.slow - t.label j Q c.slow)| ≤ 2 * quotientValueConstCost d * (t.T.error U + δ) + 2 * gap) :
    letI gap := 𝒮.gap w (D * 𝒮.π.bulk 𝒮.𝒬.M.C A + 1) j; t.QuotientRoundingBound fixed pos j gap V ∧ t.WholeQuotientBound pos j gap V := by
  have ε0 := (𝒮.late.margins.2.1.1.trans_le 𝒮.late.margins.2.1.2).le; have α0 := 𝒮.π.pos.2.2.1
  have c0 : 0 ≤ quotientValueConstCost d := by have := roundingConstCost_nonneg (d := d); unfold quotientValueConstCost; positivity
  obtain ⟨z, small, top, unit⟩ : ∃ z, 384 * quotientValueConstCost d * z ≤ 𝒮.π.α ∧ t.T.error ⊤ ≤ z ∧ (x.job 𝒮.late).M.ε * t.T.m' ≤ z := ⟨_, nums.small.2,
    whole_le (K := (x.job 𝒮.late).K) (by linarith only [(x.job 𝒮.late).le_K, (x.job 𝒮.late).margins.1]) nums.pos.1 ε0 t.mass_mem.1 (add_le_add level le_rfl) t.T.top⟩
  obtain ⟨irr, e0⟩ := t.irr_whole fixed
  have z0 := mul_nonneg c0 (e0.trans top)
  obtain ⟨b0, bulk⟩ := (x.job 𝒮.late).bulk_mem (r := 2 * 𝒮.π.rows) (add_le_add level le_rfl) nums.pos.1 nums.small.1
  replace bulk : _ ≤ D * 𝒮.π.bulk 𝒮.𝒬.M.C A + 1 := add_le_add (mul_le_mul_of_nonneg_left bulk D0) le_rfl
  have rest N := rest_le 𝒮.π.pos.1.le t.mass_mem.1 (𝒮.gapAt_mem w bulk j N) ⟨add_nonneg (mul_nonneg D0 b0) zero_le_one, bulk⟩ flat.1 flat.2
  replace near := near (add_le_add ((t.T.V.termSharedConstants t.T.V.poles).irr_whole (irr.trans top) (e0.trans top)) le_rfl)
  constructor
  · refine t.ties_of_continuous_of_near fixed pos j cont fun c power => (near power).imp fun _ near U g Q sub inner rounds => ((near sub inner).2 g Q rounds).trans ?_
    unfold gap; linarith only [mul_le_mul_of_nonneg_right nums.pos.2 ((mul_nonneg ε0 t.mass_mem.1.1).trans rounds.le_error.2.1.le), rest c.slow, small, fine, α0, z0]
  refine t.top_bound_of_near pos j fun c power => (((near power).choose_spec (Tuple.isSub_whole _) (by simp)).1 z rfl (irr.trans top) unit).trans ?_
  have g0 := 𝒮.gap_nonneg (w := w) (D * 𝒮.π.bulk 𝒮.𝒬.M.C A + 1) j c.slow
  unfold gap at g0 ⊢; linarith only [mul_nonneg pos e0, rest c.slow, small, fine, g0]

set_option maxHeartbeats 3200000 in
theorem ties_of_first_eq_continuous {V D e τ} (nums : 𝒮.π.Reads 𝒮.𝒬.M.C 𝒮.C 𝒮.C 𝒮.𝒬.M.ε) (level : x.A ≤ 𝒮.C) (D0 : 0 ≤ D) (fine : 128 * quotientValueConstCost d * e ≤ 𝒮.π.α)
    (flat : 0 ≤ τ ∧ 32 * 𝒮.π.k * (2 * 𝒮.π.Λ) * (3 + (D * 𝒮.π.bulk 𝒮.𝒬.M.C 𝒮.C + 1)) * τ ≤ 𝒮.π.α) {f}
    (near : t.T.IsRead towerLevels (t.test pos) j f 𝒮.π.k e τ (D * (x.job 𝒮.late).bulk (2 * 𝒮.π.rows) + 1) V)
    (same : 𝒮.𝒟.first ((x.job 𝒮.late).site.add (Products.Lat.Dir.one.by (place x.toSpot).offset)) j t.n = f) (cont : ∀ Q, Continuous (f Q)) :
    letI gap := 𝒮.gap w (D * 𝒮.π.bulk 𝒮.𝒬.M.C 𝒮.C + 1) j; t.QuotientRoundingBound fixed pos j gap V ∧ t.WholeQuotientBound pos j gap V := by
  subst same; exact t.ties_and_tops_of_near fixed pos j nums level D0 fine flat cont near

end TestedTerm

end Stand

end Term

end FormsAsCovers.Summit.Prime
