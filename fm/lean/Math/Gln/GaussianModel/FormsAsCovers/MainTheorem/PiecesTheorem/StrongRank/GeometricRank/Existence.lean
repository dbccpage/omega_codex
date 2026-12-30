import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.TermHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.RayChoiceProperties
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.SolvedTerms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.CellComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.ExactDivision
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.Constants
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lengths.BandGroundField
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.LiftData.TermData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.UniformModulus.ExactEventualTerms

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
namespace FormsAsCovers.Summit.Main
open Filter Topology Choices GaussianFoundations.Laurent
open GaussianFoundations (Lin Site)
open Grand.Limit (IsConvex majorant)
open Fibres (polars)
open UltraPower (diag)
open Prime.Term (TestConstants Query Floor)

attribute [local instance] Prime.Settled.field

theorem card_windows (d : ℕ) (ω : Prime.Term.Windows) : Fintype.card (Finset (Fin (d + 1)) × ω.Idx) = 2 ^ (d + 1) * (ω.count + 2) := by simp

variable {G : Given} {C : Choices G} [C.HasGrids] {𝔸 : C.base.counted.Atlas}

namespace AssembledFrameData
open Grand Grand.Variety GaussianFoundations QuaternionForms

variable {Q H} {F : C.Frame Q H} {g : 𝔸.model.Hom C.total C.base.pull} {κ a π size letters y K ε cost η} {𝔅 : AssembledFrameData F g κ a π size letters y K ε cost η} {δ : Dials} {m : ℝ} (P : 𝔅.Placing δ m)
  (S : C.Shared 𝔸) (s : ℚ) (r : ℝ) (w : Prime.Weight C.Λ)

variable {P S s w} in
set_option maxHeartbeats 1600000 in
theorem Internal.Term.nonempty_dividingLine {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart} [NeZero δ.N] {x} (t : P.Term S s w count apart x) (degrees : t.T.degrees = S.B.C) :
    Nonempty (t.T.V.StandardDividingLine t.T.degrees) := by
  have found := And.intro t.aimed.tied ((𝔅.home.hosts.banded w.zone).exists_standard count apart tripleUltrafilter)
  obtain ⟨⟨u, v, x₀, y₀, -, -, -, -, -, ray, tied, -⟩, cell, power, -⟩ := found
  have cont := (C.bandData.suits.cutoff.cutoffAt (n := G.n) s).1.continuous
  have fixes : ∀ s, Prime.Yoneda.Fixes t.Φ.B s := by obtain ⟨_, _, _, _, _, _, _, e, -⟩ := t.flows; rw [e]; exact S.B.fixes
  exact (t.T.exists_tied (Nat.le_add_left 3 _) ⟨_, rfl⟩ fixes (degrees ▸ t.fits.divides) t.fits.clears (tied cell power (Θ := fun m j => (fdeg G.n * x₀ * y₀) •
    (C.meanTest a (some 1) H w ⟨fun v => t.l⁻¹ * Fibres.cutoffAt G.n C.bandData.ρ s (GaussianFoundations.Flow.pos _ ((C.tower.towerLevels.C j).q (w.graph v))) ^ (Fibres.Finer.factorConditions C s a (some 1)).factors.length,
      by fun_prop⟩ ((𝔅.home.hosts.banded w.zone).length (cell.slow m)) j ∘ₗ Products.Rough.shift (-P.o x.toSpot t.n))) fun _ _ _ => rfl) ray 0).nonempty

theorem Internal.exists_exact_fits {f : 𝔸.model.Lower C.top (C.base.pull · ∘ C.place 0)} {Y : C.top.Over} {i} (F : C.Frame Q H) (home : Prime.Yoneda.ClosureSquareData i)
    (same : (diag Variety.late).comp ((diag Variety.late).comp (Prime.Yoneda.baseConstsEmbedding Y.flat (Prime.Yoneda.marked C.holds) f)) = i) {rows shared : Set Site} (count : (rows ∪ shared).Countable)
    (apart inf n α β) {t : ℚ≥0} (t0 : 0 < t) : ∃ Φ : Floor (Y := Y.flat) H f home C.surface.F, S.B.Flows (fun r => (.log (r 0), .log (r 1))) Φ ∧ Φ.IsExact F n α β t ∧
      Nonempty (Φ.Fits F.frame w.zone count apart inf S.B.C n α β t) := by
  obtain ⟨Φ, flows, same, ⟨s⟩⟩ := S.B.exists_exact (home := home) F same w.zone count apart inf n α β t0
  obtain ⟨K, big, low⟩ := s.low
  exact ⟨Φ, flows, same, ⟨s.Λ, s.slow, s.fast, s.same, Φ.base.clears Φ.U Φ.Λ Φ.dom low, by obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := flows; exact (S.B.divides · |>.2), fun V cell cv pos high liftingCondition =>
    ⟨Φ.hasAdmissiblePoles_of_unit_pole V cell s.halves big low (by omega) cv pos high liftingCondition ⟨Prime.Term.isOpen_base V.R, rfl⟩ (V.base_le cell) And.right, Φ.nonempty_closed_plain_image V s.halves big low F.frame.big high⟩⟩⟩

end AssembledFrameData

open Grand Grand.Variety GaussianFoundations in
set_option maxHeartbeats 6400000 in
theorem Internal.decides_of_eventuallyHasRankFunctions {S : C.Shared 𝔸} {s : ℚ} {Ψ} {δ : Dials} {a H Q} {F : C.Frame Q H} {g : 𝔸.model.Hom C.total C.base.pull} {κ π size letters y K ε cost η m}
    {𝔅 : AssembledFrameData F g κ a π size letters y K ε cost η} {P : 𝔅.Placing δ m} {r w n₁} {β₀ β₁ : Fibres.Finer.Depth C.toScene} (reach : Summit.Generic.reach C.dim ≤ δ.N) (E0 : 0 ≤ δ.E)
    (yields : Prime.Term.AllYield C.dim δ.K δ.N δ.W (18 * δ.K ^ 2 + 1) δ.E) (main : Fibres.Finer.Aims S s Ψ a 1 H β₀) (n0 : 0 < n₁) (tune : Prime.Strong.AdaptedToDepths S s H β₁ n₁)
    (large : ∃ δ > (0 : ℝ), δ • majorant ≤ H.1) (full : F.frame.IsFull) (nums : π.Reads K cost cost ε) (r0 : 0 < r) (fixed : 𝔅.stand.Fixed w) (level : ∃ j, (C.tower.towerLevels.C j).Carries w.ψ)
    (narrow : ∀ v, w.ψ v ≠ 0 → |(FormsAsCovers.Close.flow C.Λ).pos v - s| ≤ S.w) (metered : P.EventuallyHasRankFunctions S s r w Ψ) : P.Decides S s r w := by
  have key {i e z c α : ℝ} (x : i ≤ 2 * z) (y : e ≤ z) (pos : 0 ≤ z) (three : 3 ≤ c) (le : 384 * c * z ≤ α) : i + e ≤ α / 4 := by nlinarith only [x, y, pos, three, le]
  have three : 3 ≤ Prime.Term.quotientValueConstCost C.dim := le_add_of_nonneg_right (by have := Prime.Term.roundingConstCost_nonneg (d := C.dim); clear * - this; positivity)
  have ne : NeZero δ.N := ⟨((Summit.Generic.reach_pos _).trans_le reach).ne'⟩
  obtain ⟨rows, shared, count, apart, inf, many, metered⟩ := metered
  replace nums : π.Reads 𝔅.𝒬.M.C cost cost 𝔅.𝒬.M.ε := (congrArg₂ (π.Reads · cost cost) 𝔅.margins.1 𝔅.margins.2).mpr nums
  have n₀ := F.frame.𝒰.neBot.nonempty.some
  have found := And.intro ((𝔅.home.hosts.banded w.zone).exists_standard count apart tripleUltrafilter) (𝔅.home.inner_spec (Y := 𝔅.𝕊.stage.Y n₀) (F' := C.surface.F) w.zone count apart)
  obtain ⟨⟨cell, -⟩, val, -, const⟩ := found
  let j := ((Grand.Variety.emb (Prime.Yoneda.Bunch (𝔅.𝕊.stage.Y n₀).C) (Op 𝔅.home.Ω)).comp Prime.Yoneda.Bunch.incl).toRingHom.comp (algebraMap ℚ (𝔅.𝕊.stage.Y n₀).C)
  have first : Algebra ℚ (Op (𝔅.home.tame w.zone count apart).L) := FormsAsCovers.Graph.JointVariety.ratAlgebra <|
    (RingEquiv.ofLeftInverse (f := (𝔅.home.tame w.zone count apart).ι.toRingHom) (Function.leftInverse_invFun (𝔅.home.tame w.zone count apart).ι.injective)).symm.toRingHom.comp <|
      ((diag tripleUltrafilter).toRingHom.comp j).codRestrict _ fun q => (const (fun _ => j q) fun _ => ⟨_, rfl⟩).elim fun _ e => ⟨_, (val _).trans e⟩
  have second (c : (𝔅.home.ground w.zone count apart).Cell tripleUltrafilter) (m) : Algebra ℚ (Op (c.Λ m).L) := FormsAsCovers.Graph.JointVariety.ratAlgebra <|
    (c.ρ m).comp (((Pi.constRingHom ..).comp j).codRestrict _ fun q => (Prime.Ground.mem_seqs ..).2 fun _ => (𝔅.home.ground w.zone count apart).le ⟨_, rfl⟩)
  have found := ((eventually_ge_atTop (β₀ 𝔅.home w)).and (eventually_gt_atTop (β₁ 𝔅.home w))).exists
  obtain ⟨k, tied, deep⟩ := found
  have dear : 1 ≤ cost ∧ 2 ≤ cost * 4 := by have := three.trans nums.pos.2; clear * - this; constructor <;> linarith
  have deeper : k ≤ (P.depth + 1) * k := Nat.le_mul_of_pos_left _ P.depth.succ_pos
  have found := metered cell ((P.depth + 1) * k * n₁) (Nat.mul_pos (deep.pos.trans_le deeper) n0)
  obtain ⟨Ours, some, single, all⟩ := found
  have small : (size + 2 : ℝ)⁻¹ ∈ Set.Ioc 0 1 := by clear * - size; exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith only [size.cast_nonneg (α := ℝ)])⟩
  refine ⟨rows, shared, count, apart, inf, many, first, second, fun x R t => ∃ flows fits same few aim base l aimed,
    @Ours x ⟨t.n, t.inf, t.Φ, t.D, t.steps, t.b, t.T, flows, fits, same, few, aim, base, l, aimed⟩ t.loose.t, fun x low R => ?_, fun x t each => ?_⟩; swap
  · choose flows fits same few aim base l aimed each using each
    have found := all x (fun i => ⟨(t i).n, (t i).inf, (t i).Φ, (t i).D, (t i).steps, (t i).b, (t i).T, flows i, fits i, same i, few i, aim i, base i, l i, aimed i⟩) (t · |>.loose.t) each
    dsimp only at found; exact found
  have found := 𝔅.decides rows shared
  obtain ⟨D, decides⟩ := found
  let _ := 𝔅.ranked
  rw [show π.rows = _ from (card_windows C.dim (x.job 𝔅.late).ω).symm] at decides
  have found := (x.job 𝔅.late).eventually_term w.zone count apart inf (ground g) (k₀ := 𝔅.k₀) (κ := Fin letters) (θ := 𝔅.θ) (γ := 𝔅.γ) (D := D) (𝔽 := C.surface.F) (@decides)
    many (Nat.le_add_left 3 _) (S.B.divides · |>.1)
  obtain ⟨α, b, cube, data⟩ := found
  refine ⟨D, b, ((cube.and data).and ((some x low D b).and ((single x low ⌈𝔅.θ / 𝔅.γ⌉₊ (R + (D + 1) + 2 / η)).and
    ((x.job 𝔅.late).eventually_low (f := ground g) (𝔽 := C.surface.F) (z := w.zone) (count := count) (apart := apart) (κ := Fin letters) (θ := 𝔅.θ) (γ := 𝔅.γ) (x.given.1 .fast))))).mono ?_⟩
  rintro n ⟨⟨cube, data⟩, some, single, lower⟩
  have room := ((x.job 𝔅.late).ample n).2.2
  obtain ⟨_, positive, room⟩ := room
  have found := Prime.Ends.Scalars.exists_divides (X := C.top) (Prime.Term.isAmple_of positive room)
  obtain ⟨roots, divides⟩ := found
  have found := roots.exists_image _ ((x.job 𝔅.late).ample n).2.2
  obtain ⟨axes, image⟩ := found
  have found := main F.frame.big large (f := ground g) (Y := (𝔅.𝕊.Z n).base) 𝔅.home (𝔅.same n) w (level.imp fun _ => Exists.imp fun _ k => k.2.2) narrow
  obtain ⟨i, main⟩ := found
  have found := And.intro (some i)
    (AssembledFrameData.Internal.exists_exact_fits S w (Y := (𝔅.𝕊.Z n).base) F 𝔅.home (𝔅.same n) count apart inf n (α n) ((P.place x.toSpot).β n) (x.job 𝔅.late).legs.2.2)
  obtain ⟨⟨z, V, base, ⟨ez, eV⟩, suits, above, some⟩, Φ, flows, exact', ⟨fits⟩⟩ := found
  have found := data 𝔅.home 𝔅.emb 𝔅.home.closed fixed cell Φ fits axes
  obtain ⟨T, same, degrees⟩ := found
  have found := main ez eV suits.1 above suits.2.2 flows cell T.bed roots ((congrArg (·.x) same).trans image) (divides · |>.2) (Prime.Term.isAmple_of positive room)
    (Prime.Term.Job.IsStrict.step (J := x.job 𝔅.late) (fun n => ⟨_, (P.strict x.toSpot).choose_spec n⟩) full n)
    (Prime.Term.vol_pos F.frame.big positive room) (-P.o x.toSpot n) δ.N reach _
    (tied.trans (deeper.trans (Nat.le_mul_of_pos_right _ n0)))
    (tune flows w narrow _ (deep.trans_le deeper) ez eV cell T.bed.isLean_bot)
  obtain ⟨aim, l, ⟨-, rfl, rfl, eβ⟩, aimed⟩ := found
  let t : P.Term S s w count apart x := ⟨n, inf, Φ, D, α n, b, T, flows, fits, exact', cube, aim, base, l, aimed⟩
  have found := And.intro (t.nonempty_dividingLine degrees) (some t ⟨rfl, rfl, rfl, rfl, eβ⟩)
  obtain ⟨⟨dividingLine⟩, L, q, meters, mine⟩ := found
  have found := yields aim cell T.poles ((x.job 𝔅.late).ample n).2.1.nef aimed.level (level.elim fun _ k => ⟨_, Exists.imp (fun _ k => k.2.2) k⟩) (q := q) (P.places _).start small
    (mul_nonneg (div_nonneg (mul_nonneg π.pos.1.le E0) r0.le) (mul_pos (pow_pos (F.pos n).1 _) aimed.pos).le) meters cost dear.1
  obtain ⟨u, ours, ⟨eL, keeps⟩, solved⟩ := found
  replace mine := mine ours eL keeps
  obtain ⟨mine, gauged⟩ := mine
  replace single := single t rfl _ mine
  dsimp only [t] at single gauged
  let v : 𝔅.stand.TestedTerm w count apart x R := ⟨n, inf, Φ, D, α n, b, T, dividingLine, u, by dsimp only; exact single⟩
  have found := And.intro (flows.exists_spanning T.V T.high (Prime.Yoneda.isFed (((𝔅.𝕊.stage.pow 𝔅.𝒬.ν').pow 𝔅.𝒬.ν).isTame.regular n))) aimed.legs
  obtain ⟨⟨_, _, _, plane, -⟩, e, _, _, legs, ray⟩ := found
  replace lower := lower T fits (j := α n) (k := P.depth) (β₁ := aim.Θ.β) suits.2.2 suits.2.1 (Prime.Strong.below_floor flows :) (S.positive s flows w narrow count apart inf) plane cell
    (tune flows w narrow k deep ez eV cell) ((Nat.mul_le_mul_right _ P.depth.le_succ).trans (eβ.trans (mul_assoc ..)).ge) legs.1 legs.2.1 legs.2.2
  replace lower := (congrArg (T.IsLow x.g (α n) P.depth aim.Θ.z suits.2.1.choose aim.Θ.W · aim.Θ.β) ray).mpr lower
  refine ⟨v, ⟨rfl, rfl, rfl⟩, ?_, ?_, fun pos => ?_⟩
  · dsimp only [v]; exact ⟨flows, fits, exact', cube, aim, base, l, aimed, mine⟩
  · unfold AssembledFrameData.Placing.Aimed; dsimp only [v]; exact ⟨flows, fits, exact', degrees, ne, aim, base, l, suits, aimed, ours, lower, gauged, trivial⟩
  refine solved (v.test pos) rfl dear.2 ?_
  have found := And.intro (v.irr_whole fixed) (Prime.Term.whole_le (K := (x.job 𝔅.late).K) ((le_add_of_le_of_nonneg (x.job 𝔅.late).margins.1 (Nat.ofNat_nonneg 9)).trans (x.job 𝔅.late).le_K)
    nums.pos.1
    (𝔅.late.margins.2.1.1.trans_le 𝔅.late.margins.2.1.2).le v.mass_mem.1 (add_le_add low le_rfl) T.top)
  obtain ⟨⟨irr, e0⟩, top, unit⟩ := found
  exact key ((T.V.termSharedConstants T.V.poles).irr_whole (irr.trans top) (e0.trans top)) ((𝔅.late.small _ ((P.place x.toSpot).unit.2.1.trans T.mem.1)).2.2.trans unit) (e0.trans top) three nums.small.2

theorem Internal.exists_decides (tailored : C.IsTailored) (S : C.Shared 𝔸) (s : ℚ) : ∃ Ψ : ℕ → C.T.P → ℝ, (∀ k, Summit.Exact.IsBase C.o (C.pr · |>.det) 0 (Ψ k)) ∧ ∀ᶠ δ in dials, ∀ a, ∀ᶠ H in polars C.Top,
    (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) → ∀ {Q} {F : C.Frame Q H}, F.frame.IsFull → ∀ {g : 𝔸.model.Hom C.total C.base.pull} {κ π size letters y K ε cost η m}
      {𝔅 : AssembledFrameData F g κ a π size letters y K ε cost η} {P : 𝔅.Placing δ m} {r w}, π.Reads K cost cost ε → 0 < r → 𝔅.stand.Fixed w → (∃ j, (C.tower.towerLevels.C j).Carries w.ψ) →
      (∀ v, w.ψ v ≠ 0 → |(FormsAsCovers.Close.flow C.Λ).pos v - s| ≤ S.w) → P.EventuallyHasRankFunctions S s r w Ψ → P.Decides S s r w := by
  have owns := Fibres.Finer.exists_powerCellFormulaAll (S.owns s)
  obtain ⟨Ψ, base, owns⟩ := owns
  have all : ∀ᶠ δ in dials, Summit.Generic.reach C.dim ≤ δ.N ∧ 0 ≤ δ.E ∧ Prime.Term.AllYield C.dim δ.K δ.N δ.W (18 * δ.K ^ 2 + 1) δ.E :=
    eventually_dials.2 <| (eventually_ge_atTop (Summit.Generic.reach C.dim)).mono fun K wide => ((eventually_ge_atTop _).and (Prime.Term.eventually_yields C.dim K (by omega)
      (c := 18 * K ^ 2 + 1) (by positivity))).mono fun _ k => k.2.mono fun _ l => ((eventually_ge_atTop 0).and l).mono fun _ => .intro k.1
  refine ⟨Ψ, base, all.mono fun δ k a => ((Fibres.Finer.eventually_aimed S owns a 1).and (Prime.Strong.eventually_adaptedToDepths tailored S s)).mono ?_⟩
  rintro H ⟨⟨_, main⟩, tune⟩ large Q F full g κ π size letters y K ε cost η m 𝔅 P r w
  replace tune := tune large
  obtain ⟨_, _, n0, tune⟩ := tune
  exact Internal.decides_of_eventuallyHasRankFunctions k.1 k.2.1 @k.2.2 main n0 @tune large full

export Internal (exists_decides)

end FormsAsCovers.Summit.Main
