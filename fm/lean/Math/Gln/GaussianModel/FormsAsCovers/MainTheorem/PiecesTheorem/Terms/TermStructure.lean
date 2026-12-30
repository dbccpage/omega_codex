import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.AllEventualTerms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.OpenUnitPole
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.QuotientPoles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.MatrixRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.TermRays

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Term
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Powers Model Model.Over
open Products.Lat (Stage Mult Presented Leg Dir Margins)
open Products.Steps (tick)
open Yoneda (Sites ClosureSquareData Decides)
open FormsAsCovers.Summit.Prime.Ends (Ready StepScaleParameters corner generic)
open UltraPower (diag)
open Closed

local notation "Cv" => Grand.Limit.IsConvex

theorem growth_le {m δ ε u g A e : ℝ} (m0 : 0 < m) (mem : δ ∈ Set.Ioc 0 ε) (u0 : 0 ≤ u) (top : g ≤ A * (ε * m)) (h : e ≤ (g / (δ * m) + 1) * (δ * u)) : e ≤ (g / m + δ) * u ∧ e ≤ (A + 1) * (ε * u) := by
  have δ0 := mem.1
  replace h : e ≤ (g / m + δ) * u := h.trans_eq (by field_simp)
  exact ⟨h, by grw [h, top, mem.2]; exact le_of_eq (by field_simp)⟩

theorem exists_constants (L : Lin) [World L] [Arith L] (k₀ : Lin) [Ranked k₀] [RamanujanBound.IsHard k₀] (κ : Type) [Fintype κ] {θ : ℝ} (pos : 0 < θ) : ∃ γ > 0, ∀ n > (0 : ℕ), ∀ ε > (0 : ℝ), ∀ margin > (0 : ℝ),
    ∃ ζ > 0, ∃ s c : ℕ, (∀ a ≥ (2 * n : ℝ)⁻¹, 12 * ζ < margin * a ∧ 8 * ζ ≤ ε * a ∧ ∀ t ≥ s, (t + 2 : ℝ)⁻¹ ≤ ε * a) ∧
      ∀ (𝔽 : CoverField L) [IsCover 𝔽] (S T), ∃ D, Decides 𝔽 k₀ κ S T n c θ γ ζ D := (Yoneda.exists_decides (L := L) k₀ κ pos).imp fun _ => .imp_right fun all n n0 ε ε0 margin p => by
  obtain ⟨ζ, z, small⟩ := exists_pos_mul_lt (show 0 < min (margin * (2 * n : ℝ)⁻¹) (ε * (2 * n : ℝ)⁻¹) by positivity) 12
  obtain ⟨⟨c, all⟩, s, big⟩ := And.intro (all ζ z) (exists_nat_ge ζ⁻¹)
  refine ⟨ζ, z, s, c, fun a le => ?_, fun 𝔽 _ S T => all 𝔽 S T n⟩
  grw [lt_min_iff, ← le] at small
  exact ⟨small.1, by linarith, fun t l => (inv_le_of_inv_le₀ z (by grw [big, ← l]; simp)).trans (by linarith)⟩

section
variable {P R Ω ι : Type} [Limit.Divisors P] [OpField R] [OpField Ω] {d s : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C R] [Serves Y.C R] {Ξ : Yoneda.Exchange Y.C R}
  {T : Yoneda.NearSectionPair H Ξ} {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {M : Y.Mod H} {Z : Products.GradedSubmodules M} {ω : Windows} {o h : Deg H} (V : Piece N Z ω o h s)

omit [NeZero d] [Serves Y.C R] in
theorem corner_high {F : Products.Lat.Frame ι X H} (g : Products.Lat.Point) {n f} {β : ℕ} {u : Deg H} (e : (β + 1 : ℝ) • u = F.deg (Dir.fast.by f) n) (c : Cv (u - T.legs true (0, 1)).1)
    (pos : 0 < g .fast) (le : (f / g .fast : ℝ) ≤ β) : Cv (corner F g n (T.legs true) - T.deg 1).1 := by
  rw [div_le_iff₀ (mod_cast pos)] at le
  refine Near.Second.convex_of (show Cv (F.deg (Function.update (Function.update g .slow 0) .fast 0) n + (u - T.legs true (0, 1))).1 from (F.convex_deg _ n).add c) (F.fast.isConvex n)
    (sub_nonneg.2 (show (f / (β + 1) : ℝ) ≤ g .fast from (div_le_iff₀ β.cast_add_one_pos).2 (by linarith [show (0 : ℝ) ≤ g .fast by positivity]))) ?_
  rw [Prime.Ends.corner, show T.deg 1 = T.legs true (1, 0) + T.legs true (0, 1) by rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]; rfl, (eq_inv_smul_iff₀ β.cast_add_one_ne_zero).2 e, F.deg_by]
  simp [Products.Lat.Frame.deg, Products.Lat.Frame.dir, show (Finset.univ : Finset Dir) = {.one, .two, .fast, .slow, .round, .rest} from rfl]; module

omit [NeZero d] [Serves Y.C R] in
theorem corner_room {F : Products.Lat.Frame ι X H} {g : Products.Lat.Point} (one : g .slow = 1) {n} {α : ℕ} {Λ : ℝ × ℝ →ₗ[ℝ] Deg H} (e : (α + 1 : ℝ) • Λ (1, 0) = F.slow.deg n)
    (c : Cv (T.legs true ((α + 1 : ℕ), (0 : ℕ)) - Λ ((α + 1 : ℕ), (0 : ℕ))).1) {x} (k : Cv (F.deg g n + x).1) : Cv (α • T.deg 1 + (Prime.Ends.corner F g n (T.legs true) + x)).1 := by
  rw [show (((α + 1 : ℕ), (0 : ℕ)) : ℝ × ℝ) = (α + 1 : ℝ) • (1, 0) by simp, map_smul, map_smul, e] at c
  refine Near.Second.convex_of (show Cv (F.deg g n + x + ((α + 1 : ℝ) • T.legs true (1, 0) - F.slow.deg n)).1 from k.add c)
    (show Cv (T.legs true (0, 1)).1 from T.isConvex (v := (1, 0)) ⟨zero_le_one, le_rfl⟩) α.cast_nonneg ?_
  rw [Prime.Ends.corner, show T.deg 1 = T.legs true (1, 0) + T.legs true (0, 1) by rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]; rfl]
  simp [Products.Lat.Frame.deg, Products.Lat.Frame.dir, show (Finset.univ : Finset Dir) = {.one, .two, .fast, .slow, .round, .rest} from rfl, one]; module

end

variable {P ι : Type} [Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Stage F} (h : Ready E) (ν ν' : Mult ι)

structure Job where
  p : Presented ((E.pow ν').pow ν)
  N₀ : ((E.pow ν').pow ν).Sub
  N : ((h.stage.pow ν').pow ν).Sub
  (g : Products.Lat.Point) (L : Leg ι)
  follows : h.Follows ν ν' N₀ N
  formula : ∀ δ > 0, ((h.stage.pow ν').pow ν).plain.Formula (Function.update g .slow δ) N
  tied : ∀ᶠ n in F.𝒰, ∃ k U, Ends.IsTied (N₀ n) k U ∧ 0 ∈ U ∧ U.Finite ∧ ∀ x ∈ U, Cv (F.deg g n + x).1
  legs : g .slow = 1 ∧ 0 < g .fast ∧ 0 < L.f
  (M : Margins) (m ζ level : ℝ) (t c s : ℕ) (ω : Windows) (Δ : StepScaleParameters d (F.r₁ + 1))
  (𝒯 : Finset (ι → Transport.Test H)) (v : (ι → Transport.Test H) → ℝ)
  stable : (h.site ν ν' p N g L).IsStable M 𝒯 (h.stage.natural ν ν') m v
  pos : 0 < m ∧ 0 < ζ ∧ 0 < t ∧ 0 < ω.total (h.site ν ν' p N g L)
  margins : 1 ≤ M.C ∧ M.δ ∈ Set.Ioc 0 M.ε ∧ M.η ∈ Set.Icc 0 M.ε
  slope : M.l / (d + 1) ∈ Set.Icc 0 4
  mesh : t * ω.q = M.q ∧ ω.step = 2 ^ Δ.i ∧ (∀ r, ω.level d r ≤ ω.q) ∧ ∀ k, Δ.A * 2 ^ Δ.i ≤ ω.start k ∧ ω.start k + Δ.A * 2 ^ Δ.i ≤ ω.q
  card : (4 * Yoneda.size 1 c + 12 + 1) * Fintype.card (Finset (Fin (d + 1)) × ω.Idx) = M.c + 1
  top : letI x := generic (h.site ν ν' p N g L) ω.q; x ω.q - M.l * x 0 ≤ level * (M.ε * m)
  small : letI a := m / (2 * ω.total (h.site ν ν' p N g L)); 12 * ζ < M.ζ * a ∧ 8 * ζ ≤ M.ε * a ∧ (s + 2 : ℝ)⁻¹ ≤ M.ε * a
  (e 𝔥 : ι → Deg H)
  step (n) : 𝔥 n = F.deg (tick .one ω.q 1) n + e n
  tiny : F.Tiny e ∧ ∀ n, Cv (e n).1 ∧ 0 ≤ (e n).1
  ample (n) : 0 < X.vol (𝔥 n) ∧ Transport.IsAmple ((E.Y n).all.rich H) (𝔥 n) ∧ Transport.IsAmple ((E.Y n).all.rich H) (ω.step • 𝔥 n)
  β : ι → ℕ
  large : Tendsto β F.𝒰 atTop

variable {P₀ : Type} [FormsAsCovers.Graph.Meets 1 P₀] {𝕃 : Lin} [World 𝕃] [Arith 𝕃] {W : Counted P₀} {A : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ} {f : A.model.Lower X pull} {𝔽 : CoverField 𝕃} [IsCover 𝔽]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] (z : Zone (Weil 𝕃) Γ) {rows shared : Set Site} (count : (rows ∪ shared).Countable)
  (apart : Disjoint rows shared) (inf : rows.Infinite)

variable (F) in
structure Floor.Fits {Y : X.Over} {i : Op (Far.Const 𝕃) →ₒ Y.C} {home : ClosureSquareData i} (Φ : Floor H f home 𝔽) (C : ℕ → ℕ) (n : ι) (α β : ℕ) (t : ℚ≥0) where
  Λ : ℝ × ℝ →ₗ[ℝ] Deg H
  slow : (α + 1 : ℝ) • Λ (1, 0) = F.slow.deg n
  fast : (β + 1 : ℝ) • Λ (0, 1) = F.deg (Dir.fast.by t) n
  same (a b : ℕ) : Λ (a, b) - Φ.baseComparison₃.legs true (a, b) ∈ Ends.principal Y H ∧ Cv (Λ (a, b) - Φ.baseComparison₃.legs true (a, b)).1 ∧ Cv (Φ.baseComparison₃.legs true (a, b) - Λ (a, b)).1
  clears : Φ.baseComparison₃.Clears
  divides (k : ℕ) : Yoneda.Divides Φ.holds A (1 / (k + 1)) (C k)
  pieces {M : Y.Mod H} {Z : Products.GradedSubmodules M} {ω o h s} (V : Piece (Φ.sites z count apart inf) Z ω o h s) : (home.ground z count apart).Cell tripleUltrafilter → Cv h.1 → 0 < X.vol h → Cv (o - Φ.baseComparison₃.deg 1).1 →
    Yoneda.IsFed M → V.HasAdmissiblePoles V.poles ∧ Nonempty (RegularPieceModule V ((emb (Yoneda.Bunch Y.C) (Op home.Ω)).comp Yoneda.Bunch.incl))

namespace Job
variable {h ν ν'} (J : Job h ν ν') (κ : Type) [Fintype κ] (θ γ : ℝ) (D : ℕ)

protected abbrev rows := Fintype.card (Finset (Fin (d + 1)) × J.ω.Idx)

abbrev site := h.site ν ν' J.p J.N J.g J.L

set_option maxHeartbeats 1600000 in
structure Data (α b : ℕ) (n : ι) {i : Op (Far.Const 𝕃) →ₒ (E.Y n).C} {home : ClosureSquareData i} (Φ : Floor H f home 𝔽) where
  V : Piece (Y := (E.Y n)) (Φ.sites z count apart inf) (J.N₀ n) J.ω (corner F J.g n (Φ.baseComparison₃.legs true)) (J.𝔥 n) J.s
  high : Cv (corner F J.g n (Φ.baseComparison₃.legs true) - Φ.baseComparison₃.deg 1).1
  bed : RegularPieceModule V ((emb (Yoneda.Bunch (E.Y n).C) (Op home.Ω)).comp Yoneda.Bunch.incl)
  poles {u y} : (bed.inner.allPoles (Φ.sites z count apart inf).splits).Mem u y → (V.inner.allPoles (Φ.sites z count apart inf).splits).Mem u y
  fair : V.HasAdmissiblePoles V.poles
  m' : ℝ
  mem : m' ∈ Set.Icc (J.m / (2 * J.ω.total J.site)) (2 * J.m / J.ω.total J.site)
  twists : (h.term ν ν' J.Δ J.site J.M J.m J.ω.q n (J.𝔥 n) V.axes.x).Twists V.cast m'
  weight : J.m * (V.w * ((h.stage.pow ν').pow ν).unit n / ((α + 1) * (J.β n + 1))) = m'
  sees : Interior.Sees (Y := (E.Y n)) (Products.GradedSubmodules.quot (J.N₀ n)) V.inner (fun i => F.deg (J.site.far i) n) fun i => J.m * J.site.unit n i / m'
  growth : V.excess J.M.l ⊤ ≤ ((Prime.Ends.generic J.site J.ω.q J.ω.q - J.M.l * Prime.Ends.generic J.site J.ω.q 0) / J.m + J.M.δ) * m'
  top : V.excess J.M.l ⊤ ≤ (J.level + 1) * (J.M.ε * m')
  degrees : ℕ → ℕ
  storey (closed fixed) (a : κ → Op (home.tame z count apart).L) (letters : ∀ j, a j ∈ V.letters V.poles ∧ Lies (rows ∪ shared) (a j)) : ∃ j ≤ D, ∃ R,
    Decided (fair.over closed fixed J.slope).frame a (fun j => (letters j).imp_left And.left) R J.c θ γ J.ζ (1 / (j + 1)) ∧
    ∀ (dividingLine : V.StandardDividingLine degrees) U, (V.tuple V.poles).IsSub ((fair.over closed fixed J.slope).frame.j U) → IsShallow R J.c J.ζ U →
      ObeysDeficitBounds (N₀ := J.N₀) J.t J.m h ν ν' J.Δ J.M J.ω J.site J.𝒯 J.v b J.ζ V V.poles twists dividingLine.line ((fair.over closed fixed J.slope).frame.j U)

variable {κ θ γ D}

set_option maxHeartbeats 3200000 in
theorem eventually_term (f : A.model.Lower X pull) {k₀ : Lin} [Ranked k₀] (all : Decides 𝔽 k₀ κ rows shared (Fintype.card (Finset (Fin (d + 1)) × J.ω.Idx)) J.c θ γ J.ζ D) (many : shared.Infinite) (three : 2 < d)
    {C : ℕ → ℕ} (four : ∀ k, 4 ≤ C k) : ∃ (α : ι → ℕ) (b : ℕ), (∀ᶠ n in F.𝒰, α n + 1 ≤ (J.β n + 1) ^ 3) ∧
      ∀ᶠ n in F.𝒰, ∀ {i : Op (Far.Const 𝕃) →ₒ (E.Y n).C} (home : ClosureSquareData i),
      Emb k₀ home.k.lin → IsClosure home.k home.k →
      (home.hosts.action z).fixedBy ((home.hosts.action z).fixing (square 𝔽 home.k home.σ)) = square 𝔽 home.k home.σ → (home.ground z count apart).Cell tripleUltrafilter →
      ∀ (Φ : Floor H f home 𝔽) ⦃C₀⦄, Φ.Fits F z count apart inf C₀ n (α n) (J.β n) J.L.f → ∀ axes, ∃ T : J.Data z count apart inf κ θ γ D (α n) b n Φ, T.V.axes = axes ∧ T.degrees = C := by
  obtain ⟨⟨m0, ζ0, t0, total⟩, ⟨slow, fast, f0⟩, eq, step, le, fits⟩ := And.intro J.pos (And.intro J.legs J.mesh)
  obtain ⟨α, b, cube, main⟩ := eventually_storey J.Δ J.ω J.follows slow J.formula J.step J.tiny.1 J.tiny.2 total f z count apart inf true J.stable m0 J.margins.1 J.slope J.margins.2.1 J.margins.2.2
    t0 eq step le fits J.card (div_mul_cancel₀ _ (mul_pos J.margins.2.1.1 m0).ne').ge J.large all ζ0 J.small four
  refine ⟨α, b, cube, ?_⟩
  filter_upwards [J.tied, main, eventually_piece J.ω J.follows slow J.formula J.step J.tiny.1 J.tiny.2 total true,
    (tendsto_natCast_atTop_atTop.comp J.large).eventually_ge_atTop (J.L.f / J.g .fast : ℝ)] with n shifts main piece late i home hard closed fixed cell Φ _ s axes
  obtain ⟨k, U, tied, zero, fin, cv⟩ := shifts
  have high := corner_high (T := Φ.baseComparison₃) J.g s.fast (by simpa only [Nat.cast_zero, Nat.cast_one] using (s.same 0 1).2.1) fast late
  have pencils := Φ.base.hasPencils Φ.U Φ.Λ Φ.dom
  have clears := s.clears
  have convex : Cv (J.𝔥 n).1 := J.step n ▸ (F.convex_deg _ n).add (J.tiny.2 n).1
  obtain ⟨V, ours⟩ : ∃ V : Piece (Y := (E.Y n)) (Φ.sites z count apart inf) (J.N₀ n) J.ω (corner F J.g n (Φ.baseComparison₃.legs true)) (J.𝔥 n) J.s, V.axes = axes :=
    (piece (Φ.sites z count apart inf) J.s s.slow s.fast (s.same · · |>.1) pencils many (J.ample n).2.2 high).elim fun V => ⟨{ V with axes }, rfl⟩
  obtain ⟨fair, ⟨bed⟩⟩ := s.pieces V cell convex (J.ample n).1 high (Yoneda.isFed (((E.pow ν').pow ν).isTame.regular n))
  have poles {u y} (m : (bed.inner.allPoles (Φ.sites z count apart inf).splits).Mem u y) :=
    V.toScaled.isPole Φ.line.1 clears F.big (h.taut_pow ν ν' n) (((E.pow ν').pow ν).isTame.regular n) tied zero fin
      ⟨(F.convex_deg _ n).add (Φ.baseComparison₃.isConvex (v := (0, 1)) ⟨le_rfl, zero_le_one⟩), α n, fun x m => corner_room slow s.slow (s.same (α n + 1) 0).2.2 (cv x m)⟩
      bed.R (by rw [bed.eq]; exact ⟨V.isBed.1, V.isBed.2.1⟩) m cell bed.π bed.full
  obtain ⟨m', mem, twists, weight, top, storey⟩ := main fair closed fixed hard clears
    s.slow s.fast (s.same · · |>.1) (J.ample n).2.1 fun c => (Φ.base.hasLegs Φ.U Φ.Λ Φ.dom).exists_lt three c convex (J.ample n).1 1
  replace top := growth_le m0 J.margins.2.1 (mem.1.trans' (by positivity)) J.top top
  exact ⟨⟨V, high, bed, poles, fair, m', mem, twists, weight, twists.sees (lt_of_lt_of_le (by positivity) mem.1).ne' Φ.line.1 clears pencils F.big
    (Yoneda.isFed (((E.pow ν').pow ν).isTame.regular n)) ((F.convex_deg _ n).add (Φ.baseComparison₃.isConvex (v := (0, 1)) ⟨le_rfl, zero_le_one⟩)), top.1, top.2, C, fun _ _ => storey⟩, ours, rfl⟩

end FormsAsCovers.Summit.Prime.Term.Job
