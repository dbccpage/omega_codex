import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.Main

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Term
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near Model Model.Over
open Grand.Limit (Divisors)
open Products.Lat (Stage Mult Presented Leg Dir Margins)
open Products.Steps (tick)
open Yoneda (NearSectionPair Sites ClosureSquareData Decides whole whole_apply)
open Ends (Ready StepScaleParameters corner generic Labels)
open Closed

variable {P ι : Type} [Divisors P] {d t c s : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Stage F} {m : ℝ} {h : Ready E} {ν ν' : Mult ι}
  (Δ : StepScaleParameters d (F.r₁ + 1)) {p : Presented ((E.pow ν').pow ν)} {N₀ : ((E.pow ν').pow ν).Sub} {N : ((h.stage.pow ν').pow ν).Sub} {g : Products.Lat.Point} {L : Leg ι} {M : Margins} (ω : Windows)
  {β : ι → ℕ} {e 𝔥 : ι → Deg H}

variable (follows : h.Follows ν ν' N₀ N) (slow : g .slow = 1) (formula : ∀ δ > 0, ((h.stage.pow ν').pow ν).plain.Formula (Function.update g .slow δ) N)
  (deg : ∀ n, 𝔥 n = F.deg (tick .one ω.q 1) n + e n) (tiny : F.Tiny e) (cv : ∀ n, Limit.IsConvex (e n).1 ∧ 0 ≤ (e n).1) (pos : 0 < ω.total (h.site ν ν' p N g L))
include follows slow formula deg tiny cv pos

variable {P₀ : Type} {d₀ : ℕ} [FormsAsCovers.Graph.Meets d₀ P₀] {𝕃 : Lin} [World 𝕃] [Arith 𝕃] {W : Counted P₀} {A : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ} (f : A.model.Lower X pull) {𝔽 : CoverField 𝕃}
  [IsCover 𝔽] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (z : Zone (Weil 𝕃) G) {rows shared : Set Site} (count : (rows ∪ shared).Countable)
  (apart : Disjoint rows shared) (inf : rows.Infinite) {k₀ : Lin} [Ranked k₀] {κ : Type} [Fintype κ] {θ γ ζ : ℝ} {D : ℕ}

set_option maxHeartbeats 1200000 in
theorem eventually_storey (side) {𝒯 v} (st : (h.site ν ν' p N g L).IsStable M 𝒯 (h.stage.natural ν ν') m v) (m0 : 0 < m) (one : 1 ≤ M.C) (slope : M.l / (d + 1) ∈ Set.Icc 0 4)
    (δ0 : M.δ ∈ Set.Ioc 0 M.ε) (η0 : M.η ∈ Set.Icc 0 M.ε) (t0 : 0 < t) (eq : t * ω.q = M.q) (step : ω.step = 2 ^ Δ.i) (le : ∀ r, ω.level d r ≤ ω.q)
    (fits : ∀ k, Δ.A * 2 ^ Δ.i ≤ ω.start k ∧ ω.start k + Δ.A * 2 ^ Δ.i ≤ ω.q) (card : (4 * Yoneda.size 1 c + 12 + 1) * Fintype.card (Finset (Fin (d + 1)) × ω.Idx) = M.c + 1)
    {level : ℝ} (top : generic (h.site ν ν' p N g L) ω.q ω.q - M.l * generic (h.site ν ν' p N g L) ω.q 0 ≤ level * (M.δ * m)) (large : Tendsto β F.𝒰 atTop)
    (all : Decides 𝔽 k₀ κ rows shared (Fintype.card (Finset (Fin (d + 1)) × ω.Idx)) c θ γ ζ D) (ζ0 : 0 < ζ)
    (small : letI a := m / (2 * ω.total (h.site ν ν' p N g L)); 12 * ζ < M.ζ * a ∧ 8 * ζ ≤ M.ε * a ∧ (s + 2 : ℝ)⁻¹ ≤ M.ε * a) {C : ℕ → ℕ} (four : ∀ k, 4 ≤ C k) :
    ∃ (α : ι → ℕ) (b : ℕ), (∀ᶠ n in F.𝒰, α n + 1 ≤ (β n + 1) ^ 3) ∧
      ∀ᶠ n in F.𝒰, ∀ {i : Op (Far.Const 𝕃) →ₒ (E.Y n).C} {home : ClosureSquareData i} {Φ : Floor H f home 𝔽}
      {V : Piece (Y := E.Y n) (Φ.sites z count apart inf) (N₀ n) ω (corner F g n (Φ.baseComparison₃.legs side)) (𝔥 n) s} {poles : V.inner.Poles (Φ.sites z count apart inf).splits} (fair : V.HasAdmissiblePoles poles)
      (closed fixed), Emb k₀ home.k.lin → Φ.baseComparison₃.Clears → ∀ {Λ : ℝ × ℝ →ₗ[ℝ] Deg H}, (α n + 1 : ℝ) • Λ (1, 0) = F.slow.deg n →
      (β n + 1 : ℝ) • Λ (0, 1) = F.deg (Dir.fast.by L.f) n → (∀ a b : ℕ, Λ (a, b) - Φ.baseComparison₃.legs side (a, b) ∈ Ends.principal (E.Y n) H) → Transport.IsAmple ((E.Y n).all.rich H) (𝔥 n) →
      (∀ {U : P → ℝ}, Limit.IsConvex U → ∃ p, (Φ.baseComparison₃.deg 1).1 p < U p + (𝔥 n).1 p) → ∃ m' ∈ Set.Icc (m / (2 * ω.total (h.site ν ν' p N g L))) (2 * m / ω.total (h.site ν ν' p N g L)),
      ∃ T : (h.term ν ν' Δ (h.site ν ν' p N g L) M m ω.q n (𝔥 n) V.axes.x).Twists V.cast m', m * (V.w * ((h.stage.pow ν').pow ν).unit n / ((α n + 1) * (β n + 1))) = m' ∧
        V.excess M.l ⊤ ≤ (level + 1) * (M.δ * m') ∧
        ∀ (a : κ → Op (home.tame z count apart).L) (letters : ∀ j, a j ∈ V.letters poles ∧ Lies (rows ∪ shared) (a j)), ∃ j ≤ D, ∃ R,
          Decided (fair.over closed fixed slope).frame a (fun j => (letters j).imp_left And.left) R c θ γ ζ (1 / (j + 1)) ∧
          ∀ (dividingLine : V.StandardDividingLine C) U, (V.tuple poles).IsSub ((fair.over closed fixed slope).frame.j U) → IsShallow R c ζ U →
            ObeysDeficitBounds (N₀ := N₀) t m h ν ν' Δ M ω (h.site ν ν' p N g L) 𝒯 v b ζ V poles T dividingLine.line ((fair.over closed fixed slope).frame.j U) := by
  obtain ⟨r, few⟩ := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (5 * 4 ^ D * (3 ^ c - 1))).eventually_le_const ((mul_zero _).trans_lt ζ0)).exists
  obtain ⟨k, k0, α, b, cube, main⟩ := eventually_tuple Δ ω follows slow formula deg tiny cv pos side st m0 one slope δ0 η0 t0 eq step le fits card top large
    (τ := (522 * Fintype.card (Finset (Fin (d + 1)) × ω.Idx) ^ 2 * D + 2 : ℝ)⁻¹) ζ0 (by positivity) (2 ^ D * C r * (D + 1)) small
  refine ⟨α, b, cube, ?_⟩
  filter_upwards [main] with n main i home Φ V poles fair closed fixed hard clears Λ x y same ample thin
  refine (main fair clears x y same ample thin).imp fun m' => .imp_right (.imp fun T => .imp_right (.imp_right fun main a letters => ?_))
  obtain ⟨j, le, R, decided, near⟩ := fair.exists_decided closed fixed slope hard all (Nat.one_div_pos_of_nat (n := r)).le (four r) (mul_pos k0 (β n).succ_pos)
    (deg n ▸ (F.convex_deg _ n).add (cv n).1) thin (V.settled_of_lt_mul_sq fair.unit le_rfl main.1) a letters
  exact ⟨j, le, R, decided, fun dividingLine U sub shallow => (near dividingLine.line ⟨dividingLine.divided r, dividingLine.const⟩ U shallow).elim fun Z k => main.2 dividingLine.line _ Z sub k.1 (k.2.trans (by linarith only [few]))⟩

end FormsAsCovers.Summit.Prime.Term
