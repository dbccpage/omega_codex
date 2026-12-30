import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.ReadRow

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Main.Choices
open Filter Topology
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent GaussianFoundations.Integers Powers Closed
open Grand.Limit (IsConvex majorant)
open FormsAsCovers.Summit.Fibres (polars)
open FormsAsCovers.Summit.Fibres.Finer.FibreRefinement (DensityRay)
open FormsAsCovers.Summit.Prime.Interior (Sited View IsConvexUpToNegligible)
open FormsAsCovers.Summit.Products.Lat (grid)
variable {G : Given} (C : Choices G) [C.HasGrids] (a : Fin 2 → signs)

omit [C.HasGrids] in
theorem exists_edge {ι : Type} {H : (Summit.convex C.Top).Convex} {z₁ z₂ : ι → Deg H} {edge : Fin 2 → ℕ → C.T.P → ℝ} {n} (x : ∃ l, (z₁ n).1 = edge 1 l ∘ C.place 1)
    (y : ∃ l, (z₂ n).1 = edge 0 l ∘ C.place 0) (e i : Bool) (k l : ℕ) : ∃ m : Fin 2 → ℕ × ℕ,
    (cond e (k • z₁) (cond i (k • z₁ + l • z₂) (l • z₂)) n).1 = C.onSides (fun i => (m i).1 • edge i (m i).2) (cond e (some 1) (cond i none (some 0))) := by
  obtain ⟨⟨a, x⟩, b, y⟩ := And.intro x y
  replace x := congrArg (k • ·) x; replace y := congrArg (l • ·) y
  refine ⟨![(l, b), (k, a)], ?_⟩
  cases e; cases i
  exacts [y, (add_comm ..).trans (congrArg₂ (· + ·) y x), x]

set_option maxHeartbeats 3200000 in
theorem exists_lift_label_readings (k : Option (Fin 2)) (A : C.FilterPositions) {t : ℚ≥0} (t0 : 0 < t) (t1 : t ≤ 1) {K : ℝ} (K0 : 0 ≤ K) : ∃ B > (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ Q : Fin 2 → C.T.P → ℝ,
    (∀ i, k.getD i = i → ∃ U, Fibres.Polytope.Exceeds C.total (C.fast + ∑ j, ![C.slow] j) majorant U (Q i)) →
    ∀ {𝓛} (_ : Fibres.Flight C.dim C.N G.φ C.recurrence (FilterPositions.towerLevels C (k.getD 0)) (C.factorParameters a k) (|A.y₁| + 1) 𝓛) {edge : Fin 2 → ℕ → C.T.P → ℝ},
    (∀ i l, IsConvex (edge i l) ∧ 0 ≤ edge i l) → ∀ᶠ H in polars C.Top, ∀ (F : C.Frame Q H) {E : Products.Lat.Stage F.frame} {𝒬 : Prime.Term.Query E} {I π D₁ D₂ z₁ z₂ β} {x : 𝒬.Spot}
    {s : Sited I π D₁ D₂ z₁ z₂ β x} (R : s.QuotientReading) {label lead} (drift : Strong.smalls F.frame) {b : Deg H} {γ : ℕ → ℝ} {κ η ε : ℝ} (μ : ℝ), letI S := 𝒬.site x.r x.g
    I.Suit C.top lead → I.Divide 𝒬.M.q' → s.Reads R.U label → cond R.U.e (some 1) (cond R.U.i none (some 0)) = k → t ≤ (2 * I.q₀ : ℚ≥0)⁻¹ →
    (2 * I.M + I.A + 1 + 2 * Prime.Interior.boxRowCount C.top I.N : ℕ) ≤ K → b.1 = C.poles →
    (∀ n, (∃ l, (z₁ n).1 = edge 1 l ∘ C.place 1) ∧ IsConvexUpToNegligible F.frame b (grid I.u₁ 1 0 0) (z₁ n) n) →
    (∀ n, (∃ l, (z₂ n).1 = edge 0 l ∘ C.place 0) ∧ IsConvexUpToNegligible F.frame b (grid I.u₂ 0 1 0) (z₂ n) n) →
    (∀ n, Transport.Dom (C.top.self.all.rich H) (K • R.U.ν.1 n) (drift.1 n - (Prime.Interior.tiny R.U.row).1 n)) → (∀ L, 0 < γ L) →
    (∀ᶠ n in F.frame.𝒰, IsConvex (R.U.ν.1 n - γ (F.L n) • Tests.Space.polar H).1) → 0 < κ → 0 < η → 0 < ε → ∀ᶠ n in F.frame.𝒰,
      ∀ {L Ω : Lin} [World L] [GaussianFoundations.Sheaves L] [Places L] [Tensor Ω] [Complete Ω] [Products Ω] {ℛ} {𝕜 : SubField Ω} [Grand.Volume.Exact 𝕜] [Prime.Wild 𝕜] {ι}
        (hosts : Prime.ContainsCurveConstants (L := C.L) (L' := L) ℛ 𝕜 ι) (p : Prime.Weight C.Λ) {sites shared count apart} {J : Type} [Countable J] {𝒰 : Ultrafilter J}
        (cell : ((hosts.banded p.zone).ground (rows := sites) (shared := shared) count apart).Cell 𝒰) {V : View x.own n} {o z z' g : Deg H} {α β : ℕ} {𝒱}
        {θ : ℕ → ℕ → Transport.Test H} {ρ : C(p.zone.Space, ℝ)} {σ c τ : ℝ}, V.HasCorner o z z' α β σ → Prime.Interior.value n (R.U.step + R.U.w) = g → 𝒱 = hyperfilter ℕ → 0 < c →
        (∀ z ∈ tsupport p.ψ, |GaussianFoundations.Flow.pos _ z| ≤ |A.y₁| + 1) → (∀ v, |ρ v| ≤ 1 ∧ |ρ v - 1| ≤ τ) →
        (∀ i j, θ i j = (c * (𝒬.stage.unit n / ((α + 1) * (β + 1))) * (F.area S n * F.N n ^ (C.factorParameters a k).lines.length)) •
          (C.meanTest a k H p ρ ((hosts.banded p.zone).length (cell.slow i)) j ∘ₗ Products.Rough.shift ((R.course label drift).twist n))) →
        ∃ ω : DensityRay C.top 𝒱 g z z' θ (c * B), (∀ i, ∃ a b : ℕ, ω.u i + ω.p i = (β + 1) * 2 ^ a ∧ ω.u i = (α + 1) * 2 ^ b) ∧ ∀ ⦃Z j⦄,
          Products.Rough.IsTame (F.frame.deg 1 n) κ (μ * 𝒬.stage.unit n) Z → S.Rounds R.all (fun _ _ => R.Z) (η * x.m) n Z → (C.tower.towerLevels.C j).Carries p.ψ →
          R.Labels V o ω η (c * (x.m * V.w) * (p.mean hosts (F.solution a (S.add label) k j n Z ∘ (C.tower.towerLevels.C j).q) cell.slow / x.m))
            (c * (x.m * V.w) * (p.gapAt hosts C.tower.towerLevels.C (D * (1 + 4 * η) + 1) j cell.slow + 3 * ε + τ * (D * (1 + 4 * η) + 1))) := by
  obtain ⟨B, B0, D, D0, all⟩ := C.exists_faces a k A t0 t1 K0
  refine ⟨B, B0, D, D0, fun Q exceeds 𝓛 flight edge edges => (all Q exceeds flight edges).mono ?_⟩
  intro H all F E 𝒬 I π D₁ D₂ z₁ z₂ β x s R label lead drift b γ κ η ε μ suit fine reads factor width large poles first second dom γ0 round κ0 η0 ε0
  obtain ⟨g, low, row⟩ := reads.below large
  refine (all F (h := 𝒬.ready) (R.course label drift) (o₀ := g) (o₁ := label) (o₂ := 0) μ poles (add_zero _).symm (fun _ => NNRat.cast_zero.trans_le (mul_nonneg K0 (NNRat.cast_nonneg _))) low
    (fun i e => reads.width width i (factor ▸ e)) γ0 (round.mono fun n => R.round label drift) κ0 (mul_pos η0 x.pos) x.pos ε0).mp
    ((R.eventually_labels suit label drift).mp ((s.eventually_sizes suit R.U fine R.le fun _ _ l => (R.mem l).2).mono ?_))
  intro n sizes labels all L Ω _ _ _ _ _ _ ℛ 𝕜 _ _ ι hosts p sites shared count apart J _ 𝒰 cell V o z z' g α β 𝒱 θ ρ σ c τ corner sum filter c0 slab cutoff eq
  refine (all hosts p cell (R.corner label drift corner) (reads.dom ⟨large, le_rfl⟩ (dom n)) (Prime.Interior.value_convex n R.U.w) ((R.step_add label drift).trans sum) filter c0 slab cutoff eq).imp
    fun ω => .imp_right fun gives Z j tame rounds on => ?_
  obtain ⟨l, same⟩ := C.exists_edge (first n).1 (second n).1 R.U.e R.U.i s.B.k s.B.l
  rw [factor] at same; simp only [row, add_assoc label] at sizes
  exact labels corner sum (gives (s := 1 + 4 * η) same (R.U.spares ⟨suit.small.1.le, suit.small.2.1, suit.spare⟩ (first n).2 (second n).2) corner.weight.1 corner.weight.2
    (R.rounds label drift corner tame rounds) (by exact sizes rounds) on)

end FormsAsCovers.Summit.Main.Choices
