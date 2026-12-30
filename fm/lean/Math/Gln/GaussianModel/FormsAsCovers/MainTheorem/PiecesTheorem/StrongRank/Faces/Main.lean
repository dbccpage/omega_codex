import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.ReadingRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.DensityMean
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FaceValues.BoundaryVanishing

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Main.Choices
open Filter Topology Products Products.Lat Strong
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent GaussianFoundations.Integers Powers Closed
open Grand.Limit (IsConvex majorant)
open Fibres (polars polars_mem)
open Fibres.Finer.FibreRefinement (DensityRay Spares)
variable {G : Given} (C : Choices G) [C.HasGrids] (a : Fin 2 → signs)

theorem _root_.FormsAsCovers.Summit.Strong.add_add {P ι : Type} [Grand.Limit.Divisors P] {d} {X : Summit.Model P d} {H} {F : Lat.Frame ι X H} {W : Stage F} (S : Products.Generic.Site W) (p q) :
    (S.add p).add q = S.add (p + q) := congrArg (Products.Generic.Site.mk _ _ _) (add_assoc ..)

omit [C.HasGrids] in
theorem convex_onSides (k : Option (Fin 2)) {z : Fin 2 → C.T.P → ℝ} (h : ∀ i, IsConvex (z i) ∧ 0 ≤ z i) : IsConvex (C.onSides z k) ∧ 0 ≤ C.onSides z k := by
  have each (i) := And.intro ((C.lifting_place i).pulls (h i).1) (show 0 ≤ z i ∘ C.place i from ((h i).2 <| C.place i ·))
  cases k
  exacts [⟨(each 0).1.add (each 1).1, add_nonneg (each 0).2 (each 1).2⟩, each _]

set_option maxHeartbeats 3200000 in
theorem exists_faces (k : Option (Fin 2)) (A : C.FilterPositions) {t : ℚ≥0} (t0 : 0 < t) (t1 : t ≤ 1) {K : ℝ} (K0 : 0 ≤ K) : ∃ B > (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ Q : Fin 2 → C.T.P → ℝ,
    (∀ i, k.getD i = i → ∃ U, Fibres.Polytope.Exceeds C.total (C.fast + ∑ j, ![C.slow] j) majorant U (Q i)) →
    ∀ {𝓛} (_ : Fibres.Flight C.dim C.N G.φ C.recurrence (FilterPositions.towerLevels C (k.getD 0)) (C.factorParameters a k) (|A.y₁| + 1) 𝓛) {edge : Fin 2 → ℕ → C.T.P → ℝ},
    (∀ i l, IsConvex (edge i l) ∧ 0 ≤ edge i l) → ∀ᶠ H in polars C.Top, ∀ (F : C.Frame Q H) {E : Stage F.frame} {h : Prime.Ends.Ready E} {ν ν'}
    {S : Products.Generic.Site ((h.stage.pow ν').pow ν)} {Z} {I : Type} {rows : I → Point} (R : Course S Z rows) {b : Deg H} {o₀ o₁ o₂ : Point} {γ : ℕ → ℝ} {κ η m ε : ℝ} (μ : ℝ),
    b.1 = C.poles → R.label = o₁ + o₂ → (∀ i, o₂ i ≤ K * R.p i) → (∀ i, o₀ i ≤ K * R.p i) → (∀ i, k.getD i = i → t ≤ R.p (![.two, .one] i)) → (∀ L, 0 < γ L) →
    (∀ᶠ n in F.frame.𝒰, IsConvex (R.step n - γ (F.L n) • Tests.Space.polar H).1) → 0 < κ → 0 < η → 0 < m → 0 < ε → ∀ᶠ n in F.frame.𝒰,
      ∀ {L Ω : Lin} [World L] [GaussianFoundations.Sheaves L] [Places L] [Tensor Ω] [Complete Ω] [Products Ω] {ℛ} {𝕜 : SubField Ω} [Grand.Volume.Exact 𝕜] [Prime.Wild 𝕜] {ι}
        (hosts : Prime.ContainsCurveConstants (L := C.L) (L' := L) ℛ 𝕜 ι) (p : Prime.Weight C.Λ) {sites shared count apart} {J : Type} [Countable J] {𝒰 : Ultrafilter J}
        (cell : ((hosts.banded p.zone).ground (rows := sites) (shared := shared) count apart).Cell 𝒰) {o z z' w g : Deg H} {α β : ℕ} {𝒱} {θ : ℕ → ℕ → Transport.Test H} {ρ : C(p.zone.Space, ℝ)} {c τ : ℝ},
        R.Corner n o z z' α β → Transport.Dom (C.top.self.all.rich H) (K • R.step n) (R.twist n) → IsConvex w.1 → R.step n + w = g → 𝒱 = hyperfilter ℕ → 0 < c →
        (∀ z ∈ tsupport p.ψ, |GaussianFoundations.Flow.pos _ z| ≤ |A.y₁| + 1) → (∀ v, |ρ v| ≤ 1 ∧ |ρ v - 1| ≤ τ) →
        (∀ i j, θ i j = (c * (((h.stage.pow ν').pow ν).unit n / ((α + 1) * (β + 1))) * (F.area S n * F.N n ^ (C.factorParameters a k).lines.length)) •
          (C.meanTest a k H p ρ ((hosts.banded p.zone).length (cell.slow i)) j ∘ₗ Rough.shift (R.twist n))) →
        ∃ ω : DensityRay C.top 𝒱 g z z' θ (c * B), (∀ i, ∃ a b : ℕ, ω.u i + ω.p i = (β + 1) * 2 ^ a ∧ ω.u i = (α + 1) * 2 ^ b) ∧ ∀ {σ r s : ℝ} {e : Deg H} {V j}
          {l : Fin 2 → ℕ × ℕ}, e.1 = C.onSides (fun i => (l i).1 • edge i (l i).2) k → Spares C.top b (R.step n) z z' e → 0 < σ → σ * ((h.stage.pow ν').pow ν).unit n / ((α + 1) * (β + 1)) = r → R.Rounds n κ μ η V →
          (∀ j ≤ C.dim, ∀ᶠ i in atTop, FormsAsCovers.Tests.Mods.row V (F.frame.deg ((S.add (o₁ + (o₀ + j • R.p))).far i) n) ≤ s * m * S.unit n i) → (C.tower.towerLevels.C j).Carries p.ψ →
          R.Gives n ω σ r η w o e (c * (m * r) * (p.mean hosts (F.solution a (S.add R.label) k j n V ∘ (C.tower.towerLevels.C j).q) cell.slow / m))
            (c * (m * r) * (p.gapAt hosts C.tower.towerLevels.C (D * s + 1) j cell.slow + 3 * ε + τ * (D * s + 1))) := by
  obtain ⟨⟨B, B0, norm⟩, D, D0, means⟩ := And.intro (C.exists_cellNorm a k (|A.y₁| + 1) K t0 t1) (C.exists_means a k A t0 t1 K0)
  obtain ⟨x, hx, x0⟩ : ∃ x : ℝ, 4 / (t : ℝ) ^ (C.factorParameters a k).lines.length = x ∧ 0 < x := ⟨_, rfl, by positivity⟩
  refine ⟨x * B, mul_pos x0 B0, D, D0, fun Q exceeds 𝓛 flight edge edges => ?_⟩
  replace edges (l : Fin 2 → ℕ × ℕ) (i) : IsConvex ((l i).1 • edge i (l i).2) ∧ 0 ≤ (l i).1 • edge i (l i).2 :=
    ⟨(Summit.convex C.T.P).Convex.nsmul_mem (edges i _).1 _, nsmul_nonneg (edges i _).2 _⟩
  refine (means Q exceeds flight).mp ((norm Q exceeds).mp ((eventually_countable_forall.2 fun m => C.eventually_cellEdge a k (|A.y₁| + 1) K (edges m · |>.1) (edges m · |>.2)).mono ?_))
  intro H vanishes norm means F E h ν ν' S Z I rows R b o₀ o₁ o₂ γ κ η m ε μ poles split label near large γ0 round κ0 η0 m0 ε0
  replace norm := norm F.frame.big poles
  have sides := F.has_sides t0 large
  have more {n U} (k : IsConvex ((F.frame.deg R.p n).1 - U)) : IsConvex ((R.step n).1 - U) := (congrArg IsConvex (add_sub_right_comm ..)).mpr (k.add (R.e.2.2 n).1)
  obtain ⟨δ, δ0, means⟩ := means F (S.add o₁) label near large κ κ0 μ m m0 ε ε0
  refine means.mp (round.mp (((R.lag + R.drift).2.1 δ δ0).mp ((R.eventually_gives (norm x x0) (mul_pos x0 B0)
    (by rw [poles]; exact ⟨(C.lifting_place 0).pulls C.convex_poles, C.poles_nonneg⟩) (F.isTall S poles γ0 round) (fun n => more (sides n).1) (F.exists_long S poles) κ0 η0 μ).mono ?_)))
  intro n gives tiny round means L Ω _ _ _ _ _ _ ℛ 𝕜 _ _ ι hosts p sites shared count apart J _ 𝒰 cell o z z' w g α β 𝒱 θ ρ c τ corner dom cw sum filter c0 slab cutoff eq
  have am : Transport.IsAmple (C.top.self.all.rich H) (R.step n) := ⟨_, γ0 (F.L n), round⟩
  replace norm := norm _ (mul_pos c0 x0); rw [mul_assoc] at norm
  obtain ⟨ω, inside⟩ := F.exists_densityRay a S (k := k) (n := n) (c := c) (A := c * (x * B)) (𝒱 := 𝒱) (μ := fun i => (hosts.banded p.zone).length (cell.slow i)) (cutoff · |>.1)
    (filter ▸ Nat.hyperfilter_le_atTop) (NNRat.cast_pos.2 t0) (mul_pos c0 (mul_pos x0 B0)) (by rw [hx]; exact norm) poles am (more (sides n).1)
    (fun i e => more ((sides n).2 i e (exceeds i e).choose_spec.convex)) corner.fast corner.slow slab K0 dom eq
  rw [hx] at inside
  refine (gives ω corner inside.whole inside.mem norm (C.grows_scaledDominatedCellTests a k _ K0 _ H) (fun _ => Set.image_subset_iff.2 fun τ m => ⟨_, ⟨τ, m, rfl⟩, smul_smul ..⟩) c0 am cw sum).imp
    fun ω => .imp_right ?_
  intro gives σ r s e V j l same spares σ0 ratio rounds sizes on
  have r0 : 0 < r := ratio ▸ div_pos (mul_pos σ0 (((h.stage.pow ν').pow ν).pos n)) (by positivity)
  obtain ⟨_, _, cv, small, row⟩ := corner.exists_tiny tiny.2
  refine gives (by rw [same]; exact vanishes l F.frame.big poles _ (mul_pos c0 x0)) (same ▸ C.convex_onSides k (edges l)) spares σ0 ratio rounds ?_
  rw [filter]
  rw [split, ← add_assoc S.g] at row
  refine (means rounds.2.1.1 rounds.1 (fun j l => by rw [Strong.add_add]; exact sizes j l) cv small row hosts p cell on slab cutoff).mono fun _ k => k.mono fun _ k => ?_
  rw [Strong.add_add, ← split] at k
  rw [eq]; exact Strong.scale_mean m0 (mul_pos m0 r0).le c0.le (congrArg _ ratio) rfl k

end FormsAsCovers.Summit.Main.Choices
