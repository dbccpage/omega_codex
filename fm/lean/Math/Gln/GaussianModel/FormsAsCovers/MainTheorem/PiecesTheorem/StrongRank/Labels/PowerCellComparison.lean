import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.TestEquality
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.Constants
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.CellComparison

noncomputable section

namespace FormsAsCovers.Summit.Main.Choices

open Filter Topology
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand.Variety Powers Closed
open Products.Steps (tick)
open Fibres (polars)

local notation "Cvx" => Grand.Limit.IsConvex

set_option maxHeartbeats 1600000 in
theorem eventually_isRead {G : Given} (C : Choices G) [C.HasGrids] (a : Fin 2 → signs) [Closed.IsCover C.surface.F] (A : C.FilterPositions) (K : ℕ) (wide : Generic.reach C.dim ≤ K + 2 * C.dim + 2) {c : ℝ}
    (c0 : 0 ≤ c) : ∀ᶠ N : ℕ in atTop, ∀ᶠ W : ℕ in atTop, ∀ᶠ E : ℝ in atTop, ∀ [NeZero N], ∀ m ≥ (0 : ℝ), ∀ t ∈ Set.Ioc (0 : ℚ≥0) 1, ∀ᶠ k : ℝ in 𝓝[>] 0, ∀ q > C.dim, ∃ D ≥ (0 : ℝ),
    ∀ Q : Fin 2 → C.T.P → ℝ, (∃ U, Fibres.Polytope.Exceeds C.total (C.fast + ∑ j, ![C.slow] j) Grand.Limit.majorant U (Q 1)) → ∀ {𝓛} (_ : A.FarTestFamily a 𝓛), ∀ᶠ H in polars C.Top,
    ∀ (F : C.Frame Q H) {𝔼 : Products.Lat.Stage F.frame} {h : Prime.Ends.Ready 𝔼} {ν ν'} (J : Prime.Term.Job h ν ν') {k₀ k₁ : ℕ} {κ τ : ℝ} (μ R : ℝ) (b : ℕ) {γ : ℕ → ℝ} {o g : F.ι → Deg H},
      F.frame.Tiny g → (∀ n, Cvx (g n).1 ∧ o n + g n = k₀ • J.𝔥 n ∧ Transport.Dom (C.top.self.all.rich H) (m • J.ω.step • J.𝔥 n) (o n)) → J.M.q = q → J.g.Pos → (J.ω.step / J.ω.q : ℚ≥0) = t →
      ∀ {row offset}, k₀ + k₁ = row → offset = (k₁ / J.ω.q : ℚ≥0) → row + (2 * C.dim + 2 + Prime.Term.labelCount C.dim) * J.ω.step ≤ J.ω.q →
      (∀ j ∈ Finset.Icc 1 W, ∃ i, J.ω.start i = j * J.ω.step + row) → (∀ L, 0 < γ L) → (∀ᶠ n in F.frame.𝒰, Cvx (J.ω.step • J.𝔥 n - γ (F.L n) • Tests.Space.polar H).1) → 0 < κ → 0 < τ →
    ∀ {𝔸 : C.base.counted.Atlas} {pull} (f : 𝔸.model.Lower C.top pull) (w : Prime.Weight C.Λ) {s r : ℝ}, 0 < r → (∀ z ∈ tsupport w.ψ, |GaussianFoundations.Flow.pos _ z| ≤ |A.y₁| + 1) →
      (∃ ρ : C(w.zone.Space, ℝ), (∀ v, Fibres.cutoffAt G.n C.bandData.ρ s (GaussianFoundations.Flow.pos _ (w.graph v)) = r * ρ v) ∧ ∀ v, |ρ v| ≤ 1 ∧ |ρ v - 1| ≤ τ) →
    ∀ {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart inf) (letters : ℕ) (θ₀ γ₀ D₀), ∀ᶠ n in F.frame.𝒰, ∀ {i} {home : Prime.Yoneda.ClosureSquareData i}
      {Φ : Prime.Term.Floor (Y := 𝔼.Y n) H f home C.surface.F} {steps} (T : J.Data w.zone count apart inf (Fin letters) θ₀ γ₀ D₀ steps b n Φ) [Algebra ℚ (Op (home.tame w.zone count apart).L)]
      [∀ (c : (home.ground w.zone count apart).Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] (aim : T.bed.AdaptedRay N) {C₁} (test : (T.V.tuple T.V.poles).Test C₁) {x y l e : ℝ} {u v : Deg H} {j V},
      (∃ Z : C.top.Over, Z.flat = 𝔼.Y n) → (∀ s, Prime.Yoneda.Fixes Φ.B s) → (∀ k : ℕ, Prime.Yoneda.Divides Φ.holds 𝔸 (1 / (k + 1)) (T.degrees k)) → Φ.baseComparison₃.Clears →
      u.1 = x • C.fast ∘ C.place 0 ∧ v.1 = y • C.slow ∘ C.place 0 → (J.β n + 1) * x = J.L.f * (legUnit * F.N' n) ∧ (steps + 1) * y = legUnit * ⌈Real.exp (F.L n / 9)⌉₊ * F.N n →
      Fibres.Finer.FibreRefinement.IsPencilRay Φ.baseComparison₃ aim.Ξ.ray u v → (∀ cell : (home.ground w.zone count apart).Cell tripleUltrafilter, cell.IsPower → ∀ {θ : ℕ → ℕ → Transport.Test H},
        (∀ i j χ, θ i j χ = Grand.fdeg G.n * x * y * MeasureTheory.integral ((home.hosts.banded w.zone).length (cell.slow i)) fun v => letI z := (C.tower.towerLevels.C j).q (w.graph v)
          l⁻¹ * Fibres.cutoffAt G.n C.bandData.ρ s (GaussianFoundations.Flow.pos _ z) ^ 1 * C.density a (some 1) j H (Products.Rough.shift (-o n) χ) z) →
        Fibres.Finer.IsTiedTo (Φ.sites w.zone count apart inf) (home.inner C.surface.F w.zone count apart) cell aim.Ξ.D aim.Θ.𝔹.h u v θ) →
      aim.PieceTestData T.V.poles row W K c (k * E / r * (F.N n ^ (C.factorParameters a (some 1)).lines.length * l)) e E test.t → e ∈ Set.Ioc 0 1 → 0 < l → 1 ≤ R * T.m' → (C.tower.towerLevels.C j).Carries w.ψ →
      Products.Rough.IsTame (F.frame.deg 1 n) κ (μ * ((h.stage.pow ν').pow ν).unit n) V → J.site.Rounds (fun a : Finset.Iic J.M.q => tick .one J.M.q a) (fun _ => J.site.rel) (J.M.η * J.m) n V →
      T.IsRead C.tower.towerLevels.C test j (F.solution a (J.site.add (Products.Lat.Dir.one.by offset)) (some 1) j n) k e τ (D * J.bulk R + 1) V := by
  refine (C.eventually_comparison_bounds a A K wide c0).mono fun N h => h.mono fun W h => (h.and (eventually_gt_atTop 0)).mono fun E h _ m m0 t mem => ?_
  have E0 := h.2
  refine ((h.1 m m0 t mem).and self_mem_nhdsWithin).mono fun k h q lt => ?_
  have k0 : 0 < k := h.2
  refine (h.1 q lt).imp fun D => And.imp_right fun main Q exceeds 𝓛 flights => (main Q exceeds flights).mono fun H main => ?_
  clear * - main E0 k0
  rintro F 𝔼 h ν ν' J k₀ k₁ κ τ μ R b γ o g tiny twist mesh pos step _ _ rfl rfl room start γ0 round κ0 τ0 𝔸 pull f w s r r0 slab ⟨ρ, cutoff, near⟩ rows shared count apart inf letters θ₀ γ₀ D₀
  refine (main F J μ R b tiny twist mesh pos step room start γ0 round κ0 τ0 f w count apart inf letters θ₀ γ₀ D₀).mono fun n ties => ?_
  clear main
  intro i home Φ steps T _ _ aim C₁ test x y l e u v j V flat fixes div clears legs exact ray tied ours small l0 mass carries tame rounds δ irr cell power
  have N0 := (F.pos n).1
  have factor {N : ℝ} (_ : 0 < N) : l⁻¹ * r = k * E / (k * E / r * (N * l)) * N := by field_simp
  have equal := F.legs_eq J.site exact.1 exact.2 legs.1 legs.2
  have slant := ray.slant.choose_spec.1.legs
  have spec := home.inner_spec (F' := C.surface.F) w.zone count apart
  refine (T.exists_tied (show 2 < C.dim from Nat.le_add_left 3 _) flat fixes div clears (tied cell power (θ := fun i => F.cellTest a J.site n steps (J.β n)
    (k * E / (k * E / r * (F.N n ^ (C.factorParameters a (some 1)).lines.length * l))) (o n) w ρ ((home.hosts.banded w.zone).length (cell.slow i))) fun _ _ _ => ?_) ray (k₀ + k₁)).imp fun dividingLine tied U sub inner => ?_
  · simp only [pow_one]; exact F.meanTest_eq J.site exact.1 exact.2 a _ cutoff (factor (pow_pos N0 _)) _ _ _ _
  exact ties T test spec.1 spec.2.2 ours ⟨⟨slant _ (.head _), slant _ (.tail _ (.head _))⟩, equal.1, equal.2, ray.legs⟩ tied (fun _ => ⟨_, rfl⟩) small
    (mul_pos (div_pos (mul_pos k0 E0) r0) (mul_pos (pow_pos N0 _) l0)) mass irr carries slab near tame rounds sub (spec.2.1 _ inner)

end FormsAsCovers.Summit.Main.Choices
