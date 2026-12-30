import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.GeneralComparison

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Main.Choices
open Filter Topology
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand.Variety Powers Closed
open Products.Steps (tick)
open Fibres (polars polars_mem)
open Prime.Term (Job)
local notation "Cvx" => Grand.Limit.IsConvex
variable {G : Given} (C : Choices G) [C.HasGrids] (a : Fin 2 → signs)

variable {C} in
def Frame.cellTest {Q H} (F : C.Frame Q H) {W : Products.Lat.Stage F.frame} (S : Products.Generic.Site W) (n : F.ι) (α β : ℕ) (c : ℝ) (o : Deg H) (w : Prime.Weight C.Λ)
    (ρ : C(w.zone.Space, ℝ)) (μ : MeasureTheory.Measure w.zone.Space) [MeasureTheory.IsFiniteMeasure μ] (j : ℕ) : Transport.Test H :=
  (c * (W.unit n / ((α + 1) * (β + 1))) * (F.area S n * F.N n ^ (C.factorParameters a (some 1)).lines.length)) • (C.meanTest a (some 1) H w ρ μ j ∘ₗ Products.Rough.shift (-o))

set_option maxHeartbeats 2400000 in
theorem eventually_comparison_bounds [Closed.IsCover C.surface.F] (A : C.FilterPositions) (K : ℕ) (wide : Generic.reach C.dim ≤ K + 2 * C.dim + 2) {c : ℝ} (c0 : 0 ≤ c) : ∀ᶠ N : ℕ in atTop, ∀ᶠ W : ℕ in atTop, ∀ᶠ E : ℝ in atTop,
    ∀ [NeZero N], ∀ m ≥ (0 : ℝ), ∀ t ∈ Set.Ioc (0 : ℚ≥0) 1, ∀ᶠ k : ℝ in 𝓝[>] 0, ∀ q > C.dim, ∃ D ≥ (0 : ℝ), ∀ Q : Fin 2 → C.T.P → ℝ,
    (∃ U, Fibres.Polytope.Exceeds C.total (C.fast + ∑ j, ![C.slow] j) Grand.Limit.majorant U (Q 1)) → ∀ {𝓛} (_ : A.FarTestFamily a 𝓛), ∀ᶠ H in polars C.Top,
    ∀ (F : C.Frame Q H) {𝔼 : Products.Lat.Stage F.frame} {h : Prime.Ends.Ready 𝔼} {ν ν'} (J : Job h ν ν') {k₀ k₁ : ℕ} {κ ε : ℝ} (μ r : ℝ) (b : ℕ) {γ : ℕ → ℝ}
    {o g : F.ι → Deg H}, F.frame.Tiny g → (∀ n, Cvx (g n).1 ∧ o n + g n = k₀ • J.𝔥 n ∧ Transport.Dom (C.top.self.all.rich H) (m • J.ω.step • J.𝔥 n) (o n)) →
    J.M.q = q → J.g.Pos → (J.ω.step / J.ω.q : ℚ≥0) = t → k₀ + k₁ + (2 * C.dim + 2 + Prime.Term.labelCount C.dim) * J.ω.step ≤ J.ω.q →
    (∀ j ∈ Finset.Icc 1 W, ∃ i, J.ω.start i = j * J.ω.step + (k₀ + k₁)) → (∀ L, 0 < γ L) → (∀ᶠ n in F.frame.𝒰, Cvx (J.ω.step • J.𝔥 n - γ (F.L n) • Tests.Space.polar H).1) →
    0 < κ → 0 < ε → ∀ {𝔸 : C.base.counted.Atlas} {pull} (f : 𝔸.model.Lower C.top pull) (w : Prime.Weight C.Λ) {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart inf)
      (letters : ℕ) (θ₀ γ₀ D₀), ∀ᶠ n in F.frame.𝒰, ∀ {i} {home : Prime.Yoneda.ClosureSquareData i} {Φ : Prime.Term.Floor (Y := 𝔼.Y n) H f home C.surface.F} {steps}
      (T : J.Data w.zone count apart inf (Fin letters) θ₀ γ₀ D₀ steps b n Φ) [Generic.HasStandard (C.top.self.all.axes H)] [Generic.HasStandard ((𝔼.Y n).all.axes H)]
      [Algebra ℚ (Op (home.tame w.zone count apart).L)] [∀ (c : (home.ground w.zone count apart).Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {aim : T.bed.AdaptedRay N} {C₁}
      (test : (T.V.tuple T.V.poles).Test C₁) {l e δ τ : ℝ} {cell : (home.ground w.zone count apart).Cell tripleUltrafilter} {u v : Deg H} {j : ℕ}
      {V : (((h.stage.pow ν').pow ν).Y n).Cx H} {U : (home.tame w.zone count apart).L.Sub Unit} {ρ : C(w.zone.Space, ℝ)} {dividingLine : T.V.StandardDividingLine T.degrees}
      {A' : (home.ground w.zone count apart).Tame tripleUltrafilter} {σ : SitedFieldEmbedding A'.L (home.tame w.zone count apart).L}, (∀ x, (home.tame w.zone count apart).ι (OpHom.ofFEmb σ x) = A'.ι x) →
      (∀ u : _ → _, (∀ q, u q ∈ (home.ground w.zone count apart).consts) → UltraPower.mk tripleUltrafilter u ∈ Set.range A'.ι) →
      aim.PieceTestData T.V.poles (k₀ + k₁) W K c l e E test.t → T.HasLegs u v → aim.IsTied A' dividingLine.line cell (k₀ + k₁) u v
        (fun i => F.cellTest a J.site n steps (J.β n) (k * E / l) (o n) w ρ ((home.hosts.banded w.zone).length (cell.slow i))) →
      (∀ x, (emb (Prime.Yoneda.Bunch (𝔼.Y n).C) (Op home.Ω)).comp Prime.Yoneda.Bunch.incl x ∈ (home.ground w.zone count apart).consts) → e ∈ Set.Ioc 0 1 → 0 < l → 1 ≤ r * T.m' →
      (T.V.plain T.V.poles).irr ⊤ + e ≤ δ → (C.tower.towerLevels.C j).Carries w.ψ → (∀ z ∈ tsupport w.ψ, |GaussianFoundations.Flow.pos _ z| ≤ |A.y₁| + 1) →
      (∀ v, |ρ v| ≤ 1 ∧ |ρ v - 1| ≤ τ) →
      Products.Rough.IsTame (F.frame.deg 1 n) κ (μ * ((h.stage.pow ν').pow ν).unit n) V →
      J.site.Rounds (fun a : Finset.Iic J.M.q => tick .one J.M.q a) (fun _ => J.site.rel) (J.M.η * J.m) n V → (T.V.tuple T.V.poles).IsSub U → σ.range U →
      letI y (V) := k * T.m' * (w.mean home.hosts (F.solution a (J.site.add (tick .one J.ω.q k₁)) (some 1) j n V ∘ (C.tower.towerLevels.C j).q) cell.slow / J.m)
      letI gap := k * T.m' * (w.gapAt home.hosts C.tower.towerLevels.C (D * J.bulk r + 1) j cell.slow + 3 * ε + τ * (D * J.bulk r + 1))
      (∀ x, U = ⊤ → (T.V.tuple T.V.poles).irr U ≤ x → J.M.ε * T.m' ≤ x → |test.val cell U - y V| ≤ 2 * Prime.Term.quotientValueConstCost C.dim * (x + δ) + gap) ∧
      ∀ g Q, T.Rounds dividingLine U g Q → |test.val cell U - (y V - y Q)| ≤ 2 * Prime.Term.quotientValueConstCost C.dim * (T.error U + δ) + 2 * gap := by
  refine (Prime.Term.eventually_general_comparison C.dim K (Nat.le_add_left 3 _) wide c0).mono fun N k => k.mono fun W k => k.mono ?_
  intro E tying _ m m0 t mem
  have t0 := mem.1; have t1 := mem.2
  obtain ⟨B, B0, norm⟩ := C.exists_cellNorm a (some 1) (|A.y₁| + 1) m t0 t1
  obtain ⟨x, hx, x0⟩ : ∃ x : ℝ, 4 / (t : ℝ) ^ (C.factorParameters a (some 1)).lines.length = x ∧ 0 < x := ⟨_, rfl, by positivity⟩
  have small (y : ℝ) : ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k ∧ k * y ≤ 1 :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ((tendsto_id.mul_const y).eventually_le_const ((zero_mul y).trans_lt one_pos)))
  refine (small (E * ((∑ r, |Generic.twistWeights C.dim (C.dim + 2) r|) * (x * B * Fibres.Finer.FibreRefinement.densityMeasureCostConstant C.dim + x * B)))).mono ?_
  rintro k ⟨k0, tiny⟩ q large
  refine (C.exists_firstMeans a A large).imp fun D => .imp_right fun labelled Q exceeds 𝓛 flights => (labelled Q exceeds flights).mp
    ((norm Q fun _ (e : 1 = _) => e ▸ exceeds).mp (Eventually.mono (polars_mem (Tests.Space.mem_div (Y := convex C.Top) ((C.lifting_place 0).pulls C.convex_poles))) ?_))
  intro H mem norm labelled F 𝔼 h ν ν' J k₀ k₁ κ ε μ r b γ o g slight twist mesh pos step fits starts γ0 round κ0 ε0 𝔸 pull f w rows shared count apart inf letters θ₀ γ₀ D₀
  replace norm := norm F.frame.big (b := ⟨_, mem⟩) rfl
  have sides := F.has_sides (k := some 1) (p := Products.Lat.Dir.one.by t) t0 fun _ (e : 1 = _) => by simp [← e, Products.Lat.Dir.by]
  have more {n U} := J.convex_step (n := n) (U := U) step
  have weighs {n u v α c} {ρ : C(w.zone.Space, ℝ)} (μ : ℕ → MeasureTheory.Measure w.zone.Space) [∀ m, MeasureTheory.IsProbabilityMeasure (μ m)] (cutoff : ∀ v, |ρ v| ≤ 1)
      (slab : ∀ z ∈ tsupport w.ψ, |GaussianFoundations.Flow.pos _ z| ≤ |A.y₁| + 1) (p : 0 < c) (fast : (J.β n + 1) • u = F.frame.deg (J.L.up 1) n) (slow : (α + 1) • v = F.frame.deg (Products.Lat.Dir.slow.by 1) n) :
      ∃ ω : Fibres.Finer.FibreRefinement.DensityRay C.top (hyperfilter ℕ) (J.ω.step • J.𝔥 n) u v (fun i => F.cellTest a J.site n α (J.β n) c (o n) w ρ (μ i)) (c * (x * B)),
        ω.IsIn α (J.β n) fun h => (c • ·) '' C.scaledDominatedCellTests a (some 1) (|A.y₁| + 1) m x H h :=
    (F.exists_densityRay a J.site (k := some 1) (n := n) (c := c) (b := ⟨_, mem⟩) (μ := μ) cutoff Nat.hyperfilter_le_atTop (NNRat.cast_pos.2 t0) (mul_pos p (mul_pos x0 B0))
      (by rw [hx, ← mul_assoc]; exact norm _ (mul_pos p x0)) rfl (J.ample n).2.2 (more (sides n).1) (fun i (e : 1 = _) => more ((sides n).2 i e (e ▸ exceeds.choose_spec.convex)))
      fast slow slab m0 (twist n).2.2.neg fun _ _ => rfl).imp fun _ inside =>
        ⟨inside.whole, fun i => (inside.mem i).elim fun τ k => ⟨_, ⟨τ, k.1, rfl⟩, (smul_smul c x τ).trans ((congrArg (fun x => (c * x) • τ) hx.symm).trans k.2)⟩⟩
  refine (labelled F J mesh slight (twist · |>.1) k₁ (le_add_self.trans (le_self_add.trans fits)) (min κ (b + 1 : ℝ)⁻¹) (lt_min κ0 (inv_pos.2 b.cast_add_one_pos)) (max μ b) ε ε0).mp
    ((tying J μ r b pos (norm x x0) (mul_pos x0 B0) ((C.lifting_place 0).pulls C.convex_poles) (F.isTall J.site rfl γ0 round) (fun n => more (sides n).1) (F.exists_long J.site rfl) fits starts
      κ0 k0 tiny f C.surface.F w.zone count apart inf letters θ₀ γ₀ D₀).mono ?_)
  intro n tying means i home Φ steps T _ _ _ _ aim C₁ test l e δ τ cell u v j V U ρ dividingLine A' σ val const ours legs tied consts e0 l0 mass slack on slab cutoff tame rounds sub low
  exact tying T test (x := F.area J.site n * F.N n ^ (C.factorParameters a (some 1)).lines.length) (fun i => C.meanTest a (some 1) H w ρ ((home.hosts.banded w.zone).length (cell.slow i)))
    (fun V => w.mean home.hosts (F.solution a (J.site.add (tick .one J.ω.q k₁)) (some 1) j n V ∘ (C.tower.towerLevels.C j).q) cell.slow) val const ours legs tied consts e0 l0 mass slack tame rounds
    sub low (twist n).2.1 (fun _ _ => rfl) (weighs (fun i => (home.hosts.banded w.zone).length (cell.slow i)) (cutoff · |>.1) slab)
    fun _ _ _ _ thick tame sizes unit slow => means thick tame sizes unit slow home.hosts w cell on slab cutoff

end FormsAsCovers.Summit.Main.Choices
