import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.QuotientReading

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Term
open Filter Topology
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Powers Closed
open Products.Lat (Dir)
open Fibres.Finer.FibreRefinement (DensityRay Finally densityMeasureCostConstant)
local notation "Cvx" => Grand.Limit.IsConvex

set_option maxHeartbeats 3200000 in
theorem eventually_general_comparison (d K : ℕ) [NeZero d] (three : 2 < d) (wide : Generic.reach d ≤ K + 2 * d + 2) {C : ℝ} (C0 : 0 ≤ C) : ∀ᶠ N : ℕ in atTop, ∀ᶠ W : ℕ in atTop, ∀ᶠ E : ℝ in atTop,
    ∀ [NeZero N] {P ι : Type} [Limit.Divisors P] {X : Model P d} {H} {F : Products.Lat.Frame ι X H} {𝔼 : Products.Lat.Stage F} {h : Ends.Ready 𝔼} {ν ν'} (J : Job h ν ν') {p : Deg H} {𝒯 U}
    {k₀ k₁ : ℕ} {a s k : ℝ} (μ r : ℝ) (b : ℕ), J.g.Pos → Summit.Strong.HasNorm X 𝒯 U ∅ p a → 0 < a → Cvx p.1 →
    (Summit.Strong.DominatesPolarisation F p fun n => J.ω.step • J.𝔥 n + (F.deg (J.L.up 1) n + F.deg (Dir.slow.by 1) n)) → (∀ n, Cvx ((J.ω.step • J.𝔥 n).1 - U)) →
    (∀ n, ∃ t : ℝ, Cvx (t • (F.deg (J.L.up 1) n + F.deg (Dir.slow.by 1) n) - p).1) → k₀ + k₁ + (2 * d + 2 + labelCount d) * J.ω.step ≤ J.ω.q →
    (∀ j ∈ Finset.Icc 1 W, ∃ i, J.ω.start i = j * J.ω.step + (k₀ + k₁)) → 0 < s → 0 < k → k * (E * ((∑ r, |Generic.twistWeights d (d + 2) r|) * (a * densityMeasureCostConstant d + a))) ≤ 1 →
    ∀ {P₀ : Type} [FormsAsCovers.Graph.Meets 1 P₀] {𝕃 : Lin} [World 𝕃] [Arith 𝕃] {𝕎 : Counted P₀} {A : 𝕎.Atlas} {pull} (f : A.model.Lower X pull) (𝔽 : CoverField 𝕃) [IsCover 𝔽] {Γ : Type} [Group Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] (z : Zone (Weil 𝕃) Γ) {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart inf) (letters : ℕ)
    (θ₀ γ₀ D), ∀ᶠ n in F.𝒰, ∀ {i} {home : Yoneda.ClosureSquareData i} {Φ : Floor (Y := 𝔼.Y n) H f home 𝔽} {steps} (T : J.Data z count apart inf (Fin letters) θ₀ γ₀ D steps b n Φ)
      [Generic.HasStandard (X.self.all.axes H)] [Generic.HasStandard ((𝔼.Y n).all.axes H)] [Algebra ℚ (Op (home.tame z count apart).L)]
      [∀ (c : (home.ground z count apart).Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {aim : T.bed.AdaptedRay N} {C₁} (test : (T.V.tuple T.V.poles).Test C₁) {l e δ x gap : ℝ} {cell u v V U} {o g : Deg H}
      {dividingLine : T.V.StandardDividingLine T.degrees} {A' : (home.ground z count apart).Tame tripleUltrafilter} {σ : SitedFieldEmbedding A'.L (home.tame z count apart).L} {θ} (τ : ℕ → ℕ → Transport.Test H)
      (y : (((h.stage.pow ν').pow ν).Y n).Cx H → ℝ), (∀ x, (home.tame z count apart).ι (OpHom.ofFEmb σ x) = A'.ι x) →
      (∀ u : _ → _, (∀ q, u q ∈ (home.ground z count apart).consts) → UltraPower.mk tripleUltrafilter u ∈ Set.range A'.ι) → aim.PieceTestData T.V.poles (k₀ + k₁) W K C l e E test.t → T.HasLegs u v →
      aim.IsTied A' dividingLine.line cell (k₀ + k₁) u v θ → (∀ x, (emb (Yoneda.Bunch (𝔼.Y n).C) (Op home.Ω)).comp Yoneda.Bunch.incl x ∈ (home.ground z count apart).consts) →
      e ∈ Set.Ioc 0 1 → 0 < l → 1 ≤ r * T.m' → (T.V.plain T.V.poles).irr ⊤ + e ≤ δ → Products.Rough.IsTame (F.deg 1 n) s (μ * ((h.stage.pow ν').pow ν).unit n) V →
      J.site.Rounds (fun a : Finset.Iic J.M.q => Products.Steps.tick .one J.M.q a) (fun _ => J.site.rel) (J.M.η * J.m) n V → (T.V.tuple T.V.poles).IsSub U → σ.range U →
      o + g = k₀ • J.𝔥 n → (∀ m j, θ m j = (k * E / l * (((h.stage.pow ν').pow ν).unit n / ((steps + 1) * (J.β n + 1))) * x) • (τ m j ∘ₗ Products.Rough.shift (-o))) →
      (0 < k * E / l → (J.β n + 1) • u = F.deg (J.L.up 1) n → (steps + 1) • v = F.deg (Dir.slow.by 1) n →
        ∃ ω : DensityRay X (hyperfilter ℕ) (J.ω.step • J.𝔥 n) u v θ (k * E / l * a), ω.IsIn steps (J.β n) fun h => ((k * E / l) • ·) '' 𝒯 h) →
      (∀ ⦃V⦄ ⦃c : Deg H⦄ ⦃m φ⦄, Transport.IsThick V → Products.Rough.IsTame (F.deg 1 n) (min s (b + 1 : ℝ)⁻¹) (max μ b * ((h.stage.pow ν').pow ν).unit n) V →
        (∀ j ∈ Set.Icc 1 J.M.q, ∀ᶠ i in atTop, Tests.Mods.row V (F.deg ((J.site.row J.M j).far i) n) ≤ J.bulk r * J.m * J.site.unit n i) →
        (X.val m · φ) = (c + steps • v - F.deg J.g n).1 → (steps + 1) • v = F.deg (Dir.slow.by 1) n →
        Finally (hyperfilter ℕ) fun m j _ _ => |x * τ m j (Products.Rough.shift (c + k₁ • J.𝔥 n + g) V.obj.chi) - y V| ≤ J.m * gap) →
      (∀ x, U = ⊤ → (T.V.tuple T.V.poles).irr U ≤ x → J.M.ε * T.m' ≤ x → |test.val cell U - k * T.m' * (y V / J.m)| ≤ 2 * quotientValueConstCost d * (x + δ) + k * T.m' * gap) ∧
      ∀ g Q, T.Rounds dividingLine U g Q → |test.val cell U - (k * T.m' * (y V / J.m) - k * T.m' * (y Q / J.m))| ≤ 2 * quotientValueConstCost d * (T.error U + δ) + 2 * (k * T.m' * gap) := by
  refine (eventually_reads d K wide C0).mono fun N k => k.mono fun W k => (k.and (eventually_gt_atTop 0)).mono ?_
  rintro E ⟨reads, E0⟩ _ P ι _ X H F 𝔼 h ν ν' J p 𝒯 U k₀ k₁ a s k μ r b pos norm a0 cv tall has long fits starts s0 k0 tiny P₀ _ 𝕃 _ _ 𝕎 A pull f 𝔽 _ Γ _ _ _ _ _ z rows shared count apart inf
    letters θ₀ γ₀ D
  refine (J.eventually_gives f 𝔽 z count apart inf (Fin letters) θ₀ γ₀ D three pos norm a0 cv tall has long fits s0 μ r b).mono ?_
  intro n gives i home Φ steps T _ _ _ _ aim C₁ test l e δ x gap cell u v V U o g dividingLine A' σ θ τ y val const ours legs tied consts e0 l0 mass slack tame rounds sub low twist eq some means
  have p : 0 < k * E / l := by positivity
  rw [← aim.Ξ.ray.on.filter] at some means
  obtain ⟨⟨ω, inside⟩, _, _, unit⟩ := And.intro (some p legs.fast legs.slow) legs.exists_corner
  obtain ⟨whole, good⟩ := gives T ω (fun V => k * E / l * T.m' * (y V / J.m)) (δ := k * E / l * T.m' * gap) legs inside p mass fun V thick tame sizes =>
    (means thick tame sizes unit legs.slow).mono fun _ k => k.mono fun _ k u o => (k u o).mono fun _ l => by
      beta_reduce; rw [eq]; exact Summit.Strong.scale_mean J.pos.1 T.mass_pos.le p.le T.weight (by rw [add_smul, ← twist]; abel) l
  have : Algebra ℚ (Op A'.L) := ratInner _ consts const
  have read {x y₁ δ₁} (irr) (le : J.M.ε * T.m' ≤ x) := reads (e := x) (y₁ := y₁) (δ₁ := δ₁) test ω ours tied
    (fun i => let ⟨a, b, x, y⟩ := inside.whole i; ⟨(J.β n + 1) * 2 ^ a, (steps + 1) * 2 ^ b, mod_cast x, mod_cast y⟩) starts (T.isBase three) consts val const e0 l0.le
    (le_of_eq_of_le (by field_simp) tiny) sub low slack irr (T.zeta_le.trans le) ((mul_comm ..).trans_le le) (whole V tame rounds)
  have scale (y) : l / E * (k * E / l * T.m' * y) = k * T.m' * y := by field_simp
  refine ⟨fun x top irr le => ?_, fun g Q rounds => ?_⟩
  · have := read irr le (.inl ⟨top, rfl, rfl⟩)
    rwa [sub_zero, add_zero, scale, scale] at this
  have := read rounds.irr_le rounds.le_error.2.1.le (.inr (good U g Q rounds))
  rwa [mul_sub (l / E), mul_add (l / E), scale, scale, scale, ← two_mul] at this

end FormsAsCovers.Summit.Prime.Term
