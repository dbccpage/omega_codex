import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.TermStructure
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.BaseAtlas

noncomputable section
namespace FormsAsCovers.Summit.Prime.Term
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Powers Model Model.Over Yoneda Closed
open Main (Given Choices)
open UltraPower (diag)

variable {G : Given} {C : Choices G} {A : C.base.counted.Atlas} {f : A.model.Lower C.top (C.base.pull · ∘ C.place 0)} {Q H} (F : C.Frame Q H) {𝔽 : CoverField C.L} [IsCover 𝔽]
  (B : Footing C.toScene A 𝔽) (times : (Fin 2 → ℚ) → ℝ × ℝ) {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] (z : Zone (Weil C.L) Γ)
  {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared) (inf : rows.Infinite)

set_option maxHeartbeats 800000 in
theorem Footing.exists_fits {Y : C.top.Over} {i : Op (Far.Const C.L) →ₒ Y.flat.C} (home : ClosureSquareData i) (same : (diag late).comp ((diag late).comp (baseConstsEmbedding Y.flat (marked C.holds) f)) = i)
    (n α β) {t : ℚ≥0} (t0 : 0 < t) : ∃ Φ : Floor (Y := Y.flat) H f home 𝔽, B.Flows times Φ ∧ Nonempty (Φ.Fits F.frame z count apart inf B.C n α β t) := by
  obtain ⟨Φ, flows, ⟨s⟩⟩ := B.exists_floor (home := home) F times same z count apart inf n α β t0
  obtain ⟨K, big, low⟩ := s.low
  exact ⟨Φ, flows, ⟨s.Λ, s.slow, s.fast, s.same, Φ.base.clears Φ.U Φ.Λ Φ.dom low, by obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := flows; exact (B.divides · |>.2), fun V cell cv pos high liftingCondition =>
    ⟨Φ.hasAdmissiblePoles_of_unit_pole V cell s.halves big low (by omega) cv pos high liftingCondition ⟨isOpen_base V.R, rfl⟩ (V.base_le cell) And.right, Φ.nonempty_closed_plain_image V s.halves big low F.frame.big high⟩⟩⟩

set_option maxHeartbeats 800000 in
theorem eventually_data {κ₀} {E : Products.Lat.Stage F.frame} (S : Settled (groundConsts f) κ₀ E) {h : Prime.Ends.Ready S.stage} {ν ν'} (J : Job h ν ν') {k₀ : Lin} [Ranked k₀] {κ : Type} [Fintype κ] {θ γ D}
    (all : Decides 𝔽 k₀ κ rows shared J.rows J.c θ γ J.ζ D) (many : shared.Infinite) {degrees : ℕ → ℕ} (four : ∀ k, 4 ≤ degrees k) :
    ∃ b, ∀ᶠ n in F.frame.𝒰, ∀ {i : Op (Far.Const C.L) →ₒ (S.stage.Y n).C} (home : ClosureSquareData i),
      (diag late).comp ((diag late).comp (baseConstsEmbedding (S.stage.Y n) (marked C.holds) f)) = i → Emb k₀ home.k.lin → IsClosure home.k home.k →
      (home.hosts.action z).fixedBy ((home.hosts.action z).fixing (square 𝔽 home.k home.σ)) = square 𝔽 home.k home.σ → (home.ground z count apart).Cell tripleUltrafilter →
      ∃ α < (J.β n + 1) ^ 3, ∃ Φ : Floor H f home 𝔽, B.Flows (Y := (S.Z n).base) times Φ ∧ Nonempty (Φ.Fits F.frame z count apart inf B.C n α (J.β n) J.L.f) ∧
        ∀ axes, ∃ T : J.Data z count apart inf κ θ γ D α b n Φ, T.V.axes = axes ∧ T.degrees = degrees := by
  obtain ⟨α, b, cube, main⟩ := J.eventually_term z count apart inf f all many (by omega) four
  exact ⟨b, (cube.and main).mono fun n ⟨cube, main⟩ _ home same hard closed fixed cell => ⟨α n, cube, (B.exists_fits F times z count apart inf (Y := (S.Z n).base) home same n (α n) (J.β n) J.legs.2.2).imp
    fun Φ k => ⟨k.1, k.2, k.2.elim (main home hard closed fixed cell Φ ·)⟩⟩⟩

end FormsAsCovers.Summit.Prime.Term
