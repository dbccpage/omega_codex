import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.PositiveUnits

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open Filter Summit.Main Yoneda FormsAsCovers.Powers
open FormsAsCovers.Close (flow)
open FormsAsCovers.Period.Over (extra)
open FormsAsCovers.Cover.ClassField (sqMap)
variable {G : Given} {C : Choices G}

set_option maxHeartbeats 1600000 in
theorem exists_belts (tied : C.tower.Obeys (Prime.IsTied C.L G.n)) : ∃ w > (0 : ℝ), ∀ {𝔽 : CoverField C.L} [Summit.Closed.IsCover 𝔽],
    (CoverField.of (C.tower.towerLevels.C 0).cover).field ≤ 𝔽.field → 𝔽.field ≤ C.surface.F.field → ∀ 𝓣, ∀ᶠ A in C.base.counted.aligned,
      ∀ atlases (s : ℚ), ApproximatesThetaUnit { C with atlases } s ∧ ∃ b : ConcaveBand { C with atlases } s, ∀ B : Term.Footing C.toScene A 𝔽, B.𝓣 = 𝓣 → b.IsPositive B w ∧ b.IsDeep B w := by
  obtain ⟨⟨k, main⟩, le₀, set, ⟨_, _, _, -, ties⟩, -, belts⟩ := And.intro (eventually_exists_concaveBand_isAbove C).exists (tied.storey 0)
  refine ⟨(k + 10 : ℝ)⁻¹ / 2, by positivity, fun {𝔽} _ storey le 𝓣 => ?_⟩
  have lies := (C.tower.towerLevels.X 0).lies C.T.places.dets.fixed
  choose b above using fun s : ℚ => main belts lies (fun _ _ ⟨_, χ, _, _, e⟩ => ⟨χ, e⟩) s
  obtain ⟨κ, κ0, all⟩ := C.T.eventually_hasDepthBound_floor C.target.square.full le 𝓣 (s := (fun x => (x.1, (Grand.InvertibleMatrixClass.emb (sqMap storey) <| x.2 ·))) '' set) fun i : ℚ × _ =>
    (above i.1 i.2).mono fun _ _ ⟨x, χ, m, agree, e⟩ => ⟨_, χ, ⟨_, m, rfl⟩, by simpa only [← Grand.InvertibleMatrixClass.emb_comp, Total.sqMap_comp] using agree, e⟩
  filter_upwards [all] with A positive atlases s
  refine ⟨hasBeams (C := C) lies belts (fun _ _ ⟨_, χ, _, _, e⟩ => ⟨χ, e⟩) s, { b s with }, ?_⟩
  rintro B rfl
  have each ⦃K : Type⦄ [GaussianFoundations.Laurent.OpField K] ⦃i : GaussianFoundations.Laurent.OpHom (GaussianFoundations.Laurent.Op (Grand.Far.Const C.L)) K⦄ (home : ClosureSquareData i) (p : Weight C.Λ) : ∃ β : ℕ,
      (∀ v, p.ψ v ≠ 0 → |(flow C.Λ).pos v - s| ≤ (k + 10 : ℝ)⁻¹ / 2) → ∃ ψ, (Period.Profile ψ ∧ 0 < ∫ y, ψ y ∧ (∀ y, 0 < ψ y → |(flow (C.tower.towerLevels.C 0).labels).pos y - s| ≤ (k + 10 : ℝ)⁻¹) ∧
        p.zone.ψ ≤ (ties home.R).choose • lifted (C.tower.towerLevels.C 0).labels ψ) ∧ ∀ y, ψ y ≤ β * κ (s, .inl true) := by
    by_cases narrow : ∀ v, p.ψ v ≠ 0 → |(flow C.Λ).pos v - s| ≤ (k + 10 : ℝ)⁻¹ / 2; swap; · exact ⟨0, (narrow · |>.elim)⟩
    obtain ⟨ψ, facts⟩ := exists_profile (C := C) p (C.tower.towerLevels.C 0) (by positivity) ((ties home.R).choose_spec home.hosts).1 narrow
    obtain ⟨M, top⟩ := facts.1.continuous.bddAbove_range_of_hasCompactSupport facts.1.compact
    exact (exists_nat_ge (M / κ (s, .inl true))).imp fun _ large _ => ⟨ψ, facts, fun y => (top ⟨y, rfl⟩).trans ((div_le_iff₀ (κ0 _)).1 large)⟩
  choose β each using each
  refine ⟨?_, β, ?_⟩ <;> rintro f H Y i home _ ⟨ρ, pos, U, Λ, dom, E, line, rfl, times⟩ p narrow rows shared count apart inf j
  all_goals
    obtain ⟨⟨K, big, low⟩, ψ, ⟨prof, mass, near, under⟩, top⟩ := And.intro (Term.exists_polarisation (B.flows ρ pos).1) (each home p narrow)
    have main (j) := positive (B.flows ρ pos).1 (scales_flow _ pos) B.fixes big low (fun χ => congrArg (· ∘ C.place 0) (pull_extra χ)) U Λ dom E p.zone count apart inf (s, j)
      (((ties home.R).choose_spec home.hosts).2 p.zone |>.deep |> Total.HasDepthBound.above (le := storey)) (Prod.ext_iff.1 times) prof mass near under
  exacts [(main j).1, fun large => (main (.inl true)).2 j fun y => (top y).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 large) (κ0 _).le)]

end FormsAsCovers.Summit.Prime.Strong
