import Gln.GaussianModel.Varieties.Heart.StabilityCondition.RankBounds

namespace GaussianVarieties.Heart
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Slicing RamanujanBound.Stability FormsAsCovers.Hall.Angles
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {D' : Type*} [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  [IsTriangulated D] [IsTriangulated D'] {σ : Slicing D} (τ : Stability D')

theorem low_gain {G : D'} (g : τ.Between (-(π / 2) - 0.001) 0 G) : τ.mass G / 10 ≤ 2 * τ.rk (-(π / 3)) G - τ.rk (π / 3) G := by
  linarith [τ.mass_nonneg G, le_rk g 0.32 (-(π / 3)) fun t _ _ => by arches (t - -(π / 3)) 0,
    rk_le_rk (τ.ae_of_below g.below) (π / 3) 1.6 (-(π / 3)) fun t _ => by arches (t - π / 3) (t - -(π / 3))]

theorem high_gain {H : D'} (h : τ.Between (π / 6 - 0.101) (π / 6 + 0.001) H) : τ.mass H / 4 ≤ τ.rk (π / 3) H - 2 * τ.rk (-(π / 3)) H := by
  linarith [τ.mass_nonneg H, le_rk h 0.5 (π / 3) fun t _ _ => by arches (t - π / 3) 0,
    rk_le_rk (τ.ae_of_above h.above) (-(π / 3)) 0.2 (π / 3) fun t _ => by arches (t - π / 3) (t - -(π / 3))]

theorem wall_le {A : D'} (a : τ.below (π / 6 + 0.001) A) : τ.rk (-(π / 3) + π) A ≤ 0.02 * τ.rk (2 * π / 3 - 0.1) A :=
  rk_le_rk (τ.ae_of_below a) _ _ _ fun t _ => by arches (t - (-(π / 3) + π)) (t - (2 * π / 3 - 0.1))

theorem mass_le_gain {A B G C H : D'} (s : IsExt A B G) (t : IsExt C B H) (a : τ.below (π / 6 + 0.001) A) (g : τ.Between (-(π / 2) - 0.001) 0 G)
    (c : τ.below (π / 6 - 0.1) C) (h : τ.Between (π / 6 - 0.101) (π / 6 + 0.001) H) :
    τ.mass G / 20 ≤ 2 * (τ.rk (-(π / 3)) C - τ.rk (-(π / 3)) A) + τ.rk (π / 3) B - τ.rk (π / 3) C - τ.rk (π / 3) G := by
  have := pi_gt_d2
  obtain ⟨r, e⟩ := τ.rk_exact s
  have e₁ := e (-(π / 3))
  have e₂ := e (-(π / 3) - π)
  have wall := wall_le τ a
  grw [τ.rk_le₁ s (2 * π / 3 - 0.1), τ.rk_le₂ t (2 * π / 3 - 0.1), τ.rk_of_below c, τ.rk_le_mass _ H, τ.rk_le_mass _ G] at wall
  linarith [τ.rk_le₂ t (-(π / 3)), τ.rk_add (θ := π / 3) t (.inr (τ.rk_of_below c)) (.inl (τ.rk_of_above h.above)), τ.rk_of_above (θ := -(π / 3) - π) g.above,
    τ.mass_nonneg G, τ.mass_nonneg H, low_gain τ g, high_gain τ h]

theorem exists_improve {T E : D} (e : T ⟶ E) (h : σ.above (-0.0005) E) : ∃ (A Y : D) (a : A ⟶ E) (q : E ⟶ Y), IsTri a q ∧
    σ.Between (-0.0005) (π / 6 - 0.1) A ∧ σ.above (-0.0005) Y ∧ (∀ {Q} (u : E ⟶ Q), σ.above (-0.0005) Q → e ≫ u = 0 → a ≫ u = 0) ∧
    ∀ (Ψ : D ⥤ D') [Ψ.CommShift ℤ] [Ψ.IsTriangulated], σ.Turns τ Ψ.obj 0.0005 → ∀ {Q} (u : E ⟶ Q), e ≫ u = 0 →
      (τ.rankFn 0).r (Ψ.map (a ≫ u)) / 20 ≤
        2 * (τ.rk (-(π / 3)) (Ψ.obj A) - (τ.rankFn (-(π / 3))).r (Ψ.map e)) - (τ.rk (π / 3) (Ψ.obj A) - (τ.rankFn (π / 3)).r (Ψ.map e)) := by
  have := pi_gt_d2
  obtain ⟨C, c, tc⟩ := IsTri.cone (σ.loι (π / 6 + 0.0005) T ≫ e)
  obtain ⟨A, a, ta⟩ := IsTri.cocone (c ≫ σ.hiπ (-(π / 2) - 0.0005) C)
  obtain ⟨p, _, tp, ep, -⟩ := tc.octahedral_cocone (σ.isTri ..) ta
  obtain ⟨B, b, tb⟩ := IsTri.cocone ((c ≫ σ.hiπ (-(π / 2) - 0.0005) C) ≫ σ.hiπ (-0.0005) _)
  obtain ⟨i, _, ti, rfl, -⟩ := ta.octahedral_cocone (σ.isTri ..) tb
  obtain ⟨Y, q, tq⟩ := IsTri.cone (σ.loι (π / 6 - 0.1005) B ≫ b)
  obtain ⟨_, _, ty, -⟩ := (σ.isTri ..).exists_octahedron tb tq
  have la := tp.isExt.below₂ (σ.below_lo ..) (σ.below_lo ..).mono
  have lb := ti.isExt.below₂ la (σ.below_lo ..).mono
  refine ⟨_, Y, _, q, tq, ((tb.isExt.above₁ h (σ.above_hi ..)).between_lo _).mono, ty.isExt.above₂ (σ.above_hi ..).mono (σ.above_hi ..), fun u k z => ?_,
    fun Ψ _ _ turn _ u z => ?_⟩
  · obtain ⟨v, w⟩ := tp.desc ((i ≫ b) ≫ u) (by rw [← Category.assoc, ep]; simp [z])
    obtain ⟨v', w⟩ := ti.desc (b ≫ u) (by simpa [(σ.below_lo ..).perp k (by angles) v] using w.symm)
    simp [← w, (σ.below_lo ..).perp k le_rfl v']
  have onto (θ) (l : 0 ≤ θ) {Q} (u : E ⟶ Q) : (τ.rankFn θ).r (Ψ.map (b ≫ u)) ≤ (τ.rankFn θ).r (Ψ.map (e ≫ u)) + τ.rk θ (Ψ.obj (σ.lo (-0.0005) (σ.hi (-(π / 2) - 0.0005) C))) := by
    grw [(τ.rankFn θ).le_comp_add (ti.map Ψ), ← (τ.rankFn θ).onto_comp (rank_of_below (tp.map Ψ) (turn.below (σ.below_lo ..))), ← Ψ.map_comp, ← Ψ.map_comp,
      reassoc_of% ep, Ψ.map_comp, (τ.rankFn θ).right, dim_rankFn]
  have mid := onto 0 le_rfl u
  have tgt := onto (π / 3) (by positivity) (𝟙 _)
  rw [Category.comp_id, Category.comp_id, rank_of_above (tb.map Ψ) (turn.above (σ.above_hi ..)), dim_rankFn] at tgt
  have src : (τ.rankFn (-(π / 3))).r (Ψ.map e) ≤ τ.rk (-(π / 3)) (Ψ.obj A) := by
    grw [(τ.rankFn _).le_comp_add ((σ.isTri (π / 6 + 0.0005) T).map Ψ), ← Ψ.map_comp, ← ep, Ψ.map_comp, (τ.rankFn _).left, (τ.rankFn _).le_tgt, dim_rankFn, dim_rankFn,
      τ.rk_of_above (turn.above (σ.above_hi (π / 6 + 0.0005) T)), add_zero]
  have := mass_le_gain τ (ti.map Ψ).isExt ((σ.isExt (π / 6 - 0.1005) B).map Ψ) (turn.below la).mono (turn.between ((σ.above_hi ..).between_lo _)).mono
    (turn.below (σ.below_lo ..)).mono (turn.between (lb.between_hi _)).mono
  grw [Category.assoc, Ψ.map_comp, (τ.rankFn 0).right, mid, z, Ψ.map_zero, RankFn.zero, τ.rk_le_mass 0]
  linarith

end GaussianVarieties.Heart
