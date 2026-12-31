import Gln.GaussianModel.Varieties.Heart.StabilityCondition.RankBounds

namespace GaussianVarieties.Heart
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Slicing RamanujanBound.Stability FormsAsCovers.Hall.Angles
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {D' : Type*} [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  [IsTriangulated D] [IsTriangulated D'] (σ : Stability D) (τ : Stability D')

section
variable {E I P L H : D'} {l : L ⟶ I} {h : I ⟶ H}

theorem cone_le {p : E ⟶ I} {q : I ⟶ P} (s : IsTri p q) (t : IsTri l h) (e : τ.below (π / 6 + 0.001) E) (c : τ.below (-(π / 2) + 0.001) P)
    (low : τ.below (π / 6 - 0.1) L) : τ.rk 0 P ≤ 0.004 * (20 * (τ.rk (-(π / 3)) I - (τ.rankFn (-(π / 3))).r p) + τ.mass H) := by
  have := pi_gt_d2
  have a := (τ.rankFn (-(π / 6))).le_comp_add t q
  grw [rank_of_below' s e, slope_of_below low (l ≫ q) (-(π / 6)) 20 (-(π / 3)) fun t _ => by arches (t - -(π / 6)) (t - -(π / 3)), (τ.rankFn _).right] at a
  have b := (τ.rankFn (-(π / 3))).exact s
  simp only [dim_rankFn] at a b
  linarith [τ.rk_le_mass (-(π / 6)) H, rk_le_rk (τ.ae_of_below c) 0 0.004 (-(π / 6)) fun t _ => by arches (t - 0) (t - -(π / 6))]

theorem cocone_le {i : I ⟶ E} {j : P ⟶ I} (s : IsTri j i) (t : IsTri l h) (e : τ.above (-(π / 6) - 0.001) E) (c : τ.above (π / 2 - 0.001) P)
    (high : τ.above (-(π / 6) + 0.1) H) : τ.rk 0 P ≤ 0.004 * (20 * (τ.rk (π / 3) I - (τ.rankFn (π / 3)).r i) + τ.mass L) := by
  have := pi_gt_d2
  have a := (τ.rankFn (π / 6)).le_comp_add' t j
  grw [rank_of_above s e, slope_of_above high (j ≫ h) (π / 6) 20 (π / 3) fun t _ => by arches (t - π / 6) (t - π / 3), (τ.rankFn _).left] at a
  have b := (τ.rankFn (π / 3)).exact s
  simp only [dim_rankFn] at a b
  linarith [τ.rk_le_mass (π / 6) L, rk_le_rk (τ.ae_of_above c) 0 0.004 (π / 6) fun t _ => by arches (t - 0) (t - π / 6)]

theorem top_edge (t : IsTri l h) (low : τ.below (π / 6 - 0.1) L) (k : τ.Between (π / 6 - 0.101) (π / 6 + 0.001) H) :
    τ.rk (-(π / 3) + π) I ≤ 0.002 * τ.mass H ∧ τ.mass H / 4 + 2 * τ.rk (-(π / 3)) H + (τ.rankFn (π / 3)).r l ≤ τ.rk (π / 3) I := by
  have := pi_gt_d2
  have e := (τ.rankFn (π / 3)).exact t
  rw [rank_of_below' t low, dim_rankFn, dim_rankFn] at e
  have := le_rk k 0.5 (π / 3) fun t _ _ => by arches (t - π / 3) 0
  have := rk_le_rk (τ.ae_of_above k.above) (-(π / 3)) 0.2 (π / 3) fun t _ => by arches (t - π / 3) (t - -(π / 3))
  have := rk_le_rk (τ.ae_of_below k.below) (-(π / 3) + π) 0.002 0 fun t _ => by arches (t - 0) (t - (-(π / 3) + π))
  constructor <;> linarith [τ.mass_nonneg H, τ.rk_le₂ t.isExt (-(π / 3) + π), τ.rk_of_below (θ := -(π / 3) + π) low, τ.rk_le_mass 0 H]

theorem bottom_edge (t : IsTri l h) (high : τ.above (-(π / 6) + 0.1) H) (k : τ.Between (-(π / 6) - 0.001) (-(π / 6) + 0.101) L) :
    τ.rk (π / 3 - π) I ≤ 0.002 * τ.mass L ∧ τ.mass L / 4 + 2 * τ.rk (π / 3) L + (τ.rankFn (-(π / 3))).r h ≤ τ.rk (-(π / 3)) I := by
  have := pi_gt_d2
  have e := (τ.rankFn (-(π / 3))).exact t
  rw [rank_of_above t high, dim_rankFn, dim_rankFn] at e
  have := le_rk k 0.5 (-(π / 3)) fun t _ _ => by arches (t - -(π / 3)) 0
  have := rk_le_rk (τ.ae_of_below k.below) (π / 3) 0.2 (-(π / 3)) fun t _ => by arches (t - π / 3) (t - -(π / 3))
  have := rk_le_rk (τ.ae_of_above k.above) (π / 3 - π) 0.002 0 fun t _ => by arches (t - 0) (t - (π / 3 - π))
  constructor <;> linarith [τ.mass_nonneg L, τ.rk_le₂ t.isExt (π / 3 - π), τ.rk_of_above (θ := π / 3 - π) high, τ.rk_le_mass 0 L]

theorem rk_middle (k : τ.Between (-(π / 2)) (π / 2) I) : τ.rk (-(π / 3)) I + τ.rk (π / 3) I = τ.rk 0 I + τ.rk (-(π / 3) + π) I + τ.rk (π / 3 - π) I := by
  have e {t} (l : 0 ≤ t) (m : t ≤ π) : arch t = cos t + arch (t - π) := by
    rcases le_total t (π / 2) with c | c
    · rw [arch_of_le (by grind), arch_of_ge (by grind), add_zero]
    · rw [arch_of_ge (by grind), arch_of_le (by grind), cos_sub_pi, add_neg_cancel]
  replace e {t} (l : -(π / 2) ≤ t) (m : t ≤ π) : arch t = cos t + arch (t - π) :=
    (le_total 0 t).elim (e · m) fun _ => by rw [arch_of_le (by grind), arch_of_ge (by grind [pi_pos]), add_zero]
  unfold rk
  iterate 3 rw [← MeasureTheory.integral_add (τ.integrable (by fun_prop) I) (τ.integrable (by fun_prop) I)]
  refine MeasureTheory.integral_congr_ae ((τ.ae_of_between k).mono fun t ⟨_, _⟩ => ?_)
  beta_reduce
  rw [arch_sub_comm t (π / 3), arch_sub_comm t (π / 3 - π), e (t := t - -(π / 3)) (by angles) (by angles), e (t := π / 3 - t) (by angles) (by angles), cos_sub, cos_sub]
  simp only [cos_neg, sin_neg, cos_pi_div_three]
  rw [arch_of_le (t := t - 0) (by grind)]; ring_nf
end

theorem dim_comap (F : RankFn D') (Ψ : D ⥤ D') [Ψ.CommShift ℤ] [Ψ.IsTriangulated] (A) : (F.comap Ψ).dim A = F.dim (Ψ.obj A) := congrArg F.r (Ψ.map_id A)

structure Core {E E' : D} (f : E ⟶ E') where
  {A B I P Q : D}
  (a : A ⟶ E) (b : E' ⟶ B)
  {p : A ⟶ I} {i : I ⟶ B} {q : I ⟶ P} {j : Q ⟶ I}
  fac : p ≫ i = a ≫ f ≫ b
  cone : IsTri p q
  cocone : IsTri j i
  between : σ.Between (-(π / 6) - 0.0005) (π / 6 + 0.0005) I

theorem exists_core {E E' : D} (f : E ⟶ E') : ∃ (c : Core σ f) (A B : Bool → D) (a : ∀ k, A k ⟶ E) (b : ∀ k, E' ⟶ B k),
    (∀ k, σ.below (2 * π) (A k) ∧ (σ.below π E' → σ.below π (B k))) ∧ (∀ k, σ.mass (A k) ≤ 3 * σ.mass E ∧ σ.mass (B k) ≤ 3 * σ.mass E') ∧
    ∀ (Ψ : D ⥤ D') [Ψ.CommShift ℤ] [Ψ.IsTriangulated], σ.Turns τ Ψ.obj 0.0005 →
      letI F θ := (τ.rankFn θ).comap Ψ
      letI quot k := (F (π / 3)).r f - (F (π / 3)).r (a k ≫ f) - 2 * ((F (-(π / 3))).r f - (F (-(π / 3))).r (a k ≫ f))
      letI sub k := (F (-(π / 3))).r f - (F (-(π / 3))).r (f ≫ b k) - 2 * ((F (π / 3)).r f - (F (π / 3)).r (f ≫ b k))
      (F 0).r f - (F 0).dim c.I + 2 * ((F 0).dim c.P + (F 0).dim c.Q) ≤
        (F 0).r f - (F (π / 3)).r f - (F (-(π / 3))).r f + quot false + sub false + (quot true + sub true) / 10 := by
  have := pi_gt_d2
  obtain ⟨I, p, i, fac, mid, rank, ⟨P, q, tp, lp⟩, Q, j, ti, hq⟩ :=
    GaussianCohomology.Angles.exists_middle (σ := σ) 0 (σ.loι (π / 6 + 0.0005) E ≫ f ≫ σ.hiπ (-(π / 6) - 0.0005) E') (σ.below_lo ..) (σ.above_hi ..)
  obtain ⟨A, a, ta⟩ := IsTri.cocone (p ≫ σ.hiπ (π / 6 - 0.1005) I)
  obtain ⟨B, b, tb⟩ := IsTri.cone (σ.loι (-(π / 6) + 0.1005) I ≫ i)
  refine ⟨⟨_, _, fac, tp, ti, mid⟩, (cond · A (σ.lo (π / 6 + 0.0005) E)), (cond · B (σ.hi (-(π / 6) - 0.0005) E')), Bool.rec (σ.loι ..) (a ≫ σ.loι ..),
    Bool.rec (σ.hiπ ..) (σ.hiπ .. ≫ b), Bool.rec ⟨(σ.below_lo ..).mono, (·.between_hi _ |>.below)⟩
      ⟨ta.isExt.below₁ (σ.below_lo ..).mono (mid.below.between_hi _).below, fun h => tb.isExt.below₃ (σ.below_lo ..) (h.between_hi _).below⟩, ?_, fun Ψ _ _ turn => ?_⟩
  · have m := le_rk mid 0.5 0 fun t _ _ => by arches (t - 0) 0
    grw [rank, (σ.rankFn 0).right, (σ.rankFn 0).left] at m
    have l := ((σ.rankFn 0).le_src f).trans_eq (dim_rankFn ..) |>.trans (σ.rk_le_mass ..)
    have l' := ((σ.rankFn 0).le_tgt f).trans_eq (dim_rankFn ..) |>.trans (σ.rk_le_mass ..)
    have x := σ.isNorm.le_add ta.isExt.inv
    have y := σ.isNorm.le_add tb.isExt.rot
    grw [σ.mass_shift, σ.mass_lo_le, σ.mass_hi_le] at x y
    simp only [Bool.forall_bool, cond]
    grw [σ.mass_lo_le, σ.mass_hi_le]
    and_intros <;> linarith [σ.mass_nonneg E, σ.mass_nonneg E']
  have top := (σ.isTri (π / 6 - 0.1005) I).map Ψ
  have bot := (σ.isTri (-(π / 6) + 0.1005) I).map Ψ
  have c₁ := cone_le τ (tp.map Ψ) top (turn.below (σ.below_lo ..)).mono (turn.below lp).mono (turn.below (σ.below_lo ..)).mono
  have c₂ := cocone_le τ (ti.map Ψ) bot (turn.above (σ.above_hi ..)).mono (turn.above hq).mono (turn.above (σ.above_hi ..)).mono
  have e₁ := top_edge τ top (turn.below (σ.below_lo ..)).mono (turn.between (mid.below.between_hi _)).mono
  have e₂ := bottom_edge τ bot (turn.above (σ.above_hi ..)).mono (turn.between (mid.above.between_lo _)).mono
  have sum := rk_middle τ (I := Ψ.obj I) (turn.between mid).mono
  have onto {Y} (u : _ ⟶ Y) : (τ.rankFn (-(π / 3))).r (Ψ.map (σ.loι (π / 6 + 0.0005) E) ≫ u) = (τ.rankFn (-(π / 3))).r u :=
    RankFn.onto_comp _ (RankFn.onto _ ((σ.isTri ..).map Ψ) ((dim_rankFn ..).trans (τ.rk_of_above (turn.above (σ.above_hi ..))))) u
  have inj {Y} (u : Y ⟶ _) : (τ.rankFn (π / 3)).r (u ≫ Ψ.map (σ.hiπ (-(π / 6) - 0.0005) E')) = (τ.rankFn (π / 3)).r u :=
    RankFn.comp_inj _ u (RankFn.inj _ ((σ.isTri ..).map Ψ) ((dim_rankFn ..).trans (τ.rk_of_below (turn.below (σ.below_lo ..)))))
  obtain ⟨v, ev⟩ := (σ.isTri ..).lift (a ≫ p) ((Category.assoc ..).trans ta.zero)
  obtain ⟨w, ew⟩ := (σ.isTri ..).desc (i ≫ b) ((Category.assoc ..).symm.trans tb.zero)
  have q₁ : (τ.rankFn (π / 3)).r (Ψ.map (σ.loι (π / 6 + 0.0005) E ≫ f)) ≤ (τ.rankFn (π / 3)).r (Ψ.map i) := by
    grw [← inj, ← Ψ.map_comp, Category.assoc, ← fac, Ψ.map_comp, RankFn.right]
  have q₂ : (τ.rankFn (π / 3)).r (Ψ.map ((a ≫ σ.loι ..) ≫ f)) ≤ (τ.rankFn (π / 3)).r (Ψ.map (σ.loι (π / 6 - 0.1005) I)) := by
    grw [← inj, ← Ψ.map_comp, Category.assoc, Category.assoc, ← fac, ← reassoc_of% ev, Ψ.map_comp, RankFn.right, Ψ.map_comp, RankFn.left]
  have q₃ := (τ.rankFn (-(π / 3))).le_comp_add (ta.map Ψ) (Ψ.map (σ.loι ..) ≫ Ψ.map f)
  have s₁ : (τ.rankFn (-(π / 3))).r (Ψ.map (f ≫ σ.hiπ (-(π / 6) - 0.0005) E')) ≤ (τ.rankFn (-(π / 3))).r (Ψ.map p) := by
    grw [← onto, ← Ψ.map_comp, ← fac, Ψ.map_comp, RankFn.left]
  have s₂ : (τ.rankFn (-(π / 3))).r (Ψ.map (f ≫ σ.hiπ .. ≫ b)) ≤ (τ.rankFn (-(π / 3))).r (Ψ.map (σ.hiπ (-(π / 6) + 0.1005) I)) := by
    grw [← onto, ← Ψ.map_comp, ← reassoc_of% fac, ← ew, Ψ.map_comp, RankFn.right, Ψ.map_comp, RankFn.left]
  have s₃ := (τ.rankFn (π / 3)).le_comp_add' (tb.map Ψ) (Ψ.map f ≫ Ψ.map (σ.hiπ ..))
  rw [onto, ← Category.assoc] at q₃
  rw [inj, Category.assoc] at s₃
  have q₄ := And.intro (onto (Ψ.map f)) ((τ.rankFn (π / 3)).right (Ψ.map (σ.loι (π / 6 + 0.0005) E)) (Ψ.map f))
  have s₄ := And.intro (inj (Ψ.map f)) ((τ.rankFn (-(π / 3))).left (Ψ.map f) (Ψ.map (σ.hiπ (-(π / 6) - 0.0005) E')))
  simp only [← Ψ.map_comp, dim_rankFn] at q₃ s₃ q₄ s₄
  simp only [dim_comap, dim_rankFn]
  simp only [RankFn.comap]
  dsimp only [cond]
  linarith [(τ.rankFn (π / 3)).le_src (Ψ.map i), (τ.rankFn (-(π / 3))).le_tgt (Ψ.map p), dim_rankFn τ (π / 3) (Ψ.obj I), dim_rankFn τ (-(π / 3)) (Ψ.obj I),
    τ.mass_nonneg (Ψ.obj (σ.hi (π / 6 - 0.1005) I)), τ.mass_nonneg (Ψ.obj (σ.lo (-(π / 6) + 0.1005) I))]

end GaussianVarieties.Heart
