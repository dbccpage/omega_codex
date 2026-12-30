import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.BeilinsonTruncation
import Gln.GaussianModel.FormsAsCovers.ShearedStability.Deformation
import Gln.GaussianModel.AllRanks.Complexes.StabilityConditions

noncomputable section
namespace FormsAsCovers.Blur.Letters
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Lines RamanujanBound.Descent

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {s : Scale r} {σ τ : Stability (𝔸.Mod R)} {X Y Z : 𝔸.Large R} {η : ℝ}

theorem low_biprod (a : Low s σ X) (b : Low s σ Y) (c : Low s σ Z) (e : Z ≅ X ⊞ Y) : Nonempty (c.A ≅ a.A ⊞ b.A) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts (isFin (𝔸.Large R)).ι
  have t := (isExt_biprod (ext_cone a.i) (ext_cone b.i)).of_iso ((isFin _).ι.mapBiprod a.A b.A).symm e.symm (.refl _)
  refine (nonempty_iso (P := fun A => ∃ B, σ.below 3 B ∧ B.obj = A) (Q := σ.Upper 3) ?_ (fun {V} u => ?_) (ext_cone c.i) t ⟨_, c.below, rfl⟩ c.upper
    ⟨_, a.below.biprod b.below, rfl⟩ ((IsExt.biprod _ _).upper₂ a.upper b.upper)).map (ObjectProperty.isoMk _)
  · rintro _ _ ⟨B, l, rfl⟩ u; exact u B l
  exact fun B l => (Perp.shift_iff 1).1 ((u _ (l.shift 1)).of_iso (FinPart.shiftIso B 1) (.refl _))

theorem rk_low_le (turns : σ.Turns τ.toSlicing id (1 / 10)) (a : Low s σ X) (b : Low s σ Y) (c : Low s σ Z) (t : IsExt X Y Z) :
    τ.rk 0 b.A ≤ τ.rk 0 a.A + τ.rk 0 c.A := by
  have := pi_le_four
  obtain ⟨f, g, t⟩ := t
  obtain ⟨j, -, ext⟩ := nine (FinPart.isTri_iff.1 (tri_cone (a.map b f))) t (a.map_i b f)
  obtain ⟨v, e⟩ := upper_lift c.upper ((ext_cone (a.map b f)).below₃ a.below b.below) j
  have up := turns.above (above_cone (θ := 3 - π) e c.upper.mono (ext.upper₃ a.upper b.upper.mono))
  linarith [τ.rk_le₂ (ext_cone (a.map b f)) 0, τ.rk_le₁ (ext_cone v) 0, τ.rk_of_above (θ := 0 - π) (E := cone v) up]

variable (st : Standard s σ)
include st

theorem isComplete [Algebra ℚ R] : Shear.IsComplete σ :=
  have : Algebra (ZMod 0) R := Ring.toIntAlgebra R
  have := (Grand.GradedComplexes.exists_free R 𝔸).choose_spec.1.some.isRightAdjoint
  have : PreservesLimitsOfShape (Discrete ℕ) (𝔸.U R) := comp_preservesLimitsOfShape ..
  (KeepsSize.milnor (C := s.C) ⟨by linarith [s.one_le_C], esize_U_le s, esize_le_U s⟩ (stab_milnor _) st.turns_U).complete.of_le σ.isNorm
    st.norm_le st.mass_le

theorem exists_compare (a : Low s σ X) {L : (lines r).Mod R} {V} {i : L.obj ⟶ (𝔸.U R).obj X} {q : _ ⟶ V} (t : IsTri i q) (ge : BoxCohomologyVanishesBelow s.far 1 V) :
    ∃ k : (FinPart.map (𝔸.U R)).obj a.A ⟶ L, k.hom ≫ i = (𝔸.U R).map a.i ∧ (s.lines R).mass (cone k) ≤ κ * high (s.lines R) L ∧
      σ.mass (σ.hi (2 / 5) a.A) ≤ 2 * (κ * high (s.lines R) L) := by
  have := s.pos; have := s.le; have := pi_gt_d2
  have v := (s.upper_of_box (θ := 31 / 10) ge).of_iso t.coneIso.symm
  obtain ⟨k, e⟩ := upper_lift v (st.turns_U.below a.below).mono ((𝔸.U R).map a.i)
  have up : (s.lines R).above (3 / 10) (cone k) := above_cone e v.mono (a.lines.of_iso (coneMap ..).symm).mono
  have l := mass_le_high _ (ext_cone k) (st.turns_U.below a.below).mono up
  obtain ⟨W, x, y⟩ := ((σ.isExt (2 / 5) a.A).map (FinPart.map (𝔸.U R))).assoc (ext_cone k)
  have := mass_le_high _ x (st.turns_U.below (σ.below_lo ..)).mono (y.above₂ (st.turns_U.above (σ.above_hi ..)).mono up)
  exact ⟨k, e, l, by linarith [st.mass_le_U (σ.hi (2 / 5) a.A), (s.lines R).isNorm.le₁ y]⟩

theorem low_near (a : Low s σ X) (b : Low s σ Y) {f : X ⟶ Y} (pos : 0 ≤ η) (near : Descent.Near s f η) :
    |irreg s X - irreg s Y| ≤ 2 * (s.C * (s.C * η)) ∧ ‖cone (a.map b f)‖ ≤ s.C * (κ * irreg s X + s.C * (s.C * η) + κ * irreg s Y) := by
  have := s.pos; have := s.le; have := pi_gt_d2; have := s.one_le_C
  obtain ⟨V, ⟨i, _, t⟩, le, ge⟩ := isTrunc a.toTame
  obtain ⟨V', ⟨i', _, t'⟩, le', ge'⟩ := isTrunc b.toTame
  obtain ⟨u, e⟩ : ∃ u : trunc s X ⟶ trunc s Y, u.hom ≫ i' = i ≫ (𝔸.U R).map f := have ⟨u, e⟩ := exists_lift i t' le ge' _; ⟨⟨u⟩, e⟩
  have l : (s.lines R).mass (cone u) ≤ s.C * (s.C * η) := by grw [s.mass_lines_le, norm_cone_le a.toTame b.toTame pos near t t' le le' ge ge' e]
  refine ⟨(abs_high_sub_le _ (ext_cone u)).trans (by linarith), ?_⟩
  obtain ⟨k, ek, m, -⟩ := exists_compare st a t ge
  obtain ⟨k', ek', m', -⟩ := exists_compare st b t' ge'
  have sq : (FinPart.map (𝔸.U R)).map (a.map b f) ≫ k' = k ≫ u :=
    upper_ext ((s.upper_of_box (θ := 31 / 10) ge').of_iso t'.coneIso.symm) (st.turns_U.below a.below).mono (by
      rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom, Category.assoc, Category.assoc, e, ek', reassoc_of% ek]
      exact ((𝔸.U R).map_comp ..).symm.trans (((𝔸.U R).congr_map (a.map_i b f)).trans ((𝔸.U R).map_comp ..)))
  grw [st.norm_le, st.mass_le_U, ← (s.lines R).mass_iso (coneMap ..)]
  unfold irreg
  gcongr
  linarith [(s.lines R).isNorm.le₁ (ext_comp sq), (s.lines R).isNorm.le_add (ext_comp (f := k) (g := u) rfl)]

theorem abs_rk_sub_le (turns : σ.Turns τ.toSlicing id (1 / 10)) (comp : Shear.Comparable σ τ 2) {t : 𝔸.Mod R → ℝ} (z : ∀ E, τ.Z E = σ.Z E + t E)
    (a : Low s σ X) : |τ.rk 0 a.A - (s.lines R).proj 0 (trunc s X) - t a.A| ≤ 9 * (κ * irreg s X) := by
  have := s.pos; have := s.le; have := two_le_pi
  obtain ⟨V, ⟨i, _, ti⟩, -, ge⟩ := isTrunc a.toTame
  obtain ⟨k, -, m, m'⟩ := exists_compare st a ti ge
  have up := upper_obj.1 ((ext_cone a.i).upper₁ (st.upper_of_U (upper_U s a.neg)) a.upper)
  have e := τ.rk_eq_proj (θ := 0) (E := σ.lo (2 / 5) a.A) (turns.between (up.between_lo (2 / 5))).mono
  have cut := σ.isExt (2 / 5) a.A
  have w : τ.proj 0 a.A = (s.lines R).proj 0 ((FinPart.map (𝔸.U R)).obj a.A) + t a.A := by
    simp only [Stability.proj, st.Z_U, z]; simp
  have p := abs_le.1 ((τ.abs_proj_le 0 (σ.hi (2 / 5) a.A)).trans (τ.norm_Z_le _))
  have q := abs_le.1 (((s.lines R).abs_proj_le 0 (cone k)).trans ((s.lines R).norm_Z_le _))
  have := τ.proj_additive 0 cut; have := (s.lines R).proj_additive 0 (ext_cone k); have := comp.le (σ.hi (2 / 5) a.A)
  unfold irreg
  exact abs_le.2 ⟨by linarith [τ.rk_le₁ cut 0, τ.rk_le_mass (0 - π) (σ.hi (2 / 5) a.A)], by linarith [τ.rk_le₂ cut 0, τ.rk_le_mass 0 (σ.hi (2 / 5) a.A)]⟩

theorem isIso_low {E : 𝔸.Mod R} (h : E.obj.hsum s (Ioi 0) = 0) (a : Low s σ E.obj) : IsIso a.i :=
  let j : a.A ⟶ E := ObjectProperty.homMk a.i
  (ObjectProperty.isIso_hom_iff j).2 <| (tri_cone j).isIso_left.2 <|
    ((ext_cone j).below₃ (θ := 3) a.below ((st.below_of_U (below_U s h)).mono (by linarith [s.le]))).isZero (upper_obj.1 (a.upper.of_iso (coneObj j)))

end FormsAsCovers.Blur.Letters
