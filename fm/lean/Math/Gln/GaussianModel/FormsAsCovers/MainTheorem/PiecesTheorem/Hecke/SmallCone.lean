import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.ImagesCokernels

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Hecke
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Grand.GradedComplexes
open FormsAsCovers.Tests.Mods (tw twAdd twZero res)
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {E : 𝔸.Mod R} {h g : G} {C : ℝ} {y : Form 𝒜} {A : Rich 𝔸}
  (F : IsFrame A h C σ) (nef : h ∈ A.nef)

def coneSizeConstCost (r : ℕ) (C : ℝ) : ℝ := cost r 1 * (2 * C ^ 2 + cost r 1 * C ^ 2 / cos (3 * π / 8 + 1 / 5) * (cost r 1 * (145 * C ^ 2) + 1))

theorem cos_wide : 0 < cos (3 * π / 8 + 1 / 5) := cos_pos_of_mem_Ioo ⟨by linarith [two_le_pi], by linarith [two_le_pi]⟩

theorem coneSizeConstCost_nonneg (r C) : 0 ≤ coneSizeConstCost r C := by have := cos_wide; have := cost_twist_constant_pos r 1; unfold coneSizeConstCost; positivity

include F nef

theorem dom_of_small (s : IsSmall h C A g) : Dom A ((1 : ℝ) • h) g := Dom.of_le nef s (inv_le_one_of_one_le₀ (by linarith [F.one_le]))

theorem size_le_loss (s : IsSmall h C A y.g) (k : Kills y (𝟙 E.obj)) : size h E ≤ cost r 1 * loss h y.g y.x E := by
  let M := (tw (-y.g)).obj E
  obtain ⟨w, e⟩ := (Descent.tri_cone (M.obj.times y.cen y.g)).desc (𝟙 _) ((Category.comp_id _).trans (kills_id.1 (Tests.Mods.kills_twist_obj.2 k)))
  rw [← (isSize_size h).iso (twAdd E rfl ≪≫ twZero _ (neg_add_cancel y.g))]
  exact ((isSize_size h).retract (X := (tw y.g).obj M) (Y := res y M) ⟨ObjectProperty.homMk (Descent.toCone _), ObjectProperty.homMk w, ObjectProperty.hom_ext _ e⟩).trans
    ((size_res ..).trans_le (loss_tw nef (dom_of_small F nef s.neg) ..))

theorem exists_cone_size_le_div {k : ℕ} (s : ∀ j ≤ k, IsSmall h C A (j • y.g)) (pos : 0 < k) (b : σ.Between (-(1 / 10)) (1 / 10) E) :
    ∃ I T, IsExt I E T ∧ (IsShare σ E I h C (145 * C ^ 2) A ∧ IsShare σ E T h C (145 * C ^ 2) A) ∧ Kills (y ^ k) (𝟙 T.obj) ∧
      loss h y.g y.x I ≤ coneSizeConstCost r C * size h E / k := by
  have := two_le_pi; have := cos_wide; have := cost_twist_constant_pos r 1; have := F.one_le
  have one : IsSmall h C A y.g := one_nsmul y.g ▸ s 1 pos
  by_contra! no
  let Φ (j : ℕ) (I) := cost r 1 * (cost r 1 * C / cos (3 * π / 8 + 1 / 5) * σ.proj (-(5 * π / 8)) ((tw (j • y.g)).obj I) - 2 * C * σ.proj 0 I)
  have main (j) (l : j ≤ k) : ∃ I T, IsExt I E T ∧ σ.above (-(π / 4)) T ∧ Kills (y ^ j) (𝟙 T.obj) ∧ (∀ i, j + i ≤ k → σ.below (3 / 20) ((tw (-(i • y.g))).obj I)) ∧
      (j = 0 ∧ I = E ∨ j * (coneSizeConstCost r C * size h E / k) < Φ j I - Φ 0 E) := by
    induction j with
    | zero => exact ⟨E, _, b.below.cuts.isExt, .zero (isZero_zero _), (FinPart.isZero_iff.1 (isZero_zero _)).eq_of_src ..,
        fun i l => ((F.gentle (s i (by omega)).neg).below b.below).mono, .inl ⟨rfl, rfl⟩⟩
    | succ j ih =>
    obtain ⟨I, T, t, a, kT, lo, le⟩ := ih (by omega)
    have hi := t.above₁ b.above a
    obtain ⟨J, Q, K, u, v, c, kQ, -⟩ := F.exists_image one hi (one_nsmul y.g ▸ lo 1 l).mono
    obtain ⟨T', t', e⟩ := u.assoc t
    refine ⟨J, T', t', e.above₂ c.above a, pow_succ' y j ▸ Tests.Mods.kills_ext (FinPart.isExt_iff.1 e) kQ kT, fun i l =>
      (v.map (tw _)).below₂ ((lo (i + 1) (by omega)).of_iso (twAdd I (by module)).symm) ((F.gentle (s i (by omega)).neg).below c.below).mono, .inr ?_⟩
    have big := no I T t (F.pieces b.mono t ((lo 0 (by omega)).of_iso (twZero I (by simp))).mono a) (kT.of_dvd (pow_dvd_pow y (by omega)))
    have mQ := σ.mass_mul_cos_le (θ := 0) (w := π / 3) ⟨c.above.mono, u.below₃ (v.below₂ (one_nsmul y.g ▸ lo 1 l) c.below.mono)
      ((lo 0 (by omega)).of_iso (twZero I (by simp))).mono⟩ (by angles)
    have mK := σ.mass_mul_cos_le (θ := -(5 * π / 8)) (w := 3 * π / 8 + 1 / 5) ⟨((F.gentle (s _ l)).above (c.isExt.above₁ (θ := -π - 3 / 20)
      ((Tests.Mods.ext_res y _).above₃ ((F.gentle one.neg).above hi) ((F.gentle one).above ((F.gentle one.neg).above hi)).mono) c.above)).mono,
      ((F.gentle (s _ l)).below c.below).mono⟩ (by angles)
    rw [← le_div_iff₀ cos_wide] at mK
    rw [cos_pi_div_three, ← le_div_iff₀ one_half_pos] at mQ
    have : loss h y.g y.x I ≤ Φ (j + 1) J - Φ j I := by
      have x := ((isSize_loss h y.g y.x).iso (twAdd I rfl ≪≫ twZero _ (neg_add_cancel y.g))).ge.trans (loss_tw nef (dom_of_small F nef one) ..)
      have z := ((isSize_size h).iso (twAdd K rfl ≪≫ twZero _ (add_neg_cancel ((j + 1) • y.g)))).ge.trans (size_tw nef (dom_of_small F nef (s _ l).neg) _)
      grw [x, ← size_res, (isSize_size h).le_add c.isExt, z, F.le_mass, F.le_mass Q, mQ, mK]
      simp only [Φ, σ.proj_additive 0 u, σ.proj_additive _ ((v.map (tw ((j + 1) • y.g))).iso₁ (twAdd I (show _ = j • y.g by module)))]
      exact le_of_eq (by ring)
    push_cast
    obtain ⟨rfl, rfl⟩ | le := le
    exacts [by push_cast; linarith, by linarith]
  obtain ⟨I, T, t, a, -, lo, le⟩ := main k le_rfl
  replace lo := (lo 0 le_rfl).of_iso (twZero I (by simp))
  refine (le.resolve_left (pos.ne' ·.1)).not_ge ?_
  rw [mul_div_cancel₀ _ (by positivity)]; unfold Φ
  grw [← σ.proj_nonneg (θ := 0) ⟨(t.above₁ b.above a).mono, lo.mono⟩, le_of_abs_le (Rate.Fast.abs_proj σ _ ((tw (k • y.g)).obj I)),
    (σ.proj_additive _).iso (twZero E (zero_nsmul y.g)), ← neg_le_of_abs_le (Rate.Fast.abs_proj σ (-(5 * π / 8)) E), le_of_abs_le (Rate.Fast.abs_proj σ 0 E),
    F.mass_le E, F.mass_le E, F.mass_le ((tw (k • y.g)).obj I), show size h ((tw (k • y.g)).obj I) ≤ _ from size_tw nef (dom_of_small F nef (s k le_rfl)) I, (F.pieces b.mono t lo.mono a).1.size_le]
  exact le_of_eq (by unfold coneSizeConstCost; ring)

end FormsAsCovers.Summit.Hecke
