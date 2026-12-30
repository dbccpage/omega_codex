import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Cover.Lattice

noncomputable section

namespace FormsAsCovers.Summit.Near.Fitting

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests Mods Cox
open RamanujanBound.Descent (tri_cone)
open scoped ENNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {A E F K : 𝔸.Large R}

theorem erank_three {A B C D : ModuleCat.{0} R} {f : A ⟶ B} {t : B ⟶ C} {g : C ⟶ D} (z : f ≫ t ≫ g = 0) : erank (f ≫ t) + erank (t ≫ g) ≤ erank t := by
  have := imageLength_add_imageLength_le (f := f ≫ factorThruImage t) (g := image.ι t ≫ g) (by simpa using z)
  rwa [← erank_eq_objectLength _ _ (image.fac t), ← imageLength_comp_mono (f ≫ _) (image.ι t), ← imageLength_epi_comp (factorThruImage t) (_ ≫ g), Category.assoc, image.fac,
    image.fac_assoc] at this

theorem hrank_three {f : A ⟶ E} {t : E ⟶ F} {g : F ⟶ K} (z : f ≫ t ≫ g = 0) (a j) : hrank (f ≫ t) a j + hrank (t ≫ g) a j ≤ hrank t a j := by
  have all (E : 𝔸.Large R) : ∃ X, (𝔸.LargeLocalisation R).obj X = E := by obtain ⟨K, rfl⟩ := E.exists_Q; exact ⟨⟨K⟩, rfl⟩
  obtain ⟨⟨A, rfl⟩, ⟨E, rfl⟩, ⟨F, rfl⟩, K, rfl⟩ := And.intro (all A) (And.intro (all E) (And.intro (all F) (all K)))
  have iso {X Y} {s : X ⟶ Y} := Localization.inverts (𝔸.LargeLocalisation R) (𝔸.null R).trW s
  obtain ⟨φ, x⟩ := Localization.exists_rightFraction (𝔸.LargeLocalisation R) (𝔸.null R).trW f
  obtain ⟨τ, y⟩ := Localization.exists_leftFraction (𝔸.LargeLocalisation R) (𝔸.null R).trW t
  have := iso φ.hs; have := iso τ.hs
  obtain ⟨ψ, w⟩ := Localization.exists_leftFraction (𝔸.LargeLocalisation R) (𝔸.null R).trW (inv ((𝔸.LargeLocalisation R).map τ.s) ≫ g)
  have := iso ψ.hs
  replace x : (𝔸.LargeLocalisation R).map φ.f = (𝔸.LargeLocalisation R).map φ.s ≫ f := by simp [x]
  replace y : (𝔸.LargeLocalisation R).map τ.f = t ≫ (𝔸.LargeLocalisation R).map τ.s := by simp [y]
  replace w : (𝔸.LargeLocalisation R).map ψ.f = (inv ((𝔸.LargeLocalisation R).map τ.s) ≫ g) ≫ (𝔸.LargeLocalisation R).map ψ.s := by simp [w]
  obtain ⟨_, u, hu, e⟩ := (MorphismProperty.map_eq_iff_postcomp (𝔸.LargeLocalisation R) (𝔸.null R).trW (φ.f ≫ τ.f ≫ ψ.f) 0).1 (by simp [x, y, w, reassoc_of% z])
  have := iso hu
  have := erank_three (f := (𝔸.H R a j).map φ.f) (t := (𝔸.H R a j).map τ.f) (g := (𝔸.H R a j).map (ψ.f ≫ u))
    (by simpa only [Functor.map_comp, Category.assoc, zero_comp, Functor.map_zero] using congrArg (𝔸.H R a j).map e)
  simp only [← Functor.map_comp, ← hrank_largeLocalisation_map] at this
  simp only [Functor.map_comp, x, y, w, Category.assoc, IsIso.hom_inv_id_assoc, hrank_iso_comp] at this
  simpa only [← Category.assoc, hrank_comp_iso] using this

variable (y : Axes.Form 𝒜)

abbrev power (E : 𝔸.Large R) (n : ℕ) := E.times (y ^ n).cen (y ^ n).g

theorem exists_power_add (E : 𝔸.Large R) (n m : ℕ) : ∃ e : _ ≅ _, power y E (n + m) = (power y E n ≫ (𝔸.twist R _).map (power y E m)) ≫ e.hom := by
  unfold power; rw [pow_add]; exact exists_times_mul ..

def lasting (f : E ⟶ F) (j : ℤ) (i : ℕ) : ℝ≥0∞ := ⨅ n, hrank (f ≫ power y F n) (i • y.g) j

def stable (f : E ⟶ F) (j : ℤ) : ℝ≥0∞ := ⨆ i, lasting y f j i

theorem lasting_mono (f : E ⟶ F) (j) : Monotone (lasting y f j) := fun i k l => le_iInf fun m => by
  obtain ⟨n, rfl⟩ := exists_add_of_le l
  obtain ⟨e, h⟩ := exists_power_add y F n m
  refine iInf_le_of_le (n + m) ?_
  rw [h, ← Category.assoc, hrank_comp_iso, comp_times_assoc, ← Functor.map_comp, add_smul]
  exact (hrank_comp_le_right ..).trans (hrank_twist ..).le

theorem stable_add {f : E ⟶ F} {g : F ⟶ K} (t : IsTri f g) (j) : stable y (𝟙 F) j = stable y f j + stable y g j := by
  refine le_antisymm (iSup_le fun i => ?_) ?_
  · refine le_trans ?_ (add_le_add le_rfl (le_iSup (lasting y g j) i))
    refine (le_iInf fun n => le_trans ?_ (add_le_add (le_iSup (lasting y f j) (i + n)) le_rfl)).trans ENNReal.add_iInf.ge
    refine (le_iInf fun m => iInf_le_of_le (n + m) ?_).trans ENNReal.iInf_add.ge
    obtain ⟨e, h⟩ := exists_power_add y F n m
    rw [Category.id_comp, h, hrank_comp_iso]
    refine (hrank_comp_le_add (t.map (𝔸.twist R _)) ..).trans ?_
    rw [← comp_times, ← Functor.map_comp, hrank_twist, add_comm, add_smul]; rfl
  · refine (ENNReal.iSup_add_iSup_of_monotone (lasting_mono ..) (lasting_mono ..)).trans_le (iSup_mono fun i => le_iInf fun n => ?_)
    refine (add_le_add (iInf_le _ n) (iInf_le _ n)).trans ?_
    rw [Category.id_comp, comp_times g]
    exact hrank_three (by rw [← comp_times, reassoc_of% t.zero, zero_comp]) ..

theorem stable_shift (f : E ⟶ F) (j) : stable y (f⟦(1 : ℤ)⟧') j = stable y f (j + 1) := iSup_congr fun i => iInf_congr fun n => by
  rw [power, times_shift, ← Category.assoc, ← Functor.map_comp]
  exact (hrank_comp_iso _ (((𝔸.twist R _).commShiftIso (1 : ℤ)).app F).inv ..).trans (hrank_shift ..)

def away (f : E ⟶ F) : ℝ := ∑' j : ℤ, (-1) ^ j * (stable y f j).toReal

theorem abs_away_le {f : E ⟶ F} {c : ℝ} (pos : 0 ≤ c) (h : ∑' j, stable y f j ≤ .ofReal c) : |away y f| ≤ c := by
  have ne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  refine le_trans ?_ (ENNReal.toReal_le_of_le_ofReal pos h)
  rw [ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top ne)]
  exact tsum_of_norm_bounded (E := ℝ) (ENNReal.summable_toReal ne).hasSum (by simp)

theorem away_tri {f : E ⟶ F} {g : F ⟶ K} (t : IsTri f g) (h : ∑' j, stable y (𝟙 F) j ≠ ∞) : away y (𝟙 F) = away y f + away y g := by
  simp only [stable_add y t, ENNReal.tsum_add, ENNReal.add_ne_top] at h
  have sum {u : ℤ → ℝ≥0∞} (h : ∑' j, u j ≠ ∞) : Summable fun j => (-1) ^ j * (u j).toReal := (ENNReal.summable_toReal h).of_norm_bounded (by simp)
  refine (tsum_congr fun j => ?_).trans ((sum h.1).tsum_add (sum h.2))
  rw [stable_add y t, ENNReal.toReal_add (ENNReal.ne_top_of_tsum_ne_top h.1 j) (ENNReal.ne_top_of_tsum_ne_top h.2 j), mul_add]

theorem away_ext (t : IsExt E F K) (a : ∑' j, stable y (𝟙 E) j ≠ ∞) (b : ∑' j, stable y (𝟙 F) j ≠ ∞) (c : ∑' j, stable y (𝟙 K) j ≠ ∞) :
    away y (𝟙 F) = away y (𝟙 E) + away y (𝟙 K) := by
  have sh {E F : 𝔸.Large R} (f : E ⟶ F) : away y (f⟦(1 : ℤ)⟧') = -away y f := by
    rw [away, away, ← tsum_neg, ← (Equiv.addRight (1 : ℤ)).tsum_eq fun j => -((-1) ^ j * (stable y f j).toReal)]
    simp [stable_shift, zpow_add_one₀]
  obtain ⟨f, g, w, d⟩ := t
  have d' := Pretriangulated.rot_of_distTriang _ d
  have p := away_tri y ⟨w, d⟩ b
  have q := away_tri y (f := g) (g := w) (isTri_of_mem d') c
  have s := away_tri y (f := w) (g := -f⟦(1 : ℤ)⟧') (isTri_of_mem (Pretriangulated.rot_of_distTriang _ d')) (by
    rw [← CategoryTheory.Functor.map_id]; simp only [stable_shift]; exact ((Equiv.addRight (1 : ℤ)).tsum_eq _).trans_ne a)
  rw [← CategoryTheory.Functor.map_id, sh, show away y (-f⟦(1 : ℤ)⟧') = away y (f⟦(1 : ℤ)⟧') by
    simp only [away, stable, lasting, Preadditive.neg_comp, hrank_neg], sh] at s
  linarith

theorem tsum_stable_le {c : ℝ≥0∞} (h : ∀ i : ℕ, ∑' j, E.hl (i • y.g) j ≤ c) : ∑' j, stable y (𝟙 E) j ≤ c := ENNReal.summable.tsum_le_of_sum_le fun _ =>
  (ENNReal.finsetSum_iSup_of_monotone (lasting_mono y _)).trans_le <| iSup_le fun i =>
    (Finset.sum_le_sum fun j _ => show lasting y (𝟙 E) j i ≤ E.hl (i • y.g) j from iInf_le_of_le 0 (hrank_le_src ..)).trans ((ENNReal.sum_le_tsum _).trans (h i))

theorem away_of_nil (h : Nil y E) : away y (𝟙 E) = 0 := by
  obtain ⟨n, h : _ = _⟩ := nil_iff.1 h
  have (j : ℤ) (i : ℕ) : lasting y (𝟙 E) j i = 0 := nonpos_iff_eq_zero.1 (iInf_le_of_le n (by rw [power, h, hrank_zero]))
  simp [away, stable, this]

theorem away_of_iso (fin : isFin _ E) (h : IsIso (E.times y.cen y.g)) : away y (𝟙 E) = E.chi 0 := by
  have one : IsIso (power y E 1) := by unfold power; rwa [pow_one]
  have iso (n) : IsIso (power y E (n + 1)) := by
    induction n with
    | zero => exact one
    | succ n ih => obtain ⟨e, h⟩ := exists_power_add y E (n + 1) 1; rw [h]; infer_instance
  have row (i : ℕ) (j) : E.hl (i • y.g) j = E.hl 0 j := by
    obtain _ | i := i
    · rw [zero_smul]
    · rw [cohomologyLength_congr₂ (asIso (power y E (i + 1))) 0, cohomologyLength_twist₂, zero_add]; rfl
  have (j : ℤ) (i : ℕ) : lasting y (𝟙 E) j i = E.hl 0 j := row i j ▸ le_antisymm (iInf_le_of_le 0 (hrank_le_src ..)) (le_iInf fun n => by
    obtain ⟨e, h⟩ := exists_power_add y E n 1
    rw [hl, ← hrank_comp_iso (𝟙 E) (power y E (n + 1)), h, Category.assoc, ← Category.assoc]
    exact hrank_comp_le_left ..)
  simp only [away, stable, this, ciSup_const]
  obtain ⟨N, z⟩ := exists_degrees fin 0
  exact tsum_eq_finsum ((Set.finite_Icc (-N : ℤ) N).subset fun j h => abs_le.1 (not_lt.1 fun l => h (by simp [z j l])))

variable [NeZero r] [Module ℝ G] {P : Type} (K : Cox 𝔸 P) {n₀ : ℕ} (reg : RegularFrom 𝔸 n₀) (R) [Algebra ℚ R]

theorem _root_.FormsAsCovers.Summit.Near.hasParts (Z : P → ℝ) : HasParts (K.sheaves reg R) Z fun M => (IsomorphismClass.out M).obj.chi 0 := by
  have cost := (K.sheaves reg R).cost_cut_constant_pos le_rfl
  refine ⟨1 + |-1| * (K.sheaves reg R).cost 1, fun h e le => ?_⟩
  obtain ⟨g, p, rfl⟩ := K.of_eff e
  replace le (X : IsomorphismClass 𝔸 R) (on : (K.sheaves reg R).LiesOn Z X) : ∑' j, stable (K.form g) (𝟙 X.out.obj) j ≤ .ofReal ((K.sheaves reg R).cost 1 * X.mass) :=
    tsum_stable_le _ fun i => tsum_le_finiteSupportSum.trans <| (ENNReal.ofReal_toReal (esum_cohomologyLength_lt_top X.out.property _).ne).ge.trans <| ENNReal.ofReal_le_ofReal <| by
      refine le_trans ?_ (mass_isoClass.ge.trans (le i X on))
      have := row_le_norm (M := (tw (i • g)).obj X.out) r.zero_le
      rw [row_tw, zero_smul, zero_add] at this
      rwa [map_nsmul, deg_ord]
  have ne {X} on := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le X on)
  have test : (K.sheaves reg R).IsTest ((K.sheaves reg R).LiesOn Z) ((K.sheaves reg R).cost 1) fun X => away (K.form g) (𝟙 (IsomorphismClass.out X).obj) :=
    ⟨fun _ _ _ t a b c => away_ext _ (FinPart.isExt_iff.1 t) (ne a) (ne b) (ne c), cost.le,
      fun on => abs_away_le _ (mul_nonneg cost.le (Sheaves.mass_nonneg ..)) (le _ on)⟩
  refine ⟨_, (K.isTest_chi reg _).add (test.smul (-1)), fun (X : IsomorphismClass 𝔸 R) _ on => ?_, fun (X : IsomorphismClass 𝔸 R) _ z => ?_⟩
  · change _ + -1 * away _ _ = _
    rw [away_of_nil _ ((K.liesOn_ord (C := const r n₀) p).1 (by rwa [isoClass_out])), mul_zero, add_zero]
  · replace z : ((ob (res (K.form (K.deg (K.ord g))) X.out)).twist _).mass = 0 := z
    rw [twist_isoClass, mass_isoClass, FinPart.isNorm.eq_zero, FinPart.isZero_iff, deg_ord] at z
    change _ + -1 * away _ _ = _
    rw [away_of_iso _ X.out.property ((tri_cone _).isIso_left.2 (Large.isZero_iff.2 fun a j => ?_))]
    · ring
    · simpa using (cohomologyLength_twist₂ ..).symm.trans (Large.isZero_iff.1 z (a + g) j)

end FormsAsCovers.Summit.Near.Fitting
