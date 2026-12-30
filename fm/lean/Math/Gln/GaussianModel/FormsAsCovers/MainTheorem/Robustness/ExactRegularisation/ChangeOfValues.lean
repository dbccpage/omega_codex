import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.ThickComplexApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.SiteRegrouping

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology Tests.Filtration Robustness.Ranks GenericFibreTheory.Rational
open Language.Thick (coh)
open Transport.Frame (irreg rowModuleFunctor rowsOf)
open FormsAsCovers.Rate.Fast (HasRows toSpaces len_toSpaces rank_toSpaces)
open FormsAsCovers.Shear (tw)
open RegularPairs (change nonempty_change hasRows_map hasRows_rowModule)

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {R' : Type} [Ring R'] [BigLength R']
  (T : ModuleCat.{0} R ⥤ ModuleCat.{0} R') [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] (keeps : ∀ V, elen (T.obj V) = elen V)

include keeps in
open Tests.Limit in
theorem map_zero_change {K L : GradedComplex 𝒜 R} {f : K ⟶ L} (sat : ∀ a, 𝔸.Saturated L a) (z : (𝔸.Q R).map f = 0) : (𝔸.Q R').map (((GrMod.mapCoefficientsFunctor 𝒜 T).mapHomologicalComplex _).map f) = 0 := by
  obtain ⟨⟨M⟩, s, weak, e⟩ := (MorphismProperty.map_eq_iff_postcomp (𝔸.LargeLocalisation R) (𝔸.null R).trW ((HomotopyCategory.quotient ..).map f) 0).1 (z.trans (Functor.map_zero ..).symm)
  obtain ⟨s, rfl⟩ := (HomotopyCategory.quotient ..).map_surjective (Y := M) s
  obtain ⟨N, u, _, sat'⟩ : ∃ (N : _) (u : M ⟶ N), IsIso ((𝔸.Q R).map u) ∧ ∀ a, 𝔸.Saturated N a := by
    obtain ⟨⟨N⟩, u, loc, iso⟩ := exists_isLocal (R := fun _ : Unit => R) 𝔸 ((HomotopyCategory.quotient ..).obj (piComplex fun _ => M))
    obtain ⟨u, rfl⟩ := (HomotopyCategory.quotient ..).map_surjective (Y := N) u
    exact ⟨_, (mapFamCochainComplex (ev _ ())).map u, iso (), loc _⟩
  have : IsIso ((𝔸.Q R).map s) := Localization.inverts (𝔸.LargeLocalisation R) (𝔸.null R).trW _ weak
  have : IsIso ((𝔸.Q R).map (s ≫ u)) := by rw [Functor.map_comp]; infer_instance
  have : IsIso ((𝔸.Q R').map (((GrMod.mapCoefficientsFunctor 𝒜 T).mapHomologicalComplex _).map (s ≫ u))) := (isIso_Q_iff _).2 fun j => by
    let g := HomologicalComplex.homologyMap (s ≫ u) j
    have null a : (BigLength.null R).isoModSerre (g.app a) := (ObjectProperty.SerreClassLocalization.isIso_map_iff (toQuot R) _ _).1 <|
      (NatIso.isIso_map_iff (Functor.isoWhiskerRight (Serre.homologyIso (GrMod.eval 𝒜 _ a) j) (toQuot R)) (s ≫ u)).1 (by
        have := sat a j; have := sat' a j
        exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff ((toQuot R).mapArrow.mapIso (Arrow.isoMk' _ _ (asIso ((𝔸.toH R a j).app L)) (asIso ((𝔸.toH R a j).app N))
          ((𝔸.toH R a j).naturality (s ≫ u)).symm))).2 ((NatIso.isIso_map_iff (Rate.Roof.rowIso 𝔸 R a j) (s ≫ u)).2 ((Rate.Roof.Row 𝔸 R a j).map_isIso ((𝔸.Q R).map (s ≫ u)))))
    exact ((𝔸.negligible R').isoModSerre.arrow_mk_iso_iff (Arrow.isoOfNatIso (Serre.homologyIso (GrMod.mapCoefficientsFunctor 𝒜 T) j) (.mk (s ≫ u)))).2
      ⟨negligible_of_null fun a => (objectLength_congr (PreservesKernel.iso (GrMod.eval _ _ a) _ ≪≫ (PreservesKernel.iso T (g.app a)).symm)).trans ((keeps _).trans (null a).1),
        negligible_of_null fun a => (objectLength_congr (PreservesCokernel.iso (GrMod.eval _ _ a) _ ≪≫ (PreservesCokernel.iso T (g.app a)).symm)).trans ((keeps _).trans (null a).2)⟩
  refine zero_of_comp_mono ((𝔸.Q R').map (((GrMod.mapCoefficientsFunctor 𝒜 T).mapHomologicalComplex _).map (s ≫ u))) ?_
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact (((GrMod.mapCoefficientsFunctor 𝒜 T).mapHomotopyCategory _ ⋙ 𝔸.LargeLocalisation R').congr_map (show (HomotopyCategory.quotient ..).map (f ≫ s ≫ u) = 0 by simp [reassoc_of% e])).trans (Functor.map_zero ..)

open Tests.Limit in
theorem exists_change (E : 𝔸.Mod R) : ∃ E' : 𝔸.Mod R', (∀ y : Axes.Form 𝒜, Shear.sec y.cen y.g E = 0 → Shear.sec y.cen y.g E' = 0) ∧
    ∀ j, Nonempty (coh j E' ≅ change T keeps (coh j E)) := by
  obtain ⟨K, ⟨i⟩, -⟩ := Rate.Fast.exists_models E
  obtain ⟨⟨L⟩, u, loc, iso⟩ := exists_isLocal (R := fun _ : Unit => R) 𝔸 ((HomotopyCategory.quotient ..).obj (piComplex fun _ => K))
  obtain ⟨u, rfl⟩ := (HomotopyCategory.quotient ..).map_surjective (Y := L) u
  have : IsIso ((𝔸.Q R).map ((mapFamCochainComplex (ev _ ())).map u)) := iso ()
  obtain ⟨K, m, sat⟩ : ∃ K, Rate.Fast.Models 𝔸 K E ∧ ∀ a, 𝔸.Saturated (((GrMod.mapCoefficientsFunctor 𝒜 T).mapHomologicalComplex _).obj K) a :=
    ⟨_, ⟨⟨i ≪≫ asIso ((𝔸.Q R).map ((mapFamCochainComplex (ev _ ())).map u))⟩, loc _⟩, loc (ev _ () ⋙ T)⟩
  have e j : (((GrMod.mapCoefficientsFunctor 𝒜 T).mapHomologicalComplex _).obj K).homology j ≅ (K.homology j).map T := (K.sc j).mapHomologyIso (GrMod.mapCoefficientsFunctor 𝒜 T)
  have hl {R : Type} [Ring R] [BigLength R] {K : GradedComplex 𝒜 R} (s : ∀ a, 𝔸.Saturated K a) (a j) : ((𝔸.Q R).obj K).hl a j = elen ((K.homology j).obj a) :=
    ((Diagonal.PartialClassEmbedding.shows_of s).hl a j).trans (objectLength_congr ((Serre.homologyIso (GrMod.eval 𝒜 _ a) j).app K))
  have same a := funext fun j => (hl sat a j).trans ((objectLength_congr ((GrMod.eval _ _ a).mapIso (e j))).trans ((keeps _).trans ((Large.cohomologyLength_congr₂ m.1.some a j).trans (hl m.2 a j)).symm))
  let E' : 𝔸.Mod R' := ⟨_, Grand.GradedComplexes.isFin_of_homologyLength_lt_top fun _ _ => same _ ▸ Large.esum_cohomologyLength_lt_top E.2 _⟩
  refine ⟨E', fun y z => (sec_iff y (X := E') (.refl _)).2 (map_zero_change T keeps (fun _ => saturated_twist.2 (m.2 _)) ((sec_iff y m.1.some).1 z)), fun j => ?_⟩
  obtain ⟨⟨f, ⟨x⟩⟩, _, ⟨y⟩⟩ := And.intro (m.rows j) (Rate.Fast.Models.rows (X := E') ⟨⟨.refl _⟩, sat⟩ j)
  exact ⟨y ≪≫ toSpaces.mapIso (Y := ⟨_, hasRows_map T keeps f⟩) (ObjectProperty.isoMk _ (e j)) ≪≫ (nonempty_change T keeps x.symm).some⟩
end

variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r} [GaussianFoundations.Laurent.OpField K]

theorem Sites.Keeps.exists_twist {ι : Type} [Fintype ι] {𝒮 : Sites 𝒜} {M N : ι → GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {T : Rel M} (k : 𝒮.Keeps T) {g}
    (h : ∀ i, ∃ f : (M i).twist g ⟶ N i, ∀ a, off QuaternionForms.Rk (f.app a).hom = 0) : ∃ U : Rel N, 𝒮.Keeps U ∧ (∀ i a, projectionDefect QuaternionForms.Rk i (U a) ≤ projectionDefect QuaternionForms.Rk i (T (a + g))) ∧
      ∀ c a b σ q, ratio U c a b σ q ≤ ratio T (c + g) (a + g) (b + g) σ q := by
  obtain ⟨U, p, q⟩ := (Across.null h).1 (T <| · + g)
  simp only [Pi.zero_apply, add_zero, ratio_twist] at p q
  exact ⟨_, 𝒮.keeps_closure (T := U) fun a c => by simpa [show defect T _ _ c = 0 from mapsToDefect_eq_zero _ (k (a + g) c)] using q a a a 1 c,
    fun i a => (isoDefect_closure_le (R := Kᵐᵒᵖ) ..).trans (p i a), fun _ _ _ _ _ => (ratio_closure U).trans_le (q ..)⟩

theorem chi_early [Module ℝ G] {A : FormsAsCovers.Language.Rich 𝔸} {h : G} {u : Polynomial ℝ} {o n : ℕ} (nef : h ∈ A.nef) (deg : u.natDegree < r + 1)
    (inv : (.X - .C 1) ^ (r + 1) ∣ u * .X ^ (o * (n + 1)) - 1) (E : 𝔸.Mod Kᵐᵒᵖ) (a) :
    E.obj.chi (a + -(o • h)) = ∑ j ∈ range (r + 1), u.coeff j * E.obj.chi (a + (j * (1 / (n + 1)) : ℝ) • h) := by
  obtain ⟨v, e⟩ := inv
  have k := (congrArg (Frame.op ((1 / (n + 1) : ℝ) • h) v) (Frame.op_chi (A.nef.smul_mem (Nat.one_div_pos_of_nat (n := n)).le nef) E)).trans (map_zero _)
  rw [← mul_apply_eq_comp, ← map_mul, mul_comm, ← e, map_sub, _root_.sub_apply, sub_eq_zero, map_one, u.as_sum_range' _ deg, sum_mul, map_sum, _root_.sum_apply] at k
  refine (congrFun k _).symm.trans ((Finset.sum_apply ..).trans (sum_congr rfl fun j _ => ?_))
  rw [← Polynomial.smul_X_eq_monomial, smul_mul_assoc, map_smul, ← pow_add]
  refine congrArg (u.coeff j * ·) ((Frame.op_pow ..).trans (congrArg _ ?_))
  match_scalars <;> field_simp; ring

structure Renames (E F : 𝔸.Mod Kᵐᵒᵖ) (N : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)) : Prop where
  chi : F.obj.chi = E.obj.chi
  irreg : irreg F = irreg E
  size (h : G) : size h F = size h E
  loss (h g : G) (s : B) : loss h g s F = loss h g s E
  kill (y : Axes.Form 𝒜) : Shear.sec y.cen y.g E = 0 → Shear.sec y.cen y.g F = 0
  rows : ∃ f : N ⟶ rowsOf F, ∀ a, off QuaternionForms.Rk (f.app a).hom = 0

theorem exists_renames {E : 𝔸.Mod Kᵐᵒᵖ} {γ N} (i : N ≅ (again γ).obj (rowsOf E)) : ∃ F, Renames E F N := by
  let T := ModuleCat.restrictScalars.{0} (MulSemiringAction.toRingHom _ K γ⁻¹).op
  have : T.IsEquivalence := ModuleCat.restrictScalars_isEquivalence_of_ringEquiv (RingEquiv.op (MulSemiringAction.toRingEquiv _ K γ⁻¹))
  have keeps V : elen (T.obj V) = elen V := Rk_again γ (V := T.obj V) (W := V) (.refl _)
  obtain ⟨F, kill, e⟩ := exists_change T keeps E
  have lens j a : len ((coh j F).obj a) = len ((coh j E).obj a) := (RegularPairs.len_iso (e j).some a).trans ((len_toSpaces ..).trans
    ((congrArg ENNReal.toReal ((keeps _).trans (Frame.length_gradedPoints_obj (coh j E) a))).trans (ENNReal.toReal_ofReal (RamanujanBound.len_nonneg _))))
  have ranks j a b s : RamanujanBound.rank ((coh j F).act a b s) = RamanujanBound.rank ((coh j E).act a b s) := (RegularPairs.rank_iso (e j).some a b s).trans ((RegularPairs.rank_act_eq_toReal_erank ..).trans
    ((congrArg ENNReal.toReal ((RegularPairs.erank_map T keeps _).trans (Frame.erank_gradedPoints_act (coh j E) a b s))).trans (ENNReal.toReal_ofReal (rank_nonneg _))))
  have row a : Tests.Mods.row F a = Tests.Mods.row E a := (hasSum_row ..).unique ((hasSum_row ..).congr_fun (lens · a))
  obtain ⟨f, z⟩ := exists_points (e 0).some
  refine ⟨F, funext fun a => by simp only [Large.chi, ← Language.Thick.len_coh, lens], funext fun a => by simp only [irreg, row, lens], fun _ => by simp only [size_eq_sum, row],
    fun _ _ _ => by simp only [loss_eq_sum, ← (hasSum_lossAt ..).tsum_eq, isoError_eq, lens, ranks], kill, i.hom ≫ f, fun a => ?_⟩
  have : IsIso ((toQuot _).map (f.app a)) := (ObjectProperty.SerreClassLocalization.isIso_map_iff (toQuot _) (BigLength.null _) _).2 (add_eq_zero.1 ((off_eq _).symm.trans (z a)))
  exact off_null (i := (congrArg IsIso ((toQuot _).map_comp ((GrMod.eval _ _ a).map i.hom) (f.app a))).mpr inferInstance)

end FormsAsCovers.Summit.Robustness.Exact
