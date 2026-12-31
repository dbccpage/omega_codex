import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.GaugedSpaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.NearbyPolarisationRegularity

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Inner
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Finset Grand Transport.Frame GenericFibreTheory.Rational Hodge
open Ranks (koszulHomologyLength₃)
open scoped ENNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R V : Type} [Ring R] [AddCommGroup V] [Module R V] {φ : B →+* Module.End R V} {A C : Sub 𝒜 φ}

@[simps] def shift (A : Sub 𝒜 φ) (g : G) : Sub 𝒜 φ := ⟨fun D => A.row (D + g), fun _ _ _ m => A.stable (by simpa)⟩

variable [BigLength R]

theorem homol_null {M N : GrMod 𝒜 (ModuleCat.{0} R)} (f : M ⟶ N) (iso : ∀ a, IsIso ((toQuot R).map (f.app a))) (p b) : homol 𝔸 M p b = homol 𝔸 N p b := by
  replace iso a := (ObjectProperty.SerreClassLocalization.isIso_map_iff (toQuot R) (BigLength.null R) _).1 (iso a)
  let u p a := (f.app a).hom.compLeft (Idx r p)
  have ker p a : ParametrisedFamilies.gauge R (u p a).ker ⊥ = 0 := nonpos_iff_eq_zero.1 <| (gauge_le_idx _ (X := (u p a).ker) (X' := (f.app a).hom.ker) (Y' := ⊥) .proj (fun T _ z => congrFun z T)
    (fun v m => (funext m : v = 0) ▸ zero_mem _) fun _ => ((congrArg (ParametrisedFamilies.gauge R · ⊥) (ShortComplex.exact_kernel (f.app a)).moduleCat_range_eq_ker).symm.trans
      (erank_eq _).symm).trans_le ((imageLength_le_src _).trans_eq (iso a).1)).trans_eq (mul_zero _)
  have coker p a : ParametrisedFamilies.gauge R ⊤ (u p a).range = 0 := nonpos_iff_eq_zero.1 <| (gauge_le_idx _ (X' := ⊤) .proj (by simp)
    (fun _ m => by rw [LinearMap.range_compLeft]; exact fun T _ => m T) fun _ => ((congrArg (ParametrisedFamilies.gauge R ⊤ ·) (ShortComplex.exact_cokernel (f.app a)).moduleCat_range_eq_ker).trans
      ((erank_eq _).trans (QuaternionForms.Gauge.range_left ..)).symm).trans_le ((imageLength_le_tgt _).trans_eq (iso a).2)).trans_eq (mul_zero _)
  have comm p q a b : u q b ∘ₗ delta 𝔸 M p q a b = delta 𝔸 N p q a b ∘ₗ u p a := LinearMap.ext fun v => funext fun T => by
    simp only [u, LinearMap.comp_apply, LinearMap.compLeft_apply, Function.comp_apply, delta_apply, map_sum]
    exact sum_congr rfl fun S _ => congr($(f.comm a b _) (v S))
  have x : ParametrisedFamilies.gauge R (bounds 𝔸 N p b) ((bounds 𝔸 M p b).map (u p b)) = 0 := by
    rw [bounds, bounds, ← LinearMap.range_comp, comm, LinearMap.range_comp, LinearMap.range_eq_map]; exact nonpos_iff_eq_zero.1 (((ParametrisedFamilies.gauge R).map_le ..).trans_eq (coker ..))
  have y : ParametrisedFamilies.gauge R ((cycles 𝔸 N p b).comap (u p b)) (cycles 𝔸 M p b) = 0 := by
    rw [cycles, ← LinearMap.ker_comp, ← comm, LinearMap.ker_comp]; exact nonpos_iff_eq_zero.1 (((ParametrisedFamilies.gauge R).comap_le _ _ ⊥).trans_eq (ker ..))
  refine le_antisymm ?_ ?_ <;> unfold homol
  · grw [(ParametrisedFamilies.gauge R).triangle _ (bounds 𝔸 M p b ⊔ (u p b).ker), QuaternionForms.Gauge.self_sup, ← QuaternionForms.Gauge.map_map, (ParametrisedFamilies.gauge R).anti_right (X := (u p b).ker) bot_le, ker,
      (ParametrisedFamilies.gauge R).triangle _ (bounds 𝔸 N p b) (.map ..), x, add_zero, add_zero]
    exact (ParametrisedFamilies.gauge R).mono_left (Submodule.map_le_iff_le_comap.2 fun v z => congr($(comm ..) v).symm.trans ((congrArg (u ..) z).trans (map_zero _)))
  grw [(ParametrisedFamilies.gauge R).triangle _ (((cycles 𝔸 N p b).comap (u p b)).map (u p b)), QuaternionForms.Gauge.map_left, Submodule.map_comap_eq, QuaternionForms.Gauge.inf_self,
    (ParametrisedFamilies.gauge R).mono_left (Y := (u p b).range) le_top, coker, (ParametrisedFamilies.gauge R).triangle (.comap ..) (cycles 𝔸 M p b), y, zero_add, zero_add]
  exact (ParametrisedFamilies.gauge R).anti_right (by rintro _ ⟨v, rfl⟩; exact ⟨_, congr($(comm ..) v).symm⟩)

theorem exists_operator {a b} {u : V →ₗ[R] V} (top : A.row a ≤ (A.row b).comap u) (bot : C.row a ≤ (C.row b).comap u) (ℓ : QuaternionForms.Gauge R) :
    ∃ f : (A.mod C).obj a →ₗ[R] (A.mod C).obj b, (∀ ξ ξ', u ξ.1 = ξ'.1 → f (Sub.cls a ξ) = Sub.cls b ξ') ∧ ℓ f.range ⊥ = ℓ ((A.row a).map u) (C.row b) := by
  refine ⟨Submodule.mapQ _ _ (u.restrict top) fun _ i => bot i, fun ξ _ e => congrArg (Sub.cls (C := C) b) (a₁ := ⟨_, top ξ.2⟩) (Subtype.ext e), ?_⟩
  rw [ℓ.range_left, ℓ.map_left, ← ℓ.top_comap_subtype (A.row a)]
  exact (ℓ.comap_eq (Sub.cls_surjective (A := A) (C := C) a) ..).symm.trans (congrArg (ℓ ⊤ ·) (Submodule.ext fun ξ => Sub.cls_eq_zero (A := A) (C := C) (ξ := ⟨_, top ξ.2⟩)))

variable [Gauged R]

theorem homology_subquotient_eq_mod (h : A.IsFinite) (p b) : homol 𝔸 ((rowModuleFunctor R 𝒜).obj (A.sp C)) p b = homol 𝔸 (A.mod C) p b := by
  rw [h.sp_eq]
  exact (homol_null (M := A.mod C) (N := ((A.mod C).map (toQuot R)).map (points R))
    ⟨fun _ => (toPoints R).app _, fun _ _ _ => (toPoints R).naturality _⟩ (fun a => inferInstanceAs (IsIso ((toQuot R).map ((toPoints R).app _)))) p b).symm

theorem nonempty_shift (h : A.IsFinite) (C : Sub 𝒜 φ) (g) : Nonempty ((shift A g).sp (shift C g) ≅ (A.sp C).twist g) := by
  have k : (shift A g).IsFinite := fun _ => h _
  rw [h.sp_eq, k.sp_eq]
  refine ⟨Rate.Fast.toSpaces.mapIso (X := ⟨_, k.hasRows _⟩) (Y := ⟨(A.mod C).twist g, fun _ => h.hasRows C _⟩) (ObjectProperty.isoMk _
    (Axes.Hom.isoMk' (fun _ => .refl _) fun a b x m => ModuleCat.hom_ext (LinearMap.ext ((Sub.cls_surjective (A := shift A g) (C := shift C g) a).forall.2 fun ξ => ?_))))⟩
  exact (Sub.act_cls (C := shift C g) m ξ).trans (Sub.act_cls (A := A) (C := C) (b := b + g) (by simpa) ξ).symm

local notation "ℓ" => Gauged.gauge (R := R)

open Rate.Fast in
theorem exists_comp {A₁} (h : A.IsFinite) (l : A₁ ≤ A) (C) : ∃ f : A₁.sp C ⟶ A.sp C, ∀ ⦃C₁⦄, C ≤ C₁ → ∃ u : A.sp C ⟶ A.sp C₁, ∀ D,
    rank (u.app D) = (ℓ (A.row D) (C₁.row D)).toReal ∧ rank (f.app D ≫ u.app D) = (ℓ (A₁.row D) (C₁.row D)).toReal := by
  have e {A₁ C₁} (l : A₁ ≤ A) (k : C ≤ C₁) D := (rank_toSpaces ((h.mono l).hasRows C) (h.hasRows C₁) (Sub.incl l k) D).trans
    (congrArg ENNReal.toReal ((Sub.erank_eq _).trans (Sub.len_range ..)))
  simp only [Submodule.map_id] at e
  rw [h.sp_eq, (h.mono l).sp_eq]
  refine ⟨toSpaces.map ⟨Sub.incl l le_rfl⟩, fun C₁ k => ?_⟩
  rw [h.sp_eq]
  exact ⟨toSpaces.map ⟨Sub.incl le_rfl k⟩, fun D => ⟨e le_rfl k D, .trans congr(rank (($((toSpaces.map_comp ..).symm.trans
    (congrArg toSpaces.map (ObjectProperty.hom_ext _ (Sub.hom_ext fun _ _ => by exact rfl))))).app D)) (e l k D)⟩⟩

theorem exists_sum {A₁ C₁} (h : A.IsFinite) (l : A₁ ≤ A) (k : C ≤ C₁) : ∃ w : A.sp C ⟶ A.sp C₁ ⊞ A.sp (A₁ ⊔ C), ∀ D,
    isoError (w.app D) ≤ (ℓ (A₁.row D) (C.row D)).toReal + (ℓ (A.row D) (C₁.row D)).toReal - 2 * (ℓ (A₁.row D) (C₁.row D)).toReal := by
  obtain ⟨f, e⟩ := exists_comp h l C
  obtain ⟨⟨u, x⟩, π, y⟩ := And.intro (e k) (e (le_sup_right (a := A₁)))
  refine ⟨biprod.lift u π, fun D => ?_⟩
  have a := congrArg ENNReal.toReal ((ℓ).sup_left (A₁.row D) (A.row D) (C.row D))
  rw [sup_of_le_right (l D), ENNReal.toReal_add ((h.mono l).ne_top _) (h.ne_top _), ← Sub.row_sup] at a
  have := preservesBinaryBiproducts_of_preservesBiproducts (GrMod.eval 𝒜 (Spaces R) D)
  have b (I J : GrMod 𝒜 (Spaces R)) : len ((I ⊞ J).obj D) = len (I.obj D) + len (J.obj D) := (len_congr ((GrMod.eval 𝒜 _ D).mapBiprod I J)).trans (len_biprod ..)
  have c := rank_frobenius (f.app D) ((biprod.lift u π).app D) ((biprod.snd : _ ⊞ A.sp _ ⟶ _).app D)
  have d := rank_comp_le_left (f.app D ≫ (biprod.lift u π).app D) ((biprod.fst : _ ⊞ A.sp _ ⟶ _).app D)
  have app {X Y Z : GrMod 𝒜 (Spaces R)} (f : X ⟶ Y) (g : Y ⟶ Z) : f.app D ≫ g.app D = (f ≫ g).app D := rfl
  rw [app _ biprod.snd, biprod.lift_snd, (y D).1, (y D).2, (ℓ).eq_zero (X := A₁.row D) (Y := (A₁ ⊔ C).row D) le_sup_left, ENNReal.toReal_zero] at c
  rw [Category.assoc, app _ biprod.fst, biprod.lift_fst, (x D).2] at d
  simp only [isoError_eq, b, h.len_sp_obj_eq_toReal]; linarith

end FormsAsCovers.Summit.Robustness.Inner
