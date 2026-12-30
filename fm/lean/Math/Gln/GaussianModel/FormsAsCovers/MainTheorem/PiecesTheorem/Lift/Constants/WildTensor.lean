import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.WildTensorComplex
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.RowModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.AmpleDegreeAxes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Matrices.SylvesterFunction

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand GenericFibreTheory.Rational Matrix
open Grand.Lift (Carrier moduleProduct vec vec_mem moduleProduct_le_iff)
open Language.Thick (coh)
open FormsAsCovers.Summit.Near.Second (WildTensorProduct onMod wildTensorOnComplex)
open FormsAsCovers.Summit.Near.Copy (mat mat_apply)
open FormsAsCovers.Summit.Far.Lift (IsSylvester)
open Transport.Frame (points toPoints)

section

variable {σ : Type} {C C' : Type*} [Category C] [Category C'] (F : C ⥤ C')

variable (σ) in
abbrev onOps : Ops σ C ⥤ Ops σ C' where
  obj X := ⟨F.obj X.obj, fun s => F.map (X.e s)⟩
  map f := ⟨F.map f.f, fun s => by simp only [← F.map_comp, f.comm]⟩

variable [Abelian C] [Abelian C']

instance [F.Additive] : (onOps σ F).Additive := ⟨Ops.hom_ext F.map_add⟩

instance [PreservesFiniteColimits F] : PreservesFiniteColimits (onOps σ F) := ⟨fun J _ _ =>
  have : PreservesColimitsOfShape J (onOps σ F ⋙ Ops.forget σ C') := inferInstanceAs (PreservesColimitsOfShape J (Ops.forget σ C ⋙ F))
  preservesColimitsOfShape_of_reflects_of_preserves _ (Ops.forget σ C')⟩

end

variable {σ K R ι : Type} [OpField K] [Ring R] [BigLength R] (V : Carrier K R)

variable (R) in
abbrev FiniteLengthCat := (BigLength.finite R).FullSubcategory

variable (R) in
abbrev blur : FiniteLengthCat R ⥤ Spaces R := (isFinite R).lift ((BigLength.finite R).ι ⋙ toQuot R) fun X => serreQuotientLength_obj.trans_ne X.2.ne

instance : (blur R).Additive := ⟨ObjectProperty.hom_ext _ (toQuot R).map_add⟩

instance : PreservesFiniteColimits (blur R) :=
  have : PreservesFiniteColimits (blur R ⋙ (isFinite R).ι) := comp_preservesFiniteColimits (BigLength.finite R).ι (toQuot R)
  preservesFiniteColimits_of_reflects_of_preserves _ (isFinite R).ι

theorem rank_blur {X Y : FiniteLengthCat R} (f : X ⟶ Y) : RamanujanBound.rank ((blur R).map f) = (moduleLength R f.hom.hom.range).toReal := by
  have e : isoError ((blur R).map f) = _ := isoError_toQuot f.hom _ _
  have key {a b c : ENNReal} (e : a + b = c) (l : c < ⊤) : a.toReal + b.toReal = c.toReal := by
    subst e; exact (ENNReal.toReal_add (ENNReal.add_ne_top.1 l.ne).1 (ENNReal.add_ne_top.1 l.ne).2).symm
  have a : _ = len ((blur R).obj X) := key (Transport.Frame.elen_kernel_add_erank f.hom) X.2
  have b : _ = len ((blur R).obj Y) := key (Transport.Frame.length_cokernel_add_erank f.hom) Y.2
  rw [isoError_eq] at e
  rw [show moduleLength R f.hom.hom.range = erank f.hom by simp [Transport.Frame.erank_eq]]; linarith

theorem elen_tensor_obj (M : ModuleCat.{0} Kᵐᵒᵖ) : elen ((WildTensorProduct.functor V.φ).obj M) = moduleLength R V.V * elen M := WildTensorProduct.length_wildTensorProduct V

abbrev tensor : FiniteLengthCat Kᵐᵒᵖ ⥤ FiniteLengthCat R := (BigLength.finite R).lift ((BigLength.finite _).ι ⋙ WildTensorProduct.functor V.φ) fun X =>
  (elen_tensor_obj V X.obj).trans_lt (ENNReal.mul_lt_top V.fin.lt_top X.2)

instance : (tensor V).Additive := ⟨ObjectProperty.hom_ext _ (WildTensorProduct.functor V.φ).map_add⟩

instance : PreservesFiniteColimits (tensor V) :=
  have : PreservesFiniteColimits (tensor V ⋙ (BigLength.finite R).ι) := comp_preservesFiniteColimits (BigLength.finite _).ι (WildTensorProduct.functor V.φ)
  preservesFiniteColimits_of_reflects_of_preserves _ (BigLength.finite R).ι

abbrev onQuot := points Kᵐᵒᵖ ⋙ WildTensorProduct.functor V.φ ⋙ toQuot R

def onSpaces : Spaces Kᵐᵒᵖ ⥤ Spaces R := (isFinite R).lift ((isFinite _).ι ⋙ onQuot V) fun X =>
  (serreQuotientLength_obj.trans (elen_tensor_obj V _)).trans_ne (ENNReal.mul_ne_top V.fin ((Transport.Frame.length_points_obj X).trans_ne ENNReal.ofReal_ne_top))

instance : (onSpaces V).Additive := ⟨ObjectProperty.hom_ext _ (onQuot V).map_add⟩

def quotIso : WildTensorProduct.functor V.φ ⋙ toQuot R ≅ toQuot Kᵐᵒᵖ ⋙ onQuot V :=
  have _i (M : ModuleCat.{0} Kᵐᵒᵖ) : IsIso ((toQuot R).map ((WildTensorProduct.functor V.φ).map ((toPoints Kᵐᵒᵖ).app M))) := by
    obtain ⟨a, b⟩ : elen (kernel ((toPoints Kᵐᵒᵖ).app M)) = 0 ∧ elen (cokernel ((toPoints Kᵐᵒᵖ).app M)) = 0 := (Serre.isIso_q (BigLength.null _) _).1 inferInstance
    exact (Serre.isIso_q _ _).2 ⟨(objectLength_congr (PreservesKernel.iso (WildTensorProduct.functor V.φ) _).symm).trans (by rw [elen_tensor_obj, a, mul_zero]),
      (objectLength_congr (PreservesCokernel.iso (WildTensorProduct.functor V.φ) _).symm).trans (by rw [elen_tensor_obj, b, mul_zero])⟩
  NatIso.ofComponents (fun M => asIso ((toQuot R).map ((WildTensorProduct.functor V.φ).map ((toPoints Kᵐᵒᵖ).app M)))) fun f =>
    (Functor.whiskerRight (toPoints Kᵐᵒᵖ) (WildTensorProduct.functor V.φ ⋙ toQuot R)).naturality f

def spacesIso : tensor V ⋙ blur R ≅ blur Kᵐᵒᵖ ⋙ onSpaces V :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _ ((quotIso V).app M.obj)) fun f => ObjectProperty.hom_ext _ ((quotIso V).hom.naturality f.hom)

theorem isoError_onSpaces {X Y : Spaces Kᵐᵒᵖ} (f : X ⟶ Y) : isoError ((onSpaces V).map f) = (moduleLength R V.V).toReal * isoError f := by
  refine (isoError_toQuot ((WildTensorProduct.functor V.φ).map ((points _).map f.hom)) _ _).trans ?_
  have key {a b c : ENNReal} {x y : ℝ} (e : a + b = c) (p : b = .ofReal x) (q : c = .ofReal y) (u : 0 ≤ x) (v : 0 ≤ y) : a.toReal = y - x := by
    subst p q
    rw [← ENNReal.toReal_ofReal v, ← e, ENNReal.toReal_add (ENNReal.add_ne_top.1 (e.trans_ne ENNReal.ofReal_ne_top)).1 ENNReal.ofReal_ne_top]; simp [u]
  rw [← objectLength_congr (PreservesKernel.iso (WildTensorProduct.functor V.φ) _), ← objectLength_congr (PreservesCokernel.iso (WildTensorProduct.functor V.φ) _), elen_tensor_obj, elen_tensor_obj, ENNReal.toReal_mul, ENNReal.toReal_mul,
    key (Transport.Frame.elen_kernel_add_erank _) (Transport.Frame.erank_points f) (Transport.Frame.length_points_obj X) (rank_nonneg _) (len_nonneg _),
    key (Transport.Frame.length_cokernel_add_erank _) (Transport.Frame.erank_points f) (Transport.Frame.length_points_obj Y) (rank_nonneg _) (len_nonneg _), isoError_eq]
  ring

theorem len_onSpaces (X : Spaces Kᵐᵒᵖ) : len ((onSpaces V).obj X) = (moduleLength R V.V).toReal * len X := by
  have := isoError_onSpaces V (0 : X ⟶ X)
  rw [Functor.map_zero, isoError_eq, isoError_eq, RamanujanBound.rank_zero, RamanujanBound.rank_zero] at this; linarith

theorem rank_onSpaces {X Y : Spaces Kᵐᵒᵖ} (f : X ⟶ Y) : RamanujanBound.rank ((onSpaces V).map f) = (moduleLength R V.V).toReal * RamanujanBound.rank f := by
  have := isoError_onSpaces V f
  rw [isoError_eq, isoError_eq, len_onSpaces, len_onSpaces] at this; linarith

instance : PreservesFiniteColimits (onSpaces V) :=
  have := (onSpaces V).preservesHomology_of_map_exact fun T e => (exact_iff_len _).2 <| by
    dsimp; rw [rank_onSpaces, rank_onSpaces, len_onSpaces, (exact_iff_len _).1 e, mul_add]
  Functor.preservesFiniteColimits_of_preservesHomology _

section

variable [Algebra ℚ R] [Algebra ℚ K] (μ : Measure σ) [Fintype ι] [DecidableEq ι]

def Measure.via (X : Mod σ Kᵐᵒᵖ) : ℝ := μ.c R ((onOps σ (tensor V)).obj X) / (moduleLength R V.V).toReal

theorem isSylvester_div {M : Type*} [Category M] [Preadditive M] [HasCokernels M] {c : M → ℝ} (h : IsSylvester c) {x : ℝ} (p : 0 ≤ x) : IsSylvester (c · / x) :=
  ⟨fun f e => div_le_div_of_nonneg_right (h.mono f e) p, fun z => by simp [h.zero z], fun f g => by simpa only [add_div] using div_le_div_of_nonneg_right (h.comp f g) p⟩

theorem Measure.isSylvester_via : IsSylvester (μ.via V) := isSylvester_div ((μ.isSylvester R).comap (onOps σ (tensor V))) ENNReal.toReal_nonneg

theorem Measure.value_eq {ω : σ → Matrix ι ι K} {y : Matrix ι ι K} {X : Mod σ Kᵐᵒᵖ} (π : (ι → K) →ₗ[Kᵐᵒᵖ] X.obj.obj) (onto : Function.Surjective π)
    (comm : ∀ s v, π (ω s *ᵥ v) = Mod.op X s (π v)) (ker : ∀ v, π v = 0 ↔ ∃ w, y *ᵥ w = v) : μ.value ω V y / (moduleLength R V.V).toReal = μ.via V X := by
  let e (i : ι) := π (Pi.single i 1)
  have eq : WildTensorProduct.comb K e = π := LinearMap.pi_ext fun i c => by rw [WildTensorProduct.comb_single, ← map_smul, ← Pi.single_smul]; simp
  have act (x : Matrix ι ι K) (ξ v) : mat V.φ x (vec V.φ ξ v) = vec V.φ (x *ᵥ ξ) v := funext fun i => by simp [mat_apply, Grand.Lift.vec, mulVec, dotProduct]
  have all (v : ι → V.V) : v = ∑ i, vec V.φ (Pi.single i 1) (v i) := funext fun i => by
    rw [Finset.sum_apply, Fintype.sum_eq_single i fun j n => by simp [Grand.Lift.vec, n]]; simp [Grand.Lift.vec]
  refine congrArg (· / _) (corank_ker (μ.isSylvester R) (Mod.hom (.of (fun s => mat V.φ (ω s)) _) ((onOps σ (tensor V)).obj X) (WildTensorProduct.sum V.φ e) fun s v => ?_) ?_ ?_)
  · change WildTensorProduct.sum V.φ e (mat V.φ (ω s) v) = WildTensorProduct.map V.φ (Mod.op X s) (WildTensorProduct.sum V.φ e v)
    rw [all v]; simp only [map_sum, act, WildTensorProduct.sum_vec, eq, comm, WildTensorProduct.map_wildTmul]
  · exact fun x => WildTensorProduct.induction (p := (· ∈ (WildTensorProduct.sum V.φ e).range)) x (fun a => WildTensorProduct.wildTmul_mem_range_sum (eq ▸ onto a)) fun _ _ => add_mem
  refine (WildTensorProduct.ker_sum e).trans (le_antisymm (moduleProduct_le_iff.2 fun ξ m v => ?_) ?_)
  · obtain ⟨w, rfl⟩ := (ker ξ).1 (eq ▸ m); exact ⟨_, act y w v⟩
  rintro _ ⟨v, rfl⟩
  rw [all v, map_sum]
  exact sum_mem fun i _ => (act ..).symm ▸ vec_mem (show _ ∈ (WildTensorProduct.comb K e).ker from eq ▸ (ker _).2 ⟨_, rfl⟩) _

end

variable {G B S G' B' S' : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜'] {r r' : ℕ} {𝔸 : Axes 𝒜 r} {𝔸' : Axes 𝒜' r'}
  (f : AxesMap 𝔸' 𝔸) (g : G)

abbrev moved {C : Type*} [Category C] [Preadditive C] (M : GrMod 𝒜 C) : GrMod 𝒜' C := (M.twist g).restrict f.deg f.ring f.mem

theorem moved_act {C : Type*} [Category C] [Preadditive C] (M : GrMod 𝒜 C) {a b x} (m : x ∈ 𝒜' (b - a)) : (moved f g M).act a b x = M.act (f.deg a + g) (f.deg b + g) (f.ring x) :=
  GrMod.restrict_act _ _ f.mem _ m

abbrev movedHom {C : Type*} [Category C] [Preadditive C] {M N : GrMod 𝒜 C} (u : M ⟶ N) : moved f g M ⟶ moved f g N :=
  GrMod.homMk (fun a => u.app (f.deg a + g)) fun _ _ _ m => by rw [moved_act f g M m, moved_act f g N m]; exact u.comm ..

variable [Fact f.Affine]

theorem times_derive (y : Form 𝒜') (z : Form 𝒜) (deg : f.deg y.g = z.g) (ring : f.ring y.x = z.x) (X : 𝔸.Large Kᵐᵒᵖ) :
    ∃ i : _ ≅ _, (derive 𝔸 𝔸' (onMod V f g)).map (X.times z.cen z.g) ≫ i.hom = ((derive 𝔸 𝔸' (onMod V f g)).obj X).times y.cen y.g := by
  have k (a) : f.deg a + g + z.g = f.deg (a + y.g) + g := by rw [map_add, add_right_comm, deg]
  have cast (M : GrMod 𝒜 (ModuleCat.{0} R)) {a a' b b'} (p : a = a') (q : b = b') (x) :
      M.act a b x ≫ eqToHom (congrArg M.obj q) = eqToHom (congrArg M.obj p) ≫ M.act a' b' x := by subst p q; simp
  let e : GrMod.twistF 𝒜 _ z.g ⋙ onMod V f g ≅ onMod V f g ⋙ GrMod.twistF 𝒜' _ y.g := NatIso.ofComponents
    (fun M => GrMod.isoMk (fun a => eqToIso (congrArg (M.map (WildTensorProduct.functor V.φ)).obj (k a))) (GrMod.homMk (E := (onMod V f g).obj (M.twist z.g))
      (F := ((onMod V f g).obj M).twist y.g) (fun a => eqToHom (congrArg (M.map (WildTensorProduct.functor V.φ)).obj (k a))) fun a b x m =>
      (congrArg (· ≫ _) (Near.Second.onMod_act V f g _ m)).trans (.trans (cast (M.map (WildTensorProduct.functor V.φ)) (k a) (k b) (f.ring x))
        (congrArg (_ ≫ ·) (Near.Second.onMod_act V f g M (by simpa using m)).symm))).comm)
    fun u => GrMod.hom_ext fun a => eqToHom_naturality ((GrMod.mapCoefficientsFunctor 𝒜 (WildTensorProduct.functor V.φ)).map u).app (k a)
  let m := model 𝔸 𝔸' (onMod V f g)
  have a := (Axes.Model.id.strict (.twist z.g) ((toTwistF _ _ z.cen z.g).mapHomologicalComplex _) X.complexIso).map m
  have b := ((Axes.Model.twist z.g).comp m).strict (m.comp (.twist y.g)) (NatIso.mapHomologicalComplex e _).hom X.complexIso
  have c := Axes.Model.id.strict (.twist y.g) ((toTwistF _ _ y.cen y.g).mapHomologicalComplex _) (m.on X.complexIso)
  rw [Axes.Model.id_on] at a c; rw [Axes.Model.comp_on, Axes.Model.comp_on] at b
  refine ⟨(((Axes.Model.twist z.g).comp m).liftIso (m.comp (.twist y.g)) (NatIso.mapHomologicalComplex e _)).app X,
    (a.comp b).eq c (HomologicalComplex.hom_ext _ _ fun n => GrMod.hom_ext fun a => ?_)⟩
  exact (cast ((X.cx.X n).map (WildTensorProduct.functor V.φ)) (rfl (a := f.deg a + g)) (k a) z.x).trans
    ((Category.id_comp _).trans (ring ▸ (Near.Second.onMod_act V f g (X.cx.X n) (x := y.x) (by simpa using y.mem)).symm))

theorem nonempty_coh_onCx_iso (X : 𝔸.Mod Kᵐᵒᵖ) : Nonempty (coh 0 ((wildTensorOnComplex V f g).obj X) ≅ (moved f g (coh 0 X)).map (onSpaces V)) := by
  obtain ⟨L, i, s, t⟩ := Near.Second.exists_saturated V f g X.obj
  have e₁ := Functor.mapIso _ (Functor.mapIso _ i ≪≫ (deriveQ 𝔸 𝔸' (onMod V f g)).app L) ≪≫ (Transport.rowsIso t 0).symm ≪≫
    (GrMod.mapCoefficientsFunctor 𝒜' (toQuot R)).mapIso ((L.sc 0).mapHomologyIso (onMod V f g))
  have e₂ := Transport.rowsIso s 0 ≪≫ Functor.mapIso _ i.symm
  refine ⟨Axes.Hom.isoMk' (fun a => ObjectProperty.isoMk _ ((GrMod.eval 𝒜' _ a).mapIso e₁ ≪≫ (quotIso V).app ((L.homology 0).obj (f.deg a + g)) ≪≫
    (onQuot V).mapIso ((GrMod.eval 𝒜 _ (f.deg a + g)).mapIso e₂))) fun a b x m => ObjectProperty.hom_ext _ ?_⟩
  have p := e₁.hom.comm a b x
  have q := (quotIso V).hom.naturality ((L.homology 0).act (f.deg a + g) (f.deg b + g) (f.ring x))
  have u := (onQuot V).congr_map (e₂.hom.comm (f.deg a + g) (f.deg b + g) (f.ring x))
  rw [Functor.map_comp, Functor.map_comp] at u
  replace p := p.trans (_ ≫= (toQuot R).congr_map (Near.Second.onMod_act V f g (L.homology 0) m))
  exact (CommSq.vert_comp ⟨p⟩ (.vert_comp ⟨q⟩ ⟨u⟩)).w.trans (_ ≫= (onQuot V).congr_map congr($(moved_act f g (coh 0 X) m).hom).symm)

end FormsAsCovers.Summit.Prime.Lift
