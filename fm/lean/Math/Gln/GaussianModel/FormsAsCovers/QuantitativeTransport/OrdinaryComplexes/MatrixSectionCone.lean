import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.OrdinaryComplexes.ConeProduct
import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.Cuts

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Rate
open Fast
open CategoryTheory Limits Real Filter Topology Finset RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing GenericFibreTheory.Rational ZeroObject
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp nine coneCongr coneMap)
open FormsAsCovers.Shear (tw twAdd twZero sec move IsTest)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {U : Set B} {K : GradedComplex 𝒜 R} {X : 𝔸.Mod R}
open CochainComplex (mappingCone)
open RamanujanBound.Axes.Large RamanujanBound.Descent

structure Commutes (Θ : 𝔸.Mod R → 𝔸.Mod R) : Prop where
  apply (V : Ordinary 𝒜) (X : 𝔸.Mod R) : Nonempty (V.apply (Θ X) ≅ Θ (V.apply X))
  tw (g : G) (X : 𝔸.Mod R) : Nonempty ((tw 𝔸 R g).obj (Θ X) ≅ Θ ((tw 𝔸 R g).obj X))

theorem Commutes.of {Θ : 𝔸.Mod R → 𝔸.Mod R} (T : GradedComplex 𝒜 R ⥤ GradedComplex 𝒜 R) [T.Additive] (model : ∀ {X K}, (X.obj ≅ (𝔸.Q R).obj K) → ((Θ X).obj ≅ (𝔸.Q R).obj (T.obj K)))
    (tri : ∀ {K L} (f : K ⟶ L), IsTri ((𝔸.Q R).map (T.map f)) ((𝔸.Q R).map (T.map (mappingCone.inr f))))
    (swap : ∀ K a, (twistComplex 𝒜 R a).obj (T.obj K) ≅ T.obj ((twistComplex 𝒜 R a).obj K))
    (nat : ∀ K {a b} (x : Subring.center B), x.1 ∈ 𝒜 (b - a) → ((twistMultiplication 𝒜 _ x a b).mapHomologicalComplex _).app (T.obj K) ≫ (swap K b).hom =
      (swap K a).hom ≫ T.map (((twistMultiplication 𝒜 _ x a b).mapHomologicalComplex _).app K)) : Commutes Θ := by
  refine ⟨fun V X => ?_, fun g X => ⟨ObjectProperty.isoMk _
    ((Model.twist g).on (model X.obj.complexIso) ≪≫ (𝔸.Q R).mapIso (swap ..) ≪≫ (model ((Model.twist g).on X.obj.complexIso)).symm)⟩⟩
  suffices ∀ {Y : 𝔸.Mod R} {K}, (Y.obj ≅ (𝔸.Q R).obj (T.obj K)) → Nonempty ((V.apply Y).obj ≅ (𝔸.Q R).obj (T.obj ((V.operation 𝔸 R).F.obj K))) from
    ⟨ObjectProperty.isoMk _ ((this (model X.obj.complexIso)).some ≪≫ (model (apply_model V X.obj.complexIso).some).symm)⟩
  induction V with intro Y K e
  | nil => exact ⟨e⟩
  | cons x V ih =>
    refine ih (Y := cone (((onMod 𝔸 R).map x.hom).app Y)) (K := mappingCone ((onComplex K).map x.hom)) (coneModel x.hom e ≪≫ ?_)
    have := Abelian.hasFiniteBiproducts (C := GradedComplex 𝒜 R)
    have i : onComplex (T.obj K) ≅ onComplex K ⋙ T := matExt <| NatIso.ofComponents (fun a => onComplexIso _ a ≪≫ swap K a.g ≪≫ (T.mapIso (onComplexIso K a)).symm) fun x => by
      simp only [Iso.trans_hom, Functor.comp_map, Iso.symm_hom, Functor.mapIso_inv, Category.assoc]
      rw [onComplexIso_comm_assoc, reassoc_of% nat K x.1 x.2, ← Functor.map_comp, ← Functor.map_comp]
      congr 3
      rw [Iso.eq_inv_comp, ← onComplexIso_comm_assoc, Iso.hom_inv_id, Category.comp_id]
    replace i := Functor.isoWhiskerRight i (𝔸.Q R)
    exact (𝔸.isTri_cone ((onComplex (T.obj K)).map x.hom)).coneIso.symm ≪≫ (coneCongr (i.app _) (i.app _) (i.hom.naturality x.hom)).symm ≪≫ (tri _).coneIso

theorem isTri_operation (T : Operation 𝔸 R) {K L M} {f : K ⟶ L} {g : L ⟶ M} (t : IsTri ((𝔸.Q R).map f) ((𝔸.Q R).map g)) :
    IsTri ((𝔸.Q R).map (T.F.map f)) ((𝔸.Q R).map (T.F.map g)) := by
  have i := Localization.fac (W := GenericFibreTheory.Rational.weak 𝔸 R) (T.F ⋙ 𝔸.Q R) (fun _ _ => T.weak) (𝔸.Q R)
  generalize Localization.lift (W := GenericFibreTheory.Rational.weak 𝔸 R) (T.F ⋙ 𝔸.Q R) _ (𝔸.Q R) = F at i
  obtain ⟨S, s, ⟨e⟩⟩ := exists_splits t
  have a : IsTri (F.map ((𝔸.Q R).map S.f)) (F.map ((𝔸.Q R).map S.g)) :=
    (T.splits s).isTri.of_iso (i.app _).symm (i.app _).symm (i.app _).symm (i.inv.naturality _) (i.inv.naturality _)
  have b : IsTri (F.map ((𝔸.Q R).map f)) (F.map ((𝔸.Q R).map g)) := a.of_iso ((ShortComplex.π₁ ⋙ F).mapIso e.symm) ((ShortComplex.π₂ ⋙ F).mapIso e.symm)
    ((ShortComplex.π₃ ⋙ F).mapIso e.symm) ((CommSq.mk e.inv.comm₁₂.symm).map F).w ((CommSq.mk e.inv.comm₂₃.symm).map F).w
  exact b.of_iso (i.app _) (i.app _) (i.app _) (i.hom.naturality _) (i.hom.naturality _)

section
open CochainComplex.mappingCone
variable {A : Type*} [Category A] [Abelian A] {F F' H H' : A ⥤ A} [F.Additive] [F'.Additive] [H.Additive] [H'.Additive] (τ : F ⟶ F')

structure Swap (H : A ⥤ A) where
  left : F ⋙ H ≅ H ⋙ F
  right : F' ⋙ H ≅ H ⋙ F'
  comm (M : A) : H.map (τ.app M) ≫ right.hom.app M = left.hom.app M ≫ τ.app (H.obj M)

variable {τ}

def Swap.iso (e : Swap τ H) (K : CochainComplex A ℤ) : (H.mapHomologicalComplex _).obj ((naturalConeFunctor τ).obj K) ≅ (naturalConeFunctor τ).obj ((H.mapHomologicalComplex _).obj K) :=
  mapHomologicalComplexIso ((τ.mapHomologicalComplex _).app K) H ≪≫
    { hom := map _ _ ((e.left.hom.mapHomologicalComplex _).app K) ((e.right.hom.mapHomologicalComplex _).app K) (by ext; exact e.comm _)
      inv := map _ _ ((e.left.inv.mapHomologicalComplex _).app K) ((e.right.inv.mapHomologicalComplex _).app K) (by
        ext n; exact (CommSq.vert_inv (g := e.left.app _) (h := e.right.app _) ⟨e.comm (K.X n)⟩).w)
      hom_inv_id := by ext n; simp [ext_from_iff _ _ _ rfl, mappingCone.map]
      inv_hom_id := by ext n; simp [naturalConeFunctor, ext_from_iff _ _ _ rfl, mappingCone.map] }

theorem Swap.natural (e : Swap τ H) (e' : Swap τ H') (α : H ⟶ H') (l : ∀ M, α.app (F.obj M) ≫ e'.left.hom.app M = e.left.hom.app M ≫ F.map (α.app M))
    (r : ∀ M, α.app (F'.obj M) ≫ e'.right.hom.app M = e.right.hom.app M ≫ F'.map (α.app M)) (K) :
    (α.mapHomologicalComplex _).app ((naturalConeFunctor τ).obj K) ≫ (e'.iso K).hom = (e.iso K).hom ≫ (naturalConeFunctor τ).map ((α.mapHomologicalComplex _).app K) := by
  ext n
  simp [iso, naturalConeFunctor, mappingCone.map, mapHomologicalComplexIso, mapHomologicalComplexXIso, -NatTrans.naturality, -NatTrans.naturality_assoc,
    ← α.naturality_assoc, reassoc_of% l, reassoc_of% r]

end

namespace Moves
variable (M : Moves 𝒜 U) (b : G)

variable (𝔸) in
abbrev hom : Hom 𝔸 𝔸 := ⟨.id G, M.map, fun _ _ => M.mem, rfl, fun i => M.fix (𝔸.cen i)⟩

variable (𝔸 R) in
abbrev res := GrMod.twistF 𝒜 (ModuleCat.{0} R) b ⋙ (M.hom 𝔸).res R

theorem res_act (N : GrMod 𝒜 (ModuleCat.{0} R)) {c d y} (m : y ∈ 𝒜 (d - c)) : ((M.res 𝔸 R b).obj N).act c d y = N.act (c + b) (d + b) (M.map y) :=
  (N.twist b).restrict_act _ _ (M.hom 𝔸).mem m

instance : Derives 𝔸 𝔸 (M.res 𝔸 R b) := ⟨fun h => KeepsNull.null (𝔸 := 𝔸) (F := ((M.hom 𝔸).res R).mapHomotopyCategory _)
  (KeepsNull.null (𝔸' := 𝔸) (F := (GrMod.twistF 𝒜 (ModuleCat.{0} R) b).mapHomotopyCategory _) h)⟩

def resIso : 𝔸.twist R b ⋙ (M.hom 𝔸).push R ≅ derive 𝔸 𝔸 (M.res 𝔸 R b) :=
  NatIso.hcomp (𝔸.twistIso R b) ((M.hom 𝔸).pushIso R) ≪≫ deriveComp 𝔸 𝔸 𝔸 (T := GrMod.twistF 𝒜 _ b) (U := (M.hom 𝔸).res R) (.refl _)

instance : KeepsFin (derive 𝔸 𝔸 (M.res 𝔸 R b)) := ⟨fun {X} h => isFin.of_iso ((FinPart.map ((M.hom 𝔸).push R)).obj ((tw 𝔸 R b).obj ⟨X, h⟩)).2 ((M.resIso b).app X)⟩

abbrev on : 𝔸.Mod R ⥤ 𝔸.Mod R := FinPart.map (derive 𝔸 𝔸 (M.res 𝔸 R b))

def onTw (X : 𝔸.Mod R) : (M.on 0).obj ((tw 𝔸 R b).obj X) ≅ (M.on b).obj X :=
  ObjectProperty.isoMk _ (((M.resIso 0).app _).symm ≪≫ ((M.hom 𝔸).push R).mapIso ((𝔸.twistZero R).app _) ≪≫ (M.resIso b).app X.obj)

def swap (a : G) : M.res 𝔸 R b ⋙ GrMod.twistF 𝒜 _ a ≅ GrMod.twistF 𝒜 _ a ⋙ M.res 𝔸 R b :=
  NatIso.ofComponents (fun N => Hom.isoMk' (fun c => castIso N (add_right_comm c a b)) fun c d _ m =>
    (M.res_act b N (by rwa [add_sub_add_right_eq_sub]) =≫ _).trans <| (Hom.cast_comm N (add_right_comm c a b) (add_right_comm d a b) rfl rfl rfl).trans
      (_ ≫= M.res_act b (N.twist a) m).symm) fun f => GrMod.hom_ext fun _ => (f.comm ..).symm

theorem swap_mul {a a'} (x : Subring.center B) (m : x.1 ∈ 𝒜 (a' - a)) (N) : (twistMultiplication 𝒜 _ x a a').app ((M.res 𝔸 R b).obj N) ≫ (M.swap b a').hom.app N =
    (M.swap b a).hom.app N ≫ (M.res 𝔸 R b).map ((twistMultiplication 𝒜 _ x a a').app N) := GrMod.hom_ext fun c =>
  (M.res_act b N (by rwa [add_sub_add_left_eq_sub]) =≫ _).trans <| by rw [M.fix]; exact Hom.cast_comm N (add_right_comm c a b) (add_right_comm c a' b) rfl rfl rfl

theorem commutes_on : Commutes (𝔸 := 𝔸) (R := R) (M.on b).obj :=
  have i := deriveQ 𝔸 𝔸 (M.res 𝔸 R b)
  .of ((M.res 𝔸 R b).mapHomologicalComplex _) (model 𝔸 𝔸 _).on
    (fun f => ((𝔸.isTri_cone f).map (derive 𝔸 𝔸 (M.res 𝔸 R b))).of_iso (i.app _) (i.app _) (i.app _) (i.hom.naturality _) (i.hom.naturality _))
    (fun K a => (NatIso.mapHomologicalComplex (M.swap b a) _).app K) fun _ _ _ x m => HomologicalComplex.hom_ext _ _ fun _ => M.swap_mul b x m _

variable (s : {s : B // ∀ x, Commute s (M.map x)})

variable (𝔸 R) in
def act : M.res 𝔸 R 0 ⟶ M.res 𝔸 R b where
  app N := GrMod.homMk (fun c => N.act (c + 0) (c + b) s) fun c d y m => by
    have k g : M.map y ∈ 𝒜 (d + g - (c + g)) := by rw [add_sub_add_right_eq_sub]; exact M.mem m
    refine (M.res_act 0 N m =≫ _).trans ((N.act_comp (k 0) _ s).trans (.trans ?_ ((_ ≫= M.res_act b N m).trans (N.act_comp' (k b) _ s)).symm))
    exact congrArg _ (s.2 y)
  naturality _ _ f := GrMod.hom_ext fun _ => (f.comm ..).symm

def mul (X : 𝔸.Mod R) : (M.on 0).obj X ⟶ (M.on b).obj X := ObjectProperty.homMk ((deriveMap 𝔸 𝔸 (M.act 𝔸 R b s)).app X.obj)

theorem mul_comm {Y} (f : X ⟶ Y) : (M.on 0).map f ≫ M.mul b s Y = M.mul b s X ≫ (M.on b).map f :=
  ObjectProperty.hom_ext _ ((deriveMap 𝔸 𝔸 (M.act 𝔸 R b s)).naturality f.hom)

def swapAct (a : G) : Swap (M.act 𝔸 R b s) (GrMod.twistF 𝒜 _ a) :=
  ⟨M.swap 0 a, M.swap b a, fun N => GrMod.hom_ext fun c => Hom.cast_comm N (add_right_comm c a 0) (add_right_comm c a b) rfl rfl rfl⟩

theorem commutes_cone : Commutes fun X : 𝔸.Mod R => cone (M.mul b s X) :=
  .of (naturalConeFunctor (M.act 𝔸 R b s)) (fun e => (coneObj _).symm ≪≫ Operation.coneIso _ e) (fun f => isTri_operation (.cone 𝔸 _) (𝔸.isTri_cone f))
    (fun K a => (M.swapAct b s a).iso K) fun K _ _ x m => Swap.natural _ _ _ (M.swap_mul 0 x m) (M.swap_mul b x m) K

theorem homologyLength_on_obj (a j) : ((M.on b).obj X).obj.hl a j = X.obj.hl (a + b) j := (Large.cohomologyLength_congr₂ ((M.resIso b).app X.obj).symm a j).trans (by simp)

theorem hrank_mul (a j) : (Large.hrank (M.mul b s X).hom a j).toReal = rank ((rows j X).act (a + 0) (a + b) s) := by
  obtain ⟨K, ⟨i⟩, u⟩ := exists_models X
  have k b : 𝔸.Saturated (((M.res 𝔸 R b).mapHomologicalComplex _).obj K) a := ((M.hom 𝔸).saturated_res_iff (K := (twistComplex 𝒜 R b).obj K)).2 (saturated_twist.2 (u _))
  refine (congrArg _ ?_).trans (Language.Thick.rank_model i (u _) (u _) _ j).symm
  refine (Large.hrank_congr _ _ ((model 𝔸 𝔸 (M.res 𝔸 R 0)).strict (model 𝔸 𝔸 (M.res 𝔸 R b)) _ i) a j).trans ((hrank_Q _ (k 0) (k b) j).trans ?_)
  refine .trans ?_ (congrArg erank (NatTrans.app_homology (Language.Thick.actNat 𝒜 R (a + 0) (a + b) s) (K.sc j))).symm
  rw [imageLength_epi_comp, imageLength_comp_mono]; rfl

theorem homologyLength_cone_eq_coker_add_ker (a j) : ((cone (M.mul b s X)).obj.hl a j).toReal =
    len (cokernel ((rows j X).act a (a + b) s)) + len (kernel ((rows (j + 1) X).act a (a + b) s)) := by
  rw [Language.Thick.homologyLength_cone_eq_sub_hrank, hrank_mul, hrank_mul, homologyLength_on_obj, homologyLength_on_obj, add_zero a, len_kernel, len_cokernel, show ∀ j a, len ((rows j X).obj a) = _ from Language.Thick.len_coh, show ∀ j a, len ((rows j X).obj a) = _ from Language.Thick.len_coh]

end Moves
end FormsAsCovers.Rate
