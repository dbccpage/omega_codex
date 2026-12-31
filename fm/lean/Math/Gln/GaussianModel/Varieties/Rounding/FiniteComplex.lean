import Gln.GaussianModel.Varieties.Rounding.WholeObjectWeight

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Round
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Finset GaussianVarieties.Round.Graded FormsAsCovers.GenericFibreTheory.Rational HomologicalComplex

attribute [local instance] HasDerivedCategory.standard in
theorem saturated_of_good {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r} [Ring R]
    {a : G} (n : ℕ) (K : GradedComplex 𝒜 R) (z : ∀ j : ℤ, 0 < j ∨ j < -n → IsZero (K.X j)) (h : ∀ j ≤ 0, 𝔸.Good (K.X j) a) : 𝔸.Saturated K a := by
  induction n using Nat.strongRecOn generalizing K with | _ n ih
  obtain ⟨i, _⟩ : ∃ i : (single _ _ 0).obj (K.X 0) ⟶ K, IsIso (i.f 0) :=
    ⟨mkHomFromSingle (𝟙 _) fun k (e : 0 + 1 = k) => (z k (by omega)).eq_of_tgt .., by rw [mkHomFromSingle_f]; infer_instance⟩
  have zero := isZero_single_obj_X (.up ℤ) 0 (K.X 0)
  have := mono_of_mono_f i fun j => (eq_or_ne j 0).elim (by rintro rfl; infer_instance) fun e => (zero j e).mono _
  obtain ⟨L, p, w, s⟩ : ∃ (L : _) (p : K ⟶ L) (w : _), (ShortComplex.mk i p w).ShortExact := ⟨_, _, _, shortExact_cokernel i⟩
  have part (j) := s.map_of_exact (eval _ _ j)
  have e (j) (n : j ≠ 0) : K.X j ≅ L.X j := @asIso _ _ _ _ _ ((part j).isIso_g_iff.2 (zero j n))
  have null (j : ℤ) (l : 0 ≤ j ∨ j < -n) : IsZero (L.X j) := (eq_or_ne j 0).elim (· ▸ (part 0).isIso_f_iff.1 ‹_›) fun k => (z j (by omega)).of_iso (e j k).symm
  obtain _ | n := n
  · have iso (j) : IsIso (i.f j) := (part j).isIso_f_iff.2 (null j (by omega))
    exact Saturated.of_iso (h 0 le_rfl) (@asIso _ _ _ _ i (Hom.isIso_of_components i))
  obtain ⟨_, _, t⟩ := (isTri_of_mem (DerivedCategory.triangleOfSES_distinguished s)).isExt.inv.iso₁ ((DerivedCategory.Q.commShiftIso (-1 : ℤ)).app L).symm
  exact (saturated_three t).2.2 (ih n n.lt_succ_self _ (fun j l => null (j + -1) (by omega))
    fun j l => Saturated.of_iso (h (j + -1) (by omega)) ((single _ _ 0).mapIso (e (j + -1) (by omega)))) (h 0 le_rfl)

variable {r w l : ℕ} {B : Graded r} {ι : Type} {tw : ι → ℚ} {π : CatCenter B.Space} {v : Values}

namespace Graded

abbrev All (B : Graded r) := B.Free fun a : ℚ => a

def toricHom (V : B.Space) : Toric r →ₐ[ℤ] End V :=
  AddMonoidAlgebra.lift ℤ _ _ ⟨⟨fun m => B.x m.toAdd V, B.x_zero V⟩, fun _ _ => (B.x_add ..).trans (B.central ..)⟩

theorem toricHom_single (V : B.Space) (m n) : toricHom V (.single m n) = n • B.x m V := AddMonoidAlgebra.lift_single ..

def sheaf (V : B.Space) : GrMod (roots r) B.All := .mk' (⟨V, ·⟩)
  (fun _ _ x h => ⟨toricHom V x, roots_induction h (by rw [map_zero]; exact zero_mem _) (fun _ _ a b => by rw [map_add]; exact add_mem a b)
    fun m n e => by rw [toricHom_single]; exact zsmul_mem (cast_mem (B.x_mem m V) e) n⟩)
  (fun _ _ x y _ _ => Graded.hom_ext (map_add (toricHom V) x y)) (fun _ _ => Graded.hom_ext (map_one (toricHom V))) fun _ _ _ x y _ _ _ => Graded.hom_ext (map_mul (toricHom V) y x)

theorem sheaf_act (V : B.Space) {a b c} (e : b - a = c) (x) : ((sheaf V).act a b x).1 = toricHom V (DirectSum.decompose (roots r) x c) := e ▸ rfl

theorem sheaf_single (V : B.Space) {a b m} (e : degree m = b - a) : ((sheaf V).act a b (.single m 1)).1 = B.x m V := by
  rw [sheaf_act V rfl, DirectSum.decompose_of_mem_same _ (monomial_mem e), toricHom_single, one_smul]

theorem sheaf_comm {V W : B.Space} (f : V ⟶ W) {a b c d : ℚ} (e : b - a = d - c) (x) : ((sheaf V).act a b x).1 ≫ f = f ≫ ((sheaf W).act c d x).1 := by
  rw [sheaf_act V e, sheaf_act W rfl]
  induction (DirectSum.decompose (roots r) x (d - c)).1 using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]; exact zero_comp.trans comp_zero.symm
  | add x y a b => rw [map_add, map_add, Preadditive.add_comp, Preadditive.comp_add, a, b]
  | single m n => rw [toricHom_single, toricHom_single, Preadditive.zsmul_comp, Preadditive.comp_zsmul]; exact congrArg _ (B.central m f)

abbrev sheaves : B.Free tw ⥤ GrMod (roots r) B.All where
  obj P := (sheaf P.V).twist (tw P.a)
  map f := ⟨fun _ => ⟨f.1, cast_mem f.2 (add_sub_add_left_eq_sub ..).symm⟩, fun _ _ x => Graded.hom_ext (sheaf_comm f.1 (by ring) x)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end Graded

variable (F : B.All ⥤ CochainComplex v.C ℤ) [F.Additive]

abbrev termAt (j : ℤ) : B.All ⥤ ModuleCat.{0} v.R := F ⋙ eval _ _ j ⋙ ObjectProperty.ι _

abbrev strict : GrMod (roots r) B.All ⥤ GradedComplex (roots r) v.R where
  obj N :=
    { X j := N.map (termAt F j)
      d i j := N.mapNat ⟨fun P => ((F.obj P).d i j).hom, fun _ _ f => congr($((F.map f).comm i j).hom)⟩
      shape i j h := GrMod.hom_ext fun a => congr($((F.obj (N.obj a)).shape i j h).hom)
      d_comp_d' i j k _ _ := GrMod.hom_ext fun a => congr($((F.obj (N.obj a)).d_comp_d i j k).hom) }
  map f := ⟨fun j => (GrMod.mapCoefficientsFunctor _ (termAt F j)).map f, fun i j _ => GrMod.hom_ext fun a => congr($((F.map (f.app a)).comm i j).hom)⟩
  map_id N := HomologicalComplex.hom_ext _ _ fun j => (GrMod.mapCoefficientsFunctor _ (termAt F j)).map_id N
  map_comp f g := HomologicalComplex.hom_ext _ _ fun j => (GrMod.mapCoefficientsFunctor _ (termAt F j)).map_comp f g

instance : (strict F).Additive := ⟨HomologicalComplex.hom_ext _ _ fun j => (GrMod.mapCoefficientsFunctor _ (termAt F j)).map_add⟩

variable (π) in
structure IsRegular : Prop where
  zero : ∃ n : ℕ, ∀ j : ℤ, 0 < j ∨ j < -n → ∀ P, IsZero ((F.obj P).X j)
  exact (V j) (n : ℕ) : KoszulExact ((sheaf V).map (termAt F j)) (n + #·)
  kills (P : B.All) (f : P ⟶ P) : f.1 = π.app P.V → ∀ j, rank ((F.map f).f j) = 0

namespace IsRegular
variable {F} (h : IsRegular π F)
include h

theorem saturated (V) (n : ℕ) : (toric r).Saturated ((strict F).obj (sheaf V)) n := let ⟨l, z⟩ := h.zero
  saturated_of_good l _ (fun j k => GrMod.isZero_iff.2 fun _ => (ObjectProperty.ι _).map_isZero (z j k _)) fun j _ => good_of_koszul _ (h.exact V j) n

theorem hl (V) (n : ℕ) (j) : (((toric r).Q v.R).obj ((strict F).obj (sheaf V))).hl n j = elen ((F.obj ⟨V, n⟩).homology j).obj :=
  (Large.cohomologyLength_of_saturated₂ (h.saturated V n) j).trans (objectLength_congr ((Serre.homologyIso (BigLength.finite v.R).ι j).app (F.obj ⟨V, n⟩)))

abbrev obj (V : B.Space) : (toric r).Mod v.R := ⟨((toric r).Q v.R).obj ((strict F).obj (sheaf V)), by
  obtain ⟨l, z⟩ := h.zero
  have z (n : ℕ) (j : ℤ) (k : l < |j|) := (h.hl V n j).trans (elength_zero ((ObjectProperty.ι _).map_isZero (ExactAt.of_isZero (z j (by grind) _)).isZero_homology))
  refine (Large.esize_eq l fun j k n _ => by rw [toric_h, nsmul_one]; exact z n j k).trans_lt (ENNReal.sum_lt_top.2 fun n _ => ?_)
  rw [toric_h, nsmul_one, tsum_eq_sum (s := .Icc (-l : ℤ) l) fun j k => z n j (by grind)]
  exact ENNReal.sum_lt_top.2 fun j _ => (h.hl V n j).trans_lt ((F.obj _).homology j).2⟩

abbrev model (V : B.Space) (a : ℚ) : ((T a).obj (h.obj V)).obj ≅ ((toric r).Q v.R).obj ((strict F).obj ((sheaf V).twist a)) := (Model.twist a).on (.refl _)

def whole : Whole tw π h.obj where
  map := .mk' (fun f => ObjectProperty.homMk ((h.model ..).hom ≫ ((toric r).Q v.R).map ((strict F).map (sheaves.map f)) ≫ (h.model ..).inv)) fun f g =>
    ObjectProperty.hom_ext _ ((Strict.of ..).eq ((Strict.of ..).add (.of ..)) ((strict F).map_add (f := sheaves.map f) (g := sheaves.map g)))
  map_comp f g := ObjectProperty.hom_ext _ ((Strict.of ..).eq ((Strict.of ..).comp (.of ..)) ((strict F).map_comp (sheaves.map f) (sheaves.map g)))
  map_x {V _ _} f m d e := ObjectProperty.hom_ext _ <| (Strict.of ..).ext (.mul (.refl _)) fun j c =>
    (termAt F j).congr_map (Graded.hom_ext (e.trans (sheaf_single V (by linarith only [d])).symm))
  scalar V g m := by
    let u : sheaf V ⟶ sheaf V := ⟨fun _ => ⟨g, cast_mem m (sub_self _).symm⟩, fun _ _ x => Graded.hom_ext (sheaf_comm g rfl x)⟩
    exact ⟨ObjectProperty.homMk _, fun a f e => ObjectProperty.hom_ext _ <| (Strict.of ..).ext ((Strict.of (.refl _) (.refl _) ((strict F).map u)).map (.twist _))
      fun j c => (termAt F j).congr_map (Graded.hom_ext e)⟩
  kills P f e := by
    obtain ⟨I, p, i, _, _, k⟩ : ∃ (I : _) (p : _ ⟶ I) (i : _), Epi p ∧ Mono i ∧ p ≫ i = (strict F).map (sheaves.map f) := ⟨_, _, _, inferInstance, inferInstance, image.fac _⟩
    have z : IsZero (((toric r).Q v.R).obj I) := isZero_Q fun j => negligible_of_null fun a => by
      have := h.kills _ ((sheaves.map f).app a) e j
      rw [BigLength.rank_eq, ENNReal.toReal_eq_zero_iff] at this
      exact (erank_eq_objectLength ((p.f j).app a) ((i.f j).app a) congr((($k).f j).app a)).symm.trans (this.resolve_right ((imageLength_le_src _).trans_lt ((F.obj _).X j).2).ne)
    refine ObjectProperty.hom_ext _ (show _ ≫ ((toric r).Q v.R).map ((strict F).map (sheaves.map f)) ≫ _ = 0 from ?_)
    rw [← k, Functor.map_comp, z.eq_of_tgt (((toric r).Q v.R).map p) 0, zero_comp, zero_comp, comp_zero]

theorem ranks (n : ℕ) (j) : ranks ((widen ⋙ h.whole.functor) ⋙ Γ _ v.R (n : ℚ) j) = ranks (B.twist w n ⋙ F ⋙ homologyFunctor _ _ j) := by
  let J : v.C ⥤ Spaces v.R := (isFinite v.R).lift (ObjectProperty.ι _ ⋙ toQuot v.R) fun X => X.2.ne
  have : J.PreservesMonomorphisms := ⟨fun f _ => (isFinite v.R).ι.mono_of_mono_map ((ObjectProperty.ι _ ⋙ toQuot v.R).map_mono f)⟩
  have : J.PreservesEpimorphisms := ⟨fun f _ => (isFinite v.R).ι.epi_of_epi_map ((ObjectProperty.ι _ ⋙ toQuot v.R).map_epi f)⟩
  rw [← ranks_comp (F := J) (rank_map_eq_len J)]
  let S : B.Window w ⥤ _ := sheaves ⋙ strict F
  have a : (widen ⋙ h.whole.functor) ⋙ (isFin _).ι ≅ S ⋙ (toric r).Q v.R := NatIso.ofComponents (fun P => h.model P.V P.a.1) fun _ => Strict.of ..
  have iso (P) : IsIso ((S.whiskerLeft ((toric r).toH v.R n j)).app P) :=
    (toric r).saturated_twist (K := (strict F).obj (sheaf P.V)).2 (Nat.cast_add (R := ℚ) .. ▸ h.saturated P.V (n + P.a)) j
  have b := (@asIso _ _ _ _ _ (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ iso)).symm ≪≫ (B.twist w n ⋙ F).isoWhiskerLeft (Serre.homologyIso (BigLength.finite v.R).ι j)
  exact ranks_congr (Functor.fullyFaithfulCancelRight (isFinite v.R).ι (Functor.isoWhiskerRight a (sections _ j) ≪≫
    (S ⋙ HomotopyCategory.quotient _ _).isoWhiskerLeft (sectionsIso _ j) ≪≫ Functor.isoWhiskerRight b (toQuot v.R)))

variable {F' : B.All ⥤ CochainComplex v.C ℤ} [F'.Additive] (h' : IsRegular π F')

omit h in
abbrev strictMap (f : F ⟶ F') (N) : (strict F).obj N ⟶ (strict F').obj N :=
  ⟨fun j => N.mapNat (Functor.whiskerRight f (eval _ _ j ⋙ ObjectProperty.ι _)), fun i j _ => GrMod.hom_ext fun a => congr($((f.app (N.obj a)).comm i j).hom)⟩

def map (f : F ⟶ F') (V) : h.obj V ⟶ h'.obj V := ObjectProperty.homMk (((toric r).Q v.R).map (strictMap f _))

theorem commutes (f : F ⟶ F') : Commutes (h.whole (tw := tw)) h'.whole (h.map h' f) := fun {P Q} g => by
  have k (V) : Strict (.refl _) (.refl _) (h.map h' f V).hom (strictMap f (sheaf V)) := (Category.comp_id _).trans (Category.id_comp _).symm
  exact ObjectProperty.hom_ext _ <| ((Strict.of (h.model ..) (h.model ..) _).comp ((k _).map (.twist _))).ext (((k _).map (.twist _)).comp (.of (h'.model ..) (h'.model ..) _))
    fun j a => congr((($(f.naturality ((sheaves.map g).app a))).f j).hom)

end IsRegular
end GaussianVarieties.Round
