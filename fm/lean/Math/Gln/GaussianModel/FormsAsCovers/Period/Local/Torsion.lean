import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.FormTorsion
import Mathlib.Algebra.Category.Grp.Injective

noncomputable section

namespace FormsAsCovers.Period.Local
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Function CochainComplex

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {R : Type} [Ring R] {y z : Axes.Form 𝒜} {M N : GrMod 𝒜 (ModuleCat.{0} R)} {a : G} {m : M.obj a}

def ElementKilledByForm (y : Axes.Form 𝒜) (M : GrMod 𝒜 (ModuleCat.{0} R)) (a : G) (m : M.obj a) : Prop := ∀ b, M.act a b y.x m = 0

theorem ElementKilledByForm.eq_zero (h : ElementKilledByForm y M a m) {s} (d : y.x ∣ s) (b) : M.act a b s m = 0 := by
  obtain ⟨c, rfl⟩ := d
  rw [y.central, M.act_mul b c y.mem rfl, ModuleCat.comp_apply, h, map_zero]
theorem ElementKilledByForm.mono {j k : ℕ} (h : ElementKilledByForm (y ^ j) M a m) (l : j ≤ k) : ElementKilledByForm (y ^ k) M a m := h.eq_zero (pow_dvd_pow y.x l)
theorem ElementKilledByForm.act (h : ElementKilledByForm y M a m) (b x) : ElementKilledByForm y M b (M.act a b x m) := fun c => by
  rw [← M.act_decompose a b x, ← ModuleCat.comp_apply, M.act_comp (SetLike.coe_mem _), h.eq_zero (dvd_mul_right ..)]
omit [DecidableEq G] [AddSubgroupClass σ B] [GradedRing 𝒜] in
theorem ElementKilledByForm.map (h : ElementKilledByForm y M a m) (f : M ⟶ N) : ElementKilledByForm y N a (f.app a m) := fun c => by
  rw [← ModuleCat.comp_apply, ← f.comm, ModuleCat.comp_apply, h, map_zero]

variable (y M) in
def torPart (a : G) : Submodule R (M.obj a) where
  carrier := {m | ∃ n : ℕ, ElementKilledByForm (y ^ n) M a m}
  zero_mem' := ⟨0, fun _ => map_zero _⟩
  add_mem' := fun ⟨j, p⟩ ⟨k, q⟩ => ⟨j + k, fun b => by rw [map_add, p.mono (by simp), q.mono (by simp), add_zero]⟩
  smul_mem' c _ := Exists.imp fun _ p b => by rw [map_smul, p, smul_zero]

variable (y M) in
abbrev torObj : GrMod 𝒜 (ModuleCat.{0} R) where
  obj a := .of R (torPart y M a)
  act a b := .mk' (fun x => ModuleCat.ofHom ((M.act a b x).hom.restrict fun _ => Exists.imp fun _ h => h.act b x)) fun _ _ => by ext; simp; rfl
  act_of_ne h e := by ext m; exact congr($(M.act_of_ne h e) m.1)
  act_one a := by ext m; exact congr($(M.act_one a) m.1)
  act_mul c x h e := by ext m; exact congr($(M.act_mul c x h e) m.1)

variable (y R) in
abbrev tor : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜 (ModuleCat.{0} R) where
  obj := torObj y
  map f := ⟨fun a => ModuleCat.ofHom ((f.app a).hom.restrict fun _ => Exists.imp fun _ h => h.map f), fun a b x => by ext m; exact congr($(f.comm a b x) m.1)⟩
instance : (tor R y).Additive where

variable (y R) in
def torι : tor R y ⟶ 𝟭 _ := ⟨fun M => ⟨fun a => ModuleCat.ofHom (torPart y M a).subtype, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩

theorem nilp_tor : nilp R y.x ((tor R y).obj M) := fun _ m => m.2.imp fun _ h b => Subtype.ext (h b)
theorem isIso_torι (h : nilp R y.x M) : IsIso ((torι R y).app M) :=
  (GrMod.isIso_iff _).2 fun a => (ConcreteCategory.isIso_iff_bijective _).2 ⟨Subtype.val_injective, fun m => ⟨⟨m, h a m⟩, rfl⟩⟩

variable (y R) in
abbrev torsionComplex : GradedComplex 𝒜 R ⥤ GradedComplex 𝒜 R := (tor R y).mapHomologicalComplex _
variable (y) in
def fromTor (K : GradedComplex 𝒜 R) : (torsionComplex R y).obj K ⟶ K := ((torι R y).mapHomologicalComplex _).app K

theorem exists_factor {K L : GradedComplex 𝒜 R} (h : ∀ n, nilp R y.x (K.X n)) (u : K ⟶ L) : ∃ v, v ≫ fromTor y L = u :=
  have := @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ (fromTor y K) fun n => isIso_torι (h n)
  ⟨inv (fromTor y K) ≫ (torsionComplex R y).map u, by rw [Category.assoc, IsIso.inv_comp_eq]; rfl⟩

variable (y) in
def IsRegular : Prop := ∀ g, ∀ t ∈ 𝒜 g, y.x * t = 0 → t = 0
variable (y M) in
def Onto : Prop := ∀ a b, y.g + a = b → Surjective (M.act a b y.x)

omit [DecidableEq G] [AddSubgroupClass σ B] [GradedRing 𝒜] in
theorem Onto.mem (h : Onto y M) (f : M ⟶ N) {b} (e : y.g + a = b) (v) : f.app b v ∈ (N.act a b y.x).hom.range := by
  obtain ⟨v, rfl⟩ := h a b e v
  exact ⟨f.app a v, congr($(f.comm a b y.x) v).symm⟩

variable (M) in
def cofreeAct (a b : G) (x : B) (h : x ∈ 𝒜 (b - a)) : (∀ n, 𝒜 (n - a) →+ M.obj n) →ₗ[R] ∀ n, 𝒜 (n - b) →+ M.obj n where
  toFun u n := (u n).comp (.mk' (fun t => ⟨t * x, sub_add_sub_cancel _ b a ▸ SetLike.mul_mem_graded t.2 h⟩) fun _ _ => Subtype.ext (add_mul ..))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (M) in
abbrev cofreeObj : GrMod 𝒜 (ModuleCat.{0} R) :=
  .mk' (fun a => .of R (∀ n, 𝒜 (n - a) →+ M.obj n)) (fun a b x h => ModuleCat.ofHom (cofreeAct M a b x h))
    (fun a b x y _ _ => by ext u n t; exact (congrArg (u n) (Subtype.ext (mul_add ..))).trans (map_add (u n) _ _))
    (fun a _ => by ext u n t; exact congrArg (u n) (Subtype.ext (mul_one _)))
    fun a b c x y _ _ _ => by ext u n t; exact congrArg (u n) (Subtype.ext (mul_assoc ..).symm)

variable (𝒜 R) in
abbrev cofree : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜 (ModuleCat.{0} R) where
  obj := cofreeObj
  map f := ⟨fun a => ModuleCat.ofHom
    { toFun u n := (f.app n).hom.toAddMonoidHom.comp (u n), map_add' _ _ := by ext; simp, map_smul' _ _ := by ext; simp }, fun _ _ _ => rfl⟩
instance : (cofree 𝒜 R).Additive where

variable (M) in
def toCofree : M ⟶ cofreeObj M :=
  GrMod.homMk (fun a => ModuleCat.ofHom
    { toFun v n := .mk' (fun t => M.act a n t v) (by simp), map_add' _ _ := by ext; simp, map_smul' _ _ := by ext; simp }) fun a b x h => by
    rw [GrMod.mk'_act h]
    ext v n t
    exact congr($(M.act_comp h n t) v)

instance : Mono (toCofree M) := (GrMod.mono_iff _).2 fun a => (ModuleCat.mono_iff_injective _).2 fun u v e =>
  congr($(M.act_one a) u).symm.trans (Eq.trans (DFunLike.congr_fun (congrFun e a) ⟨1, (sub_self a).symm ▸ SetLike.one_mem_graded 𝒜⟩) congr($(M.act_one a) v))

variable [Algebra ℚ R] (reg : IsRegular y)
include reg

theorem onto_cofree : Onto y (cofreeObj M) := fun a b e u => by
  have h : y.x ∈ 𝒜 (b - a) := eq_sub_of_add_eq e ▸ y.mem
  have (n : G) : DivisibleBy (M.obj n) ℤ := divisibleByOfSMulRightSurj _ _ fun {k} z v => ⟨algebraMap ℚ R (k : ℚ)⁻¹ • v, by
    dsimp only
    rw [← Int.cast_smul_eq_zsmul R, smul_smul, ← map_intCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀ (mod_cast z), map_one, one_smul]⟩
  choose v k using fun n => (Module.Baer.of_divisible (M.obj n)).extension_property_addMonoidHom (M := 𝒜 (n - b)) (N := 𝒜 (n - a))
    (.mk' (fun t => ⟨t * y.x, sub_add_sub_cancel _ b a ▸ SetLike.mul_mem_graded t.2 h⟩) fun _ _ => Subtype.ext (add_mul ..))
    ((injective_iff_map_eq_zero _).2 fun t z => Subtype.ext (reg _ _ t.2 ((y.central _).trans (congrArg Subtype.val z)))) (u n)
  exact ⟨v, by rw [GrMod.mk'_act h]; exact funext k⟩

theorem exists_onto (K : GradedComplex 𝒜 R) : ∃ (I : GradedComplex 𝒜 R) (c : K ⟶ I), QuasiIso c ∧ ∀ n, Onto y (I.X n) := by
  obtain ⟨C, f, _, z, onto⟩ : ∃ (C : GradedComplex 𝒜 R) (f : K ⟶ C), Mono f ∧ IsZero ((HomotopyCategory.quotient _ _).obj C) ∧ ∀ n, Onto y (C.X n) := by
    obtain ⟨J, f, mono, onto⟩ : ∃ (J : GradedComplex 𝒜 R) (f : K ⟶ J), (∀ n, Mono (f.f n)) ∧ ∀ n, Onto y (J.X n) :=
      ⟨((cofree 𝒜 R).mapHomologicalComplex _).obj K, ⟨fun n => toCofree _, fun i j _ => GrMod.hom_ext fun a => ModuleCat.hom_ext <| LinearMap.ext fun v =>
        funext fun n => AddMonoidHom.ext fun t => congr($((K.d i j).comm a n t) v)⟩, fun _ => inferInstanceAs (Mono (toCofree _)), fun _ => onto_cofree reg⟩
    refine ⟨mappingCone (𝟙 J), f ≫ mappingCone.inr _, HomologicalComplex.mono_of_mono_f _ fun n =>
      mono_of_mono_fac (f := (mappingCone.snd _).v n n (add_zero n)) (h := f.f n) (by simp),
      (HomotopyCategory.isZero_quotient_obj_iff _).2 ⟨mappingCone.homotopyToZeroOfId _⟩, fun n a b e v => ?_⟩
    convert add_mem ((onto _).mem ((mappingCone.inl (𝟙 J)).v (n + 1) n (by simp)) e (((mappingCone.fst (𝟙 J)).1.v n _ rfl).app b v))
      ((onto _).mem ((mappingCone.inr (𝟙 J)).f n) e (((mappingCone.snd (𝟙 J)).v n n (add_zero n)).app b v)) using 0
    exact iff_of_eq (congrArg (· ∈ LinearMap.range _) congr(($(mappingCone.id_X (𝟙 J) n _ rfl)).app b v).symm)
  let S := ShortComplex.mk _ _ (cokernel.condition f)
  have := mappingCone.quasiIso_descShortComplex (S := S) { exact := ShortComplex.exact_cokernel f }
  obtain ⟨e, t⟩ := (isTri_of_mem (HomotopyCategory.mappingCone_triangleh_distinguished S.f)).inv
  have i : HomotopyEquiv K ((mappingCone S.f)⟦(-1 : ℤ)⟧) := HomotopyCategory.homotopyEquivOfIso
    (((HomotopyCategory.quotient _ _).commShiftIso (-1 : ℤ)).app _ ≪≫ @asIso _ _ _ _ e (t.isIso_left.2 z)).symm
  refine ⟨_, i.hom ≫ (mappingCone.descShortComplex S)⟦(-1 : ℤ)⟧', inferInstance, fun n a b e v => ?_⟩
  obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective (((cokernel.π f).f (n + -1)).app b)).1 inferInstance v
  exact (onto _).mem _ e v

variable [BigLength R] {r : ℕ} {𝔸 : Axes 𝒜 r}

theorem exists_torsion {P : GradedComplex 𝒜 R} (s : ∀ a, 𝔸.Saturated P a) (nil : Nil y ((𝔸.Q R).obj P)) : ∃ (L : GradedComplex 𝒜 R) (e : (𝔸.Q R).obj L ≅ (𝔸.Q R).obj P),
    (∀ n, nilp R y.x (L.X n)) ∧ ∀ K (u : K ⟶ P), (∀ n, nilp R y.x (K.X n)) → ∃ v, (𝔸.Q R).map v ≫ e.hom = (𝔸.Q R).map u := by
  obtain ⟨⟨I, c, quasi, onto⟩, k, z⟩ := And.intro (exists_onto reg P) nil
  have ker (M : GrMod 𝒜 (ModuleCat.{0} R)) a m : (y.toAway M).app a m = 0 ↔ m ∈ torPart y M a := by
    refine .trans ?_ ((y.toAway_eq_zero (m := Pairing.Tot.of M a m)).trans (exists_congr fun _ => smul_of_eq_zero))
    exact ⟨fun e => by simp [e], fun e => by simpa using congrArg (totPart _ a) e⟩
  let S : ShortComplex (GradedComplex 𝒜 R) := ⟨fromTor y I, (y.awayComplex R).η I, by ext n a m; exact (ker ..).2 m.2⟩
  have ex : S.ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => (GrMod.shortExact_iff _).2 fun a =>
    ModuleCat.shortComplex_shortExact _ (fun m => (ker _ a m).trans ⟨fun h => ⟨⟨m, h⟩, rfl⟩, fun ⟨m, e⟩ => e ▸ m.2⟩) Subtype.val_injective fun t => by
      have sur : Surjective fun t : Pairing.Tot (I.X n) => y.x • t := fun t => by
        induction t using Pairing.Tot.induction with
        | of b v =>
          obtain ⟨v, rfl⟩ := onto n (b - y.g) b (by simp) v
          exact ⟨Pairing.Tot.of _ _ v, Pairing.Tot.smul_of _ y.mem (by simp) _⟩
        | add _ _ i j => obtain ⟨⟨p, rfl⟩, q, rfl⟩ := And.intro i j; exact ⟨p + q, smul_add y.x p q⟩
      obtain ⟨j, m, e⟩ := y.away_surj (Pairing.Tot.of ((y.away R).obj (I.X n)) a t)
      obtain ⟨m, rfl⟩ := sur.iterate j m
      rw [smul_iterate_apply, Pairing.Tot.map_smul] at e
      exact ⟨totPart _ a m, (totPart_map (y.toAway _) m).symm.trans ((congrArg _ (y.away_cancel j e).symm).trans (totPart_of _))⟩
  have : IsIso ((𝔸.Q R).map (fromTor y I)) := (𝔸.isTri_Q ex).isIso_left.2 <| isZero_Q_iff.2 fun j =>
    (𝔸.negligible R).prop_of_iso ((y.away R).mapIso (@asIso _ _ _ _ _ ((quasiIsoAt_iff_isIso_homologyMap c j).1 (quasi.quasiIsoAt j))) ≪≫
      ((Serre.homologyIso (y.away R) j).app I).symm) <|
      negligible_of_null <| y.null_away <| y.faint_of_imageLength fun a => ⟨k, by
        rw [add_comm]; exact (hrank_times s (.refl _) (y.cen ^ k) _ a j).symm.trans (by rw [z]; simp)⟩
  refine ⟨_, asIso ((𝔸.Q R).map (fromTor y I)) ≪≫ (asIso ((𝔸.Q R).map c)).symm, fun _ => nilp_tor, fun K u h => (exists_factor h (u ≫ c)).imp fun v e => ?_⟩
  rw [Iso.trans_hom, asIso_hom, ← Functor.map_comp_assoc, e, Functor.map_comp_assoc, Iso.symm_hom, asIso_inv, IsIso.hom_inv_id, Category.comp_id]

end FormsAsCovers.Period.Local
