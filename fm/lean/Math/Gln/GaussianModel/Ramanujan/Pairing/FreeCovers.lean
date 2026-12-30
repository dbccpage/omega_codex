import Gln.GaussianModel.Ramanujan.Pairing.SheafProduct
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.Embedding.CochainComplex

noncomputable section
namespace RamanujanBound.Pairing
open CategoryTheory Limits Function TensorProduct CochainComplex

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {R : Type} [Ring R] (M : GrMod 𝒜 (ModuleCat.{0} R)) {N : GrMod 𝒜 (ModuleCat.{0} R)}

namespace Free

scoped instance : Module R (B ⊗[ℤ] Tot M) := .compHom _ ((Module.End.lTensorAlgHom ℤ (Tot M) B).toRingHom.comp (Module.toModuleEnd ℤ (Tot M)))

@[simp] theorem smul_tmul (c : R) (b : B) (t : Tot M) : c • b ⊗ₜ[ℤ] t = b ⊗ₜ (c • t) := rfl

scoped instance : SMulCommClass B R (B ⊗[ℤ] Tot M) := ⟨fun b c t => by induction t <;> simp_all [smul_tmul' b]⟩

def graded : Graded 𝒜 R (B ⊗[ℤ] Tot M) where
  deg g := .span R {z | ∃ a m, ∃ b ∈ 𝒜 (g - a), b ⊗ₜ Tot.of M a m = z}
  smul_mem {g a c x t} hx h e := by
    refine (Submodule.mem_comap (f := DistribSMul.toLinearMap R _ x)).1 (Submodule.span_le.2 ?_ h)
    rintro _ ⟨a, m, b, hb, rfl⟩
    exact Submodule.subset_span ⟨a, m, x * b, by rw [← e, add_sub_assoc]; exact SetLike.mul_mem_graded hx hb, rfl⟩

theorem bijective : Bijective (graded M).val := by
  refine Graded.val_bijective _ (Submodule.eq_top_iff'.2 fun t => ?_) fun g => ?_
  · induction t with
    | add _ _ a b => exact add_mem a b
    | tmul b t =>
      induction t using Tot.induction with
      | add _ _ a b => rw [tmul_add]; exact add_mem a b
      | of a m =>
        induction b using DirectSum.Decomposition.inductionOn 𝒜 with
        | zero => simp
        | add _ _ a b => rw [add_tmul]; exact add_mem a b
        | @homogeneous g b => exact Submodule.mem_iSup_of_mem (g + a) (Submodule.subset_span ⟨a, m, b, by simp, rfl⟩)
  obtain ⟨f, h⟩ : ∃ f : Tot M →+ B →+ B ⊗[ℤ] Tot M, ∀ a m b, f (Tot.of M a m) b = GradedRing.proj 𝒜 (g - a) b ⊗ₜ Tot.of M a m :=
    let φ a m : B →+ B ⊗[ℤ] Tot M := .mk' (fun b => GradedRing.proj 𝒜 (g - a) b ⊗ₜ Tot.of M a m) fun _ _ => by rw [map_add, add_tmul]
    ⟨(Tot.desc M fun a => ⟨⟨φ a, by intros; ext; simp [φ, tmul_add]⟩, by intros; ext; simp [φ]⟩).toAddMonoidHom,
      fun a m b => DFunLike.congr_fun (Tot.desc_of ..) b⟩
  let p := liftAddHom (R := ℤ) f.flip fun n b t => (map_zsmul (f t) n b).trans (map_zsmul (f.flip b) n t).symm
  refine ⟨p, fun c t => Submodule.closure_induction (by simp) (fun _ _ _ _ a b => by rw [map_add, a, b]; split <;> simp) ?_⟩
  rintro x _ ⟨a, m, b, hb, rfl⟩
  rw [smul_tmul, ← map_smul, show p (b ⊗ₜ _) = f _ b from liftAddHom_tmul .., h, GradedRing.proj_apply]
  obtain rfl | n := eq_or_ne c g
  · simp [DirectSum.decompose_of_mem_same 𝒜 hb]
  · simp [DirectSum.decompose_of_mem_ne 𝒜 hb (j := g - a) (by simpa), n]

variable {M} in
def map (f : M ⟶ N) : B ⊗[ℤ] Tot M →ₗ[R] B ⊗[ℤ] Tot N :=
  { (Tot.map f).toAddMonoidHom.toIntLinearMap.lTensor B with map_smul' c t := by induction t <;> simp_all }

@[simp] theorem map_tmul (f : M ⟶ N) (b : B) (t) : map f (b ⊗ₜ t) = b ⊗ₜ Tot.map f t := rfl

variable {M} in
theorem map_smul' (f : M ⟶ N) (b : B) (t) : map f (b • t) = b • map f t := by induction t <;> simp_all [smul_tmul' b]

variable (𝒜 R) in
def functor : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜 (ModuleCat.{0} R) where
  obj M := (graded M).mod
  map f := Graded.hom _ _ (map f) (map_smul' f) fun _ => Submodule.span_le.2 <| by
    rintro _ ⟨a, m, b, hb, rfl⟩; exact Submodule.subset_span ⟨a, f.app a m, b, hb, by simp⟩
  map_id M := by
    have t : map (𝟙 M) = .id := by ext t; induction t <;> simp_all
    ext a m; exact congr($t m.1)
  map_comp f g := by
    have t : map (f ≫ g) = map g ∘ₗ map f := by ext t; induction t <;> simp_all
    ext a m; exact congr($t m.1)

instance : (functor 𝒜 R).PreservesZeroMorphisms := ⟨fun M N => by
  have t : map (0 : M ⟶ N) = 0 := by ext t; induction t <;> simp_all
  exact Tot.map_ext fun z => (bijective N).1 <| (Graded.val_hom _ _ _ (by simp [t]) _ z).trans <|
    congr($t _).trans ((map_zero _).symm.trans congr((graded N).val ($(Tot.map_zero'.symm) z)))⟩

def act : B ⊗[ℤ] Tot M →ₗ[R] Tot M :=
  { liftAddHom (R := ℤ) (smulAddHom B (Tot M)) (by simp only [map_zsmul, AddMonoidHom.zsmul_apply, implies_true]) with
    map_smul' c t := by induction t <;> simp_all [smul_comm _ c] }

@[simp] theorem act_tmul (b : B) (t) : act M (b ⊗ₜ t) = b • t := rfl

variable (𝒜 R) in
theorem exists_cover : ∃ π : functor 𝒜 R ⟶ 𝟭 _, ∀ M, Epi (π.app M) := by
  have (M : GrMod 𝒜 (ModuleCat.{0} R)) := Tot.exists_hom (act M ∘ₗ (graded M).val)
    (fun b t => by
      simp only [LinearMap.comp_apply, Graded.val_smul]
      induction (graded M).val t <;> simp_all [smul_tmul' b, mul_smul])
    fun g m => by
      rw [LinearMap.comp_apply, Graded.val_of, ← Submodule.mem_comap]
      refine Submodule.span_le.2 ?_ m.2
      rintro _ ⟨a, m, b, hb, rfl⟩
      exact Tot.smul_mem hb ⟨m, rfl⟩ (sub_add_cancel ..)
  choose π h using this
  have nat {M N : GrMod 𝒜 (ModuleCat.{0} R)} (f : M ⟶ N) {a b} : (graded M).hom (graded N) (map f) a b ≫ π N = π M ≫ f := Tot.map_ext fun t => by
    simp only [Tot.map_comp, LinearMap.comp_apply, h, Graded.val_hom]
    induction (graded M).val t with
    | add _ _ a b => simp only [map_add, a, b]
    | tmul => simp
  exact ⟨⟨π, fun _ _ f => nat f (a := map_smul' f)⟩, fun M => Tot.epi_of_surjective (f := π M)
    (h M ▸ Surjective.comp (g := act M) (fun t => ⟨1 ⊗ₜ t, one_smul B t⟩) (bijective M).2)⟩

theorem free (K : Type) [Field K] [Algebra K B] : Module.Free B (Tot ((functor 𝒜 R).obj M)) :=
  .of_equiv (AlgebraTensorModule.cancelBaseChange ℤ K B B (Tot M) ≪≫ₗ
    (LinearEquiv.ofBijective ({ (graded M).val with map_smul' := (graded M).val_smul } : _ →ₗ[B] _) (bijective M)).symm)

end Free

def Summable {C : Type*} [Category C] [Preadditive C] (𝔉 : ObjectProperty C) : Prop :=
  ∀ ⦃M N P : C⦄ (p : P ⟶ M) (i) (q : P ⟶ N) (j), p ≫ i + q ≫ j = 𝟙 P → 𝔉 M → 𝔉 N → 𝔉 P

variable {𝔉 : ObjectProperty (GrMod 𝒜 (ModuleCat.{0} R))} {K L : GradedComplex 𝒜 R}

theorem Summable.cone (h : Summable 𝔉) (f : K ⟶ L) (a : ∀ n, 𝔉 (K.X n)) (b : ∀ n, 𝔉 (L.X n)) (n) : 𝔉 ((mappingCone f).X n) :=
  h _ _ _ _ (mappingCone.id_X f n _ rfl) (a _) (b _)

theorem exists_better (k : Type) [Field k] [Algebra k B] (h : Summable 𝔉) (free : ∀ M, Module.Free B (Tot M) → 𝔉 M) (K : GradedComplex 𝒜 R)
    (syz : ∀ n {M F} (i : M ⟶ F) (p : F ⟶ K.X n) (w), (ShortComplex.mk i p w).ShortExact → Module.Free B (Tot F) → 𝔉 M) :
    ∃ (P : GradedComplex 𝒜 R) (f : P ⟶ K), QuasiIso f ∧ (∀ n, 𝔉 (P.X n)) ∧ (K.IsStrictlyLE 0 → P.IsStrictlyLE 0) := by
  obtain ⟨π, e⟩ := Free.exists_cover 𝒜 R
  let p : ((Free.functor 𝒜 R).mapHomologicalComplex _).obj K ⟶ K := (π.mapHomologicalComplex _).app K
  have : Epi p := HomologicalComplex.epi_of_epi_f _ fun _ => e _
  have s := shortExact_kernel p
  have t n := s.map_of_exact (HomologicalComplex.eval _ _ n)
  refine ⟨_, _, mappingCone.quasiIso_descShortComplex s, h.cone _ (fun n => syz n _ _ _ (t n) (Free.free _ k)) fun n => free _ (Free.free _ k), fun _ => ?_⟩
  have z n (l : 0 < n) := (Free.functor 𝒜 R).map_isZero (K.isZero_of_isStrictlyLE 0 n l)
  exact (isStrictlyLE_iff ..).2 fun n l => (mappingCone.isZero_X_iff ..).2 ⟨@IsZero.of_mono _ _ _ _ _ _ (t _).mono_f (z _ (by omega)), z n l⟩

variable [BigLength R] {r : ℕ} (𝔸 : Axes 𝒜 r)

structure Enough (𝔉 : ObjectProperty (GrMod 𝒜 (ModuleCat.{0} R))) : Prop where
  summable : Summable 𝔉
  out (K : GradedComplex 𝒜 R) : ∃ (P : GradedComplex 𝒜 R) (f : P ⟶ K), QuasiIso f ∧ (∀ n, 𝔉 (P.X n)) ∧ (K.IsStrictlyLE 0 → P.IsStrictlyLE 0)

namespace Enough

variable {𝔸} (h : Enough 𝔉)
include h

theorem exists_iso (E : 𝔸.Large R) : ∃ P : GradedComplex 𝒜 R, (∀ n, 𝔉 (P.X n)) ∧ Nonempty ((𝔸.Q R).obj P ≅ E) := by
  obtain ⟨K, rfl⟩ := E.exists_Q
  obtain ⟨P, f, _, p, -⟩ := h.out K
  exact ⟨P, p, ⟨asIso ((𝔸.Q R).map f)⟩⟩

theorem exists_roof (f : (𝔸.Q R).obj K ⟶ (𝔸.Q R).obj L) :
    ∃ (P : GradedComplex 𝒜 R) (u : P ⟶ L) (s : P ⟶ K), (∀ n, 𝔉 (P.X n)) ∧ IsIso ((𝔸.Q R).map s) ∧ (𝔸.Q R).map s ≫ f = (𝔸.Q R).map u := by
  obtain ⟨M, u, s, _, e⟩ := Axes.exists_right_fraction f
  obtain ⟨P, g, _, p, -⟩ := h.out M
  exact ⟨P, g ≫ u, g ≫ s, p, by rw [Functor.map_comp]; infer_instance, by rw [Functor.map_comp, Functor.map_comp, Category.assoc, e]⟩

theorem exists_cone {E F H : 𝔸.Large R} (x : IsExt E F H) : ∃ (K L : GradedComplex 𝒜 R) (f : K ⟶ L), (∀ n, 𝔉 (K.X n)) ∧ (∀ n, 𝔉 (L.X n)) ∧
    Nonempty (((𝔸.Q R).obj K ≅ E) × ((𝔸.Q R).obj L ≅ F) × ((𝔸.Q R).obj (mappingCone f) ≅ H)) := by
  obtain ⟨f, g, t⟩ := x
  obtain ⟨K, rfl⟩ := E.exists_Q
  obtain ⟨L, l, ⟨i⟩⟩ := h.exists_iso F
  obtain ⟨P, u, s, p, _, e⟩ := h.exists_roof (f ≫ i.inv)
  obtain ⟨j, -⟩ := (Axes.isTri_cone (𝔸 := 𝔸) u).cone_unique (g' := i.hom ≫ g) (e ▸ (t.of_iso (.refl _) i.symm (.refl _)).iso_comp _)
  exact ⟨P, L, u, p, l, ⟨asIso ((𝔸.Q R).map s), i, j⟩⟩

end Enough
end RamanujanBound.Pairing
