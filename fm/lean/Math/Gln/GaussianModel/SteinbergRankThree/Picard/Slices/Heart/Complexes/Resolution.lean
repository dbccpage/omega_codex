import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.Resolution.AttachFreeModules
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.Functor
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

namespace SteinbergRankThree.Picard.Slices.Cubes
open CategoryTheory Limits CochainComplex

set_option linter.unusedSectionVars false

variable {ι 𝒜 : Type} [Fintype ι] [DecidableEq ι] [SmallCategory 𝒜] [Abelian 𝒜] {P Y : ModuleCochainComplex₂ ι 𝒜} {W : ι → ℕ}

theorem isIso_loc (g : P ⟶ Y) : IsIso (loc.map g) ↔ ∀ a ≤ 1, QuasiIso ((piece a).map g) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ ((res.mapHomologicalComplex _).map g)).trans <| (HomologicalComplex.quasiIso_iff_evaluation _).trans
    ⟨fun h a l => h ⟨⟨a⟩, l⟩, fun h a => h a.1.1 a.2⟩

theorem Reg.of_iso {M N : Deg ι ⥤ 𝒜} (h : Reg W M) (e : M ≅ N) : Reg W N := h.of_sum h e.inv e.hom 0 0 (by simp)

theorem Reg.biprod {M N : Deg ι ⥤ 𝒜} (h : Reg W M) (k : Reg W N) : Reg W (M ⊞ N) := h.of_sum k _ _ _ _ Limits.biprod.total

theorem reg_cone (g : P ⟶ Y) (h : ∀ n, Reg W (P.X n)) (k : ∀ n, Reg W (Y.X n)) (n) : Reg W ((mappingCone g).X n) := reg_mappingCone g h k n

theorem exists_extension {Z : CochainComplex (Cube ι ⥤ 𝒜) ℤ} (f : Z ⟶ (res.mapHomologicalComplex _).obj Y) :
    ∃ (P : ModuleCochainComplex₂ ι 𝒜) (e : Z ≅ (res.mapHomologicalComplex _).obj P) (g : P ⟶ Y), e.hom ≫ (res.mapHomologicalComplex _).map g = f := by
  let J : Cube ι ⥤ Deg ι := ObjectProperty.ι _
  have := (finite_cube (ι := ι)).to_subtype
  have : Finite (Cube ι) := .of_surjective (fun a : {a : ι → ℕ | a ≤ 1} => ⟨⟨a.1⟩, a.2⟩) fun a => ⟨⟨a.1.1, a.2⟩, rfl⟩
  have (a : Deg ι) : Finite (CostructuredArrow J a) := .of_surjective (fun p : Σ c, J.obj c ⟶ a => .mk p.2) fun p => ⟨⟨_, p.hom⟩, rfl⟩
  have (a : Deg ι) (p q : CostructuredArrow J a) : Finite (p ⟶ q) := .of_injective _ (CostructuredArrow.proj J a ⋙ J).map_injective
  let (a : Deg ι) : FinCategory (CostructuredArrow J a) := ⟨.ofFinite _, fun _ _ => .ofFinite _⟩
  have (F : Cube ι ⥤ 𝒜) : J.HasPointwiseLeftKanExtension F := fun _ => inferInstance
  obtain ⟨F, A, _⟩ : ∃ (F : _ ⥤ Deg ι ⥤ 𝒜) (A : F ⊣ res), IsIso A.unit := ⟨_, J.lanAdjunction 𝒜, inferInstance⟩
  have := A.isLeftAdjoint
  exact ⟨(F.mapHomologicalComplex _).obj Z, (NatIso.mapHomologicalComplex (asIso A.unit) _).app Z,
    (F.mapHomologicalComplex _).map f ≫ (NatTrans.mapHomologicalComplex A.counit _).app Y,
    HomologicalComplex.hom_ext _ _ fun n => (A.homEquiv _ (Y.X n)).apply_symm_apply (f.f n)⟩

theorem exists_regular {B : Der ι 𝒜} (f : B ⟶ loc.obj Y) :
    ∃ (P : ModuleCochainComplex₂ ι 𝒜) (e : loc.obj P ≅ B) (g : P ⟶ Y), (∀ W n, Reg W (P.X n)) ∧ loc.map g = e.hom ≫ f := by
  revert f
  change ∀ f : B ⟶ DerivedCategory.Q.obj ((res.mapHomologicalComplex _).obj Y), ∃ (P : ModuleCochainComplex₂ ι 𝒜)
    (e : DerivedCategory.Q.obj ((res.mapHomologicalComplex _).obj P) ≅ B) (g : P ⟶ Y), _ ∧ DerivedCategory.Q.map ((res.mapHomologicalComplex _).map g) = e.hom ≫ f
  intro f
  obtain ⟨Z, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage DerivedCategory.Q B
  obtain ⟨_, s, _, g, h⟩ := DerivedCategory.right_fac (i.hom ≫ f)
  obtain ⟨X, e, u, rfl⟩ := exists_extension g
  obtain ⟨P, v, r, q, -⟩ := resolve_corners X {a | a ≤ 1} fun _ => id
  have : IsIso (DerivedCategory.Q.map ((res.mapHomologicalComplex _).map v)) := (isIso_loc v).2 q
  exact ⟨P, asIso (DerivedCategory.Q.map ((res.mapHomologicalComplex _).map v)) ≪≫ DerivedCategory.Q.mapIso e.symm ≪≫ asIso (DerivedCategory.Q.map s) ≪≫ i,
    v ≫ u, r, by simp [h]⟩

theorem exists_half (k : ι) (Y : ModuleCochainComplex₂ ι 𝒜) :
    ∃ (P : ModuleCochainComplex₂ ι 𝒜) (g : P ⟶ Y), ∀ a ≤ (1 : ι → ℕ), (a k = 0 → ((piece a).obj P).Acyclic) ∧ (a k = 1 → QuasiIso ((piece a).map g)) := by
  obtain ⟨P, g, -, q, z⟩ := resolve_corners Y {a | a ≤ 1 ∧ a k = 1} fun _ => And.left
  exact ⟨P, g, fun a l => ⟨fun e => z a fun c m h => by simpa [m.2, e] using h k, fun e => q a ⟨l, e⟩⟩⟩

end SteinbergRankThree.Picard.Slices.Cubes
