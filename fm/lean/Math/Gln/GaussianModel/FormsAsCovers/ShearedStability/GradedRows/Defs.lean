import Gln.GaussianModel.Ramanujan.Module.Symmetric.Defs
import Gln.GaussianModel.Ramanujan.Module.ProductOfLines.Beilinson.Defs
import Gln.GaussianModel.FormsAsCovers.ShearedStability.GradedRows.RightDerived

noncomputable section

namespace FormsAsCovers.Shear
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Lines RamanujanBound.Axes.Large

set_option backward.isDefEq.respectTransparency false

section
variable (C : Type*) [Category C] [Preadditive C]

abbrev onPoint : C ⥤ GrMod (linesDeg 0) C where
  obj W :=
    { obj _ := W
      act _ _ := .mk' (fun x => MvPolynomial.constantCoeff x • 𝟙 W) (by simp [add_smul])
      act_of_ne _ n := (n (Subsingleton.elim ..)).elim
      act_one := by simp
      act_mul := by simp [mul_smul] }
  map f := { app _ := f }

instance : (onPoint C).Additive where

def pointEquiv : GrMod (linesDeg 0) C ≌ C :=
  .mk (GrMod.eval _ _ 0) (onPoint C) (NatIso.ofComponents (fun M => GrMod.isoMk (fun a => castIso M (Subsingleton.elim a 0)) fun a b x => by
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, x = n • 1 := ⟨x.coeff 0, x.eq_C_of_isEmpty.trans (by simp)⟩
    simp only [map_zsmul]; simp [act_comp_one M (Subsingleton.elim b 0)]) fun f => GrMod.hom_ext fun _ => (f.comm ..).symm) (.refl _)

instance : (onPoint C).IsEquivalence := (pointEquiv C).isEquivalence_inverse

def pointAdj : GrMod.eval _ _ 0 ⊣ onPoint C := (pointEquiv C).toAdjunction

instance : IsIso (pointAdj C).unit := (pointEquiv C).unitIso.isIso_hom
end

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {G' B' σ' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike σ' B'] [AddSubgroupClass σ' B'] {𝒜' : G' → σ'} [GradedRing 𝒜']
  {r : ℕ} (𝔸 : Axes 𝒜 r) {𝔸' : Axes 𝒜' r} (R : Type) [Ring R]

variable {R} in
theorem saturated_point (K : GradedComplex (linesDeg 0) R) (a) : (lines 0).Saturated K a :=
  (lines 0).saturated_of_inverts (g := 0) 1 (SetLike.one_mem_graded _) ⟨0, Ideal.subset_span ⟨0, by simp [elementary]⟩⟩
    (fun n a b _ => (castIso (K.X n) (Subsingleton.elim a b)).isIso_hom) a

open Box Signs in
def polyAdj (a : Fin r → ℤ) : (poly a).functor (ModuleCat.{0} R) ⊣ GrMod.eval _ _ a where
  unit := Signs.unit _ a
  counit := Signs.counit _ a
  left_triangle_components W := GrMod.hom_ext fun b => Signs.hom_ext fun d h => by
    obtain ⟨m, rfl, e⟩ := has_poly.1 h
    have z : (poly a).Has a 0 := has_poly.2 ⟨0, by simp⟩
    have := ι_value ((poly a).obj W) e
    dsimp at this ⊢
    rw [Signs.ι_map_assoc, this, ι_act z]; simp
  right_triangle_components := unit_counit

variable [BigLength R]

abbrev Val := (lines 0).Large R

@[irreducible] def rowRight (a : G) : Right 𝔸 (lines 0) (GrMod.eval 𝒜 (ModuleCat.{0} R) a ⋙ onPoint _) :=
  have := comp_preservesFiniteLimits (GrMod.eval 𝒜 (ModuleCat.{0} R) a) (onPoint _)
  have := comp_preservesFiniteColimits (GrMod.eval 𝒜 (ModuleCat.{0} R) a) (onPoint _)
  (nonempty_right _ _ _ fun _ h _ => h a).some

def row (a : G) : 𝔸.Large R ⥤ Val R := (rowRight 𝔸 R a).F

instance (a : G) : (row 𝔸 R a).CommShift ℤ := (rowRight 𝔸 R a).shift

instance (a : G) : (row 𝔸 R a).IsTriangulated := (rowRight 𝔸 R a).tri

instance (a : G) (ι : Type) : PreservesColimitsOfShape (Discrete ι) (row 𝔸 R a) := (rowRight 𝔸 R a).sums inferInstance

instance (a : G) : PreservesLimitsOfShape (Discrete ℕ) (row 𝔸 R a) := (rowRight 𝔸 R a).products saturated_point

variable {𝔸 R}

theorem isIso_rowRight {K : GradedComplex 𝒜 R} {a : G} (h : 𝔸.Saturated K a) : IsIso ((rowRight 𝔸 R a).η.app K) := by
  have : QuasiIso ((Axes.part 𝒜 R a).map ((𝔸.toCech R).app K)) :=
    ⟨fun j => (quasiIsoAt_iff_isIso_homologyMap ..).2 (h.isIso_HP (𝔸.saturated_cech K a) ((𝔸.toCech R).app K) j)⟩
  exact Right.isIso_of_cech _ <| inferInstanceAs <|
    IsIso (((lines 0).Q R).map (((onPoint _).mapHomologicalComplex _).map ((Axes.part 𝒜 R a).map ((𝔸.toCech R).app K))))

def rowIso {E : 𝔸.Large R} {K : GradedComplex 𝒜 R} {a : G} (e : E ≅ (𝔸.Q R).obj K) (h : 𝔸.Saturated K a) :
    (row 𝔸 R a).obj E ≅ ((lines 0).Q R).obj (((onPoint _).mapHomologicalComplex _).obj ((Axes.part 𝒜 R a).obj K)) :=
  (row 𝔸 R a).mapIso e ≪≫ (@asIso _ _ _ _ _ (isIso_rowRight h)).symm

@[simp] theorem hl_row_obj_eq (a : G) (E : 𝔸.Large R) (b j) : ((row 𝔸 R a).obj E).hl b j = E.hl a j := by
  obtain ⟨K, h, ⟨e⟩⟩ := E.exists_saturated
  rw [cohomologyLength_congr₂ (rowIso e (h a)), cohomologyLength_congr₂ e, cohomologyLength_of_saturated₂ (h a), cohomologyLength_of_saturated₂ (saturated_point _ _)]; rfl

theorem isZero_row {a : G} {E : 𝔸.Large R} : IsZero ((row 𝔸 R a).obj E) ↔ ∀ j, E.hl a j = 0 := by simp [Large.isZero_iff]

def rowTwist {a g b : G} (h : a + g = b) (E : 𝔸.Large R) : (row 𝔸 R a).obj ((𝔸.twist R g).obj E) ≅ (row 𝔸 R b).obj E := Nonempty.some <| by
  obtain ⟨K, s, ⟨e⟩⟩ := E.exists_saturated
  exact h ▸ ⟨rowIso ((Model.twist g).on e) (saturated_twist.2 (s _)) ≪≫ (rowIso e (s (a + g))).symm⟩

def rowPush (φ : Axes.Hom 𝔸' 𝔸) {a : G'} {b : G} (h : φ.deg a = b) (E : 𝔸.Large R) :
    (row 𝔸' R a).obj ((φ.push R).obj E) ≅ (row 𝔸 R b).obj E := Nonempty.some <| by
  obtain ⟨K, s, ⟨e⟩⟩ := E.exists_saturated
  exact h ▸ ⟨rowIso ((φ.model R).on e) (φ.saturated_res_iff.2 (s _)) ≪≫ (rowIso e (s (φ.deg a))).symm⟩

def rowUp [NeZero r] {e : Fin r → ℤ} (he : e ∈ box r 0) (X : (space r).Large R) :
    (row (lines r) R e).obj ((up r R).obj X) ≅ ⨁ fun b : Symmetric.Descent e => (row (space r) R b.deg).obj X :=
  have i : (Symmetric.down R e).obj ((up r R).obj X) ≅ ⨁ fun b : Symmetric.Descent e => ((space r).twist R b.deg).obj X := by
    unfold up; exact (Symmetric.componentsIso R he).app X
  (rowTwist (zero_add e) _).symm ≪≫ (rowPush (lines r).toSpace (map_zero _) _).symm ≪≫ (row _ R 0).mapIso i ≪≫ (row _ R 0).mapBiproduct _ ≪≫
    biproduct.mapIso fun b : Symmetric.Descent e => rowTwist (zero_add b.deg) X

open Box Signs

instance instDerivesForallFinOfNatNatIntMvPolynomialProdSubmoduleForallLinesCompGrModLinesDegModuleCatEvalFunctorPoly (a : Fin r → ℤ) : Derives (lines 0) (lines r) (GrMod.eval _ _ 0 ⋙ (poly a).functor (ModuleCat.{0} R)) :=
  (derives_iff ..).2 fun K z => isZero_poly a (W := (Axes.part _ R 0).obj K) fun n =>
    (cohomologyLength_of_saturated₂ (saturated_point K 0) n).symm.trans (Large.isZero_iff.1 z ..)

variable (r R)

def const (a : Fin r → ℤ) : Val R ⥤ (lines r).Large R := derive _ _ (GrMod.eval _ _ 0 ⋙ (poly a).functor (ModuleCat.{0} R))

instance (a) : (const r R a).CommShift ℤ := inferInstanceAs ((derive ..).CommShift ℤ)

instance (a) : (const r R a).IsTriangulated := inferInstanceAs (derive ..).IsTriangulated

theorem exists_constAdj (a) : ∃ j : const r R a ⊣ row (lines r) R a, IsIso j.unit := by
  obtain ⟨j, -, h⟩ := (rowRight (lines r) R a).exists_adj ((pointAdj _).comp (polyAdj R a))
  refine ⟨j, h (fun M => ?_) fun K => isIso_rowRight ((poly a).saturated ((Axes.part _ R 0).obj K) (by simp))⟩
  have i W : IsIso ((polyAdj R a).unit.app W) := inferInstanceAs (IsIso ((poly a).ι W a 0))
  rw [Adjunction.comp_unit_app]; exact IsIso.comp_isIso' (NatIso.isIso_app_of_isIso _ M) (@Functor.map_isIso _ _ _ _ _ _ (onPoint _) _ (i _))

def constAdj (a) : const r R a ⊣ row (lines r) R a := (exists_constAdj r R a).choose

instance (a) : IsIso (constAdj r R a).unit := (exists_constAdj r R a).choose_spec

instance (a) : (const r R a).Full := (constAdj r R a).fullyFaithfulLOfIsIsoUnit.full

instance (a) : (const r R a).Faithful := (constAdj r R a).fullyFaithfulLOfIsIsoUnit.faithful

variable {r R}

theorem vanishes_const (a : Fin r → ℤ) (j : Fin r) (W : Val R) : Vanishes j (a j - 1) ((const r R a).obj W) := fun b e n => by
  have : Vanishes j (-1) (((lines r).twist R a).obj ((const r R a).obj W)) := Box.vanishes (c := -1) (.inl rfl) fun b m e n => by
    rw [cohomologyLength_twist₂]
    exact (cohomologyLength_congr₂ ((model ..).on W.complexIso) ..).trans <| cohomologyLength_poly_of_not_le (a := a) ((Axes.part _ R 0).obj W.cx)
      (fun i => by have := mem_box.1 m i; simp; omega) (fun l => by have := l j; simp at this; omega) n
  simpa using this (b - a) (by simp [e]) n

end FormsAsCovers.Shear
