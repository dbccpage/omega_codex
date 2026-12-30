import Gln.GaussianModel.Ramanujan.LengthCategory.Freyd.Basic
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits ZeroObject Opposite
universe v u
variable {P : Type u} [Category.{v} P] [Preadditive P] {D : Type*} [Category D] [Abelian D] (F : P ⥤ D) [F.Additive]
  {K : Type*} [Semiring K]

namespace Freyd
variable {X Y : Freyd P} {T : P}
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def liftMap (f : X ⟶ Y) : cokernel (F.map X.rel) ⟶ cokernel (F.map Y.rel) :=
  cokernel.desc _ (F.map (Hom.out f) ≫ cokernel.π _) (by
    obtain ⟨r, h⟩ := Hom.out_rel f
    rw [← F.map_comp_assoc, ← h]; simp)

@[reassoc (attr := simp)] theorem π_liftMap (g : X.G ⟶ Y.G) (h) : cokernel.π _ ≫ liftMap F (homMk g h) = F.map g ≫ cokernel.π _ := by
  obtain ⟨k, e⟩ : ∃ k, Hom.out (homMk g h) = g + k ≫ Y.rel := Hom.mk_eq.1 (Hom.mk_out (Hom.mk g h))
  simp [liftMap, e]

abbrev lift : Freyd P ⥤ D where
  obj X := cokernel (F.map X.rel)
  map := liftMap F
  map_id _ := by ext; simp [id_def]
  map_comp := forall_hom.2 fun _ _ => forall_hom.2 fun _ _ => by ext; simp [homMk_comp]

instance : (lift F).Additive := ⟨fun {X Y f g} => by
  obtain ⟨⟨f, a, rfl⟩, g, b, rfl⟩ := And.intro (exists_homMk f) (exists_homMk g)
  rw [homMk_add, ← cancel_epi (cokernel.π _)]
  exact (π_liftMap F (f + g) _).trans (by simp)⟩

instance [Linear K P] [Linear K D] [F.Linear K] : (lift F).Linear K :=
  ⟨forall_hom.2 fun _ _ _ => by rw [← cancel_epi (cokernel.π _)]; simp [smul_homMk]⟩

variable [HasFiniteBiproducts P]

def liftIso : of P ⋙ lift F ≅ F := .symm <|
  NatIso.ofComponents (fun T => @asIso _ _ _ _ (cokernel.π (F.map (0 : 0 ⟶ T))) (cokernel.π_of_zero (F.map_zero ..)))
    fun {S T} f => (π_liftMap F (X := ⟨(0 : 0 ⟶ S)⟩) (Y := ⟨(0 : 0 ⟶ T)⟩) f _).symm

instance : PreservesFiniteColimits (lift F) := by
  have {X Y : Freyd P} (f : X ⟶ Y) : PreservesColimit (parallelPair f 0) (lift F) := by
    obtain ⟨g, h, rfl⟩ := exists_homMk f
    have e : cokernel.π _ ≫ liftMap F (Y.cokernelProj g) = cokernel.π _ := by simp [cokernelProj]
    have := epi_of_epi_fac e
    refine preservesColimit_of_preserves_colimit_cocone (isColimitCokernel g h) <|
      (isColimitMapCoconeCoforkEquiv' _ _).symm <| CokernelCofork.IsColimit.ofπ' _ _ fun k hk =>
        ⟨cokernel.desc _ (cokernel.π _ ≫ k) ?_, (cancel_epi (cokernel.π _)).1 (((reassoc_of% e) _).trans (cokernel.π_desc ..))⟩
    have := cokernel.π _ ≫= hk
    simp only [π_liftMap_assoc] at this
    simp [biprod.desc_eq, this]
  have : HasCoequalizers (Freyd P) := Preadditive.hasCoequalizers_of_hasCokernels
  exact (lift F).preservesFiniteColimits_of_preservesCokernels

section
variable (G : Freyd P ⥤ D) [G.Additive] [PreservesFiniteColimits G] {H : Freyd P ⥤ D}

theorem exact_map_π (X : Freyd P) : (ShortComplex.mk (G.map ((of P).map X.rel)) (G.map X.π) (by simp [← G.map_comp])).Exact :=
  ShortComplex.exact_of_g_is_cokernel _ (isColimitCoforkMapOfIsColimit' G _ X.isColimitπ)

theorem preservesFiniteLimits_of_comp [HasKernels P] [PreservesFiniteLimits (of P ⋙ G)] : PreservesFiniteLimits G := by
  suffices G.PreservesMonomorphisms from
    have := G.preservesHomology_of_preservesMonos_and_cokernels
    G.preservesFiniteLimits_of_preservesHomology
  refine ⟨fun {X Y} f _ => Preadditive.mono_of_cancel_zero _ fun x hx => ?_⟩
  obtain ⟨g, h, rfl⟩ := exists_homMk f
  obtain ⟨_, a, _, x', e⟩ := surjective_up_to_refinements_of_epi (G.map X.π) x
  obtain ⟨_, b, _, y, e'⟩ := (exact_map_π G Y).exact_up_to_refinements (x' ≫ G.map ((of P).map g)) (by
    dsimp only
    rw [Category.assoc, ← G.map_comp, ← π_homMk g h, G.map_comp, ← reassoc_of% e, hx, comp_zero])
  let d := biprod.desc g (-Y.rel)
  have k : (ShortComplex.mk (G.map ((of P).map (kernel.ι d))) (G.map ((of P).map d)) (by simp [← Functor.map_comp])).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (isLimitOfHasKernelOfPreservesLimit (of P ⋙ G) d)
  dsimp only at y e'
  obtain ⟨_, c, _, z, e''⟩ := k.exact_up_to_refinements
    (b ≫ x' ≫ G.map ((of P).map biprod.inl) + y ≫ G.map ((of P).map biprod.inr)) (by simp [← Functor.map_comp, d, e'])
  have w : (of P).map (kernel.ι d ≫ biprod.fst) ≫ X.π = 0 := by
    apply zero_of_comp_mono (homMk g h)
    rw [Category.assoc, π_homMk, ← Functor.map_comp_assoc, of_π_eq_zero]
    have : biprod.fst ≫ g = d + biprod.snd ≫ Y.rel := by ext <;> simp [d]
    exact ⟨kernel.ι d ≫ biprod.snd, by simp [this]⟩
  have := e'' =≫ G.map ((of P).map biprod.fst ≫ X.π)
  simp only [Category.assoc, Preadditive.add_comp, ← G.map_comp, ← (of P).map_comp_assoc, w] at this
  exact zero_of_epi_comp (c ≫ b ≫ a) (by simpa [e] using this)

variable {G}

omit [G.Additive] in
theorem natTrans_ext {α β : G ⟶ H} (h : ∀ T, α.app ((of P).obj T) = β.app ((of P).obj T)) : α = β := by
  ext X; rw [← cancel_epi (G.map X.π), α.naturality, β.naturality, h]

theorem exists_extend [H.Additive] (α : ∀ T, G.obj ((of P).obj T) ⟶ H.obj ((of P).obj T))
    (n : ∀ {S T} (f : S ⟶ T), G.map ((of P).map f) ≫ α T = α S ≫ H.map ((of P).map f)) :
    ∃ β : G ⟶ H, ∀ T, β.app ((of P).obj T) = α T := by
  have (X : Freyd P) : ∃ b : G.obj X ⟶ H.obj X, ∀ T (x : (of P).obj T ⟶ X), G.map x ≫ b = α T ≫ H.map x := by
    obtain ⟨b, e⟩ : ∃ b, G.map X.π ≫ b = α _ ≫ H.map X.π :=
      (exact_map_π G X).desc' _ (by simp [reassoc_of% n, ← H.map_comp])
    exact ⟨b, fun T x => by obtain ⟨g, rfl⟩ := exists_gen x; simp [e, reassoc_of% n]⟩
  choose b e using this
  exact ⟨⟨b, fun X Y f => by rw [← cancel_epi (G.map X.π), ← G.map_comp_assoc, e, reassoc_of% e, H.map_comp]⟩,
    fun T => by simpa using e _ T (𝟙 _)⟩

end

instance [HasKernels P] [PreservesFiniteLimits F] : PreservesFiniteLimits (lift F) :=
  have := preservesFiniteLimits_of_natIso (liftIso F).symm
  preservesFiniteLimits_of_comp _

scoped instance opLinear {C : Type*} [Category C] [Preadditive C] [Linear K C] : Linear K Cᵒᵖ where
  homModule X Y :=
    letI : SMul K (X ⟶ Y) := ⟨fun c f => (c • f.unop).op⟩
    Function.Injective.module K (unopHom X Y) Quiver.Hom.unop_inj fun _ _ => rfl
  smul_comp _ _ _ c f g := Quiver.Hom.unop_inj (Linear.comp_smul _ _ _ g.unop c f.unop)
  comp_smul _ _ _ f c g := Quiver.Hom.unop_inj (Linear.smul_comp _ _ _ c g.unop f.unop)

scoped instance opBiproducts {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C] : HasFiniteBiproducts Cᵒᵖ :=
  .of_hasFiniteProducts

variable (P) in
abbrev Ker := (Freyd Pᵒᵖ)ᵒᵖ

instance : HasKernels (Ker P) :=
  have : HasCoequalizers (Freyd Pᵒᵖ) := Preadditive.hasCoequalizers_of_hasCokernels
  inferInstance

end Freyd

open Freyd (Ker)
open scoped Freyd

variable (P) in
def Formula : Type max u v := Freyd (Ker P)

namespace Formula
instance instCategory : Category.{v} (Formula P) := (inferInstance : Category (Freyd (Ker P)))
variable [HasFiniteBiproducts P]
instance : Abelian (Formula P) := (inferInstance : Abelian (Freyd (Ker P)))
instance instLinear [Linear K P] : Linear K (Formula P) := (inferInstance : Linear K (Freyd (Ker P)))

variable (P) in
def of : P ⥤ Formula P := (Freyd.of Pᵒᵖ).rightOp ⋙ Freyd.of (Ker P)

instance : (of P).Additive := inferInstanceAs ((Freyd.of Pᵒᵖ).rightOp ⋙ Freyd.of (Ker P)).Additive
instance : (of P).Full := inferInstanceAs ((Freyd.of Pᵒᵖ).rightOp ⋙ Freyd.of (Ker P)).Full
instance : (of P).Faithful := inferInstanceAs ((Freyd.of Pᵒᵖ).rightOp ⋙ Freyd.of (Ker P)).Faithful

instance [Linear K P] : (of P).Linear K :=
  have : (Freyd.of Pᵒᵖ).rightOp.Linear K := ⟨fun f c => Quiver.Hom.unop_inj ((Freyd.of Pᵒᵖ).map_smul c f.op)⟩
  inferInstanceAs (((Freyd.of Pᵒᵖ).rightOp ⋙ Freyd.of (Ker P)).Linear K)

def lift : Formula P ⥤ D := Freyd.lift (Freyd.lift F.op).leftOp

instance : (lift F).Additive := inferInstanceAs (Freyd.lift (Freyd.lift F.op).leftOp).Additive
instance : PreservesFiniteColimits (lift F) := inferInstanceAs (PreservesFiniteColimits (Freyd.lift (Freyd.lift F.op).leftOp))

instance : PreservesFiniteLimits (lift F) :=
  have := preservesFiniteLimits_leftOp (Freyd.lift F.op)
  inferInstanceAs (PreservesFiniteLimits (Freyd.lift (Freyd.lift F.op).leftOp))

instance [Linear K P] [Linear K D] [F.Linear K] : (lift F).Linear K :=
  have : F.op.Linear K := ⟨fun f c => Quiver.Hom.unop_inj (F.map_smul c f.unop)⟩
  have : (Freyd.lift F.op).leftOp.Linear K := ⟨fun f c => Quiver.Hom.op_inj ((Freyd.lift F.op).map_smul c f.unop)⟩
  inferInstanceAs ((Freyd.lift (Freyd.lift F.op).leftOp).Linear K)

def liftIso : of P ⋙ lift F ≅ F :=
  Functor.isoWhiskerLeft (Freyd.of Pᵒᵖ).rightOp (Freyd.liftIso (Freyd.lift F.op).leftOp) ≪≫ (NatIso.unop (Freyd.liftIso F.op)).symm

variable {G H : Formula P ⥤ D} [PreservesFiniteColimits G] [PreservesFiniteLimits H]

theorem natTrans_ext {α β : G ⟶ H} (h : ∀ T, α.app ((of P).obj T) = β.app ((of P).obj T)) : α = β := by
  revert G H
  show ∀ {G H : Freyd (Ker P) ⥤ D} [PreservesFiniteColimits G] [PreservesFiniteLimits H] {α β : G ⟶ H}, _ → α = β
  intro G H _ _ α β h
  have := comp_preservesFiniteLimits (Freyd.of (Ker P)) H
  have := preservesFiniteColimits_rightOp (Freyd.of (Ker P) ⋙ H)
  have : (Functor.whiskerLeft (Freyd.of _) α).rightOp = (Functor.whiskerLeft (Freyd.of _) β).rightOp :=
    Freyd.natTrans_ext fun T => Quiver.Hom.unop_inj (h T.unop)
  exact Freyd.natTrans_ext fun T => Quiver.Hom.op_inj (congr_app this T.unop)

theorem exists_extend [G.Additive] [H.Additive] (α : of P ⋙ G ⟶ of P ⋙ H) : ∃ β : G ⟶ H, ∀ T, β.app ((of P).obj T) = α.app T := by
  revert G H
  show ∀ {G H : Freyd (Ker P) ⥤ D} [PreservesFiniteColimits G] [PreservesFiniteLimits H] [G.Additive] [H.Additive], _
  intro G H _ _ _ _ α
  have := comp_preservesFiniteLimits (Freyd.of (Ker P)) H
  have := preservesFiniteColimits_rightOp (Freyd.of (Ker P) ⋙ H)
  obtain ⟨β, b⟩ := Freyd.exists_extend (G := (Freyd.of (Ker P) ⋙ H).rightOp) (H := (Freyd.of (Ker P) ⋙ G).rightOp)
    (fun T => (α.app T.unop).op) fun f => Quiver.Hom.unop_inj (α.naturality f.unop).symm
  obtain ⟨γ, c⟩ := Freyd.exists_extend (G := G) (H := H) (fun T => (β.app T.unop).unop)
    fun f => Quiver.Hom.op_inj (β.naturality f.unop).symm
  exact ⟨γ, fun T => (c _).trans (Quiver.Hom.op_inj (b (op T)))⟩

def IsKernel (A : Formula P) : Prop := ∃ (Q Q' : P) (f : Q ⟶ Q'), Nonempty (A ≅ kernel ((of P).map f))

theorem isKernel_ker (X : Ker P) : IsKernel (P := P) ((Freyd.of (Ker P)).obj X) :=
  ⟨_, _, X.unop.rel.unop, ⟨(isLimitForkMapOfIsLimit' (Freyd.of (Ker P)) _
    (CokernelCofork.IsColimit.ofπOp _ _ X.unop.isColimitπ)).conePointUniqueUpToIso (limit.isLimit _)⟩⟩

theorem isKernel_of (Q : P) : IsKernel ((of P).obj Q) := isKernel_ker _

theorem exists_resolution (A : Formula P) : ∃ (K₂ K₁ K₀ : Formula P) (i : K₂ ⟶ K₁) (d : K₁ ⟶ K₀) (p : K₀ ⟶ A) (a : i ≫ d = 0)
    (b : d ≫ p = 0), IsKernel K₂ ∧ IsKernel K₁ ∧ IsKernel K₀ ∧ Mono i ∧ (ShortComplex.mk _ _ a).Exact ∧
    (ShortComplex.mk _ _ b).Exact ∧ Epi p :=
  let X : Freyd (Ker P) := A
  ⟨_, _, _, (Freyd.of (Ker P)).map (kernel.ι X.rel), (Freyd.of (Ker P)).map X.rel, X.π, _, _, isKernel_ker _, isKernel_ker _,
    isKernel_ker _, (Freyd.of (Ker P)).map_mono _, Freyd.exact_kernel X.rel, X.exact_π, inferInstanceAs (Epi X.π)⟩

theorem exists_subquotient (A : Formula P) : ∃ (B : Formula P) (Q : P) (p : B ⟶ A) (i : B ⟶ (of P).obj Q), IsKernel B ∧ Epi p ∧ Mono i := by
  obtain ⟨_, _, B, _, _, p, _, _, -, -, h, -, -, -, e⟩ := exists_resolution A
  have ⟨Q, _, _, ⟨j⟩⟩ := h
  exact ⟨B, Q, p, j.hom ≫ kernel.ι _, h, e, inferInstance⟩

end Formula
end RamanujanBound
