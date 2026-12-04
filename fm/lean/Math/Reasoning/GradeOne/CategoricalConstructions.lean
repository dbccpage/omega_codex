import Regression
import DerivedCategory
import DGCategory
import DendroidalSet
import ModelCategory

open HigherCategoryTheory

namespace Reasoning.GradeOne.CategoricalConstructions
universe u v w u' v' w'

-- OWE-4475
theorem composite_iso2 {H : Type v} {F : H → H → Type w}
    {C : HomCategory H F} {f g h : H} (i : Iso2 C f g) (j : Iso2 C g h) :
    C.vcomp (C.vcomp i.hom j.hom) (C.vcomp j.inv i.inv) = C.id2 f ∧
    C.vcomp (C.vcomp j.inv i.inv) (C.vcomp i.hom j.hom) = C.id2 h :=
  ⟨(i.trans j).hom_inv_id, (i.trans j).inv_hom_id⟩

-- OWE-4484
theorem closed_degree_zero_category {O : Type u} (C : DGCategory.{u,v} O) :
    ∃ D : Category.{u,v} O, ∀ X Y, D.Hom X Y = C.ClosedHom0 X Y :=
  ⟨C.Z0, fun _ _ => rfl⟩

-- OWE-4490
theorem contracted_inputs {Colour : Type u} (T : GraftedTree Colour) :
    (contractInnerEdge T).arity = T.p + T.q - 1 ∧
    (contractInnerEdge T).inputs.length = T.p + T.q - 1 :=
  ⟨rfl, (contractInnerEdge T).arity_eq⟩

-- OWE-4492
theorem chain_maps {O : Type u} {A : AdditiveCategory.{u,v} O}
    {C D E : ChainComplex A} (f : ChainMap C D) (g : ChainMap D E) :
    (∀ n, (idChainMap C).f n = A.cat.id (C.X n)) ∧
    (∀ n, (compChainMap f g).f n = A.cat.comp (f.f n) (g.f n)) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

-- OWE-4495
theorem identity_pseudofunctor {O : Type u} (B : Bicategory.{u,v,w} O) :
    ∃ F : Pseudofunctor B B, F.obj = id ∧
      (∀ {X Y Z} (f : B.Hom X Y) (g : B.Hom Y Z),
        HEq (F.compositor f g) (Iso2.refl (B.homCat X Z) (B.hcomp1 f g))) ∧
      (∀ X, HEq (F.unitor X) (Iso2.refl (B.homCat X X) (B.id1 X))) :=
  ⟨Pseudofunctor.id B, rfl, fun _ _ => HEq.rfl, fun _ => HEq.rfl⟩

section
variable {O : Type u} {O' : Type u'} {B : Bicategory.{u,v,w} O} {D : Bicategory.{u',v',w'} O'}
variable {F G : Pseudofunctor B D} {σ τ ρ : PseudoNatTrans F G}

-- OWE-4496
theorem identity_modification (σ : PseudoNatTrans F G) :
    ∃ μ : Modification σ σ, ∀ X, μ.mod2 X = (D.homCat _ _).id2 (σ.comp1 X) :=
  ⟨Modification.id σ, fun _ => rfl⟩

-- OWE-4497
theorem composite_modification (μ : Modification σ τ) (ν : Modification τ ρ) :
    ∃ ξ : Modification σ ρ, ∀ X, ξ.mod2 X = (D.homCat _ _).vcomp (μ.mod2 X) (ν.mod2 X) :=
  ⟨Modification.vcomp μ ν, fun _ => rfl⟩
end

-- OWE-4498
theorem identity_two_natural {O : Type u} (C : Strict2Category O) :
    ∃ η : Strict2NatTrans C, ∀ X, η.comp1 X = C.id1 X :=
  ⟨Strict2NatTrans.id C, fun _ => rfl⟩

-- OWE-4499
theorem factor_identity {O : Type u} {C : Category O} (M : ModelStructure C) (X : O) :
    Nonempty (AcyclicCofibrationFibrationFactorization M (C.id X)) :=
  ⟨identity_factorization M X⟩

-- OWE-4501
theorem composite_iso {O : Type u} {C : Category O} {X Y Z : O} (i : Iso C X Y) (j : Iso C Y Z) :
    C.comp (C.comp i.hom j.hom) (C.comp j.inv i.inv) = C.id X ∧
    C.comp (C.comp j.inv i.inv) (C.comp i.hom j.hom) = C.id Z :=
  ⟨(i.trans j).hom_inv_id, (i.trans j).inv_hom_id⟩

-- OWE-4505
theorem unary_operad_category (O : ColouredOperad.{u}) :
    ∃ C : Category O.Colour, ∀ X Y, C.Hom X Y = O.Op [X] Y :=
  ⟨O.toCategory, fun _ _ => rfl⟩

-- OWE-4506
theorem twisted_boolean_model :
    (∀ a b : Bool, boolCategory.comp (X := ()) (Y := ()) (Z := ()) a b = a.xor b) ∧
    (twistedUnitMonoidal.associator () () ()).hom = false ∧
    (twistedUnitMonoidal.leftUnitor ()).hom = true ∧
    (twistedUnitMonoidal.rightUnitor ()).hom = true ∧
    (type_of% twistedUnitMonoidal.pentagon) ∧ (type_of% twistedUnitMonoidal.triangle) :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, twistedUnitMonoidal.pentagon, twistedUnitMonoidal.triangle⟩

end Reasoning.GradeOne.CategoricalConstructions
