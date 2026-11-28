import OmegaCodexEschaton.Observation

/-! Which observations survive changes of representative in one or both inputs? -/
set_option autoImplicit false
namespace OmegaCodexEschaton.ObserverPairs

open OmegaCodexEschaton.Observation
open OmegaCodex.ZeroEquivalence (UnaryDescends BinaryDescends BinaryCongruent)
universe u v w z
variable {X : Type u} {R : Type v} {Y : Type w} {Z : Type z}

theorem descendMod_exists_iff (O : Observer X R) (f : X → Y) (S : Setoid Y) :
    UnaryDescends (obsSetoid O) (fun x => Quotient.mk S (f x)) ↔
      ∀ x y, ZeroRel O x y → S.r (f x) (f y) :=
  (descends_iff O (fun x => Quotient.mk S (f x))).trans
    ⟨fun h x y hxy => Quotient.exact (h x y hxy),
     fun h x y hxy => Quotient.sound (h x y hxy)⟩

theorem pair_descend_exists_iff (O : Observer X R) (f : X → Y) (g : X → Z) :
    UnaryDescends (obsSetoid O) (fun x => (f x, g x)) ↔
      UnaryDescends (obsSetoid O) f ∧ UnaryDescends (obsSetoid O) g :=
  OmegaCodex.ZeroEquivalence.pair_descends_iff (obsSetoid O) f g

theorem view_descends_pair_blocked (O : Observer X R) (f : X → Y) (g : X → Z)
    (hf : ClassConstant O f) {x y : X} (hxy : ZeroRel O x y) (hg : g x ≠ g y) :
    UnaryDescends (obsSetoid O) f ∧ ¬ UnaryDescends (obsSetoid O) (fun x => (f x, g x)) :=
  OmegaCodex.ZeroEquivalence.localGreenGlobalRed_pair_obstruction (obsSetoid O) f g hf hxy hg

def DeltaConstant (O : Observer X R) := BinaryCongruent (obsSetoid O) O.delta

theorem cross_delta_iff (O : Observer X R) (P : Observer X Y) :
    BinaryDescends (obsSetoid O) P.delta ↔ BinaryCongruent (obsSetoid O) P.delta :=
  OmegaCodex.ZeroEquivalence.binary_descends_iff (obsSetoid O) P.delta

theorem deltaDescendMod_exists_iff (O : Observer X R) (S : Setoid R) :
    BinaryDescends (obsSetoid O) (fun x y => Quotient.mk S (O.delta x y)) ↔
      ∀ a b c d, ZeroRel O a b → ZeroRel O c d → S.r (O.delta a c) (O.delta b d) :=
  (OmegaCodex.ZeroEquivalence.binary_descends_iff (obsSetoid O) _).trans
    ⟨fun h a b c d hab hcd => Quotient.exact (h a b c d hab hcd),
     fun h a b c d hab hcd => Quotient.sound (h a b c d hab hcd)⟩

def collapseAllObs : Observer Bool Bool where
  delta x _ := x
  Zero _ := True
  zero_refl _ := trivial
  zero_symm _ := trivial
  zero_trans _ _ := trivial

theorem collapse_no_delta : ¬ BinaryDescends (obsSetoid collapseAllObs) collapseAllObs.delta :=
  fun h => Bool.noConfusion ((cross_delta_iff _ _).mp h true false true false trivial trivial)

theorem collapse_no_identity : ¬ UnaryDescends (obsSetoid collapseAllObs) (id : Bool → Bool) :=
  fun h => Bool.noConfusion ((descends_iff collapseAllObs id).mp h true false trivial)

theorem own_does_not_imply_cross :
    DeltaConstant (kernelObs (id : Bool → Bool)) ∧
      ¬ BinaryCongruent (obsSetoid collapseAllObs) (kernelObs (id : Bool → Bool)).delta := by
  constructor
  · intro a b c d hab hcd
    exact Prod.ext hab hcd
  · intro h
    exact Bool.noConfusion (congrArg Prod.fst (h true false true false trivial trivial))

theorem subsingleton_delta_constant [Subsingleton X] (O : Observer X R) : DeltaConstant O := by
  intro a b c d _ _
  cases Subsingleton.elim a b
  cases Subsingleton.elim c d
  rfl

theorem subsingleton_view_constant [Subsingleton X] (O : Observer X R) (f : X → Y) :
    ClassConstant O f := fun x y _ => congrArg f (Subsingleton.elim x y)

#print axioms descendMod_exists_iff
#print axioms pair_descend_exists_iff
#print axioms view_descends_pair_blocked
#print axioms DeltaConstant
#print axioms cross_delta_iff
#print axioms deltaDescendMod_exists_iff
#print axioms collapseAllObs
#print axioms collapse_no_delta
#print axioms collapse_no_identity
#print axioms own_does_not_imply_cross
#print axioms subsingleton_delta_constant
#print axioms subsingleton_view_constant

end OmegaCodexEschaton.ObserverPairs
