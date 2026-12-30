import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic
import Gln.GaussianModel.SteinbergRankThree.Adic.BoundedOperators

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField SteinbergRankThree
open GaussianFoundations.Laurent (Op)

variable {k K : Lin} {R : Type} [Ring R]

namespace Absolute

structure Rep (k : Lin) [Ranked k] where
  N : Lin
  [ranked : Ranked N]
  act : Op k →+* Op N
  norm_act (b) : ‖act b‖ = ‖b‖

attribute [instance] Rep.ranked

variable [Sited k] [Sited K]

def Rep.Within (Q : Rep k) (S : Set Site) (r : Op Q.N) : Prop := ∀ b : Op k, On Sᶜ b.graph → Commute r (Q.act b)

structure Joint (Q : Rep k) (j : SitedFieldEmbedding k K) (graph : R → K.Sub (Unit ⊕ Unit)) (rank : R → ℝ) where
  N : Lin
  [ranked : Ranked N]
  old : Op Q.N →+* Op N
  act : R →+* Op N
  norm_baseMap (r) : ‖old r‖ = ‖r‖
  norm_act (a) : ‖act a‖ = rank a
  act_const {a} {b : Op k} : graph a = j b.graph → act a = old (Q.act b)
  commute {S : Set Site} {r a} : S.Countable → Q.Within S r → On Sᶜ (graph a) → Commute (old r) (act a)

attribute [instance] Joint.ranked

def Joins (j : SitedFieldEmbedding k K) (graph : R → K.Sub (Unit ⊕ Unit)) (rank : R → ℝ) : Prop := ∀ Q : Rep k, Nonempty (Joint Q j graph rank)

end Absolute

def Absolute [Sited k] [Sited K] (j : SitedFieldEmbedding k K) : Prop := Absolute.Joins j Op.graph (‖·‖)

def AbsoluteOver [Tensor k] [Sited K] {C : SubField k} (e : PartialFieldEmb C K) : Prop := Absolute (e.after C.incl fun _ _ => C.incl_mem)

variable [Sited k] [Tensor K] [ValuedField K]

def Absolute.integers (C : SubField K) : Subring (Bop K) where
  carrier := {a | Divisible 0 (Bop.val a) ∧ C (Bop.val a).graph}
  zero_mem' := ⟨.zero, Class.HasMap.zero⟩
  one_mem' := ⟨.one, Class.HasMap.one⟩
  neg_mem' h := ⟨h.1.neg, Class.HasMap.neg h.2⟩
  add_mem' h l := ⟨h.1.add l.1, Class.HasMap.add h.2 l.2⟩
  mul_mem' h l := ⟨by simpa using h.1.mul l.1, Class.HasMap.comp h.2 l.2⟩

def ValuedFlat (j : SitedFieldEmbedding k K) (C : SubField K) : Prop := ∀ ⦃θ : ℝ⦄, 0 < θ →
  Absolute.Joins j (fun a : Absolute.integers C => (Bop.val a.1).graph) fun a => len a.1.lattice (ball θ) / θ

def IsTrivialValuationOn (j : SitedFieldEmbedding k K) : Prop :=
  ∀ ⦃θ : ℝ⦄, 0 < θ → ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) (X : k.Sub ι), test θ f (j X) = rk (X.map f)

end SteinbergForms
