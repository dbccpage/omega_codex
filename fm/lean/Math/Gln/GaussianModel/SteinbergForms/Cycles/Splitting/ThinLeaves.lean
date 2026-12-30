import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Defs
import Gln.GaussianModel.SteinbergForms.Variety.GroundFields

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P I κ : Type} [MulAction G P]

def cut {α : Type} [SemilatticeSup α] [OrderBot α] [DecidableEq I] (A B : Finset I → α) (s t : Finset I) : α := B s ⊔ t.sup fun i => A (s.erase i)

def Regular [DecidableEq I] (A B : Finset I → Ω.Sub Unit) (ε : ℝ) : Prop :=
  ∀ s t c, t ⊆ s → c ∉ s → exc (A s ⊓ cut A B (insert c s) t) (cut A B s t) ≤ ε

variable (Ω G P I κ) in
structure Leaves where
  marks : I → Finset κ
  frame : I → κ → Frame Ω G P
  range : I → Ω.Sub Unit := fun i => (marks i).inf fun k => (frame i k).space

variable (Ω G I κ) in
structure Pick where
  cell : I → κ → Cell G
  (one two : I → Ω.Sub Unit)
  spare : I → Set Site

namespace Leaves
variable (L : Leaves Ω G P I κ) (M : κ → Frame Ω G P) (α : I → κ → Cell G) (i : I)

def sites : Set Site := ⋃ k ∈ L.marks i, (L.frame i k).sites
def space : Ω.Sub Unit := (L.marks i).inf fun k => (L.frame i k).space
def jets : ℝ := ∏ k ∈ L.marks i, (L.frame i k).unit * (α i k).area
def thinLeafRelation : Ω.Sub Unit := (L.marks i).sup fun k => (M k).D (L.frame i k) (α i k)

def picks (k : SubField Ω) : Filter (Pick Ω G I κ) := (Filter.pi fun _ : I => Filter.pi fun _ : κ => G.thin).bind fun α =>
  (Choice.general k ×ˢ Choice.general k ⊓ 𝓟 {x | x.1.sub ≤ x.2.sub ∧ x.1.spare = x.2.spare}).map
    fun x : Choice L.sites L.range (L.jets α) × Choice L.sites L.range (2 * L.jets α ·) => ⟨α, x.1.sub, x.2.sub, x.1.spare⟩

structure Off {S : Variety Ω G P} (F : S.Ground) (U : Set Site) : Prop where
  mem (i k) : L.frame i k ∈ F.frames
  off (i k) : Disjoint U (L.frame i k).sites
  apart : Pairwise fun p q : I × κ => Disjoint (L.frame p.1 p.2).sites (L.frame q.1 q.2).sites
  nonempty (i : I) : (L.marks i).Nonempty
  range (i : I) : F.const (L.range i) ∧ On (L.sites i) (L.range i) ∧ L.range i ≤ L.space i ∧ L.range i ≠ ⊥

variable [Fintype I] [DecidableEq I]

def corner (x : I → Ω.Sub Unit) (s : Finset I) : Ω.Sub Unit := univ.inf fun i => if i ∈ s then L.space i else x i

def weight : ℝ := ∏ i, L.jets α i

end Leaves

def IsForest (S : Variety Ω G P) (F : S.Ground) (M : κ → Frame Ω G P) (A B : Ω.Sub Unit) (U : Set Site) (n : ℕ) (t : ℝ) : Prop :=
  ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (X : Forest G V E) (T : V → Frame Ω G P), X.Wide S.toFrames T ∧ Fintype.card V ≤ n ∧
    (∀ v, T v ∈ F.frames ∧ (T v).sites ⊆ U ∧ ∀ a, (T v).width a ≤ t) ∧ (∀ k, ∃ v, T v = M k ∧ ∀ a, S.bound * X.load v a < (T v).width a) ∧
      A = Frame.joint T ∧ B = univ.sup fun e => X.diag T e (X.cell e)

end SteinbergForms.Cycle.Split
