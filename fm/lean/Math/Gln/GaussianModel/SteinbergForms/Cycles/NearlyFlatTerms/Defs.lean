import Gln.GaussianModel.SteinbergForms.Cycles.PathPairs
import Gln.GaussianModel.SteinbergForms.Cycles.RelationLimits.ApproximateRelation

noncomputable section
namespace SteinbergForms.Cycle
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter MeasureTheory
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P]

def Modular (E : Ω.Sub Unit) (l : List (Ω.Sub Unit)) (η : ℝ) (f : Ω.Sub Unit → ℝ) : Prop :=
  letI L := latticeClosure ((E ⊓ ·) '' {D | D ∈ ⊥ :: l}); ∀ a ∈ L, ∀ b ∈ L, f (a ⊓ b) + f (a ⊔ b) ≤ f a + f b + η

def links (T : Stop Ω G P Unit) (l : List (Stop Ω G P Unit)) (N : Tuple Ω G P Unit) (g : G) : List (Ω.Sub Unit) :=
  edges T l ++ [(l.getLastD T).edgeDiagonal N id fun _ => g]

def HasShape (l : List (Stop Ω G P Unit)) (w : List ℝ) : Prop := l.Forall₂ (fun T w => ∀ i a, (T.frame i).width a = w) w

def _root_.SteinbergForms.Sheaf.through (Y : Sheaf Ω G P Unit) (M : Frame Ω G P) (E : Sheaf Ω G P Bool) : Term Ω G P Unit Unit where
  frame _ := E.frame true
  disjoint _ _ n := (n rfl).elim
  cell _ := E.cell true
  source := Y.space ⊓ M.space ⊓ (E.frame false).space
  rel := Y.space ⊓ M.space ⊓ E.space ⊓ (Y.rel ⊔ M.D (Y.frame ()) (Y.cell ()) ⊔ M.D (E.frame false) (E.cell false) ⊔ E.rel)

variable (Ω G P) in
structure Bridge where
  n : ℕ
  coeff : Fin n → ℝ
  bundle : Fin n → Sheaf Ω G P Bool
  root : Frame Ω G P
  path : List (Stop Ω G P Unit)
  base : Set Site

def Bridge.sites (B : Bridge Ω G P) : Set Site := B.base ∪ B.root.sites ∪ sitesOf B.path

variable {S : Variety Ω G P}

structure Bridge.Valid (B : Bridge Ω G P) (k : S.Ground) (v w : ℝ) (l : List ℝ) : Prop where
  countable : B.base.Countable
  bundle (c) : (B.bundle c).IsBundle k v ∧ (B.bundle c).LiesOn B.base
  root : B.root ∈ k.frames ∧ Disjoint B.base B.root.sites ∧ ∀ a, B.root.width a = w
  path : ∃ u, IsPath k u (B.base ∪ B.root.sites) B.path
  widths : HasShape B.path (w :: l)
  rel_le (c) : (B.bundle c).rel ≤ (B.bundle c).space

structure Term.NearlyFlat (Y : Term Ω G P Unit Unit) (F : S.Ground) (U : Set Site) (v : ℝ) (L : ℕ) (s η : ℝ) : Prop where
  valid : Y.Valid F U
  slim : Y.IsSlim F v
  size : exc Y.top Y.rel ≤ s
  modular {p} : IsPath F v U p → p.length ≤ L →
    Modular (spaces (Y.toStop :: p)) (edges Y.toStop p) (η * s * units p) fun ξ => exc (Y.top ⊓ spaces p) (Y.rel ⊔ ξ)

end SteinbergForms.Cycle
