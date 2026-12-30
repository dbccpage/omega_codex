import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Defs

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass

variable {F : Lin} [Tensor F] {k : SubField F} {P : Type}

variable (k P) in
abbrev FibrewiseSubspaceMap := ∀ B : Fibre k, (P → B.κ.Sub Unit) → B.κ.Sub Unit

inductive Poly (S : P → Set Site) : Set Site → FibrewiseSubspaceMap k P → Prop
  | const {T N} : k N → On T N → Poly S T fun B _ => B.c N
  | var {T} (g : Equiv.Perm Site) (p) : g '' S p ⊆ T → Poly S T fun _ y => perm g (y p)
  | sup {T I J} : Poly S T I → Poly S T J → Poly S T (I ⊔ J)
  | inf {T T₁ T₂ I J} : Poly S T₁ I → Poly S T₂ J → Disjoint T₁ T₂ → T₁ ∪ T₂ ⊆ T → Poly S T (I ⊓ J)

def Layout.parametrisedWords {X : Sys F} {T} (l : Layout X T) (N : F.Sub Unit) (I : FibrewiseSubspaceMap k P) : ℕ → ℕ → FibrewiseSubspaceMap k P
  | m, 0 => fun B _ => B.c (l.source m N)
  | 0, _ + 1 => ⊥
  | m + 1, j + 1 => l.parametrisedWords N I m (j + 1) ⊓ (fun B _ => B.c (perm (l.g m) N)) ⊔ l.parametrisedWords N I m j ⊓ fun B y => perm (l.g m) (I B y)

end SteinbergRankThree.Gauss
