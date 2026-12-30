import Gln.GaussianModel.Ramanujan.Lattice.PerfectAffine
import Gln.GaussianModel.Ramanujan.Lattice.Defs

noncomputable section

namespace RamanujanBound

open scoped MatrixGroups

variable {F : Local} {k S : Type} [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] {n : ℕ}

variable (F k) in
def Local.ϖK : F.UnramifiedCompletion k := algebraMap (F.W k) _ (Witt.ϖ _)

namespace Affine

variable (A : Affine k F.p S)

def Reg (v : S → F.UnramifiedCompletion k) : Prop :=
  ∃ (N : ℕ) (w : S → F.W k), (∀ i, (fun s => (w s).coeff i) ∈ A.ring) ∧ ∀ s ∈ A.pts, algebraMap _ _ (w s) = F.ϖK k ^ N * v s

def RegVec (v : S → Fin n → F.UnramifiedCompletion k) : Prop := ∀ i, A.Reg (v · i)

def RegLat (L : S → F.WLat k n) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (v : ι → S → Fin n → F.UnramifiedCompletion k), (∀ j, A.RegVec (v j)) ∧ ∀ s ∈ A.pts, (L s).sub = .span _ (.range (v · s))

structure Family (m : S → Marked F k n) : Prop where
  lower : A.RegLat fun s => (m s).pair.lower
  x : A.RegVec fun s => (m s).x
  y : A.RegVec fun s => (m s).y

end Affine

namespace Pair

structure IsForm (T : Set (Pair F k n)) (a b : ℕ) (f : Marked F k n → k) : Prop where
  weight : HasWeight T a b f
  regular {S : Type} {A : Affine k F.p S} {m : S → Marked F k n} : A.Family m → (∀ s ∈ A.pts, (m s).pair ∈ T) → f ∘ m ∈ A.ring

end Pair

end RamanujanBound
