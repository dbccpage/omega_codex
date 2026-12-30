import Gln.GaussianModel.Foundations.Lines.Calculus.Support

noncomputable section
namespace GaussianFoundations.Lines
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {i j k : Λ} {P : Set Λ}

variable (L i j P) in
structure Corr where
  Rel : L → L → Prop
  ratio : ℝ
  ratio_pos : 0 < ratio
  left_notMem : i ∉ P
  right_notMem : j ∉ P
  lies_left {X X'} : Rel X X' → Lies (insert i P) X
  lies_right {X X'} : Rel X X' → Lies (insert j P) X'
  iSup' {ι : Type} {X X' : ι → L} : (∀ n, Rel (X n) (X' n)) → Rel (⨆ n, X n) (⨆ n, X' n)
  iInf' {ι : Type} [Nonempty ι] {X X' : ι → L} : (∀ n, Rel (X n) (X' n)) → Rel (⨅ n, X n) (⨅ n, X' n)
  rel_inf_of_lies {X X' V} : Rel X X' → Lies P V → Rel (X ⊓ V) (X' ⊓ V)
  span' {X X' K S} : Rel X X' → S ⊆ P → Lies S K → Rel (span S K X) (span S K X')
  excess' {X X' Y Y'} : Rel X X' → Rel Y Y' → excess (insert j P) X' Y' = .ofReal ratio * excess (insert i P) X Y

namespace Corr

instance : CoeFun (Corr L i j P) fun _ => L → L → Prop := ⟨Rel⟩

variable (g : Corr L i j P) (T : Tripod L i) (T' : Tripod L j)

def image (Y : L) : L := sInf {X' | ∃ X, Y ≤ X ∧ g X X'}

def Carries (u v : ℝ → L) : Prop := ∀ c, g (u c) (v c)

structure IsIso : Prop where
  deg : g.Carries T.deg T'.deg
  x : g.Carries T.x T'.x
  m : g.Carries T.m T'.m

def Reciprocal (u v : ℝ → L) : Prop := ∃ (U : Tripod L i) (V : Tripod L j) (D : ℝ → L),
  U.toGraded = T.toGraded ∧ V.toGraded = T'.toGraded ∧ U.m = u ∧ V.m = v ∧ U.IsGraph T' D ∧ Box D T.m v

structure Reverses (w : ℝ) : Prop where
  ratio : g.ratio = T'.unit / T.unit
  piece {s t} : 0 ≤ s → t ≤ w → g (T.deg t ⊓ T.x s) (T'.deg (w - s) ⊓ T'.x (w - t))
  flag {u v} : Reciprocal T T' u v → ∀ c, g (T.deg w ⊓ u c) (T'.deg w ⊓ v c)

structure Shifts (B : Tripod L k) (c : ℝ) : Prop where
  ratio : g.ratio = T'.unit / T.unit
  deg (t) : g (T.deg t) (T'.deg (t + c) ⊓ T'.x c)
  x {s} : 0 ≤ s → g (T.x s) (T'.x (s + c))
  flag {u u' v} : Reciprocal T B u v → Reciprocal T' B u' v → ∀ s, g (u s) (T'.x c ⊓ u' s)

end Corr
end GaussianFoundations.Lines
