import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.Defs
import Gln.GaussianModel.SteinbergForms.Lifting.Basic.BoundedFamilies
import Gln.GaussianModel.SteinbergForms.Lifting.Koszul.RingLevels

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Finset Degrees

variable {C D : Type*} [Category* C] [Abelian C] [SemiLength C] [Category* D] [Abelian D] [SemiLength D]

structure IsRoundingFunctor {r : ℕ} (w : ℕ) (K : ℝ) (c : ℕ → ℝ) (T : (poly r).Mod C ⥤ D) : Prop where
  exact {P Q S : (poly r).Mod C} (u : P ⟶ Q) (v : Q ⟶ S) : (∀ a, Epi (v.app a) ∧ ∃ z, (ShortComplex.mk (u.app a) (v.app a) z).Exact) →
    rank (T.map v) = len (T.obj S) ∧ rank (T.map u) + len (T.obj S) = len (T.obj Q)
  len_le (P) : len (T.obj P) ≤ K * ∑ j ∈ range w, len (P.obj j)
  len_near (P) : |len (T.obj P) - ∑ j ∈ range w, c j * len (P.obj j)| ≤ K * poly.defect w P

namespace Nets
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} [NeZero n] {A : Nets κ n}

def Inherits (M : A.Mod D) (N : A.Mod C) : Prop := ∀ d, ∀ s ∈ A.sec d, (∀ a, N.act a (a + d) s = 0) → ∀ a, M.act a (a + d) s = 0

def Rounds (H w : ℕ) (K : ℝ) (c : ℕ → ℝ) (b V : ℕ) (N : A.Mod C) (M : A.Mod D) : Prop :=
  ∃ (T : _ ⥤ D) (_ : T.Additive), IsRoundingFunctor w K c T ∧ ∃ (X : A.Mod D) (p : X ⟶ (trunc (b + n)).obj ((A.grid.rays H N).map T)) (q : X ⟶ M), Inherits X N ∧
    (∀ a, len (X.obj a) ≤ V * A.size V N) ∧ ∀ a ∈ window κ b, isoError (p.app a) + isoError (q.app a) ≤ V * A.defect V N

structure Cuts (S : A.Parts) (H w : ℕ) (K : ℝ) (c : ℕ → ℝ) (b V k : ℕ) (N : A.Mod C) (M P : ℕ → A.Mod D) : Prop where
  rounds : Rounds H w K c b V N (M k)
  zero : A.size b (M 0) = 0
  inherits : Inherits (M k) N
  bounded (a : κ → ℕ) : len ((M k).obj a) ≤ V * A.size V N
  ext : ∀ j < k, (P j).Ext (M (j + 1)) (M j)
  regular : ∀ j < k, A.defect b (P j) = 0
  side : ∀ j < k, (P j).Kills (S.ideal j.bodd)

end SteinbergForms.Lifting.Nets
