import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.MissingLength
import Gln.Reciprocity.FontaineMazur.Extension.Defs
import Gln.Reciprocity.FontaineMazur.LinearSystem.LocalPermutations

noncomputable section

open MetricLattice

namespace FontaineMazurTheory.Local.NewPlaces

open IndexRelabelling
open Discrete (LocalPerm)

variable {Λ : DepthSpace} (G : Ground Λ)

def Descends : Prop :=
  ∀ {S : G.Sub}, (∀ f, even.trans f = even → (G.rename f).sub S = S) → ∃ S', G.tensor.left S' = S ∧ (S.FinDeg → S'.FinDeg)

variable {G} in
structure IsSummand (B : G.Sub) : Prop where
  degGE : B.DegGE 0
  val_lt : val B < 1
  exists_compl : ∃ C : G.Sub, IsCompl B C ∧ C.DegGE 0

structure Ideals where
  Lat : Type
  [lattice : Lattice Lat]
  [orderTop : OrderTop Lat]
  [metric : MetricLattice Lat]
  val_top : val (⊤ : Lat) = 0
  loss : Lat → G.Sub → ℝ
  add : G.Sub → Lat → Lat
  val_add : ∀ {S}, S.FinDeg → ∀ Y, val (add S Y) = val Y + loss Y S
  add_le_iff : ∀ {S Y Z}, S.FinDeg → (add S Y ≤ Z ↔ Y ≤ Z ∧ loss Z S = 0)
  loss_bot : ∀ Y, loss Y ⊥ = 0
  loss_top : ∀ Y, loss Y ⊤ = -val Y
  loss_mono : ∀ {S T}, S.FinDeg → T.FinDeg → S ≤ T → ∀ Y, loss Y S ≤ loss Y T
  liouville : ∀ {S T}, S.FinDeg → T.FinDeg → ∀ Y, loss Y (S ⊔ T) + loss Y (S ⊓ T) ≤ loss Y S + loss Y T + missing S T
  exists_span : ∀ {S T}, S.FinDeg → T.FinDeg → S ⊔ T = ⊤ → ∃ Y, loss Y S = 0 ∧ loss Y T = 0 ∧ val Y = -missing S T
  rename : (ℕ ↪ ℕ) → LatticeHom Lat Lat
  rename_refl : ∀ Y, rename (.refl ℕ) Y = Y
  rename_rename : ∀ f g Y, rename g (rename f Y) = rename (f.trans g) Y
  loss_rename : ∀ {S}, S.FinDeg → ∀ f Y, loss (rename f Y) ((G.rename f).sub S) = loss Y S
  mul : Lat → Lat → Lat
  sup_mul : ∀ Y Y' Z, mul (Y ⊔ Y') Z = mul Y Z ⊔ mul Y' Z
  mul_top : ∀ Y, mul Y ⊤ = rename even Y
  mul_natural : ∀ f g Y Z, rename (Move.both f g) (mul Y Z) = mul (rename f Y) (rename g Z)
  mul_comm : ∀ Y Z, rename Move.exchange (mul Y Z) = mul Z Y
  mul_assoc : ∀ {h : ℕ ↪ ℕ}, (even.trans even).trans h = even → (odd.trans even).trans h = even.trans odd →
    odd.trans h = odd.trans odd → ∀ X Y Z, rename h (mul (mul X Y) Z) = mul X (mul Y Z)
  loss_mul_inf : ∀ {S T}, S.FinDeg → T.FinDeg → ∀ Y Z,
    loss (mul Y Z) (G.tensor.left S ⊓ G.tensor.right T) = val T * loss Y S + val S * loss Z T
  loss_mul_sup : ∀ {S T}, S.FinDeg → T.FinDeg → ∀ Y Z,
    loss (mul Y Z) (G.tensor.left S ⊔ G.tensor.right T) + loss (mul Y Z) (G.tensor.left S ⊓ G.tensor.right T) =
      loss (mul Y Z) (G.tensor.left S) + loss (mul Y Z) (G.tensor.right T)
  exists_perm : ∀ P : G.Perms, ∃ perm : LocalPerm → LatticeHom Lat Lat, (∀ Y, perm 1 Y = Y) ∧
    (∀ g k Y, perm g (perm k Y) = perm (g * k) Y) ∧ (∀ f g Y, rename f (perm g Y) = perm (pushPerm f g) (rename f Y)) ∧
    (∀ g Y Z, perm (pushPerm even g) (mul Y Z) = mul (perm g Y) Z) ∧
    ∀ {S}, S.FinDeg → ∀ g Y, loss (perm g Y) ((P.perm g).sub S) = loss Y S
  exists_source : ∀ Y, ∀ ε > 0, ∃ B M : G.Sub, IsSummand B ∧ M.FinDeg ∧ M ⊔ G.tensor.right B = ⊤ ∧
    loss (add (G.tensor.right B) (rename even Y)) M ≤ ε * (1 - val B) ∧
    missing M (G.tensor.right B) ≤ (ε - val Y) * (1 - val B)

namespace Ideals

attribute [instance] lattice orderTop metric
attribute [simp] val_top loss_bot loss_top rename_refl

variable {G} (I : Ideals G)

structure IsClosed : Prop where
  complete : CompleteSpace I.Lat
  descend : ∀ {Y}, (∀ f, even.trans f = even → I.rename f Y = Y) → ∃ Y', I.rename even Y' = Y

structure Ray where
  toFun : ℝ → I.Lat
  val_eq : ∀ {t}, 0 ≤ t → val (toFun t) = -t
  rename_eq : ∀ {t}, 0 ≤ t → ∀ f, I.rename f (toFun t) = toFun t
  mul_eq : ∀ {s t}, 0 ≤ s → 0 ≤ t → I.mul (toFun s) (toFun t) = toFun (s + t)

instance : CoeFun I.Ray fun _ => ℝ → I.Lat := ⟨Ray.toFun⟩

def deg (Y : G.Lat) (U : I.Lat) (S : G.Sub) : ℝ := Y.deg S - I.loss U S

end Ideals

end FontaineMazurTheory.Local.NewPlaces
