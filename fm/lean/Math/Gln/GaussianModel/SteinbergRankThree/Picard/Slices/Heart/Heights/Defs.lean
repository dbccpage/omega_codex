import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Defs

noncomputable section

namespace SteinbergRankThree.Picard.Slices
open GaussianFoundations Set

variable {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S] {D : ι → ℕ} (R : Pencils ι S) (E : Graded R.sec D)

structure Narrow {L : Lin} [Ranked L] (ht : L.Sub Unit → ℝ) (W X : L.Sub Unit) (r : ℝ) (ε : ℝ := 0) : Prop where
  le : X ≤ W
  low {Y} : Y ≤ X → ht X ≤ ht Y + (1 + r) * (rk X - rk Y) + ε
  high {Y} : X ≤ Y → Y ≤ W → ht X + (1 - r) * (rk Y - rk X) ≤ ht Y + ε

def Pencils.gen (a b : ι → ℕ) (k : ι) (X : E.L.Sub Unit) : E.L.Sub Unit := (E.act a b (R.x k 0)).image X ⊔ (E.act a b (R.x k 1)).image X

def Pencils.sat (a b : ι → ℕ) (k : ι) (Y : E.L.Sub Unit) : E.L.Sub Unit :=
  E.top a ⊓ ((E.act a b (R.x k 0)).preimage Y ⊓ (E.act a b (R.x k 1)).preimage Y)

structure Heights where
  bot_eq (a) : E.bot a = ⊥
  regular : E.Regular R.x
  ht : (ι → ℕ) → E.L.Sub Unit → ℝ
  ht_bot (a) : ht a ⊥ = 0
  mono (a) : MonotoneOn (ht a) (Iic (E.top a))
  lsc (a) : LowerSemicontinuousOn (ht a) (Iic (E.top a))
  fibre {a e b s X Y} : a + e = b → b ≤ D → s ∈ R.sec e → X ≤ E.top a → Y ≤ E.top b →
    ht a (X ⊓ (E.act a b s).preimage Y) + ht b ((E.act a b s).image X ⊔ Y) ≤ ht a X + ht b Y
  narrow_bot {a} : a ≤ D → Narrow (ht a) (E.top a) ⊥ (1 / 200)
  twists {a X r} : a ≤ D → r ∈ Icc 0 (1 / 4) → Narrow (ht a) (E.top a) X r → ∃ F : (ι → ℕ) → E.L.Sub Unit, F a = X ∧
    (∀ b ≤ D, Narrow (ht b) (E.top b) (F b) (r + 1 / 10)) ∧ ∀ b c k, b + Pi.single k 1 = c → c ≤ D →
      R.gen E b c k (F b) = F c ∧ R.sat E b c k (F c) = F b ∧ ∀ e ≤ D, c + Pi.single k 1 = e → ht b (F b) + ht e (F e) = 2 * ht c (F c)

end SteinbergRankThree.Picard.Slices
