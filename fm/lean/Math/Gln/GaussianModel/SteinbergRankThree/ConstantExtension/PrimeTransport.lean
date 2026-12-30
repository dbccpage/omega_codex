import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Defs
import Gln.GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.EulerArtinReciprocity
import Gln.GaussianModel.RankTwo.BaseField.RayClass.Defs
import Gln.GaussianModel.Foundations.CodesAndCurves.Length
import Gln.GaussianModel.Foundations.MovingDivisors.Defs

namespace SteinbergRankThree.Constants
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives GaussianFoundations.Places GaussianFoundations.Sheaf Maass Filter Topology MeasureTheory
open GaussianFoundations.Ideles (Place)
open GaussianFoundations.Probe (lenDist)
open Maass.Legs (Factors)

variable {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'} {Z Z' : Flow} {F P : Type} [Field F] [NumberField F]

structure Arithmetic [Sheaves L] [Places L] (N : Cover Θ Z) (A : Artin Z F) (div : Place F → L.Div) : Prop where
  factors : Factors Θ.primes div
  fields : ∃ M : Cover Θ (.prod GalQ), TrueFrobenius M ∧ M.field ≤ N.field
  codes {n : ℕ} : n ≠ 0 → ∃ C : RayClassTheory.IdeleCode div n, ∀ d, N.field (C.A d) ∧ ∀ z c, (z, c) ∈ A.rel → N.act z (C.A d) = C.A (d * c)

structure Extends (N : Cover Θ Z) (N' : Cover Θ' Z') (j : PartialFieldEmb N.field L') (f : Z' →ₜ* Z) : Prop where
  onto : Function.Surjective f
  pos (z) : Z.pos (f z) = Z'.pos z
  theta (t) : Θ'.A t = j (Θ.A t)
  const {ι : Type} [Finite ι] {X : L.Sub ι} : Neutral X → Neutral (j X)
  mem {ι : Type} [Finite ι] {X : L.Sub ι} : N.field X → N'.field (j X)
  act {ι : Type} [Finite ι] (z) {X : L.Sub ι} : N.field X → N'.act z (j X) = j (N.act (f z) X)

def Carries {M : SubField L} (j : PartialFieldEmb M L') (V : L.Div) (V' : L'.Div) : Prop :=
  ∀ ⦃X Y : L.Sub Unit⦄, M X → M Y → Bdl X → Bdl Y → ∀ t > (0 : ℝ), lenDist (t • V') (j X) (j Y) ≤ lenDist ((2 * t) • V) X Y

variable [Sheaves L] [Places L]

def Regular (M : SubField L) (J : L.Place → ℝ) : Prop := ∃ I, (∀ n, images M.toClass (I n)) ∧ TendsTo I J

structure Signed (M : SubField L) (J : L.Place → ℝ) : Prop where
  integrable : Integrable J
  near : ∀ ε > 0, ∃ U V, Regular M U ∧ Regular M V ∧ ∫ v, |U v - V v - J v| < ε

structure IsImage (M : SubField L) (V : L.Div) (J : L.Place → ℝ) : Prop where
  nonneg : 0 ≤ J
  integral : ∫ v, J v = 1
  signed (t : ℝ) : Signed M (t • J)
  le ⦃X Y : L.Sub Unit⦄ : M X → M Y → Bdl X → Bdl Y → ∀ t > (0 : ℝ),
    2 * lenMod (t • J) (sheaf X ⊔ sheaf Y) - t * (rk X + rk Y) ≤ lenDist ((2 * t) • V) X Y

end SteinbergRankThree.Constants
