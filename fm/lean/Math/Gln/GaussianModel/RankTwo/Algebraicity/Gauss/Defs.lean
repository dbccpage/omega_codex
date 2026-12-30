import Gln.GaussianModel.RankTwo.Algebraicity.Defs

noncomputable section
namespace RankTwoForms.Algebraicity₂
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub
open GaussianFoundations.Nullstellensatz (Spins RankOneConstantFlag img)

def copySum {Ω : Lin} [Tensor Ω] [Complete Ω] (P : Spins) (x : RankOneConstantFlag Ω) : ℕ → RankOneConstantFlag Ω
  | 0 => 0
  | d + 1 => copySum P x d + img (P.copy d) x

variable {K F : Ground} {e : K.Hom F}

structure Degeneration (Q Q' : Residue e) where
  flag {ι : Type} [Finite ι] : Q.N.k.Sub ι → GaussianFoundations.Flag (Q'.N.k.Sub ι)
  scoresIn {ι : Type} [Finite ι] (Y : Q.N.k.Sub ι) : (flag Y).LawSupportedIn (Set.Icc 0 1)
  mean {ι : Type} [Finite ι] (Y : Q.N.k.Sub ι) : (flag Y).mean = rk Y
  «on» {ι : Type} [Finite ι] {Y : Q.N.k.Sub ι} {S} : On S Y → ∀ t, On S (flag Y t)
  base {ι : Type} [Finite ι] (X : K.k.Sub ι) : flag (Q.base.emb X) = .ind (Q'.base.emb X)
  le_comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : Q.N.k.Sub ι} {Y : Q.N.k.Sub κ} : X ≤ Y.comap f → ∀ t, flag X t ≤ (flag Y t).comap f
  le {ι : Type} [Finite ι] (P : Spins) {Y : ι → Q.N.k.Sub Unit} (d : ℕ) (Z : F.k.Sub (ι × Unit)) : (∀ j, On (P.sites {0}) (Y j)) →
    ∫ t in (0)..d, rk (Q.near.emb (pi fun j => copySum P (.ind (Y j)) d t) ⊓ Q.far.emb Z) ≤
      ∫ t in (0)..d, rk (Q'.near.emb (pi fun j => copySum P (flag (Y j)) d t) ⊓ Q'.far.emb Z)

end RankTwoForms.Algebraicity₂
