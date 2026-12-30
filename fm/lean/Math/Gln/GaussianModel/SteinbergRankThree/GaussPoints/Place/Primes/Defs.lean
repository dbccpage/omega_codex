import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower

noncomputable section
namespace SteinbergRankThree.Gauss.Primes
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms RankTwoForms.ValuedField
open Maass.Adic (Scalars)
open Maass.Reduction (Induces)
open Maass.Reduction.Valuation (HasConstants)
open Maass.Reduction.ValuationRanks.Valuations (pol HasValue diag Aut)

variable {K k : Lin} [Tensor K] [Tensor k] {ι κ : Type} [Finite ι] [Finite κ]

def mapAut {K L : Lin} (φ : Hom K L) : Aut K →* Aut L := Units.map (φ.onEnd Unit).toMonoidHom

@[simp] theorem val_mapAut {K L : Lin} (φ : Hom K L) (τ : Aut K) : (mapAut φ τ).1 = φ.onMap τ.1 := rfl

structure Ruler (x : Galois.Point K k) where
  Pure : ℝ → Aut K → Prop
  exists_pure (s) : ∃ τ, Pure s τ
  copy {s τ} (g) : Pure s τ → Pure s (mapAut (perm g).toHom τ)
  inv {s τ} : Pure s τ → Pure (-s) τ⁻¹
  mul {s t τ τ'} : Pure s τ → Pure t τ' → Pure (s + t) (τ * τ')
  unit {τ} : Pure 0 τ → pol x.toSpec τ.1 ≤ 0
  zero {s τ} : Pure s τ → 0 < s → HasValue x.toSpec τ.1 0

def upTo (x : Galois.Point K k) (τ : Aut K) (f : Mat ι κ) (X : K.Sub ι) : ℝ :=
  rk ((x (X.comap .fst ⊓ ((diag κ τ⁻¹.1).comp (.ofMat f)).graph)).map .snd)

structure Ruler.ScalesOrders {x : Galois.Point K k} (R : Ruler x) (σ : ℤ → SitedFieldEmbedding K K) (c : ℝ) : Prop where
  pos : 0 < c
  add {ι : Type} [Finite ι] (i j) (X : K.Sub ι) : σ (i + j) X = σ i (σ j X)
  induces (j) : ∃ σ', Induces x (σ j) σ'
  pure {s τ} (j) : R.Pure s τ → R.Pure (c ^ j * s) (mapAut (σ j).toHom τ)

structure Ruler.Valued {x : Galois.Point K k} (R : Ruler x) (σ : ℤ → SitedFieldEmbedding K K) (c : ℝ) where
  L : Lin
  [tensor : Tensor L]
  [valued : ValuedField L]
  old : Galois.Point K L
  test_compatible {τ : ℝ → Aut K} : (∀ s, R.Pure s (τ s)) → ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X) {θ}, 0 < θ →
    test θ f (old X) = ∫ t in 0..1, upTo x (τ (t * θ)) f X
  frob : ℤ → SitedFieldEmbedding L L
  frob_add {ι : Type} [Finite ι] (i j) (X : L.Sub ι) : frob (i + j) X = frob i (frob j X)
  frob_scales (j) : IsScalingEmbedding (frob j) (c ^ (-j))
  frob_compat_base {ι : Type} [Finite ι] (j) (X : K.Sub ι) : frob j (old X) = old (σ j X)

attribute [instance] Ruler.Valued.tensor Ruler.Valued.valued

class HasNumbers : Prop where
  out {K k : Lin} [Tensor K] [Complete K] [CharZero (Scalars K)] [Tensor k] [Complete k] {x : Galois.Point K k} {C} {R : Ruler x} {σ c} :
    HasConstants x C → R.ScalesOrders σ c → Nonempty (R.Valued σ c)

end SteinbergRankThree.Gauss.Primes
