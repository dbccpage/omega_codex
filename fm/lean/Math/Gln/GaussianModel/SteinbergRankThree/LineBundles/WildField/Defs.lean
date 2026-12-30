import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.LimitPiecesTorsion
import Gln.GaussianModel.SteinbergRankThree.Picard.AdicFields

noncomputable section

namespace SteinbergRankThree.Bundles

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Equiv DeFinettiTheory Filter Topology
open GaussianFoundations.Laurent (Op)
open scoped Pointwise Classical

@[ext] structure Curve (B : Set Site) where
  emb : B ↪ Site
  sign : ℤˣ

namespace Curve

variable {B : Set Site}

instance : MulAction (Perm Site) (Curve B) where
  smul g c := ⟨c.emb.trans g.toEmbedding, c.sign⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem emb_smul (g : Perm Site) (c : Curve B) (b) : (g • c).emb b = g (c.emb b) := rfl
@[simp] theorem sign_smul (g : Perm Site) (c : Curve B) : (g • c).sign = c.sign := rfl

def sites (I : Finset (Curve B)) : Set Site := {s | ∃ c ∈ I, ∃ b, c.emb b = s}

def Apart (I : Finset (Curve B)) : Prop := ∀ c ∈ I, ∀ d ∈ I, ∀ a b, c.emb a = d.emb b → c = d

end Curve

variable {K F : Lin} [Tensor K] [Tensor F]

variable (K) in
structure Tests where
  B : Set Site
  countable : B.Countable
  nonempty : B.Nonempty
  V : Curve B → K.Sub Unit
  V_smul (g : Perm Site) (c) : V (g • c) = perm g (V c)
  Pair : Finset (Curve B) → K.Sub Unit → K.Sub Unit → Prop
  ν : Finset (Curve B) → K.Sub Unit → ℝ
  apart {I P Q} : Pair I P Q → Curve.Apart I
  le {I P} : Pair I P P → P ≤ I.inf V
  parts {I P Q} : Pair I P Q → ∀ X ∈ [P, Q, P ⊓ Q, P ⊔ Q], Pair I X X
  frames {I} : Curve.Apart I → Pair I (I.inf V) (I.inf V)
  pos {I} : Curve.Apart I → 0 < ν I (I.inf V)
  copy {I P Q} (g : Perm Site) : Pair I P Q → Pair (g • I) (perm g P) (perm g Q) ∧ ν (g • I) (perm g P) = ν I P
  mul {I J P Q X S} : Pair I P Q → Pair J X X → Curve.sites I ⊆ S → Curve.sites J ⊆ Sᶜ → On S P → On S Q → On Sᶜ X →
    Pair (I ∪ J) (P ⊓ X) (Q ⊓ X) ∧ Pair (I ∪ J) (P ⊓ J.inf V) (X ⊓ I.inf V) ∧ ν (I ∪ J) (P ⊓ X) = ν I P * ν J X

namespace Tests

variable (𝒯 : Tests K)

abbrev Mem (I : Finset (Curve 𝒯.B)) (P : K.Sub Unit) : Prop := 𝒯.Pair I P P

structure Values (j : SitedFieldEmbedding K F) where
  Φ : Finset (Curve 𝒯.B) → K.Sub Unit → F.Sub Unit
  rk_eq {I P} : 𝒯.Mem I P → rk (Φ I P) = 𝒯.ν I P / 𝒯.ν I (I.inf 𝒯.V)
  copy {I P} (g : Perm Site) : 𝒯.Mem I P → Φ (g • I) (perm g P) = perm g (Φ I P)
  inf {I P Q} : 𝒯.Pair I P Q → Φ I (P ⊓ Q) = Φ I P ⊓ Φ I Q
  sup {I P Q} : 𝒯.Pair I P Q → Φ I (P ⊔ Q) = Φ I P ⊔ Φ I Q
  extend {I J P} : 𝒯.Mem I P → I ⊆ J → Curve.Apart J → On (Curve.sites (J \ I))ᶜ P → Φ J (P ⊓ J.inf 𝒯.V) = Φ I P
  const {I Z} : 𝒯.Mem I (Z ⊓ I.inf 𝒯.V) → On (Curve.sites I)ᶜ Z → Φ I (Z ⊓ I.inf 𝒯.V) = j Z

variable [Datum] [ValuedField K]

def _root_.SteinbergRankThree.Bop.IntOn (a : Bop K) (S : Set Site) : Prop := ‖a‖ ≤ 1 ∧ a.On S

structure Model (I : Finset (Curve 𝒯.B)) (S : Set Site) where
  N : ℕ → Lin
  [ranked : ∀ n, Ranked (N n)]
  κ : Bop K → ∀ n, Op (N n)
  κ_one : κ 1 = 1
  κ_add {a b : Bop K} : a.IntOn S → b.IntOn S → κ (a + b) = κ a + κ b
  κ_mul {a b : Bop K} : a.IntOn S → b.IntOn S → κ (a * b) = κ a * κ b
  nilpotent (n) : IsNilpotent (κ (Bop.power K 1) n)
  rk_ker : Tendsto (fun n => rk (κ (Bop.power K 1) n).ker) atTop (𝓝 0)
  Ψ : K.Sub Unit → ∀ n, (N n).Sub Unit
  Ψ_bot (n) : Ψ ⊥ n = ⊥
  rk_eq {P} : 𝒯.Mem I P → On (Curve.sites I ∪ S) P → Tendsto (fun n => rk (Ψ P n)) atTop (𝓝 (𝒯.ν I P / 𝒯.ν I (I.inf 𝒯.V)))
  pair {P Q} : 𝒯.Pair I P Q → On (Curve.sites I ∪ S) P → On (Curve.sites I ∪ S) Q →
    Tendsto (fun n => exc (Ψ P n ⊓ Ψ Q n) (Ψ (P ⊓ Q) n)) atTop (𝓝 0) ∧ Tendsto (fun n => exc (Ψ (P ⊔ Q) n) (Ψ P n ⊔ Ψ Q n)) atTop (𝓝 0)
  image_le {P Q} {a : Bop K} : 𝒯.Mem I P → Q = ⊥ ∨ 𝒯.Mem I Q → On (Curve.sites I ∪ S) P → On (Curve.sites I ∪ S) Q → a.IntOn S →
    (Bop.val a).image P ≤ Q → Tendsto (fun n => exc ((toMap (κ a n)).image (Ψ P n)) (Ψ Q n)) atTop (𝓝 0)
  stable {P U} : 𝒯.Mem I P → On (Curve.sites I ∪ S \ U) P → U ⊆ S → ∃ Y : ∀ n, (N n).Sub Unit,
    Tendsto (fun n => dist (Y n) (Ψ P n)) atTop (𝓝 0) ∧ ∀ n, ∀ a : Bop K, a.IntOn U → stable (κ a n) (Y n)

attribute [instance] Model.ranked

def HasModels : Prop := ∀ ⦃I S⦄, Curve.Apart I → S.Countable → Disjoint (Curve.sites I) S → Nonempty (𝒯.Model I S)

end Tests

end SteinbergRankThree.Bundles
