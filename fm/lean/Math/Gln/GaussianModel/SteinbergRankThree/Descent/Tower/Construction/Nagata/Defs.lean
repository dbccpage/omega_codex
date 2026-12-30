import Gln.GaussianModel.RankTwo.Multipliers.Balls.Defs
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.UltrapowerCentres
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.Defs

noncomputable section
namespace RankTwoForms.Origin₃
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Surf Lin.Sub

variable {K L : Ground} (O : Origin₃ K) {α : Type} [Fintype α]

def degree (B : Ball) : ℝ := dot (1, 0) (K.S.cls (O.prod B.members))

structure Copy (z : Centre K L) (B : Ball) (n : ℕ) where
  sites : Set Site
  ham : (Fun L.k).Sub Unit
  (trivial source kernel : (Fun K.k).Sub Unit)
  on_hamming : On sites ham
  on_trivial : On sites trivial
  on_source : On sites source
  on_kernel : On sites kernel
  sys_eq : sys source kernel = O.prod B.members ^ n
  subsystem_eq : subsystemClassMk ham (Fun.map z.emb source) (Fun.map z.emb kernel) = O.ham z B n
  const : K.S.V.const trivial
  le : trivial ≤ source
  disjoint : Disjoint trivial kernel
  generate : source ≤ trivial ⊔ kernel

variable {O} in
def Copy.vanishing {z : Centre K L} {B n} (b : O.Copy z B n) (N J : (Fun L.k).Sub Unit) : (Fun L.k).Sub Unit :=
  N ⊓ Fun.map z.emb b.trivial ⊓ (N ⊓ b.ham ⊔ J)

end RankTwoForms.Origin₃
