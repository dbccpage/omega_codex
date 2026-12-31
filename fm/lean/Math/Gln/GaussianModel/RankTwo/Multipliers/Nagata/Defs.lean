import Gln.GaussianModel.RankTwo.Multipliers.Balls.Defs
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.UltrapowerCentres

noncomputable section
namespace RankTwoForms.Origin
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Surf Lin.Sub

variable {K L : Ground} (O : Origin K) {α : Type} [Fintype α]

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

def Generates (f : K.Hom L) (z : α → Centre K L) (B : Ball) (u : ℕ → ℕ) (l : α → ℕ) (σ : ℝ) (X : ℕ → Sys (Fun K.k)) : Prop :=
  ∀ (N A : ℕ → (Fun L.k).Sub Unit) (b : ∀ i n, O.Copy (z i) B (l i * u n)), (∀ n, sys (N n) (A n) = (Fun.map f.emb).sysMap (X n)) →
    (∀ i n, On (b i n).sitesᶜ (N n) ∧ On (b i n).sitesᶜ (A n)) → (∀ n, Pairwise fun i j => Disjoint (b i n).sites (b j n).sites) →
    ∃ J : α → ℕ → (Fun L.k).Sub Unit,
      (∀ i n S, On S (N n) → On S (A n) → On (S ∪ (b i n).sites) (J i n)) ∧
      (∀ i, letI R (n) := subsystemClassMk (J i n) (N n ⊓ Fun.map (z i).emb (b i n).source) (A n ⊔ Fun.map (z i).emb (b i n).kernel)
        (∀ᶠ n in hyperfilter ℕ, (R n).Over L.S.V.const L.S.V.field) ∧ Tendsto (fun n => (R n).share) (hyperfilter ℕ) (𝓝 0)) ∧
      ∀ᶠ n in hyperfilter ℕ, σ * (exc (N n) (A n) * ∏ i, rk (b i n).trivial) ≤ exc (N n ⊓ Finset.univ.inf fun i => (b i n).vanishing (N n) (J i n)) (A n)

end RankTwoForms.Origin
