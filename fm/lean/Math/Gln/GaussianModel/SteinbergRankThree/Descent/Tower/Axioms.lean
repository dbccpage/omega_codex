import Gln.GaussianModel.RankTwo.Multipliers.Jets.Defs
import Gln.GaussianModel.RankTwo.Multipliers.Tails.Defs
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Defs

noncomputable section
namespace SteinbergRankThree.Descent.Tower
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
open RankTwoForms (Fun SubsystemClass subsystemClassMk Centre Spot)
open RankTwoForms.Surf (dot)

variable {K : RankTwoForms.Ground}

def Inside (K : RankTwoForms.Ground) (β : ℝ) (X I : SubsystemClass (Fun K.k)) : Prop :=
  ∃ (S : Set Site) (Z N A B Z' N' A' R : (Fun K.k).Sub Unit), (subsystemClassMk Z N A = X ∧ subsystemClassMk Z' N' A' = I) ∧
    (On S Z ∧ On S N ∧ On S A ∧ On S B ∧ On Sᶜ Z' ∧ On Sᶜ N' ∧ On Sᶜ A') ∧ (K.S.V.Subsheaf B ∧ A ≤ B ∧ (1 - β) * exc N A ≤ exc N B) ∧
      K.S.V.const R ∧ R ≤ B ⊔ A' ∧ Z ⊓ N' ≤ N ⊓ Z' ⊔ R

structure Closes (K : RankTwoForms.Ground) (u : ℕ → ℕ) (Y : (Fun K.k).Sub Unit) (ξ : (K.upow (hyperfilter ℕ)).S.SystemClass₂)
    (I : ℕ → SubsystemClass (Fun (K.upow (hyperfilter ℕ)).k)) : Prop where
  nef : RankTwoForms.Surf.Nef ξ
  ideal (n) : (K.upow _).S.Ideal (I n)
  mass : ∃ c > 0, ∀ᶠ n in hyperfilter ℕ, c * u n ≤ dot ξ ((K.upow _).S.div (I n))
  vanishing : Tendsto (fun n => ((K.upow _).S.exact ξ (I n)).share ((K.centre.vanishing (sys ⊤ Y)).hamming (u n) (u n))) (hyperfilter ℕ) (𝓝 0)
  generic {X : ℕ → SubsystemClass (Fun K.k)} : (∀ᶠ n in hyperfilter ℕ, (X n).Over K.S.V.const K.S.V.field) → (K.scaled u).Rational (fun n => (X n).whole) →
    Tendsto (fun n => (X n).share - ((K.upow _).S.exact ξ (I n)).share (K.centre.subsystemClassMap (X n))) (hyperfilter ℕ) (𝓝 0)

def Steady (K : RankTwoForms.Ground) (u : ℕ → ℕ) (Y : (Fun K.k).Sub Unit) (N A B : ℕ → (Fun K.k).Sub Unit) : Prop :=
  ∀ ξ I, Closes K u Y ξ I → ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ,
    exc (N n) (A n) * ((K.upow _).S.exact ξ (I n)).share (K.centre.freeze (subsystemClassMk (N n ⊓ B n) (N n) (A n))) ≤ exc (N n ⊓ B n) (A n) + rk (N n) * ε

variable (K) in
structure Members where
  member : ℕ → (Fun K.k).Sub Unit
  subsheaf (m) : K.S.V.Subsheaf (member m)
  ne_top (m) : member m ≠ ⊤
  generate {F : SubField (Fun K.k)} : K.S.V.const ≤ F → (∀ m, F (member m)) → K.S.V.field ≤ F

namespace Members
variable (M : Members K)

def Holder : Prop := letI L := K.upow (hyperfilter ℕ)
  ∀ s : Finset ℕ, ∃ C : ℕ, ∀ᶠ β : ℝ in 𝓝[>] 0, ∃ I, L.S.Ideal I ∧ ‖L.S.cls I.whole‖ ≤ C ∧
    dot (L.S.cls I.sub) (L.S.cls I.sub) + β ^ C ≤ dot (L.S.cls I.whole) (L.S.cls I.whole) ∧
      ∀ m ∈ s, Inside L β (K.centre.vanishing (sys ⊤ (M.member m))) I

def Blocks : Prop := ∀ ε > 0, ∃ C > 0, ∃ s : Fin 2 → ℕ, ∀ (L : RankTwoForms.Ground) (f : K.Hom L) (u : ℕ → ℕ), Tendsto u (hyperfilter ℕ) atTop → ∀ a,
  ∃ (w t : ℕ) (N A B : ℕ → (Fun L.k).Sub Unit), RankTwoForms.Tails.IsBlock (L.scaled u) a ε C w t (fun n => sys (N n) (A n)) (fun n => sys (N n) (B n)) ∧
    (L.scaled u).Rational (fun n => sys (N n) (A n)) ∧ (∀ᶠ n in hyperfilter ℕ, A n ≤ B n) ∧ Steady L u (Fun.map f.emb (M.member (s a))) N A B

end Members

variable (K) in
structure Axioms extends Members K where
  holder : toMembers.Holder
  blocks : toMembers.Blocks

end SteinbergRankThree.Descent.Tower
