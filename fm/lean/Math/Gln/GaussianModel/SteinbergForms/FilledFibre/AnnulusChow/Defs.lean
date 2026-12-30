import Gln.GaussianModel.SteinbergForms.FilledFibre.ChowGenericFibre.SolutionToFraction
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.SequenceSections

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField MeasureTheory Filter Topology Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep)
open SteinbergForms.Leaf (Setting Pt Roots Rim)
open Limit (Common Levels)
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G I O : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {C : Common L} {𝒰 : Ultrafilter I} {out : I → O}

namespace Problem
variable (Q : Problem K (m + 1) G) (N κ β : ℝ)

structure Column (S : Set Site) (a : Bop K) : Prop where
  «on» : a.On (S \ Q.free)
  deep : Deep 0 a
  new : Q.new * a = a

def Pins (Z : Levels C 𝒰 out) (V : ValuedPow 𝒰 1 K) (μ : Weight (I → G × Pt (m + 1))) (v : Bop K) (A : (I → G × Pt (m + 1)) → V.K.Sub Unit) (ε : ℝ) : Prop :=
  ∀ᶠ B : ℕ in atTop, ∀ᶠ θ : ℕ in atTop, ∀ (S : Set Site) (a : I → G × Pt (m + 1) → Bop K), S.Countable → (∀ i x, Q.Column S (a i x)) →
    (∀ᶠ i in 𝒰, ∀ x ∈ range ((Z.level i).list (1, 0)).point, Q.Affords B N θ (((N + 1) * κ + β) * θ) 0 x (a i x)) →
      (μ fun x => len (limitBoundedOperator V fun i => v * a i (x i)).lattice (lat (A x) ⊔ ball θ)) ≤ ε * θ

structure KilledColumnsShort {V} (X : L.Listing (Stokes.gauss m) V) (B θ α ρ : ℝ) (D : Bop K) : Prop where
  proj : D.IsProj
  new_mul : Q.new * D = D
  mul_new : D * Q.new = D
  rank : D.rank ∈ Icc α (α + ρ)
  short (a : X.J → Bop K) : (∀ j, Q.Column univ (a j) ∧ Q.Affords B N θ (((N + 1) * κ + β) * θ) 0 (X.point j) (a j) ∧ Deep θ (D * a j)) →
    ∑ j, X.share (X.leaves j) * (a j).len θ ≤ ρ * θ

variable (L) in
def Shuts (c : Rim) (α ρ : ℝ) : Prop := ∀ (Y) (p : L.Listing (Stokes.gauss m) {c} → Prop), Leaf.Bounded Y → (∃ᶠ X in Limit.lists L _ _, p X ∧ ∀ j, X.piece j ⊆ Y) →
  ∀ᶠ B : ℕ in atTop, ∀ᶠ θ : ℕ in atTop, ∃ᶠ X in Limit.lists L _ _, p X ∧
    ∀ S : Set Site, S.Countable → Disjoint Q.sites S → ∃ D : Bop K, D.On (Q.free ∪ S)ᶜ ∧ Q.KilledColumnsShort N κ β X B θ α ρ D

structure Spreads {J : Type} [DecidableEq J] (v : J → Bop K) : Prop where
  mem (j) : Deep 0 (v j) ∧ (v j).On Q.sites ∧ v j * Q.new = v j
  out : ∃ w : J → Bop K, (∀ j, Deep 0 (w j)) ∧ ∀ i j, w i * v j = if i = j then Q.new else 0

end Problem
end SteinbergForms.Filling.Chow
