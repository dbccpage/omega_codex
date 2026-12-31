import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.Subnorm
import Gln.GaussianModel.SteinbergForms.Variety.GroundFields
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Basic

noncomputable section

namespace SteinbergForms.Atom

open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt)
open SteinbergForms.Leaf.Potential (around fine)
open Filling.Chow (HasFlatMinorants analyticOn weak)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ}

def SubOn (U : Set (Pt n)) (ψ : Pt n → ℝ) : Prop := ∃ V ∈ around U, HasFlatMinorants (analyticOn V) (weak (analyticOn V)) (ψ ·.1)

def NearSub (U : Set (Pt n)) (ε : ℝ) (f : Pt n → ℝ) : Prop := ∃ ψ, SubOn U ψ ∧ ∀ z ∈ U, |f z - ψ z| ≤ ε

variable {K : Lin} [Tensor K] [ValuedField K]

variable [NeZero n] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I} {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O}
  {b : O → Leaf.Roots SteinbergRankThree.Half.Cl} (Y : Filled Γ V out b)

def HasLengths (𝒜 : Set (Set (Pt n))) (W : Finset (Wall n)) (q : I → G × Pt n → Bop K) : Prop := ∀ R < (1 : ℝ), ∀ d > 0, ∀ H : ℝ, ∀ ε > 0, ∀ᶠ i in 𝒰,
  ∀ U ∈ 𝒜, Leaf.Affinoid U → (∀ z ∈ U, ‖z.entry‖ ≤ R ∧ z.base ∈ Y.disc i ∧ ∀ l ∈ W, d ≤ l.abs z) →
    ∀ g w, SubOn U w → (∀ᶠ z in around U, |w z| ≤ H) → NearSub U ε fun z => (q i (g, z)).len (w z)

structure Potentials : Prop where
  disc (i) : ∃ (c : _) (q : ℚ), Y.disc i = {y | ‖y - c‖₊ ≤ Leaf.pw q}
  lengths : ∃ 𝒜, (∀ B, Leaf.Bounded B → 𝒜 ∈ fine B) ∧ ∀ D, ∀ a ∈ Y.regular D, Y.Integral D (limFun V a ∘ Y.pt) →
    ∃ p ∈ Y.units, ∃ q ∈ Y.regular D, (∃ W, HasLengths Y 𝒜 W q) ∧ ∀ x, Proper 𝒰 Y.disc (Y.pt x) → Avoids 𝒰 .univ (Y.pt x) →
      limFun V a (Y.pt x) * limFun V p (Y.pt x) = limFun V q (Y.pt x) ∧ ‖limFun V q (Y.pt x)‖ ≤ (ℓ : ℝ) ^ Y.weight x D

def Meets (U : Set G) (a : ℕ) (c : ℝ) (y x : Y.Pt) : Prop :=
  ∀ᶠ i in 𝒰, (Y.pt y i).1⁻¹ * (Y.pt x i).1 ∈ U ∧ (Y.pt x i).2 ∈ Cells.shell a (Y.pt y i).2 c

def IsSlow (κ ε : ℝ) (A : Y.Pt → V.K.Sub Unit) : Prop := ∃ (w : _) (s : Finset (Y.Pt → Bop V.K)), (∀ a ∈ s, a ∈ Y.forms (.std n w)) ∧
  (Y.gauss.mean fun y => exc (A y) (s.sup fun a => (Bop.val (a y)).range)) ≤ ε ∧ ∃ U ∈ 𝓝 1, ∃ a, ∀ g : G × SL(n, ℚ_[ℓ]), (∀ i j, ‖g.2.1 i j‖ ≤ 1) →
    ∀ᶠ y in Y.gauss.mean.ae.map (Y.toric.move g), ∀ᶠ c in atTop, ∀ᶠ x in Y.large, Meets Y U a c y x → (∀ k i, Y.ord x (.coord k i) = 0) →
      len (s.sup fun a => (a x).lattice) (sub (A y) ⊔ ball (κ * c)) ≤ ε * (κ * c)

def SlowKernels [Complete V.K] {H : DimGroup} {P : Type} [MulAction H P] {S : Variety V.K H P} (F : S.Ground) (φ : Y.Pt → P) : Prop :=
  ∀ ψ : Cell H, ψ.supp ⊆ S.nhd → ∃ᶠ w : ℝ in atTop, ∀ ε > 0, ∃ κ > 0, ∃ᶠ t : ℝ in 𝓝[>] 0, ∃ T ∈ F.frames, T.width = (fun _ => t * w) ∧
    IsSlow Y (t * κ) (ε * rk T.space) fun y => T.K (φ y) (t • ψ)

end SteinbergForms.Atom
