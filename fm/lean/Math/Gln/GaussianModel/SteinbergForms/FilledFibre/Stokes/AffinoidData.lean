import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.NearlyZeroSections
import Gln.GaussianModel.SteinbergForms.Leaf.Lists.Defs

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small)
open scoped NNReal Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G]

abbrev Walls (m : ℕ) := Finset (Fin 2 × (Fin (m + 1) → ℚ_[SteinbergRankThree.Datum.ℓ]))

open Classical in
def coords (m : ℕ) : Walls m := Finset.univ.image fun p : Fin 2 × Fin (m + 1) => (p.1, Pi.single p.2 1)

def gauss (m : ℕ) : Vertex m := ⟨1, 0, 0, 1, one_pos⟩

def border (m : ℕ) : Divisor (m + 1) := ∑ k, ∑ i, .single (.coord k i) 1

def denominatorBound (D : Divisor (m + 1)) (B : ℝ) (z : Pt (m + 1)) : ℝ≥0 := pw (-B) * (gauss m).bound D 0 z

structure Request (A : Leaf.Annulus) (W : Walls m) where
  set : Set (Pt (m + 1))
  inner : ∃ μ > 0, A.Inner μ W set
  (depth err : ℝ)
  pos : 0 < err

variable (G) in
def fine : Filter (Set G × ℝ) := (𝓝 1).smallSets ×ˢ 𝓝[>] 0

def blob (z : Pt (m + 1)) (r : ℝ) : Set (Pt (m + 1)) := {y | ‖y.entry - z.entry‖ ≤ r}

variable (L : Setting K (m + 1) Γ G) {A : Leaf.Annulus} {W : Walls m}

def Request.Low (O : Set G) (q : Request A W) (p : Set G × ℝ) (f : G × Pt (m + 1) → L.Fun) (w : G × Pt (m + 1) → ℝ≥0) : Prop :=
  ∀ x ∈ O ×ˢ q.set, ∃ e, Nearly L.sites q.err e ∧ (L.left e (f x)).IsBoundedByPow (x.1 • p.1) (blob x.2 p.2) fun _ => max (pw q.depth) (w x)

variable {L} in
def Fine {v : Vertex m} {V} (X : L.Listing v V) (O : Set G) (p : Set G × ℝ) : Prop :=
  ∀ j, X.leaves j ⊆ O ∩ (X.point j).1 • p.1 ∧ X.piece j ⊆ blob (X.point j).2 p.2

variable (A) in
structure AnnulusStageData where
  O : Set G
  isOpen : IsOpen O
  nonempty : O.Nonempty
  subset : O ⊆ L.window
  Frac : ℝ → ℕ → Set (G × Pt (m + 1) → Bop K)
  anti (B) : Antitone (Frac B)
  sites {B k a} : a ∈ Frac B k → ∃ S ⊆ L.sitesᶜ, S.Countable ∧ ∀ x, (a x).On S
  perm {B k a} {g : Equiv.Perm Site} : a ∈ Frac B k → (∀ s ∈ L.sites, g s = s) → g • a ∈ Frac B k
  bounded (B) (q : Request A (coords m)) : ∃ t, ∀ᶠ k in atTop, ∀ a ∈ Frac B k, ∀ x ∈ O ×ˢ q.set, Deep t (a x)
  modulus : (G × Pt (m + 1) → Bop K) → ℝ → ℕ → Set G × ℝ
  modulus_perm (a) {g : Equiv.Perm Site} : (∀ s ∈ L.sites, g s = s) → modulus (g • a) = modulus a
  modulus_pos (a B k) : (modulus a B k).1 ∈ 𝓝 1 ∧ 0 < (modulus a B k).2
  modulus_le (a B) (k : ℕ) : (modulus a B k).2 ≤ 1 / (k + 1)
  acts (B) {W : Walls m} {D} : coords m ⊆ W → (∀ l ∈ W, ‖l.2‖ = 1) → HasPoles W D → Divisor.Ample D → ∃ E C, HasPoles W E ∧ 0 ≤ E ∧
    ∀ q : Request A W, ∃ μ > 0, ∀ᶠ k in atTop, ∀ a ∈ Frac B k,
    ∃ Y θ, A.Inner μ W Y ∧ ∀ S : L.Fun, S.IsSection Y θ → S.IsBoundedByPow univ Y (denominatorBound D 0) → ∃ (x : Bop K) (S' : L.Fun), Shrinks x q.err ∧
      S'.IsSection q.set q.depth ∧ S'.IsBoundedByPow univ q.set (denominatorBound E C) ∧ q.Low L O (modulus a B k) (fun y => L.left (a y) (op x • S) - S') 0
  unit : ℝ
  reach : Finset Rim → Set (Pt (m + 1))
  bounded_reach (V) : Leaf.Bounded (reach V)
  make {𝒱 : Finset (Finset Rim)} {F : Divisor (m + 1)} (q : Request A (coords m)) (B k) :
    (∀ V ∈ 𝒱, (V : Set Rim).Pairwise Rim.Apart ∧ ∃ μ > 0, ∀ c ∈ V, A.Holds μ c) → HasPoles (coords m) F → Divisor.deg F = 0 →
    ∃ δ > 0, ∃ μ > 0, ∀ U ∈ 𝓝 (1 : G), ∀ r > 0, ∀ 𝒳 : ∀ V, Set (L.Listing (gauss m) V), (∀ V, 𝒳 V ∈ L.long _ V) →
      ∃ Y θ, A.Inner μ (coords m) Y ∧ ∀ q' : Request A (coords m), ∃ T : L.Fun, T.IsSection q'.set q'.depth ∧
        T.IsBoundedByPow univ q'.set (denominatorBound (F + q.err • border m) q.err) ∧ ∀ (x : Bop K) (s : Set L.Fun), Shrinks x δ → s.Finite → op x • T ∈ s →
          (∀ S ∈ s, S.IsSection Y θ ∧ S.IsBoundedByPow univ Y (denominatorBound (B • border m) B)) → ∀ R ⊆ L.sitesᶜ, R.Countable → ∃ Φ : L.Fun → G × Pt (m + 1) → Bop K,
            (∀ S ∈ s, Φ S ∈ Frac B k) ∧
            (∀ (J : Type) [Fintype J] (c : J → Bop K) (S : J → L.Fun), (∀ j, S j ∈ s ∧ (c j).On R ∧ Deep (-q.depth) (c j)) → ∀ y ∈ O ×ˢ q.set, ∀ t ≤ q.depth,
              (∑ j, L.left (c j) (S j)).IsBoundedByPow (y.1 • U) (blob y.2 r) (fun _ => pw t) → Small (t - q.err) q.err (∑ j, c j * Φ (S j) y)) ∧
            ∀ V ∈ 𝒱, ∃ X ∈ 𝒳 V, Fine X O (modulus (Φ (op x • T)) B k) ∧ X.unit = unit ∧ (∀ j, X.piece j ⊆ reach V) ∧
              ∑ j, X.share (X.leaves j) * (1 - (Φ (op x • T) (X.point j)).count q.err) ≤ q.err

end SteinbergForms.Filling.Stokes
