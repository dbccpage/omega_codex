import Gln.GaussianModel.RankTwo.Congruence.Rows.Witness
import Gln.GaussianModel.RankTwo.Foundations.Weights.RieszExtension
import Gln.GaussianModel.RankTwo.Foundations.Weights.Constructions
import Gln.GaussianModel.RankTwo.Foundations.Weights.Measure
import Gln.GaussianModel.RankTwo.Lattices.RandomPoints
import Gln.GaussianModel.RankTwo.Lattices.Defs
import Gln.GaussianModel.RankTwo.Lattices.DegreeOnePrimes

noncomputable section
namespace RankTwoForms.Congruence.Rows
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Lattices Filter Topology MeasureTheory Finset

abbrev marked (R : ℝ) : Measure G := boxLaw 0 R 1

instance (R : ℝ) : IsProbabilityMeasure (marked (max R 1)) := isProbability_box (by positivity) one_pos

def mean (𝒰 : Ultrafilter ℝ) : Weight G := (ultrafilterLimitMean 𝒰).bind fun R => .ofMeasure (marked (max R 1))

instance (𝒰 : Ultrafilter ℝ) : (mean 𝒰).IsMean := by unfold mean; infer_instance

open Classical in
def line (R : ℝ) (Λ : Lattices.Lat) : Finset G := if h : {g ∈ box 0 R 1 | (g : Lattices.Lat) = Λ}.Finite then h.toFinset else ∅

def neighbour (p : RayPrime) (g : G) : Lattices.Lat := (g * hop p.leg : G)

open Classical in
def row (p : RayPrime) (R : ℝ) (g : G) : Finset G := {h ∈ line R g | neighbour p h = neighbour p g}

instance : DecidableEq Fld := Classical.decEq _
def slope (g : G) : Fld := (coord g 0 1 : Fld) / (coord g 1 1 : Fld)

def clip (H x : ℝ) : ℝ := max (-H) (min H x)

def Regular (p : RayPrime) (T : Finset G) (D : ℝ) (β W : G → ℝ) : Prop := ∃ u : Lattices.Lat → ℝ,
  ∑ g ∈ T, max 0 (W g - u (neighbour p g) - β g) ≤ D * #T / p ^ 2 ∧ ∑ g ∈ T, max 0 (u (neighbour p g) - W g - β g) ≤ D * #T / p ^ 2

structure Small (R η : ℝ) (β : G → ℝ) : Prop where
  measurable : Measurable β
  bdd : Bdd β
  nonneg (g) : 0 ≤ β g
  le : ∫ g, β g ∂marked R ≤ η

variable {K : Lin} [Tensor K] [ValuedField K] {Q : Type} (p : RayPrime) (𝒰 : Ultrafilter ℝ) (𝒱 : Ultrafilter Q)

def tubeLen (A : G × Q → K.Sub Unit) (L L' : K.Mod Unit) (g : G) : ℝ := ultrafilterLimitMean 𝒱 fun q => len L (L' ⊔ sub (A (g, q)))

def tubeExp (A : G × Q → K.Sub Unit) (M M' : K.Mod Unit) (g : G) : ℝ := tubeLen 𝒱 A M' M g - tubeLen 𝒱 A M M' g

def TubeContinuous (A : G × Q → K.Sub Unit) : Prop := ∀ g, ∀ η > 0, ∀ᶠ g' in 𝓝 g, ∀ᶠ q in 𝒱, dist (A (g', q)) (A (g, q)) ≤ η

structure IsSystem (N : K.Sub Unit) (A : G × Q → K.Sub Unit) (r : ℝ) : Prop where
  hasLim : HasLim A
  continuous : TubeContinuous 𝒱 A
  pos : 0 < r
  rank : (mean 𝒰 fun g => |(ultrafilterLimitMean 𝒱 fun q => exc N (A (g, q))) - r|) = 0

variable (𝓕 : ℝ → (Fld → K.Sub Unit) → Prop)

inductive Factors : ℝ → (Fld → K.Sub Unit) → Prop
  | one : Factors 0 ⊥
  | mul {l l' R R' S} (σ) : Factors l R → 𝓕 l' R' → (∀ a, On S (R a)) → (∀ a, On Sᶜ (perm σ (R' a))) → Factors (l + l') fun a => R a ⊔ perm σ (R' a)

def close (a c : Fld) : ℕ := (if p.abv (a - c) < 1 then 1 else 0) + if p.abv (a - c) < 1 / p then 1 else 0

variable (K) in
structure Varying (θ v : ℝ) where
  bound : Bool → K.Mod Unit
  term : Bool → Lattices.Lat → K.Mod Unit
  le (b Λ) : term b Λ ≤ bound b
  ge (b Λ) : twist θ (bound b) ≤ term b Λ
  roots : Finset Fld
  mass : Bool → Fld → ℝ
  integral : ∀ c ∈ roots, p.abv c ≤ 1
  nonneg (b c) : 0 ≤ mass b c
  sum_le (b) : ∑ c ∈ roots, mass b c ≤ v

variable {p} in
def Varying.value {θ v : ℝ} (L : Varying K p θ v) (g : G) : K.Mod Unit :=
  univ.sup fun b => twist (∑ c ∈ L.roots, L.mass b c * close p (slope g) c) (L.term b (neighbour p g))

def LineRule (N : K.Sub Unit) (A : G × Q → K.Sub Unit) (r d h η : ℝ) : Prop :=
  ∀ (M : K.Mod Unit) l R S, M ≲ lat N → lat N ≲ M → Factors 𝓕 l R → Lies S M → (∀ z, On S (A z)) → (∀ a, On Sᶜ (R a)) →
    ∀ᶠ ρ in 𝒰, ∃ β, Small ρ η β ∧ ∃ δ : Lattices.Lat → ℝ, Measurable δ ∧ (∀ Λ, δ Λ ∈ Set.Icc 0 (100 * d / η)) ∧ ∫ g, δ g ∂marked ρ ≤ d ∧
      ∀ Λ θ v H (L : Varying K p θ v) L', θ ∈ Set.Icc 0 h → v ≤ p * h → 1 ≤ H → L' ≤ twist (-h) M →
      twist h M ≤ twist H L' → (∀ b, L.bound b ≤ L') → (∀ g, twist H L' ≤ L.value g) →
        Regular p (line ρ Λ) (δ Λ + η * p * l + (1 + η) * v + 4 * p * θ) (H * β ·) fun g =>
          tubeLen 𝒱 (fun z => A z ⊔ R (slope g)) L' (L.value g) g / (r * (1 - rk (R (slope g))))

def PowerRule (N : K.Sub Unit) (A : G × Q → K.Sub Unit) (r d h η : ℝ) : Prop :=
  ∀ (k : ℕ) N' A', 0 < k → HasLim A' → sampledSystem₂ N' A' = sampledSystem₂ N A ^ k → LineRule p 𝒰 𝒱 𝓕 N' A' (r ^ k) (k * d) (k * h) η

structure IsFactor (ϱ : ℝ) (S : Set Site) (R : Fld → K.Sub Unit) : Prop where
  mem : ∃ l ∈ Set.Icc 0 1, 𝓕 l R
  pos : 0 < ϱ
  rk_eq (a) : rk (R a) = 1 - ϱ
  countable : S.Countable
  on (a) : On S (R a)

structure Inner (I : G × Q → K.Sub Unit) (S : Set Site) (R : Fld → K.Sub Unit) (t e error : ℝ) (T : Finset G) where
  F : Finset Fld
  (inside outside : Finset G)
  (lattice Y : K.Mod Unit)
  integral : ∀ g ∈ T, coord g 1 1 ∉ p.asIdeal
  subset : F ⊆ T.image slope
  inside_subset : inside ⊆ T
  outside_subset : outside ⊆ T
  close_inside : ∀ g ∈ inside, ∃ c ∈ F, close p (slope g) c = 2
  close_outside : ∀ g ∈ outside, ∀ c ∈ F, close p (slope g) c = 1
  lies : Lies S lattice
  lattice_le : lattice ≤ ball 0
  le_lattice : ball t ≤ lattice
  le : Y ≤ lattice
  value : ∀ g ∈ T, lattice ⊔ sub (R (slope g)) = ball t ⊔ sub (R (slope g))
  vanishes : ∀ g ∈ inside, tubeLen 𝒱 (fun z => I z ⊔ R (slope g)) Y (twist e lattice) g ≤ error
  spans : ∀ g ∈ outside, len lattice (Y ⊔ twist e lattice ⊔ sub (R (slope g))) ≤ error

def RowBlock (I : G × Q → K.Sub Unit) (v D : ℝ) (n : ℕ) (η ϱ : ℝ) (S : Set Site) (R : Fld → K.Sub Unit) (t : ℝ) : Prop :=
  t ∈ Set.Icc 0 η ∧ IsFactor 𝓕 ϱ S R ∧ (∀ z, On Sᶜ (I z)) ∧
  ∀ᶠ ρ in 𝒰, ∃ β, Small ρ η β ∧ ∀ g ∈ box 0 ρ 1, β g < 1 → ∀ φ : G → ℝ, (∀ h, φ h ∈ Set.Icc 0 1) →
    ∃ J : Inner p 𝒱 I S R t (D / n) (η * (D / n) * v * ϱ) (row p ρ g), #J.F = n ∧ (1 - η) * #(row p ρ g) ≤ #J.outside ∧
      n / p * ∑ h ∈ row p ρ g, (φ h - η) ≤ ∑ h ∈ J.inside, φ h

def Deviation (W : G → ℝ) (C : ℝ) : Prop := ∀ᶠ R in 𝒰, ∃ m : Lattices.Lat → ℝ, Measurable m ∧ Bdd m ∧ ∫ g, |W g - m g| ∂marked R ≤ C

def RowBound (N : K.Sub Unit) (A : G × Q → K.Sub Unit) {c : ℕ} (I : Fin c → G × Q → K.Sub Unit) (r θ : ℝ) (D e j : Fin c → ℝ) (a h H ε : ℝ) : Prop :=
  ∀ (M : Bool → K.Mod Unit) (s : Lattices.Lat → ℝ) (t : ℝ), (∀ b, M b ≲ lat N ∧ lat N ≲ M b) → Measurable s → (∀ Λ, |s Λ| ≤ h) →
    let W (g : G) := tubeExp 𝒱 A (M true) (M false) g / r + s g + t
    Deviation 𝒰 (fun g => clip H (W g)) (2 * a + ε) ∧
    ∀ (cell : Lattices.Lat → Fin c) (χ : Fin c → Bool) (Z : ∀ i, Witness (M (χ i)) A (I i) θ), Measurable cell → (∀ i, (Z i).length ≤ j i) →
      let γ i g := D i / r * ultrafilterLimitMean 𝒱 fun q => (Z i).gain (e i) (A (g, q)) (I i (g, q))
      (mean 𝒰 fun g => if |W g| ≤ H then γ (cell (neighbour p g)) g else 0) ≤
        a + (mean 𝒰 fun g => ((χ (cell (neighbour p g))).toNat - volume.real {Λ | χ (cell Λ)}) * clip H (W g)) + ε

class RowsHalf : Prop where
  out {a H w ε : ℝ} : 0 < a → 0 < H → 0 < w → 0 < ε → ∀ c > 0, ∀ᶠ η in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop, ∀ᶠ η' in 𝓝[>] 0, ∀ᶠ p : RayPrime in cofinite,
    ∀ {K : Lin} [Tensor K] [ValuedField K] {Q : Type} (𝒰 : Ultrafilter ℝ) (𝒱 : Ultrafilter Q) 𝓕 (N : K.Sub Unit) A (I : Fin c → _) (v D : Fin c → ℝ) r h ϱ S R t,
      (𝒰 : Filter ℝ) ≤ atTop → (∀ i, 0 < D i) → (∀ i, D i / n ≤ η) → IsSystem 𝒰 𝒱 N A r → (∀ i, IsSystem 𝒰 𝒱 ⊤ (I i) (v i)) →
      (∀ i, RowBlock p 𝒰 𝒱 𝓕 (I i) (v i) (D i) n η ϱ S R t) → PowerRule p 𝒰 𝒱 𝓕 N A r (p * a) (h + 20 * (H + 1)) η' →
      RowBound p 𝒰 𝒱 N A I r η D (fun i => D i / n) (fun i => w / (D i * v i)) a h H ε

def OnColumns (W : G → ℝ) (ε : ℝ) : Prop := (mean 𝒰 fun g => (∑ b ∈ range p, |W (g * slide (b * p.inv)) - W g|) / p) ≤ ε

class Tightness : Prop where
  out (C : ℝ) {ε : ℝ} : 0 < ε → ∀ᶠ H in atTop, ∀ᶠ p : RayPrime in cofinite, ∀ (𝒰 : Ultrafilter ℝ) (W : G → ℝ), (𝒰 : Filter ℝ) ≤ atTop →
    Measurable W → Bdd W → (∀ g (a : FldInt), W (g * slide (a : Adele)) = W g) →
    (∀ t, Deviation 𝒰 (fun g => clip H (W g + t)) C ∧ OnColumns p 𝒰 (fun g => clip H (W g + t)) C) →
    ∃ t, (mean 𝒰 fun g => if |W g + t| ≤ H then 0 else 1) ≤ ε

end RankTwoForms.Congruence.Rows
