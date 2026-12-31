import Gln.GaussianModel.SteinbergForms.Canonical.Twins.Main

namespace SteinbergForms.Canonical.Folding
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)
open Cover.Lengths (sections)
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} (X : Target Y) (s : Scales)

def IsExpr (A : Y.Pt → K.Sub Unit) : Prop := ∀ ε > 0, ∃ (κ : Type) (_ : Finite κ) (T : κ → Stalk K X.G X.P) (ψ : κ → Cell X.G) (R : K.Sub (κ × Unit ⊕ Unit)),
  (∀ i, X.V.Fits (T i) (ψ i)) ∧ (Y.gauss.mean fun y => dist (R.relImage (Stalk.block T ψ (X.pt y))) (A y)) ≤ ε

def Values : Prop := ∀ {w : Width} (p : X.Pack w (s.div w)) {U A M}, U.Countable → Disjoint p.R.sites U → Fam Y U A → IsExpr X A → On (p.R.sites ∪ U) M →
  HasJets p.φ M A → ∀ ε > 0, ∀ᶠ ψ in X.G.thin, (Y.gauss.mean fun y => exc M (A y ⊔ p.Z ψ y)) ≤ ε * ψ.area

variable (Y) in
def Base (B : Y.Pt → K.Sub Unit) (v w : Fin 2 → ℝ) (κ : Y.Pt → Bop K) : Prop := ∃ r, Y.gauss.Integral (.std n r) κ ∧ ∀ u ≥ v, ∀ᶠ t in atTop,
  (Y.act (.std n (u + w)) (.std n t) κ).act (ball 0) ≤ (Y.act (.std n u) (.std n t) 1).act (ball 0) ⊔ sub (sections Y (.std n t) B)

structure IsBase (U : Set Site) (B : Y.Pt → K.Sub Unit) (b w v ε : ℝ) (κ : Y.Pt → Bop K) : Prop where
  pos : 0 < b
  line : Nonempty (Line X U B (fun _ => (1 + ε) * w) b (ε * w))
  on (y) : (κ y).On U
  base : Base Y B (Divisor.deg (s.div (n := n) fun _ => v)) (Divisor.deg (s.div (n := n) fun _ => w)) κ

def Based (w v θ ε : ℝ) : Prop := ∀ S : Set Site, S.Countable → ∃ U B b κ, Disjoint S U ∧ IsBase X s U B b w v ε κ ∧
  (1 - ε) * (b * θ) ≤ Y.gauss.mean fun y => dep θ (κ y).lattice (sub (B y))

def Powers : Prop := ∀ w > 0, ∀ v > 0, ∀ θ > 0, ∀ η > 0, Based X s w v θ η → ∀ m : ℕ, 0 < m → Based X s (m * w) v θ (m * η)

def Deep : Prop := ∀ k > 0, ∀ ε > 0, ∃ θ > 0, ∀ ρ > 0, ∀ S : Set Site, S.Countable → ∃ U B b κ, Disjoint S U ∧ IsBase X s U B b k (ε * k) ε κ ∧ IsExpr X B ∧
  (Y.gauss.mean fun y => gens (ball θ) ((κ y).lattice ⊔ sub (B y)) + (b - exc ⊤ (B y))) ≤ ρ * b

def Broad : Prop := ∀ k > 0, ∀ ε > 0, Based X s k (ε * k) (ε * k) ε

noncomputable abbrev level (n : ℕ) [n.AtLeastTwo] (t : ℝ) : Filling.Divisor n := s.div fun _ => t

def Slides (U : Set Site) (m : ℕ) (k b e : ℝ) (F : Y.Pt → Bop K) : Prop := ∃ (c : Fin m → Bop K) (A : _), (∀ l, (c l).On U) ∧ Fam Y U A ∧ IsExpr X A ∧
  ∀ u ∈ Set.Ioc 0 b, dist (Finset.univ.sup fun l => (Y.act _ (level s n (k + u)) fun _ => c l).image (sections Y (level s n (k + u)) A)) (Y.act (level s n u) (level s n (k + u)) F).range ≤ e

structure Net (U : Set Site) (m N : ℕ) (k ε η : ℝ) where
  (F G : Fin (m + 1) → Y.Pt → Bop K)
  P : Y.Pt → Bop K
  integral (a) : Y.gauss.Integral (level s n k) (F a) ∧ Y.gauss.Integral (level s n (N * k - k)) (G a)
  slides (a) : ∃ S ⊆ U, (∀ y, (F a y).On S ∧ (G a y).On (U \ S)) ∧ Slides X s S m k ((n + 1) * N * k) (η * rk (Y.frame (level s n k))) (F a)
  mul (a) : G a * F a = P
  unit : (1 - η) * (η * k) ≤ Y.gauss.length 0 (η * k) P
  spans : gens (twist (η * k) (lat (Y.frame (level s n (k + ε * k))))) (Finset.univ.sup fun a => (Y.act (level s n (ε * k)) _ (F a)).act (ball 0)) ≤ η * rk (Y.frame (level s n k))

def Arrays : Prop := ∃ N : ℕ, 0 < N ∧ ∀ k > 0, ∀ ε > 0, ∃ m, ∀ η > 0, ∀ S : Set Site, S.Countable → ∃ U, U.Countable ∧ Disjoint S U ∧ ∃ A : Fin N → Net X s U m N k ε η,
  gens (twist (η * k) (lat (Y.frame (level s n ((n + 1) * N * k))))) (Finset.univ.sup fun h => (Y.act (level s n (n * N * k)) _ (A h).P).act (ball 0)) ≤ η * rk (Y.frame (level s n k))

end SteinbergForms.Canonical.Folding
