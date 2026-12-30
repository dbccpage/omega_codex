import Gln.GaussianModel.FormsAsCovers.SheafTests.NullPolynomials
import Gln.GaussianModel.FormsAsCovers.SheafTests.PatchFarTest

namespace FormsAsCovers.Near
open Tests Filter
open MvPolynomial (X)
variable {P : Type} (T : Sheaves P) (Y : Space P) (z W : P → ℝ)

def Inherits (M N : T.Ob) : Prop := ∀ ⦃G⦄, 0 ≤ G → T.Dom 1 G → T.Kills G M → T.Kills G N

structure Rules (C : ℕ) (K : ℝ) : Prop where
  const : T.C = C
  one_le : 1 ≤ K
  segre {u v M c} : u ∈ T.Nef → v ∈ T.Nef → (∀ n : ℕ, n ≤ K → T.mass (T.twist ((n : ℝ) • (u + v)) M) ≤ c) → T.mass (T.twist u M) ≤ K * c
  summand {D M} : T.Eff D → T.Kills D M → T.mass M ≤ T.mass (T.cone D M)
  cut {ι : Type} [Fintype ι] {D : ι → P → ℝ} {M} : (∀ i, 0 ≤ D i) → (∀ s : Finset ι, T.Dom 2⁻¹ (∑ i ∈ s, D i)) → T.Kills (∑ i, D i) M →
    T.Built (fun N => Inherits T M N ∧ ∃ i, T.Kills (D i) N) (K * T.mass M) M
  even {Z t M} {a : ℝ} {n : ℕ} : 0 ≤ Z → T.Dom 1 Z → 0 < n → 0 ≤ a → T.Additive (fun _ => True) t →
    (∀ N, Inherits T M N → T.LiesOn Z N → |t N| ≤ a * T.mass N) →
    (∀ N, Inherits T M N → |t N| ≤ a * (T.mass N + n * T.mass (T.cone ((n : ℝ)⁻¹ • Z) N))) → |t M| ≤ K * a * T.mass M

def NormOn (Q : T.Ob → Prop) (ζ : Poly P) (a : ℝ) : Prop :=
  ∀ ⦃c χ⦄, T.IsTest (fun _ => True) c χ → ∀ ⦃M⦄, Q M → |T.op ζ χ M| ≤ a * c * T.mass M

def DeepNorm (Q : T.Ob → Prop) (ζ : Poly P) (a : ℝ) : Prop := ∀ᶠ l : ℕ in atTop, NormOn T (fun M => Q M ∧ T.LiesOn (W - (l : ℝ) • z) M) ζ a

def Within (S : Set P) (c : ℝ) (u : P → ℝ) : Prop := ∀ᶠ l : ℕ in atTop, ∀ p ∈ S, l * z p < W p → |u p| ≤ c * z p

def NearConvex (S : Set P) (u : P → ℝ) : Prop := ∃ v ∈ Y.Convex, ∀ ε > 0, Within z W S ε (v - u)

def NearFlat (S : Set P) (u : P → ℝ) : Prop := ∃ v c, Within z W S c (u - v) ∧ NearConvex Y z W S v ∧ NearConvex Y z W S (-v)

structure IsNearFrame {k : ℕ} (G ξ : P → ℝ) (a : Fin k → P → ℝ) : Prop where
  div : ξ ∈ Y.Div
  memDivisors (i) : a i ∈ Y.Div
  nonneg (i p) : 0 ≤ a i p
  zero (p) : 0 < G p → ∃ i, a i p = 0
  flat (i) : NearFlat Y z W {p | 0 < G p ∧ a i p < W p} (a i - ξ)

structure IsEdge {k : ℕ} (G ξ η : P → ℝ) (a b : Fin k → P → ℝ) : Prop where
  div : G ∈ Y.Div
  nonneg : 0 ≤ G
  below : Below G (W ⊔ 0)
  left : IsNearFrame Y z W G ξ a
  right : IsNearFrame Y z W G η b
  twice : ∃ c, ∀ p j, 0 < G p → c * z p < W p → a j p + b j p < W p → ∃ i ≠ j, a i p + b i p ≤ a j p + b j p + c * z p

noncomputable def theta (k : ℕ) (ξ η : P → ℝ) : Poly P := geom k (X ξ) (-X η)

structure IsBand : Prop where
  convex : z ∈ Y.Convex
  nonneg : 0 ≤ z
  concave : -W ∈ Y.Convex

def ample (C : ℕ) (K : ℝ) : Filter (Sheaves P) where
  sets := {S | ∃ H ∈ Y.Convex, ∀ᶠ T in Y.rich, Rules T C K → T.H - H ∈ T.Nef → T ∈ S}
  univ_sets := ⟨0, zero_mem _, by simp⟩
  sets_of_superset := fun ⟨H, c, h⟩ l => ⟨H, c, h.mono fun _ h r n => l (h r n)⟩
  inter_sets := fun ⟨H, c, h⟩ ⟨H', c', h'⟩ => ⟨H + H', add_mem c c', by
    filter_upwards [h, h', Space.eventually_nef c, Space.eventually_nef c'] with T h h' c c' r n
    exact ⟨h r (by convert add_mem n c' using 1; abel), h' r (by convert add_mem n c using 1; abel)⟩⟩

end FormsAsCovers.Near
