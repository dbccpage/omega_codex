import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.ConvexFamilies
import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.CosineSeries
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.Defs

noncomputable section
namespace FormsAsCovers.Tests.Flat
open Grand Grand.Limit Tube
variable {n : ℕ} {P : Type}

structure IsUnits [Divisors P] (c : P → Chain n) : Prop where
  unit (φ : Test (Fin n) ℝ) : (fun p => (c p).G φ) ∈ units P
  bound : ∃ k C, ∀ (φ : Test (Fin n) ℝ) p, |(c p).G φ| ≤ C * φ.gauge k * majorant p

abbrev Label (n : ℕ) := Fin n → Fin n → ℝ

def std : Label n := fun i => Pi.single i 1

def comb (g : Label n) : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ := Fintype.linearCombination ℝ g

open Classical in
def frame (g : Label n) : GL (Fin n) ℝ := if h : IsUnit (Matrix.of g).transpose then h.unit else 1

def seen (c : Chain n) (g : Label n) : Chain n := (Chain.join (frame g) 1)⁻¹ • c

def pts (c : Chain n) (t : ℝ) : AddSubgroup (Fin n → ℝ) := (points c t).comap (WithLp.addEquiv 2 _).symm.toAddMonoidHom

def arrive (c : Chain n) (v : Fin n → ℝ) : ℝ := enter c (WithLp.toLp 2 v)

def Clear (c : Chain n) (S : Set (Fin n → ℝ)) (b : ℝ) : Prop := ∀ t < b, t ∈ c.times 1 ∧ ∀ v ∈ pts c t, v ∈ S → v = 0

structure EntersWithoutShortVector (c : Chain n) (v : Fin n → ℝ) (b : ℝ) : Prop where
  sharp : c.z = 0
  mem : v ∈ pts c (arrive c v)
  lt : arrive c v < b
  clear : Clear c (Metric.ball 0 2⁻¹) b

structure Spans (c : Chain n) (J : Finset (Fin n)) (R : ℝ) (g : Label n) (a b : ℝ) : Prop where
  lt : a < b
  mem {i} : i ∈ J → g i ∈ pts c a
  other {i} : i ∉ J → g i = std i
  atomic {t} : t < b → t ∈ c.times 1
  span {t v} : t < b → v ∈ pts c t → ‖v‖ ≤ R → ∃ k : Fin n → ℤ, (∀ i ∉ J, k i = 0) ∧ comb g (int k) = v

structure IsDepth [Divisors P] (c : P → Chain n) (J : Finset (Fin n)) (R ε : ℝ) (X Y : P → ℝ) (g : P → Label n) : Prop where
  concave : IsConvex fun p => -X p
  dominated : ∃ H, Dominates H Y
  near (p) : dist (g p) std ≤ 2 * ε
  spans {p} : (c p).z = 0 → Y p < X p → Spans (c p) J R (g p) (Y p) (X p)
  le {p h a b} : (c p).z = 0 → dist h std ≤ ε → Spans (c p) J (R + 1) h a b → Y p ≤ a ∧ b ≤ X p ∧ g p = h

structure Near (c : P → Chain n) (ε : ℝ) (Z : Set P) (g : P → Label n) : Prop where
  dist_le {p} : p ∈ Z → dist (g p) std ≤ ε
  stays {p} : p ∈ Z → Stays (seen (c p) (g p))

end FormsAsCovers.Tests.Flat
