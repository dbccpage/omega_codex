import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.CuspForms

noncomputable section
namespace AutomorphicGLn.Statement.Adelic
open NumberField IsDedekindDomain MeasureTheory ComplexConjugate
open scoped Pointwise

variable (k : Type) [Field k] [NumberField k] (n : ℕ)

abbrev Adele := ℂ × FiniteAdeleRing (𝓞 k) k

def emb : k →+* ℂ := Classical.arbitrary _

def principal : k →+* Adele k := (emb k).prod (algebraMap _ _)

def realAdeles : Subring (Adele k) :=
  Complex.ofRealHom.range.prod ((algebraMap k (FiniteAdeleRing (𝓞 k) k)).comp (algebraMap ℚ k)).range.topologicalClosure

abbrev G := GL (Fin n) (Adele k)

instance (priority := high) : MeasurableSpace (G k n) := borel _

def global : Subgroup (G k n) := (Matrix.GeneralLinearGroup.map (principal k)).range

def real : Subgroup (G k n) := (Matrix.GeneralLinearGroup.map (realAdeles k).subtype).range

def unipotent : Set (G k n) := {g | ∀ i j, j ≤ i → g i j = (1 : G k n) i j}

def radical (r : ℕ) : Set (G k n) := {g | ∀ i j : Fin n, ¬(i < r ∧ r ≤ j) → g i j = (1 : G k n) i j}

def corner : Set (G k n) := {g | ∀ i j : Fin n, i.1 + 1 = n ∨ j.1 + 1 = n → g i j = (1 : G k n) i j}

def scalars : Set (G k n) := {g | ∃ z : ℝ, 0 < z ∧ g.1 = Matrix.diagonal fun _ => ((z : ℂ), 1)}

variable {k n}

def Agree (g h : G k n) : Option (Place k) → Prop
  | none => ∀ i j, (g i j).1 = (h i j).1
  | some v => ∀ i j, (g i j).2 v = (h i j).2 v

def under (v : Option (Place k)) : ℕ := v.elim 0 below

def Divides (v : Place k) (l : ℕ) (x : Adele k) : Prop := Valued.v (x.2 v) ≤ WithZero.exp (-l : ℤ)

def HasOrder (g : G k n) (v : Place k) (j : ℕ) : Prop :=
  (∀ i i', Divides v 0 (g i i')) ∧ Valued.v (g.1.det.2 v) = WithZero.exp (-j : ℤ)

variable (n)

def atPlaces (S : Set (Option (Place k))) : Set (G k n) := {g | ∀ v ∉ S, Agree g 1 v}

def congruence (S : Set (Place k)) (e : Place k → ℕ) : Set (G k n) :=
  {g ∈ atPlaces n (some '' S) | ∀ v, HasOrder g v 0 ∧ ∀ i j, Divides v (e v) ((g.1 - 1) i j)}

def lastRow (v : Place k) (l : ℕ) : Set (G k n) :=
  {g ∈ congruence n {v} 0 | ∀ i j : Fin n, i.1 + 1 = n → Divides v l ((g.1 - 1) i j)}

variable {n}

def atInfinity : GL (Fin n) ℂ →* G k n := Units.map
  { toFun a := .of fun i j => (a i j, (1 : Matrix _ _ _) i j)
    map_one' := Matrix.ext fun i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h]
    map_mul' a b := Matrix.ext fun i j => by
      simp [Matrix.mul_apply, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Matrix.one_apply] }

def absDet (g : G k n) : ℝ := ‖g.1.det.1‖ ^ 2 * ‖g.1.det.2‖

def right (a : G k n) (φ : G k n → ℂ) (g : G k n) : ℂ := φ (g * a)

def Fixed (H : Set (G k n)) (φ : G k n → ℂ) : Prop := ∀ a ∈ H, ∀ g, φ (g * a) = φ g

def HasLevel (e : Place k →₀ ℕ) (φ : G k n → ℂ) : Prop := Fixed (congruence n .univ e) φ

def IsLocal (v : Option (Place k)) (φ : G k n → ℂ) : Prop := ∀ g h, Agree g h v → φ g = φ h

def cosetSum (v : Place k) (S : Set (G k n)) (φ : G k n → ℂ) (g : G k n) : ℂ :=
  ∑ᶠ C ∈ (· • congruence n {v} 0) '' S, φ (g * Classical.epsilon (· ∈ C))

def hecke (v : Place k) (j : ℕ) : (G k n → ℂ) → G k n → ℂ := cosetSum v {a ∈ atPlaces n {some v} | HasOrder a v j}

def heckeValue (n : ℕ) (v : Place k) (j : ℕ) (α : Multiset ℂ) : ℂ :=
  (√(ResidueFieldSize v) : ℝ) ^ (j * (n - 1)) * (α.map fun a => PowerSeries.mk (a ^ ·)).prod.coeff j

abbrev Lie (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def flow (X : Lie n) (t : ℝ) : G k n := atInfinity (Matrix.isUnit_exp (t • X)).unit

def derivs : List (Lie n) → (G k n → ℂ) → G k n → ℂ
  | [], φ => φ
  | X :: L, φ => fun g => deriv (fun t => derivs L φ (g * flow X t)) 0

def words (n d : ℕ) : Set (List (Lie n)) := {L | L.length ≤ d ∧ ∀ X ∈ L, ∀ i j, ‖X i j‖ ≤ 1}

structure IsSmooth (φ : G k n → ℂ) : Prop where
  level : ∃ e, HasLevel e φ
  continuous (L) : Continuous (derivs L φ)
  differentiable (L X g) : DifferentiableAt ℝ (fun t => derivs L φ (g * flow X t)) 0

structure IsHaar (H : Set (G k n)) (μ : Measure (G k n)) : Prop where
  ne_zero : μ ≠ 0
  compl : μ Hᶜ = 0
  finite : IsFiniteMeasureOnCompacts μ
  invariant : ∀ h ∈ H, μ.map (h * ·) = μ

def quot (H H' : Set (G k n)) : Measure (G k n) :=
  Classical.epsilon fun μ => SFinite μ ∧ ∃ ν, IsHaar H ν ∧ IsHaar H' (ν ∗ₘ μ)

variable (k n) in
def autMeasure (H : Set (G k n)) : Measure (G k n) := (quot (global k n ∩ H) H).restrict (absDet ⁻¹' .Ico 1 2)

def petersson (φ φ' : G k n → ℂ) : ℂ := ∫ g, φ g * conj (φ' g) ∂autMeasure k n .univ

def period (φ : G k n → ℂ) : ℂ := ∫ g, φ g ∂autMeasure k n (real k n)

def kirillov (H : Set (G k n)) : Measure (G k n) := quot (unipotent k n ∩ (corner k n ∩ H)) (corner k n ∩ H)

structure IsCuspidal (φ : G k n → ℂ) : Prop extends IsSmooth φ where
  automorphic : ∀ γ ∈ global k n, ∀ g, φ (γ * g) = φ g
  bounded (L) : ∃ A, ∀ g, ‖derivs L φ g‖ ≤ A
  cuspidal : ∀ r ∈ Set.Ioo 0 n, ∀ g, ∫ u, φ (u * g) ∂quot (global k n ∩ radical k n r) (radical k n r) = 0

def generic (ψ : AddChar (Adele k) Circle) (u : G k n) : ℂ := ψ (∑ i : Fin n, ∑ j : Fin n with i.1 + 1 = j.1, u i j)

def whittaker (ψ : AddChar (Adele k) Circle) (φ : G k n → ℂ) (g : G k n) : ℂ :=
  ∫ u, φ (u * g) * conj (generic ψ u) ∂quot (global k n ∩ unipotent k n) (unipotent k n)

end AutomorphicGLn.Statement.Adelic
