import Gln.GaussianModel.RationalPoints.Statement.Points
import Gln.GaussianModel.RationalPoints.Statement.HardConstants
import Gln.GaussianModel.Foundations.Statement.FieldOfIntegers

noncomputable section
namespace GaussianFoundations.Points
open Filter Topology Integers Sheaf ComplexConjugate
open Complex (I)
open scoped InnerProductSpace
variable (k : Type) [Field k] [Ground k] {L : Lin} [World L] [Module k L.M] {Θ : Integers.Theta L} {Z : Flow} (N : Cover Θ Z)
  (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}

def rational : Set (Point k L) := {P | P.Over N.field.toClass}

structure H1 where
  complete : CompleteSpace H
  cls : Point k L → H
  dense : Dense (Submodule.span ℂ (cls '' rational k N) : Set H)
  height {P Q R} : P ∈ rational k N → Q ∈ rational k N → P.IsSum Q R → R.canonical = P.canonical + Q.canonical + 2 * (⟪cls P, cls Q⟫_ℂ).re
  sum {P Q R} : P ∈ rational k N → Q ∈ rational k N → P.IsSum Q R → cls R = cls P + cls Q
  turn {P Q} : P ∈ rational k N → P.IsTurn Q → cls Q = I • cls P
  copy {P} {Q : Point k L} (g) : P ∈ rational k N → Q line = perm g (P line) → cls Q = cls P
  U : Z → H ≃ₗᵢ[ℂ] H
  U_mul (z z' v) : U (z * z') v = U z' (U z v)
  continuous (v) : Continuous fun z => U z v
  translate {P} {Q : Point k L} (z) : P ∈ rational k N → Q line = N.act z (P line) → cls Q = √(Z.exp z) • U z (cls P)

structure RationalPointsTheorem : Prop where
  ext {P Q : Point k L} : P line = Q line → P = Q
  pair {x y : AddMonoid.End L.M} {X Y} : Commute x y → y ^ 2 = x ^ 3 - x → IsGraph X x → IsGraph Y y →
    N.field X → N.field Y → Bdl X → Bdl Y → ∃ P ∈ rational k N, P.HasCoords x y
  sum {P Q} : P ∈ rational k N → Q ∈ rational k N → Indep (P line) (Q line) → ∃! R, R ∈ rational k N ∧ P.IsSum Q R
  turn {P} : P ∈ rational k N → ∃ Q ∈ rational k N, P.IsTurn Q
  copy {P} (g) : P ∈ rational k N → ∃ Q ∈ rational k N, Q line = perm g (P line)
  translate {P} (z) : P ∈ rational k N → ∃ Q ∈ rational k N, Q line = N.act z (P line)
  tate {P} : P ∈ rational k N → Tendsto P.tateHeightQuotient atTop (𝓝 P.canonical)
  exists_H1 : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H), Nonempty (H1 k N H)

variable (Z) in
structure Irrep where
  n : ℕ
  t : ℝ
  ρ : Z.ker →ₜ* Matrix (Fin n) (Fin n) ℂ
  pos : 0 < n
  unitary (g) : star (ρ g) * ρ g = 1
  irreducible (A) : (∀ g, Commute A (ρ g)) → ∃ c : ℂ, A = c • 1

def Irrep.phase (π : Irrep Z) (z : Z) : Matrix (Fin π.n) (Fin π.n) ℂ := π.ρ ⟨Z.phase z, Z.pos_phase z⟩

def Irrep.matrix (π : Irrep Z) (z : Z) : Matrix (Fin π.n) (Fin π.n) ℂ := Complex.exp (π.t * Z.pos z * I) • π.phase z

def Irrep.IsConjugate (π π' : Irrep Z) : Prop := ∀ z, (π'.matrix z).trace = conj (π.matrix z).trace

section
variable [Sheaves L] [Places L]

structure IsFrobenius (Fr : ℕ → Z) : Prop where
  pos (p) : Z.pos (Fr p) = Real.log p
  likely : Tendsto (fun p => placesOver Θ.primes p {v | ¬∃ u ∈ N.act.periods v, IsConj (Fr p) u}) cofinite (𝓝 0)

def HasOrder (π : Irrep Z) (m : ℕ) : Prop := ∃ Fr p₀ r F, IsFrobenius N Fr ∧ Statement.IsLFunction (fun p => π.phase (Fr p)) p₀ r F ∧
  analyticOrderAt F (1 / 2 - π.t * I) = m

end

structure CurveOf where
  L' : Lin
  [world : World L']
  [sheaves : Sheaves L']
  [places : Places L']
  [module : Module k L'.M]
  φ : Ext L L'
  keeps : φ.KeepsSlopes
  scalars (a : k) {G} : IsGraph G (a • ·) → IsGraph (φ G) (a • ·)
  c : Curve L' Z
  swaps : c.C.HasSwaps
  const {ι : Type} [Finite ι] {X : L.Sub ι} : Neutral X → c.C (φ X)
  A : Z → L.Sub Unit
  field : fieldOf A = N.field
  act_A (u z) : N.act u (A z) = A (z * u)
  code (z) : c.A z = φ (A z)

attribute [instance] CurveOf.world CurveOf.sheaves CurveOf.places CurveOf.module

variable {k N H}

def CurveOf.sections (C : CurveOf k N) (e : Presentation (line (k := k))) (g : Equiv.Perm Site) (P Q : Fin n → Point k L) (w w' : ℕ) :
    Set (Fin w × Fin w' × (Fin n → Fin 4) → C.L'.M) :=
  {x | ∀ j s, (fun p : (Fin w × e.ι) × Fin w' × e.κ => act e.f (fun a => x (p.1.1, p.2.1, Function.update s j a)) (p.1.2, p.2.2)) ∈
    mixed (C.c.σ.Γ w (sheaf (C.φ (P j e.E₁)))) (perm g (C.c.σ.Γ w' (sheaf (C.φ (Q j e.E₂)))))}

namespace H1
variable (h : H1 k N H)

def copies (π : Irrep Z) : Set (Fin π.n → H) := {v | ∀ z a, h.U z (v a) = ∑ b, π.matrix z a b • v b}

def mult (π : Irrep Z) : Cardinal := Module.rank ℂ (Submodule.span ℂ (h.copies π))

def part (π : Irrep Z) : Submodule ℂ H := .span ℂ (⋃ v ∈ h.copies π, Set.range v)

def eigen (s : ℂ) : Cardinal := Module.rank ℂ (Submodule.span ℂ {v : H | ∀ z, √(Z.exp z) • h.U z v = Complex.exp (s * Z.pos z) • v})

structure Sharp (P : ℕ → Point k L) (u : H) : Prop where
  mem (r) : P r ∈ rational k N
  cls : Tendsto (fun r => h.cls (P r)) (hyperfilter ℕ) (𝓝 u)
  naive : Tendsto (fun r => (P r).naive) (hyperfilter ℕ) (𝓝 (‖u‖ ^ 2))

structure SharpOn (S : Set Site) (P : ℕ → Fin n → Point k L) (u : Fin n → H) : Prop where
  sharp (j) : h.Sharp (P · j) (u j)
  on (r j) : On S (P r j line)
  indep (r) : Pairwise fun j l => Indep (P r j line) (P r l line)

structure IsCup (ω : H →ₗ[ℂ] H →ₗ[ℂ] ℂ) (ε : ℝ) : Prop where
  sign : ε = 1 ∨ ε = -1
  alternating (v) : ω v v = 0
  volume (C : CurveOf k N) (e) {S : Set Site} {g : Equiv.Perm Site} {n} {P Q} {u v : Fin n → H} :
    S.Countable → C.c.σ.sites ⊆ S → Disjoint S (g '' S) → h.SharpOn (S \ C.c.σ.sites) P u → h.SharpOn (S \ C.c.σ.sites) Q v →
    ∃ w₀ : ℕ, ∀ w ≥ w₀, ∀ w' ≥ w₀, ∃ X : ℕ → C.L'.Sub (Fin w × Fin w' × (Fin n → Fin 4)), (∀ r, X r = C.sections e g (P r) (Q r) w w') ∧
      Tendsto (fun r => rk (X r)) (hyperfilter ℕ) (𝓝 ((w - 2 * ∑ j, ‖u j‖ ^ 2) * (w' - 2 * ∑ j, ‖v j‖ ^ 2) -
        4 * ∑ j, ∑ l, (⟪u j, u l⟫_ℂ * ⟪v l, v j⟫_ℂ + ε * conj (ω (u j) (u l)) * ω (v j) (v l)).re))

def PairsSpan : Prop := Dense (Submodule.span ℂ (h.cls '' {P ∈ rational k N | ∃ x y, Commute x y ∧ y ^ 2 = x ^ 3 - x ∧ P.HasCoords x y}) : Set H)

variable [Sheaves L] [Places L]

structure TheoremB : Prop where
  discrete : Dense ((⨆ π, h.part π : Submodule ℂ H) : Set H)
  order (π) : ∃! m, HasOrder N π m
  le {π m} : HasOrder N π m → h.mult π ≤ m
  zeta (s) : h.eigen s ≤ analyticOrderNatAt completedRiemannZeta s

structure RationalPointsDuality : Prop where
  curve : Nonempty (CurveOf k N)
  sharp (u) : ∃ P, h.Sharp P u
  exists_cup : ∃ ω ε, h.IsCup ω ε
  unique {ω ε ω' ε'} : h.IsCup ω ε → h.IsCup ω' ε' → ∃ a : ℂ, ‖a‖ = 1 ∧ ω' = a • ω
  translate {ω ε} : h.IsCup ω ε → ∀ z u v, ω (√(Z.exp z) • h.U z u) (√(Z.exp z) • h.U z v) = Z.exp z * ω u v
  star {ω ε} : h.IsCup ω ε → ∃ J : H →ₗ⋆[ℂ] H, (∀ u v, ω u v = ⟪J u, v⟫_ℂ) ∧ (∀ u, ‖J u‖ ≤ ‖u‖) ∧ (∀ z u, J (h.U z u) = h.U z (J u)) ∧
    ∀ (π π' : Irrep Z) m, π.IsConjugate π' → HasOrder N π m → h.mult π = m → h.mult π' = m →
      (0 < m → ε = 1) ∧ ∀ u ∈ h.part π ⊔ h.part π', ‖J u‖ = ‖u‖ ∧ J (J u) = -u

structure ZerosArePoints₂ : Prop where
  eq {π m} : HasOrder N π m → h.mult π = m
  zeta (s) : h.eigen s = analyticOrderNatAt completedRiemannZeta s
  quaternions {ω ε} : h.IsCup ω ε → ∃ J : H ≃ₗᵢ⋆[ℂ] H, (∀ u v, ω u v = ⟪J u, v⟫_ℂ) ∧ ∀ u, J (J u) = -u

end H1

def ScalarsExist : Prop := ∀ (L : Lin) [World L] [Large L], Nonempty (Integers.Theta L) → (∃ x : L.M, 2 • x ≠ 0) →
  ∃ (k : Type) (_ : Field k) (_ : Ground k) (_ : Module k L.M), Scalars k L

def PointsAreZeros : Prop := ScalarsExist ∧
  ∀ (k : Type) [Field k] [Ground k] (L : Lin) [World L] [Sheaves L] [Places L] [Large L] [Module k L.M] [Scalars k L]
    (Θ : Integers.Theta L) (Z : Flow) (N : Cover Θ Z), Z.Lie → RationalPointsTheorem k N ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (h : H1 k N H), h.PairsSpan ∧ h.TheoremB ∧ h.RationalPointsDuality

def ZerosArePoints : Prop :=
  ∀ (k : Type) [Field k] [Ground k] [CharZero k] (L : Lin) [World L] [Sheaves L] [Places L] [Large L] [Module k L.M] [Scalars k L]
    (Θ : Integers.Theta L) (Z : Flow) (N : Cover Θ Z), Z.Lie → Hard L →
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (h : H1 k N H), h.ZerosArePoints₂

end GaussianFoundations.Points
