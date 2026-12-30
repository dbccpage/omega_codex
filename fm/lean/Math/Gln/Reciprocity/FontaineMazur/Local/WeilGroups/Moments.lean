import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.Archimedean

noncomputable section

open MeasureTheory Real Set Filter Topology NumberField
open scoped BigOperators ComplexConjugate

namespace FontaineMazurTheory.Local

def unitaryChar (n : ℤ × ℝ) (z : ℂˣ) : ℂ :=
  ((z : ℂ) / ‖(z : ℂ)‖) ^ n.1 * Complex.exp ((n.2 * (2 * log ‖(z : ℂ)‖) : ℝ) * Complex.I)

def parameterTrace (P : Multiset (ℤ × ℝ)) (z : ℂˣ) : ℂ := (P.map (unitaryChar · z)).sum

def tensorTrace {ι : Type} (a b : Multiset ι) (x : ι → ℂ) : ℂ := (a.map x).prod * conj (b.map x).prod

def complexCoord {K : Type} (ψ : K → Circle) (φ : Pt K) : ℂˣ :=
  .mk0 (exp (φ.u / 2) * ψ φ.sheet) (mul_ne_zero (Complex.ofReal_ne_zero.2 (exp_pos _).ne') (Circle.coe_ne_zero _))

namespace Tower

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ}
  {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] (T : Tower K Ω G) {ι J : Type} [Fintype J]

def complexTotal : Measure (Pt K) := T.archTotal.restrict (rectangle (Ioi 0) T.gal.ker)

structure IsAngle (ψ : K → Circle) : Prop where
  continuous : Continuous ψ
  map_mul : ∀ {a b}, T.gal a = 1 → T.gal b = 1 → ψ (a * b) = ψ a * ψ b
  map_conj : ∀ {j a} {e : Ω →+* ℂ}, ComplexEmbedding.IsConj e (T.gal j) → T.gal a = 1 → ψ (j * a * j⁻¹) = (ψ a)⁻¹
  decay : ∀ D, Weil.IsTest D → tsupport D ⊆ Ioi 0 →
    Tendsto (fun k : ℕ => (∫ φ, D φ.u * (ψ φ.sheet : ℂ) ^ k ∂T.complexTotal).re) atTop (𝓝 0)

structure HasMoments (ψ : K → Circle) (t : ι → K → ℂ) (P : J → ι → Multiset (ℤ × ℝ)) : Prop where
  isAngle : T.IsAngle ψ
  continuous : ∀ i, Continuous (t i)
  isTrace : ∀ i, ∃ (r : ℕ) (U : K → Matrix (Fin r) (Fin r) ℂ),
    ∀ {a b}, T.gal a = 1 → T.gal b = 1 → t i (a * b) = (U a * U b).trace
  rank_eq : ∀ τ i, t i 1 = (P τ i).card
  faithful : ∀ {k}, T.gal k = 1 → ψ k = 1 → (∀ i, t i k = t i 1) → k = 1
  moment : ∀ D, Weil.IsTest D → tsupport D ⊆ Ioi 0 → ∀ n a b,
    ∫ φ, D φ.u * (unitaryChar n (complexCoord ψ φ) * tensorTrace a b (t · φ.sheet)) ∂T.complexTotal =
      𝔼 τ, ∫ φ, D φ.u * (unitaryChar n (complexCoord ψ φ) *
        tensorTrace a b fun i => parameterTrace (P τ i) (complexCoord ψ φ)) ∂T.complexTotal

end Tower

end FontaineMazurTheory.Local
