/-!
# The classical-action wave and its exact Schrödinger residual

AuthorityEffect: None.

Lohmiller and Slotine, "On computing quantum waves exactly from classical action",
Proc. R. Soc. A 482: 20250413 (2026), Lemma 3.1, state that for each action branch the wave
`ψ = √ρ · exp(i φ / ħ)` solves the Schrödinger equation exactly when `φ` solves the
Hamilton–Jacobi equation and `ρ` solves the classical continuity equation.

This module computes the Schrödinger residual of that wave without any approximation, in an
arbitrary commutative ring with derivations, and shows that it equals the Hamilton–Jacobi
residual, the continuity residual and one further term, `ħ² M⁻¹ √ρ Δ√ρ`. That term is not
removed by the two classical equations. The wave solves the Schrödinger equation exactly if and
only if `Δ√ρ = 0`.

Conventions. `a` stands for `√ρ` and `E` for `exp(i φ / ħ)`; the only facts used about `E` are
`∂E = (i/ħ) (∂φ) E` for each derivation `∂`. `I` is an element with `I * I = -1`; `hi` and `mi`
are inverses of `h` (ħ) and `m` (the constant mass). Each residual is multiplied by 2 so that no
division by 2 is needed. One spatial dimension is treated first, then three dimensions with the
Laplacian `∂x∂x + ∂y∂y + ∂z∂z` and constant isotropic mass. No vector potential is included.

Supplied: the ring, the derivations, the phase factor law above, the constant mass.
Derived (kernel-checked below): the residual identities, the exactness criterion, and for finite
branch sums that the residual is additive, so the sum is exact iff the branch residuals sum to zero.
-/

namespace ClassicalActionWave

/-- A derivation of a commutative ring: an additive map obeying the Leibniz rule. -/
structure Derivation (R : Type) [Lean.Grind.CommRing R] where
  /-- The underlying map. -/
  toFun : R → R
  /-- Additivity. -/
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y
  /-- The Leibniz rule. -/
  map_mul : ∀ x y, toFun (x * y) = toFun x * y + x * toFun y

instance {R : Type} [Lean.Grind.CommRing R] : CoeFun (Derivation R) (fun _ => R → R) :=
  ⟨Derivation.toFun⟩

section OneDimension

variable {R : Type} [Lean.Grind.CommRing R]

/-- Twice the Schrödinger residual `i ħ ∂t ψ + (ħ² / 2m) ∂x² ψ − V ψ`. -/
def schrodingerResidual (Dt Dx : Derivation R) (I h mi V ψ : R) : R :=
  2 * I * h * Dt ψ + h * h * mi * Dx (Dx ψ) - 2 * V * ψ

/-- Twice the Hamilton–Jacobi residual `∂t φ + (∂x φ)² / 2m + V`. -/
def hamiltonJacobiResidual (Dt Dx : Derivation R) (mi V φ : R) : R :=
  2 * Dt φ + mi * (Dx φ * Dx φ) + 2 * V

/-- The continuity residual `∂t ρ + ∂x (ρ ∂x φ / m)` for `ρ = a * a`. -/
def continuityResidual (Dt Dx : Derivation R) (mi a φ : R) : R :=
  Dt (a * a) + mi * Dx (a * a * Dx φ)

/-- The exact residual identity in one dimension:
`a · S[aE] = E · (i ħ C − a² H + ħ² m⁻¹ a ∂x² a)`, where `S`, `H`, `C` are the doubled
Schrödinger, Hamilton–Jacobi and continuity residuals. No term is dropped. -/
theorem residual_identity (Dt Dx : Derivation R) (I h hi mi V a φ E : R)
    (hI : I * I = -1) (hh : h * hi = 1) (hIx : Dx I = 0) (hhix : Dx hi = 0)
    (hEt : Dt E = I * hi * Dt φ * E) (hEx : Dx E = I * hi * Dx φ * E) :
    a * schrodingerResidual Dt Dx I h mi V (a * E)
      = E * (I * h * continuityResidual Dt Dx mi a φ
              - a * a * hamiltonJacobiResidual Dt Dx mi V φ
              + h * h * mi * a * Dx (Dx a)) := by
  simp only [schrodingerResidual, hamiltonJacobiResidual, continuityResidual,
    Derivation.map_add, Derivation.map_mul, hEt, hEx, hIx, hhix]
  grind

/-- Exactness criterion in one dimension. If `φ` solves the Hamilton–Jacobi equation, `ρ = a²`
solves the continuity equation, and `a`, `E`, `h`, `mi` are invertible, then `aE` solves the
Schrödinger equation if and only if `∂x² a = 0`. -/
theorem schrodinger_iff_amplitude_flat (Dt Dx : Derivation R) (I h hi m mi V a ai φ E Ei : R)
    (hI : I * I = -1) (hh : h * hi = 1) (hm : m * mi = 1) (ha : a * ai = 1) (hE : E * Ei = 1)
    (hIx : Dx I = 0) (hhix : Dx hi = 0)
    (hEt : Dt E = I * hi * Dt φ * E) (hEx : Dx E = I * hi * Dx φ * E)
    (hHJ : hamiltonJacobiResidual Dt Dx mi V φ = 0)
    (hC : continuityResidual Dt Dx mi a φ = 0) :
    schrodingerResidual Dt Dx I h mi V (a * E) = 0 ↔ Dx (Dx a) = 0 := by
  have key := residual_identity Dt Dx I h hi mi V a φ E hI hh hIx hhix hEt hEx
  rw [hHJ, hC] at key
  constructor
  · intro hS
    rw [hS] at key
    -- key : a * 0 = E * (I*h*0 - a*a*0 + h*h*mi*a*Dx (Dx a))
    have : h * h * mi * a * Dx (Dx a) * E = 0 := by grind
    have h2 : Dx (Dx a) = (hi * hi * m * ai * Ei) * (h * h * mi * a * Dx (Dx a) * E) := by
      grind
    rw [h2, this]; grind
  · intro hA
    rw [hA] at key
    have : a * schrodingerResidual Dt Dx I h mi V (a * E) = 0 := by rw [key]; grind
    have h2 : schrodingerResidual Dt Dx I h mi V (a * E)
        = ai * (a * schrodingerResidual Dt Dx I h mi V (a * E)) := by grind
    rw [h2, this]; grind

/-- The failure of the general statement, in residual form: when both classical equations
hold, the Schrödinger residual of `aE`, multiplied by `a`, is exactly `ħ² m⁻¹ a (∂x² a) E`. It
vanishes only where `∂x² a` does (or where `a` or `E` does). -/
theorem residual_under_classical_equations (Dt Dx : Derivation R) (I h hi mi V a φ E : R)
    (hI : I * I = -1) (hh : h * hi = 1) (hIx : Dx I = 0) (hhix : Dx hi = 0)
    (hEt : Dt E = I * hi * Dt φ * E) (hEx : Dx E = I * hi * Dx φ * E)
    (hHJ : hamiltonJacobiResidual Dt Dx mi V φ = 0)
    (hC : continuityResidual Dt Dx mi a φ = 0) :
    a * schrodingerResidual Dt Dx I h mi V (a * E) = h * h * mi * a * Dx (Dx a) * E := by
  have key := residual_identity Dt Dx I h hi mi V a φ E hI hh hIx hhix hEt hEx
  rw [hHJ, hC] at key
  rw [key]; grind

end OneDimension

section ThreeDimensions

variable {R : Type} [Lean.Grind.CommRing R]

/-- Twice the three-dimensional Schrödinger residual with constant isotropic mass. -/
def schrodingerResidual3 (Dt Dx Dy Dz : Derivation R) (I h mi V ψ : R) : R :=
  2 * I * h * Dt ψ + h * h * mi * (Dx (Dx ψ) + Dy (Dy ψ) + Dz (Dz ψ)) - 2 * V * ψ

/-- Twice the three-dimensional Hamilton–Jacobi residual. -/
def hamiltonJacobiResidual3 (Dt Dx Dy Dz : Derivation R) (mi V φ : R) : R :=
  2 * Dt φ + mi * (Dx φ * Dx φ + Dy φ * Dy φ + Dz φ * Dz φ) + 2 * V

/-- The three-dimensional continuity residual for `ρ = a * a`. -/
def continuityResidual3 (Dt Dx Dy Dz : Derivation R) (mi a φ : R) : R :=
  Dt (a * a) + mi * (Dx (a * a * Dx φ) + Dy (a * a * Dy φ) + Dz (a * a * Dz φ))

/-- The exact residual identity in three dimensions: the extra term is `ħ² m⁻¹ a Δa`. -/
theorem residual_identity3 (Dt Dx Dy Dz : Derivation R) (I h hi mi V a φ E : R)
    (hI : I * I = -1) (hh : h * hi = 1)
    (hIx : Dx I = 0) (hIy : Dy I = 0) (hIz : Dz I = 0)
    (hhix : Dx hi = 0) (hhiy : Dy hi = 0) (hhiz : Dz hi = 0)
    (hEt : Dt E = I * hi * Dt φ * E) (hEx : Dx E = I * hi * Dx φ * E)
    (hEy : Dy E = I * hi * Dy φ * E) (hEz : Dz E = I * hi * Dz φ * E) :
    a * schrodingerResidual3 Dt Dx Dy Dz I h mi V (a * E)
      = E * (I * h * continuityResidual3 Dt Dx Dy Dz mi a φ
              - a * a * hamiltonJacobiResidual3 Dt Dx Dy Dz mi V φ
              + h * h * mi * a * (Dx (Dx a) + Dy (Dy a) + Dz (Dz a))) := by
  simp only [schrodingerResidual3, hamiltonJacobiResidual3, continuityResidual3,
    Derivation.map_add, Derivation.map_mul, hEt, hEx, hEy, hEz,
    hIx, hIy, hIz, hhix, hhiy, hhiz]
  grind

/-- Exactness criterion in three dimensions: under both classical equations, with `a`, `E`,
`h`, `mi` invertible, `aE` solves the Schrödinger equation if and only if `Δa = 0`. -/
theorem schrodinger_iff_amplitude_harmonic3 (Dt Dx Dy Dz : Derivation R)
    (I h hi m mi V a ai φ E Ei : R)
    (hI : I * I = -1) (hh : h * hi = 1) (hm : m * mi = 1) (ha : a * ai = 1) (hE : E * Ei = 1)
    (hIx : Dx I = 0) (hIy : Dy I = 0) (hIz : Dz I = 0)
    (hhix : Dx hi = 0) (hhiy : Dy hi = 0) (hhiz : Dz hi = 0)
    (hEt : Dt E = I * hi * Dt φ * E) (hEx : Dx E = I * hi * Dx φ * E)
    (hEy : Dy E = I * hi * Dy φ * E) (hEz : Dz E = I * hi * Dz φ * E)
    (hHJ : hamiltonJacobiResidual3 Dt Dx Dy Dz mi V φ = 0)
    (hC : continuityResidual3 Dt Dx Dy Dz mi a φ = 0) :
    schrodingerResidual3 Dt Dx Dy Dz I h mi V (a * E) = 0
      ↔ Dx (Dx a) + Dy (Dy a) + Dz (Dz a) = 0 := by
  have key := residual_identity3 Dt Dx Dy Dz I h hi mi V a φ E hI hh hIx hIy hIz
    hhix hhiy hhiz hEt hEx hEy hEz
  rw [hHJ, hC] at key
  constructor
  · intro hS
    rw [hS] at key
    have : h * h * mi * a * (Dx (Dx a) + Dy (Dy a) + Dz (Dz a)) * E = 0 := by grind
    have h2 : Dx (Dx a) + Dy (Dy a) + Dz (Dz a)
        = (hi * hi * m * ai * Ei) * (h * h * mi * a * (Dx (Dx a) + Dy (Dy a) + Dz (Dz a)) * E) := by
      grind
    rw [h2, this]; grind
  · intro hA
    rw [hA] at key
    have : a * schrodingerResidual3 Dt Dx Dy Dz I h mi V (a * E) = 0 := by rw [key]; grind
    have h2 : schrodingerResidual3 Dt Dx Dy Dz I h mi V (a * E)
        = ai * (a * schrodingerResidual3 Dt Dx Dy Dz I h mi V (a * E)) := by grind
    rw [h2, this]; grind

end ThreeDimensions

/-- Sum over branches: the Schrödinger residual is additive, so a finite sum of branch waves
solves the equation whenever every branch wave does (the paper's Theorem 3.2 step). -/
theorem residual_add {R : Type} [Lean.Grind.CommRing R] (Dt Dx : Derivation R)
    (I h mi V ψ χ : R) :
    schrodingerResidual Dt Dx I h mi V (ψ + χ)
      = schrodingerResidual Dt Dx I h mi V ψ + schrodingerResidual Dt Dx I h mi V χ := by
  simp only [schrodingerResidual, Derivation.map_add]
  grind

/-- The same additivity for a finite list of branch waves. -/
theorem residual_sum {R : Type} [Lean.Grind.CommRing R] (Dt Dx : Derivation R)
    (I h mi V : R) (ψs : List R) :
    schrodingerResidual Dt Dx I h mi V (ψs.foldr (· + ·) 0)
      = ψs.foldr (fun ψ acc => schrodingerResidual Dt Dx I h mi V ψ + acc) 0 := by
  induction ψs with
  | nil =>
    have h0 : ∀ D : Derivation R, D 0 = 0 := by
      intro D
      have h1 := D.map_add 0 0
      have h2 : (0 : R) + 0 = 0 := by grind
      rw [h2] at h1
      grind
    simp only [List.foldr_nil, schrodingerResidual, h0]
    grind
  | cons ψ rest ih =>
    simp only [List.foldr_cons]
    rw [residual_add, ih]

/-- A finite branch sum solves the Schrödinger equation when every branch wave does. -/
theorem branch_sum_solves {R : Type} [Lean.Grind.CommRing R] (Dt Dx : Derivation R)
    (I h mi V : R) (ψs : List R)
    (hψ : ∀ ψ ∈ ψs, schrodingerResidual Dt Dx I h mi V ψ = 0) :
    schrodingerResidual Dt Dx I h mi V (ψs.foldr (· + ·) 0) = 0 := by
  rw [residual_sum]
  induction ψs with
  | nil => rfl
  | cons ψ rest ih =>
    simp only [List.foldr_cons]
    rw [hψ ψ (List.mem_cons_self ..), ih (fun χ hχ => hψ χ (List.mem_cons_of_mem _ hχ))]
    grind

/-- Exactness of a finite branch sum is equivalent to the vanishing of the sum of the branch
residuals. Branch residuals may cancel, so this does not require every branch to be exact:
exactness of every branch is sufficient (`branch_sum_solves`) but not necessary. -/
theorem branch_sum_solves_iff {R : Type} [Lean.Grind.CommRing R] (Dt Dx : Derivation R)
    (I h mi V : R) (ψs : List R) :
    schrodingerResidual Dt Dx I h mi V (ψs.foldr (· + ·) 0) = 0 ↔
      ψs.foldr (fun ψ acc => schrodingerResidual Dt Dx I h mi V ψ + acc) 0 = 0 := by
  rw [residual_sum]

end ClassicalActionWave

#print axioms ClassicalActionWave.residual_identity
#print axioms ClassicalActionWave.schrodinger_iff_amplitude_flat
#print axioms ClassicalActionWave.residual_under_classical_equations
#print axioms ClassicalActionWave.residual_identity3
#print axioms ClassicalActionWave.schrodinger_iff_amplitude_harmonic3
#print axioms ClassicalActionWave.residual_add
#print axioms ClassicalActionWave.residual_sum
#print axioms ClassicalActionWave.branch_sum_solves
#print axioms ClassicalActionWave.branch_sum_solves_iff
