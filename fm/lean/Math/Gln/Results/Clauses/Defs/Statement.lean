import Mathlib

noncomputable section
namespace MainClauses.Defs
open Filter Topology MeasureTheory

section Length
open CategoryTheory Limits

structure IsLength {C : Type} [SmallCategory C] [Abelian C] (len : C → ℝ) : Prop where
  nonneg (X : C) : 0 ≤ len X
  add (S : ShortComplex C) : S.ShortExact → len S.X₂ = len S.X₁ + len S.X₃

def subDist {C : Type} [SmallCategory C] [Abelian C] (len : C → ℝ) {X : C} (A B : Subobject X) : ℝ :=
  len ((A ⊔ B : Subobject X) : C) - len ((A ⊓ B : Subobject X) : C)

def St_length_modular : Prop := ∀ (C : Type) [SmallCategory C] [Abelian C] (len : C → ℝ), IsLength len → ∀ (X : C) (A B : Subobject X),
  len ((A ⊔ B : Subobject X) : C) + len ((A ⊓ B : Subobject X) : C) = len (A : C) + len (B : C) ∧ (A ≤ B → len (A : C) ≤ len (B : C))

def St_subDist_metric : Prop := ∀ (C : Type) [SmallCategory C] [Abelian C] (len : C → ℝ), IsLength len → ∀ X : C,
  (∀ A B D : Subobject X, subDist len A D ≤ subDist len A B + subDist len B D) ∧
  ((∀ Y : C, len Y = 0 → IsZero Y) → ∀ A B : Subobject X, subDist len A B = 0 → A = B)

def St_sylvester : Prop := ∀ (C : Type) [SmallCategory C] [Abelian C] (len : C → ℝ), IsLength len → ∀ (X Y W : C),
  (∀ f g : X ⟶ Y, len (image (f + g)) ≤ len (image f) + len (image g)) ∧
  ∀ (f : X ⟶ Y) (g : Y ⟶ W), len (image (f ≫ g)) ≤ min (len (image f)) (len (image g)) ∧
    len (image f) + len (image g) ≤ len (image (f ≫ g)) + len Y

end Length

def eulerFactor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (q : ℝ) (s : ℂ) : ℂ := (1 - (q : ℂ) ^ (-s) • A).det⁻¹

def St_eulerFactor_basic : Prop := ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (q : ℝ) (s : ℂ), 0 < q →
  (∀ g : GL (Fin n) ℂ, eulerFactor (g.val * A * (g⁻¹).val) q s = eulerFactor A q s) ∧
  ∀ t : ℝ, eulerFactor ((q : ℂ) ^ (Complex.I * t) • A) q s = eulerFactor A q (s - Complex.I * t)

def St_eulerProduct : Prop := ∀ (n : ℕ) (U : Nat.Primes → Matrix.unitaryGroup (Fin n) ℂ),
  (∀ s : ℂ, 1 < s.re → Multipliable (fun p : Nat.Primes => eulerFactor (U p).val (p : ℕ) s) ∧
    ∏' p : Nat.Primes, eulerFactor (U p).val (p : ℕ) s ≠ 0) ∧
  DifferentiableOn ℂ (fun s => ∏' p : Nat.Primes, eulerFactor (U p).val (p : ℕ) s) {s | 1 < s.re}

section Spectral
variable {Z : Type} [Group Z] [TopologicalSpace Z] [MeasurableSpace Z]

structure Spectrum (Z : Type) [Group Z] [TopologicalSpace Z] where
  ι : Type
  countable : Countable ι
  dim : ι → ℕ
  rep (i : ι) : Z →ₜ* Matrix.unitaryGroup (Fin (dim i)) ℂ
  mult : ι → ℤ

def integrated (μ : Measure Z) {n : ℕ} (π : Z →ₜ* Matrix.unitaryGroup (Fin n) ℂ) (f : Z → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b => ∫ z, f z * (π z).val a b ∂μ

def hsSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ := ∑ a, ∑ b, ‖A a b‖ ^ 2

def autocorr (μ : Measure Z) (g : Z → ℂ) (z : Z) : ℂ := ∫ y, star (g y⁻¹) * g (y⁻¹ * z) ∂μ

def weilFunctional (μ : Measure Z) (pos : Z → ℝ) (S : Spectrum Z) (f : Z → ℂ) : ℂ :=
  ∫ z, ((Real.exp (pos z / 2) + Real.exp (-pos z / 2) : ℝ) : ℂ) * f z ∂μ - ∑' i, (S.mult i : ℂ) * (integrated μ (S.rep i) f).trace

def spectralEnergy (μ : Measure Z) (pos : Z → ℝ) (S : Spectrum Z) (ψ : Z → ℝ) : ℝ :=
  2⁻¹ * ∑' i, (S.mult i : ℝ) * hsSq (integrated μ (S.rep i) fun z => ((Real.exp (pos z / 2) * ψ z : ℝ) : ℂ))

end Spectral

def St_trace_autocorr : Prop := ∀ (Z : Type) [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [LocallyCompactSpace Z]
  [SecondCountableTopology Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z] (μ : Measure Z) [μ.IsHaarMeasure] [μ.IsInvInvariant]
  (n : ℕ) (π : Z →ₜ* Matrix.unitaryGroup (Fin n) ℂ) (g : Z → ℂ), Continuous g → HasCompactSupport g →
    (integrated μ π (autocorr μ g)).trace = (hsSq (integrated μ π g) : ℂ)

def St_weil_energy : Prop := ∀ (Z : Type) [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [LocallyCompactSpace Z]
  [SecondCountableTopology Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z] (μ : Measure Z) [μ.IsHaarMeasure] [μ.IsInvInvariant]
  (pos : Z → ℝ) (S : Spectrum Z) (ψ : Z → ℝ), Continuous pos → (∀ z w, pos (z * w) = pos z + pos w) → Continuous ψ → HasCompactSupport ψ →
    weilFunctional μ pos S (autocorr μ fun z => ((Real.exp (pos z / 2) * ψ z : ℝ) : ℂ)) =
      ((2 * ((∫ z, ψ z ∂μ) * (∫ z, Real.exp (pos z) * ψ z ∂μ) - spectralEnergy μ pos S ψ) : ℝ) : ℂ)

structure Strip where
  lo : ℝ
  hi : ℝ
  height : ℝ
  lo_lt_hi : lo < hi
  height_pos : 0 < height

def Strip.mass (B : Strip) : ℝ := B.height * (B.hi - B.lo)
def Strip.comass (B : Strip) : ℝ := B.height * ∫ ξ in B.lo..B.hi, Real.exp ξ
def Strip.shift (B : Strip) (t : ℝ) : Strip := ⟨B.lo + t, B.hi + t, B.height, by linarith [B.lo_lt_hi], B.height_pos⟩

def St_strip : Prop := ∀ B : Strip,
  B.mass = ∫ ξ, (Set.Ioc B.lo B.hi).indicator (fun _ => B.height) ξ ∧
  B.comass = ∫ ξ, Real.exp ξ * (Set.Ioc B.lo B.hi).indicator (fun _ => B.height) ξ ∧
  ∀ t, (B.shift t).mass = B.mass ∧ (B.shift t).comass = Real.exp t * B.comass

section Surface
open Pointwise
variable {V : Type} [AddCommGroup V] [Module ℝ V]

def unitOn (S : Set (V →ₗ[ℝ] ℝ)) (φ : V) : S → ℝ := fun G => G.1 φ

def IsPolytopeOn (S : Set (V →ₗ[ℝ] ℝ)) (P : S → ℝ) : Prop := ∃ (s : Finset V) (h : s.Nonempty), P = fun G : S => s.sup' h fun φ => G.1 φ

def IsToricOn (S : Set (V →ₗ[ℝ] ℝ)) (D : S → ℝ) : Prop := ∃ P Q, IsPolytopeOn S P ∧ IsPolytopeOn S Q ∧ D = P - Q

structure IsIntersectionForm (S : Set (V →ₗ[ℝ] ℝ)) (T : (S → ℝ) → (S → ℝ) → ℝ) : Prop where
  symm {D D'} : IsToricOn S D → IsToricOn S D' → T D D' = T D' D
  add {D D' E} : IsToricOn S D → IsToricOn S D' → IsToricOn S E → T (D + D') E = T D E + T D' E
  unit (φ : V) {D} : IsToricOn S D → T (unitOn S φ) D = 0
  disjoint {D D'} : IsToricOn S D → IsToricOn S D' → D ⊓ D' = 0 → T D D' = 0
  nef {D P} : IsToricOn S D → 0 ≤ D → IsPolytopeOn S P → 0 ≤ T D P

def IsFormalPolytope [Module ℚ V] (P : Set V) : Prop := ∃ s : Finset V, s.Nonempty ∧ P = convexHull ℚ (s : Set V)

def support (P : Set V) : (V →+ ℝ) → ℝ := fun G => sSup (G '' P)

def IsFormalDivisor [Module ℚ V] (D : (V →+ ℝ) → ℝ) : Prop := ∃ P Q, IsFormalPolytope P ∧ IsFormalPolytope Q ∧ D = support P - support Q

structure Model [Module ℚ V] (S : Set (V →ₗ[ℝ] ℝ)) (L : Type) [Lattice L] [OrderBot L] where
  rk : L → ℝ
  rk_bot : rk ⊥ = 0
  rk_strictMono : StrictMono rk
  rk_modular (X Y : L) : rk (X ⊔ Y) + rk (X ⊓ Y) = rk X + rk Y
  Γ : Set V → L
  u : V → L ≃o L
  rk_u (φ X) : rk (u φ X) = rk X
  m1 (φ) {P} : IsFormalPolytope P → u φ (Γ P) = Γ (φ +ᵥ P)
  m2 {P Q} : IsFormalPolytope P → IsFormalPolytope Q → IsFormalPolytope (P ∪ Q) → Γ (P ∪ Q) = Γ P ⊔ Γ Q
  m3 {X A B} : X ≠ ⊥ → IsFormalPolytope A → IsFormalPolytope B → (∀ φ ∈ A.extremePoints ℚ, u φ X ≤ Γ B) → rk (Γ A) ≤ rk (Γ B)
  T : ((V →+ ℝ) → ℝ) → ((V →+ ℝ) → ℝ) → ℝ
  T_symm {D D'} : IsFormalDivisor D → IsFormalDivisor D' → T D D' = T D' D
  T_add {D D' E} : IsFormalDivisor D → IsFormalDivisor D' → IsFormalDivisor E → T (D + D') E = T D E + T D' E
  T_unit (φ : V) {D} : IsFormalDivisor D → T (fun G => G φ) D = 0
  T_disjoint {D D'} : IsFormalDivisor D → IsFormalDivisor D' → D ⊓ D' = 0 → T D D' = 0
  T_nef {D P} : IsFormalDivisor D → (∀ G ∈ S, 0 ≤ D G.toAddMonoidHom) → IsFormalPolytope P → 0 ≤ T D (support P)
  T_ne : ∃ D D', IsFormalDivisor D ∧ IsFormalDivisor D' ∧ T D D' ≠ 0
  m4 {P} : IsFormalPolytope P → rk (Γ P) = T (support P) (support P) / 2

end Surface

def St_toric_lattice : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (S : Set (V →ₗ[ℝ] ℝ)) (D D' : S → ℝ),
  IsToricOn S D → IsToricOn S D' →
    IsToricOn S (D + D') ∧ IsToricOn S (D ⊔ D') ∧ IsToricOn S (D ⊓ D') ∧ ∀ c : ℝ, IsToricOn S (c • D)

def St_intersectionForm_basic : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (S : Set (V →ₗ[ℝ] ℝ)) (T : (S → ℝ) → (S → ℝ) → ℝ),
  IsIntersectionForm S T →
    (∀ (c : ℝ) D D', IsToricOn S D → IsToricOn S D' → T (c • D) D' = c * T D D') ∧
    (∀ P Q, IsPolytopeOn S P → IsPolytopeOn S Q → 0 ≤ T P Q) ∧
    ∀ φ, T (unitOn S φ ⊔ 0) (unitOn S φ ⊔ 0) = 0

def St_model_descends : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [Module ℚ V] (S : Set (V →ₗ[ℝ] ℝ)) (L : Type) [Lattice L] [OrderBot L]
  (M : Model S L) (D E : (V →+ ℝ) → ℝ), IsFormalDivisor D → IsFormalDivisor E → (∀ G ∈ S, D G.toAddMonoidHom = 0) → M.T D E = 0

structure HodgeLattice (X : Type) where
  T : Submodule ℝ (X → ℝ)
  sup_mem {D D'} : D ∈ T → D' ∈ T → D ⊔ D' ∈ T
  B : T →ₗ[ℝ] T →ₗ[ℝ] ℝ
  symm (D D') : B D D' = B D' D
  disjoint (D D' : T) : D.1 ⊓ D'.1 = 0 → B D D' = 0
  H : T
  H_nonneg : 0 ≤ H.1
  H_nef (e : T) : 0 ≤ e.1 → 0 ≤ B H e
  H_sq : 0 < B H H
  index (D) : B D H = 0 → B D D ≤ 0

def HodgeLattice.cone {X : Type} (𝒯 : HodgeLattice X) : Set 𝒯.T := {x | 0 < 𝒯.B x x ∧ 0 < 𝒯.B x 𝒯.H}

def St_hodgeLattice : Prop := ∀ (X : Type) (𝒯 : HodgeLattice X),
  (∀ x y, 0 < 𝒯.B x x → 𝒯.B x x * 𝒯.B y y ≤ 𝒯.B x y ^ 2) ∧
  (∀ x ∈ 𝒯.cone, ∀ y ∈ 𝒯.cone, 0 < 𝒯.B x y ∧ x + y ∈ 𝒯.cone) ∧
  (∀ x ∈ 𝒯.cone, ∀ D, 𝒯.B D x = 0 → 𝒯.B D D ≤ 0) ∧
  ∀ z z' D, 𝒯.B z z = 0 → 𝒯.B z' z' = 0 → 𝒯.B z z' = 1 → 𝒯.B D D ≤ 2 * 𝒯.B D z * 𝒯.B D z'

def canonicalHeight {A : Type} [AddCommGroup A] (h : A → ℝ) (P : A) : ℝ := limUnder atTop fun r : ℕ => h ((2 ^ r : ℕ) • P) / 4 ^ r

def AlmostQuadratic {A : Type} [AddCommGroup A] (h : A → ℝ) : Prop := ∃ C, ∀ P Q, |h (P + Q) + h (P - Q) - 2 * h P - 2 * h Q| ≤ C

def St_canonicalHeight : Prop := ∀ (A : Type) [AddCommGroup A] (h : A → ℝ), AlmostQuadratic h →
  (∀ P, Tendsto (fun r : ℕ => h ((2 ^ r : ℕ) • P) / 4 ^ r) atTop (𝓝 (canonicalHeight h P))) ∧
  (∃ C, ∀ P, |canonicalHeight h P - h P| ≤ C) ∧
  (∀ P Q, canonicalHeight h (P + Q) + canonicalHeight h (P - Q) = 2 * canonicalHeight h P + 2 * canonicalHeight h Q) ∧
  (∀ (n : ℤ) P, canonicalHeight h (n • P) = n ^ 2 * canonicalHeight h P) ∧
  (BddBelow (Set.range h) → ∀ P, 0 ≤ canonicalHeight h P)

def St_hermitianPairing : Prop := ∀ (A : Type) [AddCommGroup A] [Module GaussianInt A] (q : A → ℝ),
  (∀ P Q, q (P + Q) + q (P - Q) = 2 * q P + 2 * q Q) → (∀ P, q ((⟨0, 1⟩ : GaussianInt) • P) = q P) →
    ∃! B : A → A → ℂ, (∀ P Q (a : GaussianInt), q (P + a • Q) = q P + ‖(a : ℂ)‖ ^ 2 * q Q + 2 * ((a : ℂ) * B P Q).re) ∧
      (∀ P Q, B Q P = star (B P Q)) ∧ (∀ P Q R, B P (Q + R) = B P Q + B P R) ∧ ∀ P, B P P = (q P : ℂ)

def IsRapid (f : ℂ → ℂ) : Prop := Differentiable ℂ f ∧ ∀ (a : ℝ) (k : ℕ), ∃ C, ∀ s : ℂ, |s.re| ≤ a → (1 + |s.im|) ^ k * ‖f s‖ ≤ C

def IsModerate (f : ℂ → ℂ) : Prop := Differentiable ℂ f ∧ ∀ a : ℝ, ∃ (k : ℕ) (C : ℝ), ∀ s : ℂ, |s.re| ≤ a → ‖f s‖ ≤ C * (1 + |s.im|) ^ k

def IsAdmissible (l : ℂ → ℂ) : Prop := IsModerate l ∧
  ∀ a : ℝ, ∃ (k : ℕ) (C : ℝ), ∀ s : ℂ, |s.re| ≤ a → (3 ≤ s.re ∨ s.re ≤ -2) → l s ≠ 0 ∧ ‖(l s)⁻¹‖ ≤ C * (1 + |s.im|) ^ k

def rapid : Submodule ℂ (ℂ → ℂ) := Submodule.span ℂ {f | IsRapid f}

def multiples (l : ℂ → ℂ) : Submodule ℂ (ℂ → ℂ) := Submodule.span ℂ {f | ∃ g, IsRapid g ∧ f = l * g}

abbrev H1 (l : ℂ → ℂ) : Type := rapid ⧸ (multiples l).comap rapid.subtype

def flow (t : ℝ) (f : ℂ → ℂ) : ℂ → ℂ := fun s => (t : ℂ) ^ s * f s

def St_rapid_basic : Prop :=
  (∀ f, f ∈ rapid ↔ IsRapid f) ∧ (∀ m f, IsModerate m → IsRapid f → IsRapid (m * f)) ∧
  (∀ l f, f ∈ multiples l ↔ ∃ g, IsRapid g ∧ f = l * g) ∧
  ∀ t > (0 : ℝ), (∀ f ∈ rapid, flow t f ∈ rapid) ∧ ∀ l, ∀ f ∈ multiples l, flow t f ∈ multiples l

def St_moderate_of_edges : Prop := ∀ g : ℂ → ℂ, Differentiable ℂ g →
  (∃ C c : ℝ, c < Real.pi / 5 ∧ ∀ s : ℂ, -2 ≤ s.re → s.re ≤ 3 → ‖g s‖ ≤ Real.exp (C * Real.exp (c * |s.im|))) →
  ∀ (k : ℤ) (C : ℝ), (∀ s : ℂ, s.re = 3 ∨ s.re = -2 → ‖g s‖ ≤ C * (1 + |s.im|) ^ k) →
    ∃ C', ∀ s : ℂ, -2 ≤ s.re → s.re ≤ 3 → ‖g s‖ ≤ C' * (1 + |s.im|) ^ k

def St_quotient_moderate : Prop := ∀ g l f : ℂ → ℂ, Differentiable ℂ g → IsAdmissible l → IsModerate f → f = l * g → IsModerate g

def St_division : Prop := ∀ l f : ℂ → ℂ, IsAdmissible l → IsRapid f →
  (f ∈ multiples l ↔ ∀ ρ, analyticOrderAt l ρ ≤ analyticOrderAt f ρ)

def St_eigenvalue : Prop := ∀ (l : ℂ → ℂ) (ρ : ℂ), IsModerate l → l ρ = 0 →
  (∀ f ∈ multiples l, f ρ = 0) ∧ (∃ f ∈ rapid, f ρ ≠ 0) ∧
  (deriv l ρ = 0 → (∀ f ∈ multiples l, deriv f ρ = 0) ∧
    ∀ t > (0 : ℝ), ∀ f ∈ rapid, deriv (flow t f) ρ = (t : ℂ) ^ ρ * (deriv f ρ + Real.log t * f ρ))

def St_local_quotient : Prop := ∀ P : Polynomial ℂ, P.eval 0 = 1 →
  Module.finrank ℂ (LaurentPolynomial ℂ ⧸ Ideal.span {Polynomial.toLaurent P}) = P.natDegree

def sqrtField : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ {x | ∃ p : ℕ, p.Prime ∧ x = √p}

abbrev hamilton : Type := Quaternion sqrtField

def St_sqrtField : Prop :=
  (∀ (σ : sqrtField →+* ℂ) (x : sqrtField), (σ x).im = 0) ∧ (∀ q : ℚ, 0 ≤ q → √(q : ℝ) ∈ sqrtField) ∧ ∀ x : hamilton, x ≠ 0 → IsUnit x

def ObeysRecurrence {G : Type} [Group G] (p : Polynomial ℂ) (θ : G) (g : G → ℂ) : Prop := ∀ σ, p.sum (fun j c => c * g (θ ^ j * σ)) = 0

def St_recurrence : Prop := ∀ (G : Type) [Group G] (θ : G),
  (∀ (n : ℕ) (ρ : G →* Matrix (Fin n) (Fin n) ℂ) (a b : Fin n), ObeysRecurrence (ρ θ).charpoly θ fun σ => ρ σ a b) ∧
  ∀ (p : Polynomial ℂ) (g : G → ℂ), ObeysRecurrence p θ g → (∀ τ, ObeysRecurrence p θ fun σ => g (σ * τ)) ∧ ∀ q, ObeysRecurrence (q * p) θ g

end MainClauses.Defs
