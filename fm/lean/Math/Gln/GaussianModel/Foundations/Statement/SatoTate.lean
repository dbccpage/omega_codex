import Gln.GaussianModel.Foundations.Statement.Representations

noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open NumberField IsDedekindDomain Polynomial Filter Topology Matrix MeasureTheory ComplexConjugate Set Module

section
variable {k : Type*} [Field k] [NumberField k]

variable (k) in
def window (L P : ℝ) : Set (HeightOneSpectrum (𝓞 k)) := {𝔭 | (normOf 𝔭).Prime ∧ Real.log (normOf 𝔭) ∈ Ico P (P + L)}

def weight (𝔭 : HeightOneSpectrum (𝓞 k)) : ℝ := Real.log (normOf 𝔭) / normOf 𝔭 / finrank ℚ k

structure HasMean (f : HeightOneSpectrum (𝓞 k) → ℂ) (m : ℂ) : Prop where
  windows : ∀ L > 0, Tendsto (fun P => (∑ᶠ 𝔭 ∈ window k L P, weight 𝔭 * f 𝔭) / ∑ᶠ 𝔭 ∈ window k L P, (weight 𝔭 : ℂ)) atTop (𝓝 m)
  natural : Tendsto (fun x : ℕ => (∑ᶠ 𝔭 ∈ {𝔭 | normOf 𝔭 ≤ x}, f 𝔭) / {𝔭 : HeightOneSpectrum (𝓞 k) | normOf 𝔭 ≤ x}.ncard) atTop (𝓝 m)

variable (k) in
def Splits (p : ℕ) : Prop := {𝔭 : HeightOneSpectrum (𝓞 k) | normOf 𝔭 = p}.ncard = finrank ℚ k

def size (w : ℤ) (𝔭 : HeightOneSpectrum (𝓞 k)) : ℂ := ((normOf 𝔭 : ℝ) ^ ((w : ℝ) / 2) : ℝ)

end

open Classical in
def Orthogonality : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (S S' : System k ℓ) (ι)
  (U : Motive S ι) (U' : Motive S' ι) (w w'), U.HasWeight w → U'.HasWeight w' →
  ∀ F : HeightOneSpectrum (𝓞 k) → k.fixingSubgroup, (∀ᶠ 𝔭 in cofinite, IsFrobAt 𝔭 (F 𝔭)) →
    HasMean (fun 𝔭 => (U.ρ (F 𝔭)).trace / size w 𝔭 * conj ((U'.ρ (F 𝔭)).trace / size w' 𝔭)) (if U.IsTwist U' then 1 else 0)

section
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

variable (V) in
def polynomials : Subalgebra ℂ (V → ℂ) := Algebra.adjoin ℂ (range fun f : Dual ℂ V => ⇑f)

def zariski (s : Set V) : Set V := {x | ∀ f ∈ polynomials V, (∀ y ∈ s, f y = 0) → f x = 0}

end

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def IsSemisimplePart {n : ℕ} (s g : Mat n) : Prop := End.IsSemisimple s.toLin' ∧ Commute s g ∧ IsNilpotent (g - s)

def Meets {G : Type*} {m n : ℕ} (π : G → Mat m) (π' : G → Mat n) : Prop := ∃ A : Matrix (Fin n) (Fin m) ℂ, A ≠ 0 ∧ ∀ g, π' g * A = A * π g

variable {k k' : IntermediateField ℚ Qbar} [NumberField k] [NumberField k'] {ℓ : ℕ} [Fact ℓ.Prime] (S : System k ℓ) (ι : ℚ_[ℓ] →+* ℂ) (w : ℤ)

def OneWeight : Prop := ∀ U : Motive S ι, U.HasWeight w

def point (σ : k.fixingSubgroup) : Mat S.r × ℂ := ((S.ρ σ).map ι, cyclo ι σ)

def group : Set (Mat S.r × ℂ) := {x ∈ zariski (range (point S ι)) | IsUnit x}

def kernel : Set (GL (Fin S.r) ℂ) := {g | (g.1, 1) ∈ group S ι}

def IsGroup (H : Subgroup (GL (Fin S.r) ℂ)) : Prop :=
  Maximal (fun K : Subgroup (GL (Fin S.r) ℂ) => IsCompact (K : Set (GL (Fin S.r) ℂ)) ∧ ↑K ⊆ kernel S ι) H

def IsClass (𝔭 : HeightOneSpectrum (𝓞 k)) (h : GL (Fin S.r) ℂ) : Prop :=
  ∀ σ, IsFrobAt 𝔭 σ → ∃ g ∈ kernel S ι, IsSemisimplePart (size w 𝔭 • (g * h * g⁻¹).1) ((S.ρ σ).map ι)

def angles (𝔭 : HeightOneSpectrum (𝓞 k)) (σ : k.fixingSubgroup) : Multiset ℂ := ((S.ρ σ).map ι).charpoly.roots.map (· / size w 𝔭)

def IsTensorPower (d : ℕ) (S' : System k ℓ) : Prop :=
  ∃ e : Fin S'.r ≃ (Fin d → Fin S.r), ∀ σ a b, S'.ρ σ a b = ∏ i, S.ρ σ (e a i) (e b i)

variable {S ι} in
def Restricts {S' : System k ℓ} {H : Subgroup (GL (Fin S.r) ℂ)} (U : Motive S' ι) (π : H →ₜ* Mat U.d) : Prop :=
  ∀ a b, ∃ f ∈ polynomials (Mat S.r × ℂ), (∀ σ, f (point S ι σ) = U.ρ σ a b) ∧ ∀ h : H, f (h.1.1, 1) = π h a b

structure AutomorphicFormDictionary (H : Subgroup (GL (Fin S.r) ℂ)) : Prop where
  of_motive {d S'} : IsTensorPower S d S' → ∀ U : Motive S' ι, ∃ π : H →ₜ* Mat U.d, Restricts U π ∧ IsIrreducible π ∧
    ∀ 𝔭 σ (h : H), S.GoodAt 𝔭 → IsFrobAt 𝔭 σ → IsClass S ι w 𝔭 h → (π h).trace = (U.ρ σ).trace / size (d * w) 𝔭
  to_motive {n} (π : H →ₜ* Mat n) : IsIrreducible π →
    ∃ d S', IsTensorPower S d S' ∧ ∃ (U : Motive S' ι) (π' : H →ₜ* Mat U.d), Restricts U π' ∧ Meets π π'
  twists {d₁ d₂ S₁ S₂} : IsTensorPower S d₁ S₁ → IsTensorPower S d₂ S₂ → ∀ (U₁ : Motive S₁ ι) (U₂ : Motive S₂ ι)
    (π₁ : H →ₜ* Mat U₁.d) (π₂ : H →ₜ* Mat U₂.d), Restricts U₁ π₁ → Restricts U₂ π₂ → (Meets π₁ π₂ ↔ U₁.IsTwist U₂)

structure Distribution (H : Subgroup (GL (Fin S.r) ℂ)) : Prop where
  exists_class {𝔭} : S.GoodAt 𝔭 → ∃ h : H, ∀ h' : H, IsClass S ι w 𝔭 h' ↔ IsConj h h'
  angles_eq {𝔭 σ h} : IsFrobAt 𝔭 σ → IsClass S ι w 𝔭 h → angles S ι w 𝔭 σ = h.1.charpoly.roots
  classes [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (h : HeightOneSpectrum (𝓞 k) → H) (f : H → ℂ) : (∀ᶠ 𝔭 in cofinite, IsClass S ι w 𝔭 (h 𝔭)) →
    Continuous f → (∀ g x, f (g * x * g⁻¹) = f x) → HasMean (fun 𝔭 => f (h 𝔭)) (∫ x, f x ∂μ)
  angles [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (F : HeightOneSpectrum (𝓞 k) → k.fixingSubgroup) (f : (ℕ → ℂ) → ℂ) : (∀ᶠ 𝔭 in cofinite, IsFrobAt 𝔭 (F 𝔭)) →
    Continuous f → HasMean (fun 𝔭 => f (angles S ι w 𝔭 (F 𝔭)).esymm) (∫ x, f x.1.1.charpoly.roots.esymm ∂μ)

structure Connected : Prop where
  algebraic : IsConnected (group S ι)
  no_root (n : ℕ) (ψ : Mat S.r × ℂ → ℂ) : ContinuousOn ψ (group S ι) → (∀ x ∈ group S ι, ψ x ^ n = x.2) → n = 1
  ker : IsConnected (kernel S ι)
  compact (H) : IsGroup S ι H → ConnectedSpace H

structure Holds : Prop where
  good : ∀ᶠ 𝔭 in cofinite, S.GoodAt 𝔭 ∧ ∃ σ, IsFrobAt 𝔭 σ
  subgroup : ∃ G : Subgroup (Mat S.r × ℂ)ˣ, group S ι = Units.val '' (G : Set (Mat S.r × ℂ)ˣ)
  powers (d : ℕ) : (∃ S', IsTensorPower S d S') ∧ ∀ S', IsTensorPower S d S' → OneWeight S' ι (d * w)
  scalars (t : ℂ) : t ≠ 0 → (t ^ w • 1, t ^ 2) ∈ group S ι
  exists_group : ∃ H, IsGroup S ι H
  unique {H H'} : IsGroup S ι H → IsGroup S ι H' → ∃ g ∈ kernel S ι, ∀ h, h ∈ H ↔ g * h * g⁻¹ ∈ H'
  dictionary {H} : IsGroup S ι H → AutomorphicFormDictionary S ι w H
  distribution {H} : IsGroup S ι H → Distribution S ι w H
  firstConsequence (E : IntermediateField ℚ Qbar) [NumberField E] : ∀ ε > 0, ∃ c > 0, ∀ L > 0, ∀ᶠ P in atTop, c * L ≤
    ∑ᶠ 𝔭 ∈ {𝔭 ∈ window k L P | Splits E (normOf 𝔭) ∧ ∀ σ, IsFrobAt 𝔭 σ → ∀ z ∈ angles S ι w 𝔭 σ, ‖z - 1‖ < ε}, weight 𝔭
  connected : ∃ k₁ ≥ k, NumberField k₁ ∧ ∀ k' ≥ k₁, ∀ [NumberField k'], ∃ (S' : System k' ℓ) (e : Fin S'.r ≃ Fin S.r),
    (∀ (σ' : k'.fixingSubgroup) (σ : k.fixingSubgroup), σ'.1 = σ.1 → S'.ρ σ' = (S.ρ σ).submatrix e e) ∧ OneWeight S' ι w ∧ Connected S' ι

def SatoTateLawOneWeight : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (S : System k ℓ) (ι w), OneWeight S ι w → Holds S ι w

end GaussianFoundations.SlidingFunctions.SatoTate
