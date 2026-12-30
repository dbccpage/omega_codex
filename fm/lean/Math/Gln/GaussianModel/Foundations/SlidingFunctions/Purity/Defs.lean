import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Recurrence.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Purity.Mean

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Systems Filter Topology MeasureTheory Polynomial
open scoped Classical ComplexConjugate

def frobOf (p : ℕ) : GalQ := Classical.epsilon (IsFrobenius p)

theorem isFrobenius_frobOf {p : ℕ} (h : p.Prime) : IsFrobenius p (frobOf p) := Classical.epsilon_spec (exists_isFrobenius h)

def radius (p : ℕ) (w : ℤ) : ℝ := (p : ℝ) ^ ((w : ℝ) / 2)

def OfWeight (f : GalQ → ℂ) (w : ℤ) : Prop :=
  ∃ C : ℝ, ∀ᶠ p : Nat.Primes in cofinite, ∀ σ, IsFrobMod p σ → ∀ j : ℤ, ‖f (σ ^ j)‖ ≤ C * radius p w ^ j

def weightPart (H : Subgroup GalQ) (f : GalQ → ℂ) (w : ℤ) : GalQ → ℂ := ((pieces H f).filter (OfWeight · w)).sum

variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] (S : System k ℓ) (ι : ℚ_[ℓ] →+* ℂ)

def Twists (u u' : GalQ → ℂ) : Prop := ∃ j : ℤ, u' = u * cyclo ι ^ j

class PureMotives : Prop where
  exists_weight {H u} : IsMotive ι H u → ∃ w ≥ 0, OfWeight u w
  isSystem_part {H f} : IsSystem ι H f → ∀ w, IsSystem ι H (weightPart H f w)
  mult_dual {H f u w} : IsSystem ι H f → u ∈ pieces H f → OfWeight u w → mult H f (dual u * cyclo ι ^ w) = mult H f u
  mean {H u w} : IsMotive ι H u → OfWeight u w →
    PrimeMean (fun p => induce H ⊤ u (frobOf p) / radius p w) (if Twists ι (unit H) u then 1 else 0)
  mean_mul {H u u' w w'} : IsMotive ι H u → IsMotive ι H u' → OfWeight u w → OfWeight u' w' →
    PrimeMean (fun p => induce H ⊤ (u * conj u') (frobOf p) / radius p (w + w')) (if Twists ι u u' then 1 else 0)
  mean_places {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {H u u' w w'} {len : ℝ} :
    IsMotive ι H u → IsMotive ι H u' → OfWeight u w → OfWeight u' w' → 0 ≤ len →
      Tendsto (fun P => ∫ ω, u (T.galois (T.θ ω)) / radius ω.1 w * conj (u' (T.galois (T.θ ω)) / radius ω.1 w') ∂Integers.window D len P) atTop
        (𝓝 (if Twists ι u u' then len / H.index else 0))

class PureSystem : Prop where
  norm_eigen {u w p σ} {j : ℕ} : u ∈ pieces k.fixingSubgroup (S.char ι) → OfWeight u w → S.Good p → IsFrobMod p σ →
    σ ^ j ∈ k.fixingSubgroup → ∀ z ∈ eigen u (σ ^ j), ‖z‖ = radius p w ^ j
  hasWeight_iff {U : Motive S ι} {w} : U.HasWeight w ↔ OfWeight U.char w
  conj_eq {u w σ} : u ∈ pieces k.fixingSubgroup (S.char ι) → OfWeight u w → S.FrobPow σ → conj (u σ) = (dual u * cyclo ι ^ w) σ
  conjugates {τ u u'} : u ∈ pieces k.fixingSubgroup (S.char ι) → S.Conjugates ι τ u u' →
    mult k.fixingSubgroup (S.char ι) u = mult k.fixingSubgroup (S.char ι) u' ∧ ∀ w, OfWeight u w ↔ OfWeight u' w
  pure {M : Coefs ℓ} {w} : M.IsModuleOfSystem S → OfWeight (S.char ι) w → ∃ Q, M.Pure (k.fixingSubgroup.index * S.r) (w / 2) Q
  recurs {w} : 0 < S.r → OfWeight (S.char ι) w → ∃ (S' : System ⊥ ℓ) (M : Coefs ℓ) (Q : ℕ → ℤ[X]),
    S'.char ι = induce k.fixingSubgroup ⊤ (S.char ι) ∧ M.IsModuleOfSystem S' ∧ M.t = 0 ∧ M.RecurrenceHypothesis (k.fixingSubgroup.index * S.r) (w / 2) Q ∧
      ∀ p σ, S.Good p → IsFrobMod p σ → M.Good p ∧ M.int M.f 0 σ = induce k.fixingSubgroup ⊤ (S.char ι) σ

class Weights : Prop where
  [motives {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ) : PureMotives ι]
  [system {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] (S : System k ℓ) (ι) : PureSystem S ι]
  purity : Purity
  traceFields : TraceFields

attribute [instance] Weights.motives Weights.system

end GaussianFoundations.SlidingFunctions
