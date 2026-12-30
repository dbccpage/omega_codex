import Gln.GaussianModel.MaassForms.Adelic.CuspSpace
import Gln.GaussianModel.MaassForms.Factor.Spectrum
import Gln.GaussianModel.Foundations.Statement.Codes

namespace Maass
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Adelic Filter Topology
open scoped MatrixGroups

variable {ℓ : ℕ} [Fact ℓ.Prime]

def IsRotation (r : SL(2, ℝ)) : Prop := |r.1.trace| < 2

section
variable {k : Lin} [Tensor k] {G : HaarGroup} {P : Type} [MulAction G P] [LocallyFree G P]

def Curve.NoCrossing (C : Curve k G P) (ψ ψ' : Profile G) : Prop := ∀ ε > 0, ∀ w, ∃ T ∈ C.frames, ∃ T' ∈ C.frames,
  Disjoint T.sites T'.sites ∧ w ≤ T.width ∧ w ≤ T'.width ∧ exc (T.K 0 ⊓ T'.K 0) (T.D T' ψ ⊔ T.D T' ψ') ≤ T.unit * T'.unit * ε
end

section
variable {k : Lin} [Tensor k] {P : Type} [MulAction (𝔾 ℓ) P] [LocallyFree (𝔾 ℓ) P]

structure Curve.IsModular (C : Curve k (𝔾 ℓ) P) : Prop where
  spectrum : C.HasSpectrum (fun ψ => Smooth (ℓ := ℓ) ψ) (fun ψ => hs (op (ℓ := ℓ) ψ)) fun ψ => ‖op (ℓ := ℓ) ψ‖
  noCrossing : ∃ M, ¬ℓ ∣ M ∧ ∀ ψ ψ' : Profile (𝔾 ℓ),
    (∀ g ∈ tsupport ψ, ∀ g' ∈ tsupport ψ', ∃ r, ∃ u ∈ U ℓ M, IsRotation r ∧ g⁻¹ * g' = real r * u) → C.NoCrossing ψ ψ'

variable (ℓ) in
structure MovesOrdinary (M p : ℕ) (f : P → P) (x : P) : Prop where
  neighbour : ∃ t ∈ heckeSet ℓ M p, f x = t • x
  rotation (g : G ℓ) : ∃ n > 0, ∃ r, ∃ u ∈ U ℓ M, (∀ m > 0, IsRotation (r ^ m)) ∧ f^[n] (g • x) = (real r * u) • g • x
end

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow}

def IsFrobenius (N : Cover Θ Z) (p : ℕ) (z : Z) : Prop := Z.pos z = Real.log p ∧ ∃ (Ω : Lin) (_ : Tensor Ω) (ξ : Galois.Point L Ω),
  (∃ s t, ξ (Θ.A s) ≠ ξ (Θ.A t)) ∧ (∀ (ι : Type) [Finite ι] (X Y : L.Sub ι), Neutral X → Neutral Y → ξ (X ⊓ Y) = ξ X ⊓ ξ Y) ∧
    ∀ (ι : Type) [Finite ι] (X : L.Sub ι), N.field X → ξ (N.act z X) = ξ X

variable (ℓ) in
structure Model (N : Cover Θ Z) where
  P : Type
  [action : MulAction (𝔾 ℓ) P]
  [points : Points (𝔾 ℓ) P]
  countable : ∃ s : Set P, s.Countable ∧ ∀ x, ∃ g : G ℓ, ∃ y ∈ s, x = g • y
  free : ∃ M, ¬ℓ ∣ M ∧ ∀ (r) (x : P), ∀ u ∈ U ℓ M, (real r * u) • x = x → real r * u = 1
  C : Curve L (𝔾 ℓ) P
  modular : C.IsModular
  rational : ∀ T ∈ C.frames, ∀ E, N.field (T.K E)
  τ : Z → P → P
  τ_mul (z z' x) : τ (z * z') x = τ z' (τ z x)
  τ_real (s x) : τ (Z.real s) x = x
  τ_near (x) : ∀ V ∈ 𝓝 (1 : G ℓ), ∀ᶠ z in 𝓝 1, ∃ g ∈ V, τ z x = g • x
  κ : Z →ₜ* GL (Fin 2) (Af ℓ)
  κ_mem (z M) : κ z ∈ DiagonalModLevelUnits ℓ M
  κ_real (s) : κ (Z.real s) = 1
  τ_smul (z) (g : G ℓ) (x) : τ z (g • x) = conj (finiteAdelicGL (κ z)) g • τ z x
  act_frame (z) : ∀ T ∈ C.frames, ∃ T' ∈ C.frames, T'.width = Z.exp z * T.width ∧ T'.unit = T.unit / Z.exp z ∧ T'.sites = T.sites ∧
    ∀ E E' : Divisor (𝔾 ℓ) P, (∀ x, E' (τ z x) = Z.exp z * E x) → T'.K E' = N.act z (T.K E)

attribute [instance] Model.action Model.points

def Model.OrdinaryAt {N : Cover Θ Z} (𝓜 : Model ℓ N) (s : Set ℕ) : Prop := ∀ M, ¬ℓ ∣ M → ∀ᶠ p in atTop, p.Prime → p ∈ s →
  ∀ z, IsFrobenius N p z → ∃ x, MovesOrdinary ℓ M p (𝓜.τ z) x

end Maass
