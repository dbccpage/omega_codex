import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Product
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.RegularModules.Defs
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Rees

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H α κ κ' : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]

structure Colouring (p : Polarisation P Γ) (W : Set H) where
  m : ℕ
  Z : Fin m → Set H
  θ : Fin m → P → Cl
  measurable (c) : MeasurableSet (Z c)
  subset (c) : Z c ⊆ W
  bounded : IsCompact (closure W)
  peak (c) : ∃ C, IsPeak p.ω C (θ c)
  cover (g : H) (z : P) : ∃ c, ∃ γ : Γ, γ • g ∈ Z c ∧ ‖θ c (γ • z)‖₊ = p.ω (γ • z)
  apart {c g z} {γ : Γ} : g ∈ Z c → γ • g ∈ Z c → (ℓ : ℝ≥0)⁻¹ * p.ω z < ‖θ c z‖₊ → (ℓ : ℝ≥0)⁻¹ * p.ω (γ • z) < ‖θ c (γ • z)‖₊ → γ = 1

variable (P Γ H) in
structure Net where
  ω : P → ℝ≥0
  pos (z) : 0 < ω z
  nef : Nef ⊥ ω
  factor : Γ → P → Cl
  isFn_factor (γ) : IsFn ⊥ (factor γ)
  one (z) : factor 1 z = 1
  mul (γ δ : Γ) (z) : factor (γ * δ) z = factor γ z * factor δ (γ⁻¹ • z)
  keeps (γ : Γ) (z) : ‖factor γ z‖₊ * ω (γ⁻¹ • z) = ω z
  m : ℕ
  α : Type
  Z : Fin m → α → Set H
  θ : Fin m → α → P → Cl
  measurable (c a) : MeasurableSet (Z c a)
  isFn (c a) : IsFn ⊥ (θ c a)
  le (c a z) : ‖θ c a z‖₊ ≤ ω z
  permutes (γ : Γ) : ∃ e : α ≃ α, ∀ c a, Z c (e a) = γ • Z c a ∧ ∀ z, θ c (e a) z = factor γ z * θ c a (γ⁻¹ • z)
  small (c R) {C ε} : IsCompact C → 0 < ε → ∀ᶠ a in cofinite, (Z c a ∩ C).Nonempty → ∀ z ∈ region P R, ‖θ c a z‖₊ ≤ ε * ω z
  cover (g z) : ∃ c a, g ∈ Z c a ∧ ‖θ c a z‖₊ = ω z
  apart {c a b g z} : g ∈ Z c a → g ∈ Z c b → (ℓ : ℝ≥0)⁻¹ * ω z < ‖θ c a z‖₊ → (ℓ : ℝ≥0)⁻¹ * ω z < ‖θ c b z‖₊ → a = b

namespace Net

variable (N : Net P Γ H)

@[simps] def cocycle (w : ℝ) : Cocycle σ P Γ where
  toFun γ i z := N.factor γ z ^ expo w i
  isFn γ _ := (N.isFn_factor γ).pow _
  isMult γ := (N.isFn_factor γ).isMult_pow (.expo w)
  one := by simp [N.one]
  mul := by simp [N.mul, mul_pow]

def weight (w : ℝ) (i : σ) (_ : H) (z : P) : ℝ≥0 := N.ω z ^ expo w i

def scalar (L : Cuts K P H) (w : ℝ) (c : Fin N.m) : L.End := L.scalar (N.Z c) fun a i z => N.θ c a z ^ expo w i

variable {P' Γ' H' : Type} [Leaf P'] [TopologicalSpace H'] [MeasureSpace H'] [Group Γ'] [MulAction Γ' P'] [MulAction Γ' H']

def comap (u : Γ' →* Γ) (φ : P' → P) (k : IsFn ⊥ φ) (e : ∀ γ z, φ (γ • z) = u γ • φ z) (v : H' → H) (c : Continuous v) (m : Measurable v)
    (d : ∀ γ g, v (γ • g) = u γ • v g) : Net P' Γ' H' where
  ω z := N.ω (φ z)
  pos _ := N.pos _
  nef := N.nef.comp k
  factor γ z := N.factor (u γ) (φ z)
  isFn_factor _ := (N.isFn_factor _).comp k
  one := by simp [N.one]
  mul := by simp [N.mul, e]
  keeps := by simp [e, N.keeps]
  m := N.m
  α := N.α
  Z c a := v ⁻¹' N.Z c a
  θ c a z := N.θ c a (φ z)
  measurable c a := m (N.measurable c a)
  isFn c a := (N.isFn c a).comp k
  le _ _ _ := N.le _ _ _
  permutes γ := (N.permutes (u γ)).imp fun _ h c a => ⟨by ext; simp [(h c a).1, Set.mem_smul_set_iff_inv_smul_mem, d], by simp [(h c a).2, e]⟩
  small n R _ _ h p := by
    obtain ⟨R', r⟩ := k.exists_mapsTo R
    exact (N.small n R' (h.image c) p).mono fun a s ⟨g, x, y⟩ z m => s ⟨v g, x, g, y, rfl⟩ _ (r m)
  cover _ _ := N.cover _ _
  apart := N.apart

variable {ι : Type} [Fintype ι] (P Γ H : ι → Type) [∀ a, Leaf (P a)] [∀ a, Group (Γ a)] [∀ a, MulAction (Γ a) (P a)]
  [∀ a, TopologicalSpace (H a)] [∀ a, MeasureSpace (H a)] [∀ a, MulAction (Γ a) (H a)]

def eval (a : ι) (N : Net (P a) (Γ a) (H a)) : Net (∀ a, P a) (∀ a, Γ a) (∀ a, H a) :=
  N.comap (Pi.evalMonoidHom Γ a) (· a) (isFn_apply a) (fun _ _ => rfl) (· a) (continuous_apply a) (measurable_pi_apply a) fun _ _ => rfl

theorem cocycle_eval (a N w) : (eval P Γ H a N).cocycle (σ := σ) w = .eval P Γ a (N.cocycle w) := rfl

theorem weight_eval (a N w) (i : σ) (g z) : (eval P Γ H a N).weight w i g z = N.weight w i (g a) (z a) := rfl

end Net

variable [Fintype κ]

def Splits (W : Set H) (v : κ' → ℤ) (M : κ → κ' → ℤ) (ρ : σ → H → P → ℝ≥0) (τ : κ → σ → H → P → ℝ≥0) : Prop :=
  ∃ C : ℝ, ∀ᶠ 𝕜 in atTop, ∀ R T, ∃ R', ∀ g ∈ W, ∀ᶠ i in σ.𝒰, ∀ f ∈ Sec 𝕜 (region P R') (ρ i g), ∃ x : κ → P → Cl,
    (∀ k, x k ∈ Sec 𝕜 (region P R) fun z => size C i * τ k i g z) ∧
      ∀ n, ∀ z ∈ region P R, ‖v n * f z - ∑ k, M k n * x k z‖₊ ≤ size T i

end SteinbergRankThree.Lam
