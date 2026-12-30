import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Main
import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeilDeligne.GaloisAwayFromEll
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Coordinates

noncomputable section

open Filter Topology Matrix MeasureTheory FontaineMazurTheory FontaineMazurTheory.Character FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters FontaineMazurTheory.Local.Parameters.AtEll

namespace ReciprocityAllWeights.FrobeniusSemisimplicity₂

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ r w : ℕ} [hℓ : Fact ℓ.Prime] {p : Nat.Primes} {𝔓 : PrimeAbove Ω p}
  {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} {σ : PadicAlgCl ℓ →+* ℂ}

local notation "𝕜" => PadicAlgCl ℓ

variable (w R) in
structure IsSimple : Prop where
  span : Submodule.span 𝕜 (Set.range R) = ⊤
  arithmetic : ∃ bad, IsArithmetic bad ⊤ w fun g => (R g).trace

variable (R) in
def IsGrothendieck (W : WeilDeligne 𝔓 𝕜 (Fin r)) : Prop :=
  W.act = (fun _ φ => R φ.val) ∧
    (∀ j (φ : 𝔓.group), 0 < j → HasDegree j φ → Monodromy.IsMonodromy (𝔓.ideal.inertia Gal(Ω/ℚ)) φ.val⁻¹ ((p : ℕ) ^ j) R W.N) ∧
    ∀ k v, (∀ᶠ ι : 𝔓.group in 𝓝 1, HasDegree 0 ι → (R ι - 1) ^ k *ᵥ v = 0) ↔ W.N ^ k *ᵥ v = 0

variable (R) in
def BelongsTo (W : WeilDeligne 𝔓 𝕜 (Fin r)) : Prop :=
  ((p : ℕ) ≠ ℓ ∧ IsGrothendieck R W) ∨
    (IsAdmissible R ∧ ∃ (E : Embedding ℓ 𝔓) (B : PeriodBasis (R.comp (Periods.restrict E.e))), W = B.weilDeligne E)

structure IsBlock (W : WeilDeligne 𝔓 𝕜 (Fin r)) (φ : 𝔓.group) (α : 𝕜) {d : ℕ} (X : Matrix (Fin r) (Fin d) 𝕜) (Φ : Matrix (Fin d) (Fin d) 𝕜) : Prop where
  split : ∃ X' : Matrix (Fin d) (Fin r) 𝕜, X' * X = 1
  flat : W.N * X = 0
  inertia : ∀ ι, HasDegree 0 ι → W.act 0 ι * X = X
  semi : W.act 1 φ * X = X * Φ
  nil : IsNilpotent (Φ - α • 1)
  ne : Φ - α • 1 ≠ 0

variable (σ w R) in
def IsStrict (W : WeilDeligne 𝔓 𝕜 (Fin r)) : Prop :=
  ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} [Registers G] (T : Tower K Ω G) {M}
    {U : K → Matrix (Fin r) (Fin r) ℂ}, Window.HasWindows G T.places M → T.LogConductor → T.Realises σ ⊤ w (fun g => (R g).trace) U →
    ∀ {φ α ω d} {X : Matrix (Fin r) (Fin d) 𝕜} {Φ}, HasDegree 1 φ → σ α = (√(p : ℕ) : ℝ) ^ w * ω → ‖ω‖ = 1 → IsBlock W φ α X Φ →
      ∀ᵐ v, T.prime v = p → d < Module.finrank ℂ (localEigenspace (T.kernel v) p U ω)

variable (w R) in
structure Decomposition where
  ι : Type
  [fintype : Fintype ι]
  rank : ι → ℕ
  rep : ∀ i, Gal(Ω/ℚ) →* Matrix (Fin (rank i)) (Fin (rank i)) 𝕜
  proj : ∀ i, Matrix (Fin (rank i)) (Fin r × Fin r) 𝕜
  incl : ∀ i, Matrix (Fin r × Fin r) (Fin (rank i)) 𝕜
  simple : ∀ i, IsSimple (2 * w) (rep i)
  admissible : IsAdmissible R → ∀ i, IsAdmissible (rep i)
  comm : ∀ i g, proj i * kron R (twist (dual R) w) g = rep i g * proj i
  sum : ∑ i, incl i * proj i = 1

attribute [instance] Decomposition.fintype

structure IsEndMaps (D : Decomposition w R) (W : WeilDeligne 𝔓 𝕜 (Fin r)) (φ : 𝔓.group) (V : ∀ i, WeilDeligne 𝔓 𝕜 (Fin (D.rank i)))
    (y : ∀ i, Matrix (Fin r) (Fin r) 𝕜 →ₗ[𝕜] Fin (D.rank i) → 𝕜) : Prop where
  belongs : ∀ i, BelongsTo (D.rep i) (V i)
  invariant : ∀ x, Commute x W.N → (∀ τ, HasDegree 0 τ → Commute x (W.act 0 τ)) → ∀ i, (V i).IsInvariant (y i x)
  act : ∀ i x, (V i).act 1 φ *ᵥ y i x = ((p : ℕ) : 𝕜) ^ w • y i (W.act 1 φ * x * (W.act 1 φ)⁻¹)
  injective : ∀ x, (∀ i, y i x = 0) → x = 0

end ReciprocityAllWeights.FrobeniusSemisimplicity₂
