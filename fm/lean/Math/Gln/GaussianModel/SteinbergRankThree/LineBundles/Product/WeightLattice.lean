import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Integers
import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.Main

noncomputable section
namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half Bundles Filter MeasureTheory MulOpposite
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]

def Close (δ : ℝ) (ρ τ : σ → H → P → ℝ≥0) : Prop := ∀ᶠ i in σ.𝒰, ∀ g z, ρ i g z ≤ size δ i * τ i g z ∧ τ i g z ≤ size δ i * ρ i g z

def IsGood (p : Polarisation P Γ) (j : Cocycle σ P Γ) (ρ : σ → H → P → ℝ≥0) : Prop := ∀ δ > 0, ∃ τ, IsWide p.ω τ ∧ j.Keeps τ ∧ Close δ ρ τ

def IsNefApproximable (j : Cocycle σ P Γ) (ρ : σ → H → P → ℝ≥0) : Prop := ∀ δ > 0, ∃ τ, IsNef τ ∧ j.Keeps τ ∧ Close δ ρ τ

variable [IsFoliation P Γ H]

def Label.lat (L : Label K P Γ H) (j : Cocycle σ P Γ) (ρ : σ → H → P → ℝ≥0) : Submodule (UnitBallSubring₆ K) L.Fun :=
  have := (IsFoliation.transversal (P := P) (Γ := Γ) (H := H)).borel
  have up {t u} (l : t ≤ u) : (fun i g z => size t i * ρ i g z) ≤ fun i g z => size u i * ρ i g z := fun i _ _ =>
    mul_le_mul_left (NNReal.rpow_le_rpow_of_exponent_le (mod_cast (Fact.out : ℓ.Prime).one_le) (by gcongr)) _
  { carrier := {s | s ∈ L.sections j ∧ ∃ t < 0, L.Le s fun i g z => size t i * ρ i g z}
    zero_mem' := ⟨zero_mem _, -1, by simp, .zero⟩
    add_mem' := fun ⟨a, t, h, l⟩ ⟨b, u, k, m⟩ => ⟨add_mem a b, max t u, max_lt h k,
      (l.trans (up le_sup_left)).add (m.trans (up le_sup_right))⟩
    smul_mem' := fun c _ ⟨a, t, h, l⟩ => ⟨Submodule.smul_mem _ c.1 a, t, h, l.smul_int c.2⟩ }

theorem Label.mem_lat {L : Label K P Γ H} {j ρ s} : s ∈ L.lat j ρ ↔ s ∈ L.sections j ∧ ∃ t < 0, L.Le s fun i g z => size t i * ρ i g z := .rfl

end SteinbergRankThree.Lam
