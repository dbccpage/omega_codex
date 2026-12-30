import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.OrdinaryPolynomials
import Gln.GaussianModel.RankTwo.Lattices.Adele

noncomputable section
namespace RankTwoForms.Integers.Orbits
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Polynomial Topology
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {α : Type} (κ κ' : Type) [Finite κ] [Finite κ']

section
variable {L : Lin} (𝒜 : Acts Q R L)

def _root_.RankTwoForms.Planes.Acts.cond (m : τ → Qbar[X]) (Y : L.Sub Unit) : L.Sub κ := (𝒜.rem κ m).preimage (Y.pow κ)

def _root_.RankTwoForms.Planes.Acts.deep (a : ℝ) : L.Sub κ := (𝒜.cut κ a).ker

def _root_.RankTwoForms.Planes.Acts.raise (a : ℝ) : L.Map κ κ' := 𝒜.oper κ κ' fun i p => X ^ Q.len a i * p

def _root_.RankTwoForms.Planes.Acts.window {κ' : Type} [Finite κ'] (Γ : L.Sub κ') (a m : ℝ) : L.Sub κ := (𝒜.raise κ κ' a).preimage (Γ ⊔ 𝒜.deep κ' (a + m))

variable {κ}

def _root_.RankTwoForms.Planes.Acts.count [Ranked L] (Γ : L.Sub κ) (a : ℝ) : ℝ := exc ⊤ (Γ ⊔ 𝒜.deep κ a)

def _root_.RankTwoForms.Planes.Acts.IsIdeal (Γ : L.Sub κ) : Prop := ∀ ⦃f⦄, IsPoly R f → ∀ x ∈ Γ, 𝒜.mul κ f x ∈ Γ

end

def mass (D : α →₀ ℝ) : ℝ := ∑ k ∈ D.support, D k

def Thin (ε : ℝ) (D : α →₀ ℝ) : Prop := ∀ k, D k ∈ Set.Icc 0 ε

variable (α) in
def fine (M : ℝ) : Filter (α →₀ ℝ) := (𝓝[>] 0).bind fun ε => 𝓟 {D | Thin ε D ∧ mass D = M}

variable (α) in
def heavy : Filter (α →₀ ℝ) := atTop.bind (fine α)

variable {K : Lin} [Tensor K] [ValuedField K] {𝒜 : Ordinary Q R K}

variable (𝒜 α) in
structure Row where
  pt : α → τ → Qbar
  powers (k) {n : τ → ℕ} : Short n → R fun i => pt k i ^ n i
  small (k) {θ : ℝ} : 0 < θ → 𝒜.res.Kills fun i => pt k i ^ Q.len θ i
  apart : Pairwise fun j k => Function.Injective (𝒜.act fun i => (pt j i - pt k i) ^ Q i • 1)

namespace Row
variable (x : Row α 𝒜) (A : α → K.Sub Unit) (D : α →₀ ℝ)

def root (k : α) (ε : ℝ) (i : τ) : Qbar[X] := (X - C (x.pt k i)) ^ Q.len ε i

def relations : K.Sub κ := D.support.inf fun k => 𝒜.cond κ (x.root k (D k)) (A k)

def fibre : K.Res.Sub (Fin ⌈mass D⌉₊) := ValuedField.red (x.relations _ A D)

def count (a : ℝ) : ℝ := 𝒜.res.count (x.fibre A D) a

def window (a m : ℝ) : K.Res.Sub κ := 𝒜.res.window κ (x.fibre A D) a m

def jets (m : ℝ) : K.Res.Sub κ := limUnder (heavy α) fun D => x.window κ A D (mass D / 2) m

def torsion (σ : ℝ) : ℝ := ⨆ a : Set.Ici (0 : ℝ), x.count A D a - σ * a

structure Circle (A : Adele → α → K.Sub Unit) (σ b : ℝ) : Prop where
  on (θ k) : On 𝒜.sitesᶜ (A θ k)
  tendsto_rk (θ) : Tendsto (fun k => rk (A θ k)) cofinite (𝓝 (1 - σ))
  near : ∀ η > 0, ∃ δ > 0, ∀ θ θ', ‖θ - θ'‖ ≤ δ → ∀ k, dist (A θ k) (A θ' k) ≤ η
  bound (M : ℝ) (θ₀ : Adele) : ∀ η > 0, ∀ᶠ ε in 𝓝[>] 0, ∀ D, Thin ε D → mass D ≤ M → ∫ θ in Adele.cell 1, x.torsion (A (θ₀ + θ)) D σ ≤ b + η

end Row
end RankTwoForms.Integers.Orbits
