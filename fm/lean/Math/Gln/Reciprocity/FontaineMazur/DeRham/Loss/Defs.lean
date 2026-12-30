import Gln.Reciprocity.FontaineMazur.Registers.Point
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Height

noncomputable section

open Filter Topology MetricLattice RealFiltration Discrete FontaineMazurTheory.Registers
open scoped BigOperators NNReal

namespace FontaineMazurTheory.DeRham

variable {Λ : DepthSpace} {G : Ground Λ} {K : Type} [Fintype K]

structure IsTame (Δ : ℝ) (loss : (K → RealFiltration G.Sub) → ℝ) : Prop where
  const_nonneg : 0 ≤ Δ
  of_le : ∀ {a : ℝ} {y y' : K → RealFiltration G.Sub}, 0 ≤ a → (∀ κ, (y κ).IsBounded a) →
    (∀ κ, (y' κ).IsBounded a) → y ≤ y' → |loss y' - loss y| ≤ Δ * a * 𝔼 κ, ((y' κ).mean - (y κ).mean)

structure IsEnergy [G.Perms] (ϖ : Λ) (Δ : ℝ) (loss : (K → RealFiltration G.Sub) → ℝ) : Prop
    extends IsTame Δ loss where
  pos : 0 < ϖ
  fixed : ∀ {a : ℝ} {u : RealFiltration G.Sub}, u.IsBounded a → loss (fun _ => u) = 0
  translate : ∀ {a : ℝ} {y : K → RealFiltration G.Sub}, (∀ κ, (y κ).IsBounded a) →
    ∀ c, loss (fun κ => (y κ).translate c) = loss y
  perm : ∀ {a : ℝ} {y : K → RealFiltration G.Sub}, (∀ κ, (y κ).IsBounded a) →
    ∀ g : LocalPerm, loss (g • y) = loss y
  rename : ∀ {a : ℝ} {y : K → RealFiltration G.Sub}, (∀ κ, (y κ).IsBounded a) →
    ∀ f, loss (fun κ => (G.rename f).filt (y κ)) = loss y
  submodular : ∀ {a : ℝ} {y y' : K → RealFiltration G.Sub}, (∀ κ, (y κ).IsBounded a) → (∀ κ, (y' κ).IsBounded a) →
    ∃ δ : ℝ, 0 ≤ δ ∧ size ϖ * (loss (y ⊓ y') + loss (y ⊔ y') - loss y - loss y') ≤
      𝔼 κ, ∫ s, contact (δ • ϖ) ((y κ).step s) ((y' κ).step s)

def extend (loss : (K → RealFiltration G.Sub) → ℝ) (y : K → RealFiltration G.Sub) : ℝ :=
  limUnder atTop fun R : ℝ≥0 => loss fun κ => (y κ).truncate R

variable (G K) in
structure Energy [G.Perms] (ϖ : Λ) (Δ : ℝ) where
  toFun : (K → RealFiltration G.Sub) → ℝ
  isEnergy : IsEnergy ϖ Δ toFun
  continuous : Continuous toFun

section

variable [G.Perms] {ϖ : Λ} {Δ : ℝ}

instance : CoeFun (Energy G K ϖ Δ) fun _ => (K → RealFiltration G.Sub) → ℝ := ⟨Energy.toFun⟩

attribute [coe] Energy.toFun

def Energy.FiltrationFunctionalLECost (L : Energy G K ϖ Δ) (μ : ℝ) (z : K → RealFiltration G.Sub) (c : ℝ) : Prop :=
  ∃ h : K → ℝ, (∀ κ, HtLE (z κ) (h κ)) ∧ 𝔼 κ, h κ + size ϖ / μ * L (μ.toNNReal • z) ≤ c

end

namespace Loss

variable [Registers G] {V Z : Type} [AddCommGroup V] [Finite V] [Finite Z] [Nonempty Z]

@[simps] def shear (f : Z → V) : V × Z ≃ V × Z :=
  ⟨fun x => (x.1 - f x.2, x.2), fun x => (x.1 + f x.2, x.2), fun _ => by simp, fun _ => by simp⟩

def lift (f : Z → V) (α : Point G Z) : Point G (V × Z) := .relabel (shear f) (.sum (.block G V 1) α)

variable (V) in
def Compares [Group K] [DistribMulAction K V] {K' T : Type} {N : ℕ} [NeZero N] (χ : K' → ZMod N) (ψ : K' → T)
    (k : ℕ) (C : ℝ) (L : (K → RealFiltration G.Sub) → ℝ) (L' : (K' → RealFiltration G.Sub) → ℝ) : Prop :=
  ∀ {Z m : Type} [Finite Z] [Nonempty Z] [Fintype m] (e : Z → m → ℤ) (ξ : m → V) (α : Point G Z)
    (g : T → LocalPerm) (μ : ℝ≥0), ModP.DependsOnVar α.filt (Placement.std Z 0).get → height α.filt ≠ ⊤ →
    L (μ • fun γ => (lift (fun z => γ⁻¹ • ∑ i, e z i • ξ i) ((k : ℝ≥0) • α)).filt) ≤
      L' ((k * μ) • fun γ => g (ψ γ) • (lift (fun z i => χ γ * e z i) α).filt) +
        C * μ ^ 2 * (‖α‖ ^ 2 + Real.log (Nat.card Z))

end Loss

end FontaineMazurTheory.DeRham
