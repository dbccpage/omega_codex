import Gln.GaussianModel.Foundations.Zeros.Main
import Gln.GaussianModel.Foundations.Fibres.Main
import Gln.GaussianModel.Foundations.MovingDivisors.Main
import Gln.GaussianModel.Foundations.Graphs.Heights.Main
import Gln.GaussianModel.Foundations.Statement.Towers

noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places Graphs Rules Filter Topology MeasureTheory Set
open Motives (ReductionLE Onto)
open Integers (placesOver)
open scoped Pointwise ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}

structure Crossings.Steady (J : L.Place → ℝ) (P ε : ℝ) (X Y : ℝ → L.Sub Unit) : Prop where
  bdl (t) : Bdl (X t) ∧ Bdl (Y t)
  sup_eq : X 0 ⊔ Y 0 = ⊤
  ht_lt : ht (X 0) + ht (Y 0) - ht (X 0 ⊓ Y 0) < (1 - rk (Y 0)) * (P + ε)
  crosses (t) : excMod ((Real.exp t * P) • J) (X t) (Y t) = 0
  apart {t} : (∀ n : ℤ, ε ≤ |t - n * P|) → excMod J (Y t) (Y 0) = 1 - rk (Y 0)

variable (c : Curve L Z) [MovingDivisors c] [Graphs c]

namespace Curve

def crossTail (B C : Z → ℝ) (v : L.Place) (a : ℝ) : ℝ :=
  tailOf (.fst + .snd) ((c.K ⌈mass (B ⊔ C)⌉₊ C).prod (c.K ⌈mass (B ⊔ C)⌉₊ B)) v a

def crossLen (B C : Z → ℝ) (v : L.Place) : ℝ := ∫ a in Ioi 0, c.crossTail B C v a

def Vanishes (C B : Z → ℝ) (v : L.Place) (a : ℝ) : Prop := ∀ b ∈ Ico 0 a, c.crossTail B C v b = mass B

variable [GraphBoxes c]

def Below (m a b : ℝ) : Prop := ∃ ε > 0, GraphBoxes.ℓ c (m - ε) (a + ε) (b + ε) = 0

structure IsLimit (v : L.Place) (κ : Measure Z) : Prop where
  radon : Zeros.RadonOn {1}ᶜ κ
  bounded {B C} : Zeros.Within univ B → Zeros.Within (tsupport B)ᶜ C → ∃ a, c.crossTail B C v a = 0
  tendsto {P} : Zeros.Within {1}ᶜ P → Tendsto (fun α => c.crossLen α P v / mass α) c.square.thin (𝓝 (∫ z, P z ∂κ))

structure IsLocal (v : L.Place) (κ : Measure Z) : Prop extends c.IsLimit v κ where
  len {B C} : Zeros.Within univ B → Zeros.Within (tsupport B)ᶜ C → c.crossLen B C v = ∫ z, (∫ σ, Z.exp σ * B σ * C (σ * z)) ∂κ
  support {z} : z ≠ 1 → (z ∈ κ.support ↔ z ∈ c.stab v)
  inv : κ.map (·⁻¹) = κ.withDensity fun z => .ofReal (Z.exp z)⁻¹
  vanishes {B P C} : Zeros.Within univ B → Zeros.Within {1}ᶜ P → IsOpenProfile C →
    (∀ x ∈ tsupport B, ∀ y ∈ tsupport P, c.Below (C (x * y)) (B x) (P y / Z.exp x)) → c.Vanishes C B v (∫ z, P z ∂κ)

def κ : L.Place → Measure Z := Classical.epsilon fun κ => Measurable κ ∧ (∀ v, Zeros.RadonOn {1}ᶜ (κ v)) ∧ ∀ᵐ v, c.IsLocal v (κ v)

def κTotal : Measure Z := volume.bind c.κ

def ord (p : Nat.Primes) (v : L.Place) : ℝ := (c.κ v).real (Z.pos ⁻¹' {Real.log p}) / Real.log p

def factor (w : ℕ) : Factor c.square := (Rules.exists_frame c (lt_max_of_lt_right (b := w) Nat.one_pos) countable_empty).choose.factor

theorem exists_frame_eq {w : ℕ} (p : 0 < w) : ∃ f : Frame c, f.k = w ∧ c.factor w = f.factor :=
  ⟨_, (Rules.exists_frame c (lt_max_of_lt_right (b := w) Nat.one_pos) countable_empty).choose_spec.1.trans (max_eq_left p), rfl⟩

theorem width_factor {w : ℕ} (p : 0 < w) : (c.factor w).width = w := by
  obtain ⟨f, rfl, e⟩ := c.exists_frame_eq p; rw [e]; rfl

abbrev kernel (w : ℕ) (ψ : Z → ℝ) : L.Sub Unit := (c.factor w).K ψ

open Classical in
def energy (ψ : Z → ℝ) : ℝ≥0∞ := if c.square.Fin ψ then .ofReal (c.square.E ψ) else ∞

end Curve

variable [GraphBoxes c]

class LocalCrossings : Prop where
  measurable_κ : Measurable c.κ
  radon_κ (v) : Zeros.RadonOn {1}ᶜ (c.κ v)
  isLocal : ∀ᵐ v, c.IsLocal v (c.κ v)
  crosses_total : c.square.energy.Crosses c.κTotal
  excAt_K {A B C} {k : ℕ} : IsProfile A → IsProfile B → IsProfile C → mass A + mass (B ⊔ C) ≤ k →
    ∀ v a, excessAtDepth (c.K k (A + C)) (c.K k (A + B)) v a = mass B - c.crossTail B C v a
  hiddenLength_K {A B C} {k : ℕ} : c.square.Fin A → c.square.Fin B → c.square.Fin C → Disjoint (tsupport B) (tsupport C) → mass (A + B + C) < k →
    hid (sheaf (c.K k (A + B)) ⊔ sheaf (c.K k (A + C))) = ht (c.K k A)
  regular_κ {P : Z → ℝ} : 0 ≤ P → Integrable P c.κTotal → c.Regular fun v => ∫ z, P z ∂c.κ v
  κ_mul : (∀ a b, 0 ≤ a → 0 ≤ b → GraphBoxes.ℓ c (a + b) a b = 0) → ∀ᵐ v, ∀ (S T : Set Z) (N : ℝ), IsCompact S → IsCompact T →
    1 ∉ S → 1 ∉ T → 1 ∉ S * T → (∀ z ∈ S, N ≤ Z.exp z) → (c.κ v (S * T))⁻¹ ≤ (c.κ v S)⁻¹ + (.ofReal N * c.κ v T)⁻¹

class PrimeCrossings : Prop where
  measurable_ord (p) : Measurable (c.ord p)
  ord_nonneg (p v) : 0 ≤ c.ord p v
  integral_ord (p) : ∫ v, c.ord p v = 1
  regular_ord (p) {t : ℝ} : 0 ≤ t → c.Regular (t • c.ord p)
  ord_disjoint {p q} : p ≠ q → ∀ᵐ v, c.ord p v = 0 ∨ c.ord q v = 0
  ord_pos_iff (p : Nat.Primes) : ∀ᵐ v, 0 < c.ord p v ↔ Z.HasLength (c.stab v) (Real.log p)
  kernel_le (p : Nat.Primes) : ∀ᵐ v, 0 < c.ord p v → ∀ (w : ℕ) (ψ α : Z → ℝ), IsOpenProfile ψ → IsOpenProfile α → mass ψ < w → ∀ h > 0,
    (∀ θ ∈ c.stab v, Z.pos θ = Real.log p → ∀ z, 0 < α z → α z + h / Z.exp z ≤ ψ (z * θ⁻¹)) →
      ReductionLE v (h * Real.log p / p * c.ord p v) (c.kernel w ψ) (c.kernel w α)
  exists_steady (p : Nat.Primes) {ε : ℝ} : 0 < ε → ∃ (w : ℕ) (ψ α : ℝ → ℝ), IsOpenProfile (ψ ∘ Z.pos) ∧ IsOpenProfile (α ∘ Z.pos) ∧
    mass (ψ ∘ Z.pos) < w ∧ mass (α ∘ Z.pos) < w ∧
    Crossings.Steady (c.ord p) (Real.log p) ε (fun t => c.kernel w fun z => ψ (Z.pos z - t)) fun t => c.kernel w fun z => α (Z.pos z - t)
  ord_eq {p : Nat.Primes} {J : L.Place → ℝ} : 0 ≤ J → ∫ v, J v = 1 → (∀ ε > 0, ∃ X Y, c.Alg (X 0) ∧ c.Alg (Y 0) ∧
    (∀ u, c.tr u (X 0) = X (Z.pos u) ∧ c.tr u (Y 0) = Y (Z.pos u)) ∧ Crossings.Steady J (Real.log p) ε X Y) → J =ᵐ[volume] c.ord p
  exists_curve {D : PrimeDivisors L Nat.Primes} {Z' : Flow} (q : Onto Z Z') : (∀ p, D.ord p =ᵐ[volume] c.ord p) → Z'.Lie →
    ∃ M : Motives.FullCurve D Z', (∀ w ψ, M.K w ψ = c.kernel w (ψ ∘ q)) ∧ (∀ ψ, M.energy ψ = c.energy (ψ ∘ q)) ∧
      (∀ p, p ∈ M.good ↔ ∀ᵐ v ∂placesOver D p, ∀ u ∈ c.stab v, Z.pos u = 0 → q u = 1) ∧
      ∀ p ∈ M.good, ∀ᵐ v ∂placesOver D p, q '' c.stab v = Subgroup.zpowers (M.frob (p, v))

namespace Curve
export LocalCrossings (measurable_κ radon_κ isLocal crosses_total excAt_K hiddenLength_K regular_κ κ_mul)
export PrimeCrossings (measurable_ord ord_nonneg integral_ord regular_ord ord_disjoint ord_pos_iff kernel_le exists_steady ord_eq exists_curve)
end Curve

end GaussianFoundations
