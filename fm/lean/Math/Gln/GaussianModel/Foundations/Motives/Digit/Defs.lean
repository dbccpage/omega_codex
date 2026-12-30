import Gln.GaussianModel.Foundations.Motives.Readings.RegisterFlags
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Defs

noncomputable section
namespace GaussianFoundations.Motives
open Set MeasureTheory ProbabilityTheory GaussianFoundations.Flag
variable {L : Lin} [World L] {ℓ : ℕ} {I α : Type}

structure VariesOn (k : (I → Fin ℓ) → α) (x : (I → Fin ℓ) → UnitAddCircle) : Prop where
  finitary : Finitary x
  gate : ∃ γ : Gate I (Fin ℓ), ∀ ω, k (γ.1 ω) = k ω ∧ x (γ.1 ω) = x ω + ↑(ℓ : ℝ)⁻¹

abbrev IsVariable (x : (I → Fin ℓ) → UnitAddCircle) : Prop := VariesOn (fun _ => ()) x

structure Lead (R : Readings L ℓ I) where
  c : ((I → Fin ℓ) → UnitAddCircle) → L.SubspaceFlag
  neutral_c (x) : (c x).In (Neutral ·)
  mean_c (x) : (c x).mean = 0
  on_c {x S} : DependsOn x S → R.From S (c x)
  gate_c (γ x) : R.gate γ • c x = c (x ∘ γ⁻¹.1)
  moment_c (x) {φ} : IsYoung φ → ∫⁻ t, .ofReal (φ t) ∂(c x).law ≤ ∫⁻ t, .ofReal (φ t) ∂gaussianReal 0 1
  C : ℝ
  C_pos : 0 < C
  d2_c_le {x x'} {ε : ℝ} : IsVariable x → IsVariable x' → (∀ ω, dist (x ω) (x' ω) ≤ ε) → d2 (c x) (c x') ≤ C * ε ^ (3⁻¹ : ℝ)
  half_le_c {α : Type} {k : _ → α} {n x} : Reads k n → IsVariable x → x.FactorsThrough k → 2⁻¹ ≤ pair (c x) (R.flag k)
  pair_c_nonneg {α : Type} {k : _ → α} {n x} : Reads k n → VariesOn k x → 0 ≤ pair (c x) (R.flag k)
  carry_c {α : Type} {k : _ → α} {n x S} {γ : Gate I (Fin ℓ)} (f : α → UnitAddCircle) : Reads k n → IsVariable x →
    DependsOn x S → DependsOn k Sᶜ → (∀ ω, k (γ.1 ω) = k ω ∧ x (γ.1 ω) = x ω + f (k ω)) → R.gate γ • (c x + R.flag k) = c x + R.flag k

class HasLead : Prop where
  out {L : Lin} [World L] {ℓ : ℕ} [Fact (1 < ℓ)] {I : Type} [Infinite I] (R : Readings L ℓ I) : Nonempty (Lead R)

variable (ℓ I) in
structure Control where
  digits : Finset I
  u : (I → Fin ℓ) → ℕ
  u_lt (ω) : u ω < ℓ ^ digits.card
  u_eq (ω ω') : u ω = u ω' ↔ EqOn ω ω' digits

def Control.U (K : Control ℓ I) : ℝ := ℓ ^ K.digits.card

def Control.shift (K : Control ℓ I) (x : (I → Fin ℓ) → UnitAddCircle) (δ : ℝ) (ω : I → Fin ℓ) : UnitAddCircle := x ω + ↑(δ * K.u ω)

def Lead.mark {R : Readings L ℓ I} (M : Lead R) (K : Control ℓ I) (x : (I → Fin ℓ) → UnitAddCircle) : L.SubspaceFlag :=
  bary volume[|Icc 0 (K.U ^ 2)⁻¹] fun α => M.c (K.shift x α)

end GaussianFoundations.Motives
