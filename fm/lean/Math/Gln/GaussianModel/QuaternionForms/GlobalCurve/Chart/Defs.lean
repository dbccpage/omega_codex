import Gln.GaussianModel.QuaternionForms.GlobalCurve.PolynomialRules.Theorems
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Basic.QuotientParts

noncomputable section
namespace QuaternionForms.Global.Charts
open GaussianFoundations.Laurent Set Function MulOpposite
open GaussianFoundations (Flow)
open scoped ENNReal PowerSeries
variable {L B B' : Type} [CField L] [NRing B] [NRing B'] {Z : Flow} {α : Translations L Z} {γ : Type*} [MulAction 𝔖 γ] {z : γ}

theorem lies_coe {v : Poly B} {S} : Lies S ⇑v ↔ Lies S v :=
  ⟨fun l => l.of fun _ e => Finsupp.ext (congrFun e), fun l => l.of fun _ e => congrArg DFunLike.coe e⟩

instance nominal_poly : Nominal (Poly B) := ⟨fun _ => lies_coe.1 (Nominal.lies _)⟩

theorem coe_apart {v : Poly B} : ⇑v ⫫ z ↔ v ⫫ z :=
  ⟨fun l => l.of fun _ e => Finsupp.ext (congrFun e), fun l => l.of fun _ e => congrArg DFunLike.coe e⟩

def row (c : Const L →ᵣ B) (π : ℕ → B) : Poly (Const L) →ₛₗ[c.toRingHom.op] B where
  toFun φ := φ.sum fun n x => π n * c x
  map_add' _ _ := Finsupp.sum_add_index' (by simp) (by simp [mul_add])
  map_smul' a φ := by
    rw [Finsupp.sum_smul_index' (by simp)]
    simp [Finsupp.sum_mul, mul_assoc]

section
variable (c : Const L →ᵣ B) (π : ℕ → B) (φ : Poly (Const L))

theorem row_apply : row c π φ = φ.sum fun n x => π n * c x := rfl
@[simp] theorem row_single (n x) : row c π (.single n x) = π n * c x := by simp [row_apply]
theorem row_mul (x) : row c π (op x • φ) = row c π φ * c x := map_smulₛₗ (row c π) ..

variable {φ} in
theorem row_eq {w} (m : φ ∈ width _ w) : row c π φ = ∑ n ∈ .range w, π n * c (φ n) :=
  Finsupp.sum_of_support_subset φ (fun n k => Finset.mem_range.2 (m k)) (fun n x => π n * c x) (by simp)

theorem copy_row (g : 𝔖) : g • row c π φ = row c (g • π) (g • φ) := by
  induction φ using Finsupp.induction_linear <;> simp [*]

theorem mul_row (r : B) : r * row c π φ = row c (r * π ·) φ := by simp [row_apply, Finsupp.mul_sum, mul_assoc]

theorem map_row (f : B →ᵣ B') : f (row c π φ) = row (f.comp c) (fun n => f (π n)) φ := by simp [row_apply, map_finsuppSum]

theorem row_left (x : Const L) : row c π (x • φ) = row c (π · * c x) φ := by
  induction φ using Finsupp.induction_linear <;> simp [*, mul_assoc, -Finsupp.single_mul]

end

variable (L) in
abbrev cs : Const L →ᵣ (Const L)⟦X⟧ := Series.constHom Unit (Const L)

@[simp] theorem cs_apply (q) : cs L q = PowerSeries.C q := rfl

variable (T : Kernels α)

def Linear (c : Const L →ᵣ B) (z : Frame) (π : ℕ → B) (ρ : Entire L → B) : Prop :=
  ∀ ⦃m : ℕ⦄ ⦃a : Fin m → Entire L⦄ ⦃φ : Fin m → Poly (Const L)⦄ ⦃ψ⦄, (∀ i, (a i : L) ∈ T.tame ∧ a i ⫫ T.frame ∧ a i ⫫ z) →
    T.Vanishes (toField ψ - ∑ i, (a i : L) • toField (φ i)) → row c π ψ = ∑ i, ρ (a i) * row c π (φ i)

def zeros (c : Entire L) : Submodule (Const L)ᵐᵒᵖ (Poly (Const L)) :=
  .span _ {ψ | ∃ (m : ℕ) (a : Fin m → Entire L) (φ : Fin m → Poly (Const L)), (∀ i, (a i : L) ∈ T.tame ∧ a i ⫫ T.frame) ∧
    T.Vanishes (toField ψ - ∑ i, ((c * a i : Entire L) : L) • toField (φ i))}

structure Expansion (b : Entire L) extends Line L where
  π : ℕ → (Const L)⟦X⟧
  q : Const L
  idem : q * q = q
  unit_mul : unit * ‖q‖ = 1
  scale (n) : π n * .C q = π n
  extra : Frame
  apart : extra ⫫ T.frame
  apart' : extra ⫫ T.swap • T.frame
  fixed {g : 𝔖} : g • T.frame = T.frame → g • extra = extra → g • act = act ∧ g • π = π
  lies : Lies (range extra) q
  linear : Linear T (cs L) extra π act
  dense (s : (Const L)⟦X⟧) (N : ℕ) {ε : ℝ} : 0 < ε → ∃ φ p, ‖1 - p‖ < ε ∧ .X ^ N ∣ s * .C p - row (cs L) π φ
  dense_dom (s : (Const L)⟦X⟧) (N : ℕ) {a : Entire L} {ε : ℝ} : (a : L) ∈ T.tame → a ⫫ T.frame → a ⫫ extra → 0 < ε →
    ∃ φ ∈ T.dom a, ∃ p, ‖1 - p‖ < ε ∧ .X ^ N ∣ s * .C p - row (cs L) π φ
  kernel (n : ℕ) : ∃ (N m : ℕ) (c : Entire L), n ≤ m ∧ IsPow b m c ∧ Lies (range extra) c ∧ q ⫫ c ∧
    ∀ φ, .X ^ N ∣ row (cs L) π φ → Rk ((Const L)ᵐᵒᵖ ∙ (q • φ)) (zeros T c) = 0

end QuaternionForms.Global.Charts
