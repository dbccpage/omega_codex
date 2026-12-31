import Gln.GaussianModel.Foundations.SlidingFunctions.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Variables
import Gln.GaussianModel.Foundations.Motives.Ramps.Main

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Function
variable {L : Lin} [World L] {ℓ : ℕ} {I B : Type} {R : Digits L ℓ}

namespace BesselInequality

structure NearUniform (ε : ℝ) (k : (I → Fin ℓ) → B) : Prop where
  finitary : Finitary k
  le (A : Finset B) : unif.real {x | k x ∈ A} ≤ A.card / Nat.card B + ε

structure Scrambles (N : ℕ) (ε : ℝ) (δ : (I → Fin ℓ) → UnitAddCircle) : Prop where
  finitary : Finitary δ
  uniform : ∃ m r : ℕ, m + r = N ∧ m ≤ ε * N ∧ NearUniform ε fun x => lead (ℓ ^ r) (ℓ ^ m • δ x)

def slack (c : Lead R) (N : ℕ) (ε : ℝ) : ℝ := (c.C + 4) / √N + 4 * √ε

theorem slack_small (c : Lead R) (C : ℝ) {η : ℝ} (h : 0 < η) : ∃ ε > 0, ∀ᶠ N in atTop, C * slack c N ε < η := by
  obtain ⟨ε, e, p⟩ := ((((by fun_prop : Continuous fun ε => C * (0 + 4 * √ε)).tendsto' 0 0 (by simp)).eventually_lt_const h).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0)) |>.and self_mem_nhdsWithin).exists
  exact ⟨ε, p, (((tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).add_const _).const_mul
    C).eventually_lt_const e⟩

variable (R) in
def Ignores (S : Set ℕ) (Λ : L.SubspaceFlag → ℝ) : Prop := ∀ γ : Gate Digit (Fin ℓ), GateOn (.inr '' S) γ.1 → ∀ y, Λ (R.gate γ • y) = Λ y

variable [Sheaves L] [Places L] {C : ℝ} {Y : L.SubspaceFlag} {S : Set ℕ} (v : L.Place) (a : ℝ)

theorem isPairing_response (h : ‖Y‖ ≤ C) : IsPairing C (response v a Y) :=
  ⟨by simp, fun _ _ => (le_of_abs_le (abs_rampPairing_sub_right ..)).trans (mul_le_mul_of_nonneg_right h (d2_nonneg ..)), le_rampPairing_add v a Y⟩

theorem ignores_of_fixed (h : ∀ γ : Gate Digit (Fin ℓ), GateOn (.inr '' S) γ.1 → R.gate γ • Y = Y) : Ignores R S (response v a Y) :=
  fun γ g y => by rw [← rampPairing_aut v a (R.gate γ) Y y, h γ g]

theorem ignores_of_on {T : Set Digit} (h : Y.In (On (R.site '' T) ·)) (d : Disjoint T (.inr '' S)) : Ignores R S (response v a Y) :=
  ignores_of_fixed v a fun _ g => R.gate_eq_self g h d

theorem response_le_moved (τ : Aut L) (Y y : L.SubspaceFlag) : response v a Y y ≤ response v a Y (τ • y) + rampDist v a (τ • Y) Y * ‖y‖ := by
  simpa [add_comm] using le_of_abs_le (abs_rampPairing_sub_left v a (τ • Y) Y (τ • y))

end BesselInequality

open BesselInequality

variable (ℓ) in
class ErdosTuran : Prop where
  relation (ι : Type) [Fintype ι] : ∃ A : ℕ, ∀ N > 0, ∀ {I : Type} (δ : ι → (I → Fin ℓ) → UnitAddCircle), (∀ i, Finitary (δ i)) →
    NearUniform ((ℓ : ℝ) ^ N)⁻¹ (fun x i => lead (ℓ ^ N) (δ i x)) ∨ ∃ h : ι → ℤ, h ≠ 0 ∧ (∀ i, |h i| ≤ ℓ ^ (A * N)) ∧
      ∀ (K : Control ℓ I) (α : UnitAddCircle), DependsOn (fun x => ∑ i, h i • δ i x - K.u x • α) (↑K.digits)ᶜ → ‖α‖ ≤ (ℓ : ℝ) ^ (A * N) / K.U
  linear (ι : Type) [Fintype ι] : ∃ A : ℕ, ∀ N > 0, ∀ {I J : Type} [Fintype J] (K : J → Control ℓ I) (α : J → ι → UnitAddCircle),
    Pairwise (Disjoint on fun j => (K j).digits) → NearUniform ((ℓ : ℝ) ^ N)⁻¹ (fun x i => lead (ℓ ^ N) (∑ j, (K j).u x • α j i)) ∨
      ∃ h : ι → ℤ, h ≠ 0 ∧ (∀ i, |h i| ≤ ℓ ^ (A * N)) ∧ ∀ j, ‖∑ i, h i • α j i‖ ≤ (ℓ : ℝ) ^ (A * N) / (K j).U
  exists_reads {I B : Type} {k : (I → Fin ℓ) → B} {ε n S} : NearUniform ε k → ε < 1 / 2 → Nat.card B = ℓ ^ n → DependsOn k S →
    ∃ k' : _ → B, Reads k' n ∧ DependsOn k' S ∧ unif.real {x | k x ≠ k' x} ≤ ε
  scrambles_mul (a₁ : ℝ) : ∀ a₀ > 0, ∀ ε > 0, ∀ᶠ N in atTop, ∀ {I : Type} (K : Control ℓ I) (a : ℝ), 2 * N ≤ K.digits.card → |a| ∈ Icc a₀ a₁ →
    Scrambles N ε fun x => ↑(a * (K.u x / K.U))

variable [Fact ℓ.Prime] (c : Lead R)

class Scrambling : Prop where
  bessel {ι : Type} [Fintype ι] {C Λ N n s ε} {b : ι → Fin s → ℤ_[ℓ]} {δ : ι → Controls ℓ → UnitAddCircle} : IsPairing C Λ →
    (∀ i, IsVariable N (coefficient 0 n (b i))) → (∀ i, Finitary (δ i)) → NearUniform ε (fun x i => lead (ℓ ^ N) (δ i x)) →
      ∑ i, Λ (c.mark N n (b i) (δ i)) ≤ C * (√(Fintype.card ι) + Fintype.card ι * slack c N ε)
  sum_le {ι : Type} [Fintype ι] {C Λ N n s ε δ} {b : Fin s → ℤ_[ℓ]} {e : ι → Controls ℓ → UnitAddCircle} {S : ι → Set ℕ} : IsPairing C Λ →
    IsVariable N (coefficient 0 n b) → Finitary δ → Pairwise (Disjoint on S) → (∀ i, DependsOn δ (S i)ᶜ) → (∀ i, DependsOn (e i) (S i)) →
      (∀ i, Scrambles N ε (e i)) → ∑ i, Λ (c.mark N n b (δ + e i)) ≤ C * (√(Fintype.card ι) + Fintype.card ι * slack c N ε)
  hides {C Λ N n s ε δ e S} {b : Fin s → ℤ_[ℓ]} : IsPairing C Λ → Ignores R S Λ → S.Infinite → IsVariable N (coefficient 0 n b) → Finitary δ →
    DependsOn δ Sᶜ → DependsOn e S → Scrambles N ε e → Λ (c.mark N n b (δ + e)) ≤ C * slack c N ε
  offsets (C : ℝ) : ∀ η > 0, ∃ d : ℕ, ∀ᶠ N in atTop, ∀ {Λ n s δ} {b : Fin s → ℤ_[ℓ]} (K : Fin d → Control ℓ ℕ), IsPairing C Λ →
    IsVariable N (coefficient 0 n b) → Finitary δ → Pairwise (Disjoint on fun i => (K i).digits) → (∀ i, DependsOn δ (↑(K i).digits)ᶜ) →
      (∀ i, N ≤ (K i).digits.card) → ∃ i, Λ (c.mark N n b (δ + (K i).offset)) < η
  hides_mul (C a₁ : ℝ) : ∀ a₀ > 0, ∀ η > 0, ∀ᶠ N in atTop, ∀ {Λ n s} {b : Fin s → ℤ_[ℓ]} (K : Control ℓ ℕ) (a : ℝ), IsPairing C Λ →
    Ignores R univ Λ → IsVariable N (coefficient 0 n b) → 2 * N ≤ K.digits.card → |a| ∈ Icc a₀ a₁ →
      Λ (c.mark N n b fun x => ↑(a * (K.u x / K.U))) < η
  rational : ∃ A : ℕ, ∀ C, ∀ η > 0, ∀ᶠ N in atTop, ∀ {Λ n s} {b : Fin s → ℤ_[ℓ]} (α : UnitAddCircle) (J : ℕ), IsPairing C Λ →
    IsVariable N (coefficient 0 n b) → (∀ K : Control ℓ ℕ, K.digits.card = J → η ≤ Λ (c.mark N n b fun x => K.u x • α)) →
      ∃ q : ℕ, 0 < q ∧ q ≤ ℓ ^ (A * N) ∧ ‖q • α‖ ≤ (ℓ : ℝ) ^ (A * N) / ℓ ^ J

end GaussianFoundations.SlidingFunctions
