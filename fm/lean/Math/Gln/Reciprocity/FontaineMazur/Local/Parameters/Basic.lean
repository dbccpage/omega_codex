import Gln.Reciprocity.FontaineMazur.Local.Parameters.Defs
import Gln.Reciprocity.FontaineMazur.Character.Defs

noncomputable section

open Filter FontaineMazurTheory.Character

namespace FontaineMazurTheory.Local.Parameters

variable {Ω : Type} [Field Ω] [CharZero Ω] {ℓ : ℕ} [Fact ℓ.Prime] {𝔔 : ∀ p, PrimeAbove Ω p}

namespace Parameter

instance instZero : Zero (Parameter 𝔔) := ⟨⟨0, 0⟩⟩
instance instAdd : Add (Parameter 𝔔) := ⟨fun P Q => ⟨P.finite + Q.finite, P.real + Q.real⟩⟩
instance instSMulNat : SMul ℕ (Parameter 𝔔) := ⟨fun n P => ⟨n • P.finite, n • P.real⟩⟩

instance instAddCommMonoid : AddCommMonoid (Parameter 𝔔) :=
  Function.Injective.addCommMonoid (fun P => (P.finite, P.real))
    (fun _ _ h => Parameter.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) rfl (fun _ _ => rfl) fun _ _ => rfl

variable (P Q R : Parameter 𝔔) (p : Nat.Primes)

@[simp] theorem finite_zero : (0 : Parameter 𝔔).finite p = 0 := rfl
@[simp] theorem real_zero : (0 : Parameter 𝔔).real = 0 := rfl
@[simp] theorem rank_zero : (0 : Parameter 𝔔).rank = 0 := rfl
@[simp] theorem roots_zero : (0 : Parameter 𝔔).roots p = 0 := rfl
@[simp] theorem gamma_zero : (0 : Parameter 𝔔).gamma = 0 := rfl
@[simp] theorem trace_zero (j φ) : (0 : Parameter 𝔔).trace p j φ = 0 := rfl
@[simp] theorem finite_add : (P + Q).finite p = P.finite p + Q.finite p := rfl
@[simp] theorem real_add : (P + Q).real = P.real + Q.real := rfl
@[simp] theorem angles_add : (P + Q).angles = P.angles + Q.angles := Multiset.add_bind ..
@[simp] theorem rank_add : (P + Q).rank = P.rank + Q.rank := by simp [rank]
@[simp] theorem roots_add : (P + Q).roots p = P.roots p + Q.roots p := Multiset.add_bind ..
@[simp] theorem gamma_add : (P + Q).gamma = P.gamma + Q.gamma := Multiset.add_bind ..
@[simp] theorem trace_add (j φ) : (P + Q).trace p j φ = P.trace p j φ + Q.trace p j φ := by simp [trace]
@[simp] theorem zero_tensor : tensor 0 P = 0 := rfl
@[simp] theorem tensor_zero : P.tensor 0 = 0 := Parameter.ext (funext fun p => by simp [tensor]) (by simp [tensor])

theorem add_tensor : (P + Q).tensor R = P.tensor R + Q.tensor R := Parameter.ext (funext fun p => by simp [tensor]) (by simp [tensor])

theorem tensor_add : P.tensor (Q + R) = P.tensor Q + P.tensor R := Parameter.ext (funext fun p => by simp [tensor]) (by simp [tensor])

@[simp] theorem isUnramified_add : (P + Q).IsUnramified p ↔ P.IsUnramified p ∧ Q.IsUnramified p := by
  simp only [IsUnramified, finite_add, Multiset.mem_add, or_imp, forall_and]; tauto

theorem isBounded_zero (θ : ℝ) : (0 : Parameter 𝔔).IsBounded θ := by constructor <;> simp [IsUnramified]

variable {P Q} in
theorem IsBounded.add {θ : ℝ} (h : P.IsBounded θ) (k : Q.IsBounded θ) : (P + Q).IsBounded θ where
  rank_eq p := by simp [h.rank_eq, k.rank_eq]
  unramified := by simpa only [isUnramified_add] using h.unramified.and k.unramified
  mirror p := by simp [h.mirror, k.mirror]
  mirror_real := by simp [h.mirror_real, k.mirror_real]
  shift p a m := (Multiset.mem_add.1 m).elim (h.shift p a) (k.shift p a)
  shift_real a m := (Multiset.mem_add.1 m).elim (h.shift_real a) (k.shift_real a)

def powerSum (j : ℕ) : ℂ := ((P.roots p).map (· ^ j)).sum

def SameFactors : Prop := ∀ᶠ p in cofinite, ∀ j > 0, P.powerSum p j = Q.powerSum p j

end Parameter

variable (σ : PadicAlgCl ℓ →+* ℂ) (𝒮 : Set (Parameter 𝔔))

structure Belongs (w : ℕ) (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) (P : Parameter 𝔔) : Prop where
  mem : P ∈ AddSubmonoid.closure 𝒮
  traces : ∀ᶠ p in cofinite, P.HasTraces p w fun g => σ (τ g)

structure IsComplete : Prop extends IsSystem 𝒮 where
  exists_mem : ∀ {bad w τ}, IsArithmetic bad ⊤ w τ → IsIrreducibleTrace ⊤ τ →
    ∃ P ∈ 𝒮, ∀ᶠ p in cofinite, P.HasTraces p w fun g => σ (τ g)

variable {𝒮} in
theorem IsSystem.isBounded (h : IsSystem 𝒮) {P} (m : P ∈ AddSubmonoid.closure 𝒮) : P.IsBounded (1 / 2) :=
  AddSubmonoid.closure_induction h.bounded (Parameter.isBounded_zero _) (fun _ _ _ _ => .add) m

end FontaineMazurTheory.Local.Parameters
