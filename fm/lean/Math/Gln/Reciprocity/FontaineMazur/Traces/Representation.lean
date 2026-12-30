import Gln.Reciprocity.FontaineMazur.Traces.Model

noncomputable section

open Finset Real Filter NumberField
open scoped BigOperators

namespace FontaineMazurTheory.Traces

structure FrobGroup where
  Γ : Type
  [group : Group Γ]
  frob : ℕ → Γ
  first : ℕ
  C₀ : ℕ

attribute [instance] FrobGroup.group

namespace FrobGroup

variable (F : FrobGroup)

def Good (p : ℕ) : Prop := p.Prime ∧ F.first ≤ p

instance : DecidablePred F.Good := fun p => inferInstanceAs (Decidable (p.Prime ∧ F.first ≤ p))

structure Level (H : Subgroup F.Γ) (γ : ℝ) extends Model where
  two_le : 2 ≤ γ
  first_le : F.first ≤ γ
  φ : ∀ p, Place p → F.Γ
  isConj : ∀ {p}, F.Good p → ∀ v, IsConj (F.frob p) (φ p v)
  central : ∀ {p}, F.Good p → ∀ f : F.Γ → ℝ, (∀ g, ∀ h ∈ H, f (g * h) = f g) → ∀ g,
    𝔼 v, f (g * φ p v * g⁻¹) = 𝔼 v, f (φ p v)
  hasFibres : ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] (act : F.Γ →* Equiv.Perm Ω), H ≤ act.ker →
    ∀ {x : Point Ω}, toPoints.IsMark x → toModel.HasFibres F.C₀ F.first γ (fun p v => act (φ p v)) x

variable {F} in
def Level.mono {H H' : Subgroup F.Γ} {γ : ℝ} (M : F.Level H γ) (le : H ≤ H') : F.Level H' γ where
  toModel := M.toModel
  two_le := M.two_le
  first_le := M.first_le
  φ := M.φ
  isConj := M.isConj
  central hp f hf := M.central hp f fun g h hh => hf g h (le hh)
  hasFibres act h := M.hasFibres act (le.trans h)

open Classical in
def Equidistributed (H₀ : Subgroup F.Γ) : Prop :=
  ∃ C : ℕ, ∀ {H : Subgroup F.Γ} {γ : ℝ} (M : F.Level H γ), H ≤ H₀ → ∀ {Λ X : ℝ}, 2 ≤ Λ → Λ ^ C ≤ X →
    ∀ g, |M.integral (window 1 X) (fun p v => if g⁻¹ * M.φ p v ∈ H₀ then 1 else 0) -
      (H₀.index : ℝ)⁻¹| ≤ Λ⁻¹

end FrobGroup

section

variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι] {ℓ : ℕ} [Fact ℓ.Prime]

def matrixMod (ρ : Γ →* Matrix ι ι ℤ_[ℓ]) (n : ℕ) : Γ →* Matrix ι ι (ZMod (ℓ ^ n)) :=
  (PadicInt.toZModPow n).mapMatrix.toMonoidHom.comp ρ

def characterMod (χ : Γ →* ℤ_[ℓ]) (n : ℕ) : Γ →* ZMod (ℓ ^ n) :=
  (PadicInt.toZModPow n).toMonoidHom.comp χ

@[simp] theorem matrixMod_apply (ρ : Γ →* Matrix ι ι ℤ_[ℓ]) (n : ℕ) (g : Γ) (i j : ι) :
    matrixMod ρ n g i j = PadicInt.toZModPow n (ρ g i j) := rfl

@[simp] theorem characterMod_apply (χ : Γ →* ℤ_[ℓ]) (n : ℕ) (g : Γ) :
    characterMod χ n g = PadicInt.toZModPow n (χ g) := rfl

end

structure Rep extends FrobGroup where
  ℓ : ℕ
  [prime : Fact ℓ.Prime]
  r : ℕ
  not_dvd : ¬ℓ ∣ r
  ρ : Γ →* Matrix (Fin r) (Fin r) ℤ_[ℓ]
  χ : Γ →* ℤ_[ℓ]
  χ_frob : ∀ {p}, toFrobGroup.Good p → χ (frob p) = p
  exists_level : ∃ C : ℕ, ∀ n : ℕ,
    Nonempty (toFrobGroup.Level ((matrixMod ρ n).ker ⊓ (characterMod χ n).ker) (C * (n + 1)))
  equidistributed : ∀ n, toFrobGroup.Equidistributed (matrixMod ρ n).ker

attribute [instance] Rep.prime

def IsSmall {K : Type} [AddCommGroup K] (Λ : ℝ) (s : Set K) : Prop :=
  ∃ (d : ℕ) (μ : Fin d → K), d ≤ Λ ∧ LinearIndependent ℤ μ ∧
    ∀ a ∈ s, ∃ c : Fin d → ℤ, a = ∑ i, c i • μ i ∧ ∀ i, |(c i : ℝ)| ≤ exp Λ

namespace Rep

variable (R : Rep)

abbrev level (n : ℕ) : Subgroup R.Γ := (matrixMod R.ρ n).ker

def trace (p j : ℕ) : ℤ_[R.ℓ] := (R.ρ (R.frob p ^ j)).trace

theorem trace_pow_of_isConj {p : ℕ} {g : R.Γ} (h : IsConj (R.frob p) g) (j : ℕ) :
    (R.ρ (g ^ j)).trace = R.trace p j := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  rw [conj_pow, map_mul, Matrix.trace_mul_comm, ← map_mul, inv_mul_cancel_left, trace]

theorem trace_of_isConj {p : ℕ} {g : R.Γ} (h : IsConj (R.frob p) g) :
    (R.ρ g).trace = R.trace p 1 := by
  rw [← R.trace_pow_of_isConj h, pow_one]

theorem r_pos : 0 < R.r := Nat.pos_of_ne_zero fun h => R.not_dvd (h ▸ dvd_zero _)

def BoundedConductor : Prop := ∃ γ, ∀ n, Nonempty (R.Level (R.level n) γ)

def SmallTraces : Prop :=
  ∀ J : ℕ, ∃ C : ℕ, ∀ᶠ X : ℝ in atTop, ∀ t : Finset (ℕ × ℕ), #t ≤ J →
    IsSmall (log X ^ C) {a : ℚ_[R.ℓ] | ∃ p j, R.Good p ∧ 1 ≤ j ∧ (p : ℝ) ^ j ≤ X ∧
      (j = 1 ∨ (p, j) ∈ t) ∧ a = R.trace p j}

def IntegralTraces {E : Type} [Field E] [NumberField E] (ι : E →+* ℚ_[R.ℓ]) : Prop :=
  ∃ exceptions : Set ℕ,
    (∃ c < (1 : ℝ), ∀ᶠ X : ℝ in atTop, ({p ∈ exceptions | (p : ℝ) ≤ X}.ncard : ℝ) ≤ X ^ c) ∧
    ∀ ε > (0 : ℝ), ∀ᶠ p : ℕ in atTop, p.Prime → p ∉ exceptions →
      ∃ a : 𝓞 E, ι a = R.trace p 1 ∧ house (a : E) ≤ exp ((p : ℝ) ^ ε)

end Rep

end FontaineMazurTheory.Traces
