import Mathlib

noncomputable section
namespace ShtukaTheory
open MeasureTheory

abbrev Qbar := AlgebraicClosure ℚ
abbrev GalQ := Gal(AlgebraicClosure ℚ/ℚ)

instance : IsAlgClosure ℚ Qbar := AlgebraicClosure.instIsAlgClosure ℚ

@[ext] structure AlgebraicPrime where
  p : ℕ
  abs : AbsoluteValue Qbar ℝ
  spec : (p = 0 ∧ ∃ σ : Qbar →+* ℂ, ∀ x, abs x = ‖σ x‖) ∨
    ∃ (_ : Fact p.Prime) (σ : Qbar →+* ℂ_[p]), ∀ x, abs x = ‖σ x‖

instance : MeasurableSpace GalQ := borel _
instance : BorelSpace GalQ := ⟨rfl⟩

def haar : Measure GalQ := Measure.haarMeasure ⊤

def countPrimes : Measure ℕ := Measure.count.restrict {p | p = 0 ∨ p.Prime}

namespace AlgebraicPrime

instance : SMul GalQ AlgebraicPrime where
  smul g v := ⟨v.p, v.abs.comp (f := (g.symm : Qbar →+* Qbar)) g.symm.injective, v.spec.imp
    (fun ⟨h, σ, e⟩ => ⟨h, σ.comp g.symm, fun _ => e _⟩) fun ⟨h, σ, e⟩ => ⟨h, σ.comp g.symm, fun _ => e _⟩⟩

@[simp] theorem smul_p (g : GalQ) (v : AlgebraicPrime) : (g • v).p = v.p := rfl
@[simp] theorem smul_abs (g : GalQ) (v : AlgebraicPrime) (x : Qbar) : (g • v).abs x = v.abs (g.symm x) := rfl

instance : MulAction GalQ AlgebraicPrime where
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem exists_over (p : ℕ) : ∃ v : AlgebraicPrime, v.p = if p.Prime then p else 0 := by
  split_ifs with h
  · have := Fact.mk h
    let σ : Qbar →+* ℂ_[p] := (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ_[p])
    exact ⟨⟨p, (NormedField.toAbsoluteValue _).comp σ.injective, .inr ⟨this, σ, fun _ => rfl⟩⟩, rfl⟩
  · let σ : Qbar →+* ℂ := (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ)
    exact ⟨⟨0, (NormedField.toAbsoluteValue _).comp σ.injective, .inl ⟨rfl, σ, fun _ => rfl⟩⟩, rfl⟩

def base (p : ℕ) : AlgebraicPrime := (exists_over p).choose

def IsFrob (v : AlgebraicPrime) (σ : GalQ) : Prop := v.p.Prime ∧ ∀ x : Qbar, IsIntegral ℤ x → v.abs (σ x - x ^ v.p) < 1

def IsInertia (v : AlgebraicPrime) (σ : GalQ) : Prop := v.p.Prime ∧ ∀ x : Qbar, IsIntegral ℤ x → v.abs (σ x - x) < 1

def frob (v : AlgebraicPrime) : GalQ := Classical.epsilon v.IsFrob

instance : MeasureSpace AlgebraicPrime :=
  letI : MeasurableSpace AlgebraicPrime := .map (fun x : ℕ × GalQ => x.2 • base x.1) inferInstance
  ⟨(countPrimes.prod haar).map fun x : ℕ × GalQ => x.2 • base x.1⟩

def LocConst {α : Sort*} (f : AlgebraicPrime → α) : Prop := ∃ H : OpenSubgroup GalQ, ∀ g ∈ H, ∀ v, f (g • v) = f v

structure Simple {α : Type*} [Zero α] (f : AlgebraicPrime → α) : Prop where
  loc : LocConst f
  supp : ∃ S : Finset ℕ, ∀ v, v.p ∉ S → f v = 0

end AlgebraicPrime

structure Weight where
  d : AlgebraicPrime → ℝ
  nonneg (v) : 0 ≤ d v
  simple : AlgebraicPrime.Simple d
  total : ∫ v, d v = 1

def Weight.law (w : Weight) : Measure AlgebraicPrime := volume.withDensity fun v => .ofReal (w.d v)

end ShtukaTheory
