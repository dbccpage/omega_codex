import Mathlib

open Finset
open scoped BigOperators

namespace FontaineMazurTheory.Fine

variable {V ι : Type*} [Fintype V] {Q Q' : V → Prop} {ε ε' : ℝ} {f : V → ℝ}

def Mostly (ε : ℝ) (Q : V → Prop) : Prop := ∃ b : V → ℝ, (∀ v, 0 ≤ b v) ∧ 𝔼 v, b v ≤ ε ∧ ∀ v, b v ≤ 1 → Q v

theorem Mostly.mono (h : Mostly ε Q) (le : ε ≤ ε') : Mostly ε' Q := h.imp fun _ h => ⟨h.1, h.2.1.trans le, h.2.2⟩

theorem Mostly.imp (h : Mostly ε Q) (imp : ∀ v, Q v → Q' v) : Mostly ε Q' :=
  Exists.imp (fun _ h => ⟨h.1, h.2.1, fun v hv => imp v (h.2.2 v hv)⟩) h

theorem Mostly.and (h : Mostly ε Q) (h' : Mostly ε' Q') : Mostly (ε + ε') fun v => Q v ∧ Q' v := by
  obtain ⟨b, nonneg, mean, h⟩ := h
  obtain ⟨b', nonneg', mean', h'⟩ := h'
  exact ⟨fun v => b v + b' v, fun v => add_nonneg (nonneg v) (nonneg' v), by rw [expect_add_distrib]; gcongr,
    fun v hv => ⟨h v (by linarith [nonneg' v]), h' v (by linarith [nonneg v])⟩⟩

theorem mostly_forall {s : Finset ι} {ε : ι → ℝ} {Q : ι → V → Prop} (h : ∀ i ∈ s, Mostly (ε i) (Q i)) :
    Mostly (∑ i ∈ s, ε i) fun v => ∀ i ∈ s, Q i v := by
  choose! b nonneg mean h using h
  exact ⟨fun v => ∑ i ∈ s, b i v, fun v => sum_nonneg fun i hi => nonneg i hi v,
    by rw [expect_sum_comm]; exact sum_le_sum mean,
    fun v hv i hi => h i hi v ((single_le_sum (fun i hi => nonneg i hi v) hi).trans hv)⟩

theorem mostly_le {a : ℝ} (pos : 0 < a) (nonneg : ∀ v, 0 ≤ f v) (mean : 𝔼 v, f v ≤ ε * a) :
    Mostly ε fun v => f v ≤ a :=
  ⟨fun v => f v / a, fun v => div_nonneg (nonneg v) pos.le, by rwa [← expect_div, div_le_iff₀ pos],
    fun _ => (div_le_one pos).1⟩

theorem Mostly.expect_le [Nonempty V] {a C : ℝ} (h : Mostly ε fun v => f v ≤ a) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (le : ∀ v, f v ≤ C) : 𝔼 v, f v ≤ a + C * ε := by
  obtain ⟨b, nonneg, mean, h⟩ := h
  calc _ ≤ 𝔼 v, (a + C * b v) := expect_le_expect fun v _ => by
        rcases le_total (b v) 1 with hv | hv
        · nlinarith [h v hv, nonneg v]
        · nlinarith [le v]
    _ ≤ _ := by rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]; gcongr

end FontaineMazurTheory.Fine
