import Gln.Reciprocity.FontaineMazur.Traces.Deficiency.ElementarySymmetric

noncomputable section

open Finset Real Filter

namespace FontaineMazurTheory.Traces.Deficiency

def Predictable (Good : ℕ → Prop) (W : Submodule ℂ (ℕ × ℕ → ℂ)) : Prop :=
  ∃ C : ℕ, ∀ Λ : ℝ, 2 ≤ Λ → ∃ exceptions : Finset ℕ, #exceptions ≤ Λ ^ C ∧
    ∀ {q j d : ℕ} {f : ℕ × ℕ → ℂ} {A : ℝ} (ignored : Finset ℕ), Good q → q ∉ exceptions → 1 ≤ j →
      (q : ℝ) ^ j ≤ exp Λ → f ∈ W ^ d → d ≤ Λ → 0 ≤ A → #ignored * Λ ^ C ≤ (q : ℝ) ^ j →
      (∀ p, Good p → p ∉ ignored → (q : ℝ) ^ j ≤ 3 * p → p ≤ (q : ℝ) ^ j → ‖f (p, 1)‖ ≤ A) →
      ‖f (q, j)‖ ≤ Λ ^ C * A

theorem mem_pow_of_le {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] {W : Submodule K A}
    (one : 1 ∈ W) {f : A} {d d' : ℕ} (h : f ∈ W ^ d) (le : d ≤ d') : f ∈ W ^ d' := by
  obtain ⟨k, rfl⟩ := exists_add_of_le le
  simpa [pow_add] using Submodule.mul_mem_mul h (Submodule.pow_mem_pow W one k)

structure Spectrum where
  I : Type
  [fintype : Fintype I]
  Good : ℕ → Prop
  prime : ∀ {p}, Good p → p.Prime
  eventually_good : ∀ᶠ p : ℕ in atTop, p.Prime → Good p
  β : ℕ → I → ℂ
  isIntegral : ∀ p i, IsIntegral ℤ (β p i)
  rational : ∀ p j, ∑ i, β p i ^ j ∈ (⊥ : Subalgebra ℚ ℂ)
  b : ℕ → ℝ
  norm_le : ∀ p i, ‖β p i‖ ≤ b p
  exists_eq : ∀ p, ∃ i, β p i = b p
  θ : ℝ
  θ_nonneg : 0 ≤ θ
  le_rpow : ∀ {p}, Good p → b p ≤ (p : ℝ) ^ θ
  W : Submodule ℂ (ℕ × ℕ → ℂ)
  one_mem : 1 ∈ W
  pow_mem : (fun t : ℕ × ℕ => (t.1 : ℂ) ^ t.2) ∈ W
  elem_mem : ∀ m ≤ Fintype.card I, (fun t : ℕ × ℕ => elem (β t.1 · ^ t.2) m) ∈ W
  predictable : Predictable Good W

attribute [instance] Spectrum.fintype

namespace Spectrum

variable (S : Spectrum) {p : ℕ}

instance : Nonempty S.I := (S.exists_eq 0).nonempty

theorem b_nonneg (p : ℕ) : 0 ≤ S.b p := (norm_nonneg _).trans (S.norm_le p (Classical.arbitrary _))

theorem one_lt (h : S.Good p) : (1 : ℝ) < p := mod_cast (S.prime h).one_lt

theorem pos (h : S.Good p) : (0 : ℝ) < p := one_pos.trans (S.one_lt h)

theorem exists_pow (h : S.Good p) {L : ℝ} (hL : 0 ≤ L) :
    ∃ j, 1 ≤ j ∧ exp L ≤ (p : ℝ) ^ j ∧ (p : ℝ) ^ j ≤ exp L * p := by
  obtain ⟨j, le, lt⟩ := exists_nat_pow_near (one_le_exp hL) (S.one_lt h)
  exact ⟨j + 1, by omega, lt.le, by rw [pow_succ]; gcongr⟩

open Classical in
def below (n : ℝ) (f : ℝ → ℝ) : Finset ℕ := {p ∈ Iic ⌊exp n⌋₊ | S.Good p ∧ S.b p < f p}

variable {S} {n n' : ℝ} {f f' : ℝ → ℝ}

theorem mem_below : p ∈ S.below n f ↔ p ≤ exp n ∧ S.Good p ∧ S.b p < f p := by
  simp [below, Nat.le_floor_iff (exp_pos n).le]

theorem le_of_notMem (h : p ∉ S.below n f) (good : S.Good p) (le : p ≤ exp n) : f p ≤ S.b p :=
  not_lt.1 fun lt => h (mem_below.2 ⟨le, good, lt⟩)

theorem card_below_mono (le : n ≤ n') (h : ∀ x, 1 < x → x ≤ exp n → f x ≤ f' x) :
    (#(S.below n f) : ℝ) ≤ #(S.below n' f') := by
  refine Nat.cast_le.2 (card_le_card fun p hp => ?_)
  obtain ⟨small, good, lt⟩ := mem_below.1 hp
  exact mem_below.2 ⟨small.trans (exp_le_exp.2 le), good, lt.trans_le (h _ (S.one_lt good) small)⟩

variable (S)

def Mostly (n ϑ : ℝ) : Prop := #(S.below n (· ^ (S.θ - ϑ))) ≤ exp (n / 4)

def Nearly : Prop := ∀ ϑ > 0, ∃ᶠ n in atTop, S.Mostly n ϑ

end Spectrum

end FontaineMazurTheory.Traces.Deficiency
