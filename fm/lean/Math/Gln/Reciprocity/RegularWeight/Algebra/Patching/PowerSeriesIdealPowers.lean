import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.Ideal.Operations

open MvPowerSeries

noncomputable section
namespace NormFunctor.FiB
variable {σ R : Type} [CommRing R]

def vanishingOrderIdeal (σ R : Type) [CommRing R] (k : ℕ) : Ideal (MvPowerSeries σ R) where
  carrier := {f | ∀ m : σ →₀ ℕ, m.degree < k → coeff m f = 0}
  add_mem' := fun ha hb m hm => by rw [map_add, ha m hm, hb m hm, add_zero]
  zero_mem' := fun m _ => by simp
  smul_mem' := fun c f hf m hm => by
    classical
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have h1 : p.1 + p.2 = m := Finset.mem_antidiagonal.1 hp
    have h2 : p.2.degree < k := by
      have := congrArg Finsupp.degree h1
      rw [map_add] at this
      omega
    rw [hf _ h2, mul_zero]

theorem mem_vanishingOrderIdeal {k : ℕ} {f : MvPowerSeries σ R} :
    f ∈ vanishingOrderIdeal σ R k ↔ ∀ m : σ →₀ ℕ, m.degree < k → coeff m f = 0 := Iff.rfl

theorem van_mul {a c : ℕ} {f g : MvPowerSeries σ R} (hf : f ∈ vanishingOrderIdeal σ R a) (hg : g ∈ vanishingOrderIdeal σ R c) :
    f * g ∈ vanishingOrderIdeal σ R (a + c) := fun m hm => by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have h1 : p.1 + p.2 = m := Finset.mem_antidiagonal.1 hp
  have h3 := congrArg Finsupp.degree h1
  rw [map_add] at h3
  by_cases h : p.1.degree < a
  · rw [hf _ h, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem deg_lt_one {m : σ →₀ ℕ} (h : m.degree < 1) : m = 0 :=
  (Finsupp.degree_eq_zero_iff m).1 (by omega)

theorem span_le_van : Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) ≤ vanishingOrderIdeal σ R 1 := by
  classical
  refine Ideal.span_le.2 ?_
  rintro _ ⟨i, rfl⟩ m hm
  rw [deg_lt_one hm]
  simp

theorem pow_le_van (k : ℕ) : Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) ^ k ≤ vanishingOrderIdeal σ R k := by
  induction k with
  | zero => exact fun f _ m hm => absurd hm (Nat.not_lt_zero _)
  | succ k ih =>
    rw [pow_succ]
    exact Ideal.mul_le.2 fun f hf g hg => van_mul (ih hf) (span_le_van hg)

theorem van_le [Fintype σ] (k : ℕ) :
    vanishingOrderIdeal σ R k ≤ Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) ^ k := by
  classical
  induction k with
  | zero => simp [Ideal.one_eq_top]
  | succ k ih =>
    intro f hf
    have hex : ∀ m : σ →₀ ℕ, m ≠ 0 → ∃ i, m i ≠ 0 := fun m hm => by
      by_contra h
      exact hm (Finsupp.ext fun i => by simpa using not_not.1 ((not_exists.1 h) i))
    let ch : (σ →₀ ℕ) → Option σ := fun m => if h : m ≠ 0 then some (hex m h).choose else none
    let g : σ → MvPowerSeries σ R := fun i n =>
      if ch (n + Finsupp.single i 1) = some i then coeff (n + Finsupp.single i 1) f else 0
    have hg : ∀ i, g i ∈ vanishingOrderIdeal σ R k := fun i n hn => by
      show (if _ then _ else _) = _
      rw [hf _ (by rw [map_add]; simp; omega)]
      simp
    have hf' : f = ∑ i, X i * g i := by
      ext m
      rw [map_sum]
      have term : ∀ i, coeff m (X i * g i) =
          if Finsupp.single i 1 ≤ m ∧ ch m = some i then coeff m f else 0 := fun i => by
        rw [X_def, coeff_monomial_mul]
        by_cases h1 : Finsupp.single i 1 ≤ m
        · have h2 : coeff (m - Finsupp.single i 1) (g i) =
              if ch m = some i then coeff m f else 0 := by
            show (if ch (m - Finsupp.single i 1 + Finsupp.single i 1) = some i then
              coeff (m - Finsupp.single i 1 + Finsupp.single i 1) f else 0) = _
            rw [tsub_add_cancel_of_le h1]
          simp [h1, h2]
        · simp [h1]
      simp_rw [term]
      by_cases h0 : m = 0
      · subst h0
        rw [hf 0 (by simp)]
        simp
      · have h3 : ch m = some (hex m h0).choose := dif_pos h0
        have h4 := (hex m h0).choose_spec
        rw [Finset.sum_eq_single (hex m h0).choose]
        · rw [if_pos ⟨Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h4), h3⟩]
        · intro i _ hi
          rw [if_neg]
          rintro ⟨-, h5⟩
          rw [h3] at h5
          exact hi (Option.some.inj h5).symm
        · simp
    rw [hf', pow_succ]
    exact Submodule.sum_mem _ fun i _ => by
      rw [mul_comm (X i)]
      exact Ideal.mul_mem_mul (ih (hg i)) (Ideal.subset_span ⟨i, rfl⟩)

def truncationIdeal (a : R) (σ : Type) (k : ℕ) : Ideal (MvPowerSeries σ R) :=
  Ideal.span {C a} ⊔ Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) ^ k

theorem mem_truncationIdeal [Fintype σ] {a : R} {k : ℕ} {f : MvPowerSeries σ R} :
    f ∈ truncationIdeal a σ k ↔ ∀ m : σ →₀ ℕ, m.degree < k → a ∣ coeff m f := by
  classical
  constructor
  · intro hf m hm
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hf
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    rw [map_add, pow_le_van k hy m hm, add_zero, mul_comm, coeff_C_mul]
    exact dvd_mul_right _ _
  · intro hf
    choose! c hc using hf
    let P : MvPowerSeries σ R := fun m => c m
    have h1 : f - C a * P ∈ vanishingOrderIdeal σ R k := fun m hm => by
      rw [map_sub, coeff_C_mul, hc m hm]
      exact sub_eq_zero.2 rfl
    have h2 : f = C a * P + (f - C a * P) := by ring
    rw [h2]
    exact Submodule.add_mem_sup (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)) (van_le k h1)

theorem mem_span_X_of_constantCoeff_eq_zero [Fintype σ] {g : MvPowerSeries σ R} (h : constantCoeff g = 0) :
    g ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) := by
  classical
  have : g ∈ vanishingOrderIdeal σ R 1 := fun m hm => by rw [deg_lt_one hm]; simpa using h
  simpa using van_le 1 this

end NormFunctor.FiB
end
