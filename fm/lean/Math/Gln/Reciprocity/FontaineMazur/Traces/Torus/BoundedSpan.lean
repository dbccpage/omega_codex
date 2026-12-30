import Mathlib

open Finset

namespace FontaineMazurTheory.Traces

variable {κ κ' M : Type*} [Fintype κ] [Fintype κ'] [AddCommGroup M] {μ : κ → M} {ν : κ' → M}
  {B L : ℝ} {a b : M}

def boundedSpan (μ : κ → M) (B : ℝ) : Set M :=
  {a | ∃ c : κ → ℤ, a = ∑ i, c i • μ i ∧ ∀ i, |(c i : ℝ)| ≤ B}

def IndependentUpTo (μ : κ → M) (B : ℝ) : Prop :=
  ∀ c : κ → ℤ, (∀ i, |(c i : ℝ)| ≤ B) → ∑ i, c i • μ i = 0 → c = 0

theorem independentUpTo (h : LinearIndependent ℤ μ) (B : ℝ) : IndependentUpTo μ B :=
  fun c _ zero => funext (Fintype.linearIndependent_iff.1 h c zero)

theorem boundedSpan_mono (le : B ≤ L) : boundedSpan μ B ⊆ boundedSpan μ L :=
  fun _ ⟨c, e, hc⟩ => ⟨c, e, fun i => (hc i).trans le⟩

theorem zero_mem_boundedSpan (h : 0 ≤ B) : 0 ∈ boundedSpan μ B := ⟨0, by simp, by simp [h]⟩

theorem add_mem_boundedSpan (ha : a ∈ boundedSpan μ B) (hb : b ∈ boundedSpan μ L) :
    a + b ∈ boundedSpan μ (B + L) := by
  obtain ⟨⟨c, rfl, hc⟩, d, rfl, hd⟩ := ha, hb
  exact ⟨c + d, by simp [add_smul, sum_add_distrib], fun i => by
    simpa using (abs_add_le _ _).trans (add_le_add (hc i) (hd i))⟩

theorem zsmul_mem_boundedSpan {k : ℤ} (hk : |(k : ℝ)| ≤ B) (ha : a ∈ boundedSpan μ L) :
    k • a ∈ boundedSpan μ (B * L) := by
  obtain ⟨c, rfl, hc⟩ := ha
  exact ⟨fun i => k * c i, by simp [smul_sum, mul_smul], fun i => by
    simpa using mul_le_mul hk (hc i) (abs_nonneg _) ((abs_nonneg _).trans hk)⟩

theorem neg_mem_boundedSpan (ha : a ∈ boundedSpan μ B) : -a ∈ boundedSpan μ B := by
  simpa using zsmul_mem_boundedSpan (k := -1) (B := 1) (by simp) ha

theorem sum_mem_boundedSpan {α : Type*} {s : Finset α} {a : α → M} {B : α → ℝ}
    (h : ∀ i ∈ s, a i ∈ boundedSpan μ (B i)) : ∑ i ∈ s, a i ∈ boundedSpan μ (∑ i ∈ s, B i) := by
  induction s using Finset.cons_induction with
  | empty => exact zero_mem_boundedSpan le_rfl
  | cons i s _ ih =>
    rw [sum_cons, sum_cons]
    exact add_mem_boundedSpan (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem boundedSpan_subset (h : ∀ j, ν j ∈ boundedSpan μ L) :
    boundedSpan ν B ⊆ boundedSpan μ (Fintype.card κ' * (B * L)) := by
  rintro _ ⟨c, rfl, hc⟩
  simpa using sum_mem_boundedSpan (s := univ) fun j _ => zsmul_mem_boundedSpan (hc j) (h j)

theorem exists_finset_boundedSpan (μ : κ → M) (hB : 1 ≤ B) :
    ∃ P : Finset M, boundedSpan μ B ⊆ P ∧ #P ≤ (3 * B) ^ Fintype.card κ := by
  classical
  refine ⟨(Fintype.piFinset fun _ : κ => Icc (-(⌊B⌋₊ : ℤ)) ⌊B⌋₊).image fun c => ∑ i, c i • μ i, ?_, ?_⟩
  · rintro _ ⟨c, rfl, hc⟩
    refine mem_image.2 ⟨c, Fintype.mem_piFinset.2 fun i => mem_Icc.2 (abs_le.1 ?_), rfl⟩
    rw [Int.natCast_floor_eq_floor (by linarith), Int.le_floor]
    simpa using hc i
  · refine (Nat.cast_le.2 card_image_le).trans ?_
    rw [Fintype.card_piFinset, prod_const, card_univ,
      show #(Icc (-(⌊B⌋₊ : ℤ)) ⌊B⌋₊) = 2 * ⌊B⌋₊ + 1 by rw [Int.card_Icc]; omega]
    push_cast
    gcongr
    linarith [Nat.floor_le (zero_le_one.trans hB)]

theorem IndependentUpTo.sumElim {A : Type*} [CommRing A] {μ : κ → A} {a : A} (h : IndependentUpTo μ B)
    (ha : ∀ y ∈ boundedSpan μ B, a * y ∈ boundedSpan μ B → y = 0) :
    IndependentUpTo (Sum.elim μ fun i => μ i * a) B := by
  intro c hc zero
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← smul_mul_assoc, ← sum_mul] at zero
  have right : ∑ i, c (.inr i) • μ i = 0 := ha _ ⟨_, rfl, fun _ => hc _⟩ <| by
    rw [mul_comm, eq_neg_of_add_eq_zero_right zero]
    exact neg_mem_boundedSpan ⟨_, rfl, fun _ => hc _⟩
  rw [right, zero_mul, add_zero] at zero
  ext (i | i)
  · exact congrFun (h _ (fun _ => hc _) zero) i
  · exact congrFun (h _ (fun _ => hc _) right) i

end FontaineMazurTheory.Traces
