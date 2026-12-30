import Mathlib

noncomputable section
namespace RamanujanBound.Bundles
open RingTheory.Sequence Ideal
variable {A R ι κ : Type} [CommRing A] [CommRing R] [Fintype ι] [Fintype κ] {I J K : Ideal R} {s : R}

theorem isWeaklyRegular_concat {l : List R} : IsWeaklyRegular R (l ++ [s]) ↔ IsWeaklyRegular R l ∧ ∀ a, s * a ∈ ofList l → a ∈ ofList l := by
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff, isSMulRegular_quotient_iff_mem_of_smul_mem]
  simp only [smul_eq_mul, mul_top]

structure BasisMod (J K : Ideal R) (v : ι → R) : Prop where
  span : span (.range v) = K
  indep (c : ι → R) : ∑ i, c i * v i = 0 → ∀ i, c i ∈ J

namespace BasisMod
variable {v : ι → R} {w : κ → R} {n : ℕ}

theorem mem_iff (h : BasisMod J K v) {c : ι → R} : ∑ i, c i * v i ∈ J * K ↔ ∀ i, c i ∈ J := by
  obtain ⟨rfl, h⟩ := h
  refine ⟨fun m i => ?_, fun m => sum_mem _ fun i _ => mul_mem_mul (m i) (subset_span ⟨i, rfl⟩)⟩
  obtain ⟨b, hb, e⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum J v _).1 m
  exact (J.sub_mem_iff_left (hb i)).1 (h (c - b) (by simp [sub_mul, ← e, Finsupp.sum_fintype]) i)

theorem cancel (h : BasisMod I K v) (hI : ∀ a, s * a ∈ I → a ∈ I) (hK : ∀ a, s * a ∈ K → a ∈ K) (a : R) (m : s * a ∈ I * K) : a ∈ I * K := by
  obtain ⟨c, rfl⟩ := mem_span_range_iff_exists_fun.1 (h.span.ge (hK a (mul_le_inf m).2))
  simp only [Finset.mul_sum, ← mul_assoc, h.mem_iff] at m ⊢
  exact fun i => hI _ (m i)

theorem step (hv : BasisMod I (I ^ (n + 1)) v) (hw : BasisMod J (J ^ n) w) (e : J = I ⊔ .span {s})
    (r : ∀ a, s * a ∈ I ^ (n + 1) → a ∈ I ^ (n + 1)) : BasisMod J (J ^ (n + 1)) (Sum.elim v fun j => s * w j) := by
  have l : I ≤ J := e ▸ le_sup_left
  constructor
  · have (n : ℕ) : J ^ (n + 1) = I ^ (n + 1) ⊔ .span {s} * J ^ n := by
      induction n with
      | zero => simpa
      | succ n ih =>
        have a : I ^ (n + 1) * J = I ^ (n + 2) ⊔ .span {s} * I ^ (n + 1) := by rw [e, Ideal.mul_sup, ← pow_succ, mul_comm]
        conv_lhs => rw [pow_succ, ih, Ideal.sup_mul, a, mul_assoc, ← pow_succ, sup_assoc, ← Ideal.mul_sup, sup_eq_right.2 (pow_right_mono l _)]
    rw [this, Set.Sum.elim_range, span_union, hv.span, ← hw.span, span_mul_span, Set.singleton_mul, ← Set.range_comp]; rfl
  · intro c z
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_left_comm _ s, ← Finset.mul_sum] at z
    have m := r _ (eq_neg_of_add_eq_zero_right z ▸ neg_mem (hv.span.le (mem_span_range_iff_exists_fun.2 ⟨_, rfl⟩)))
    obtain ⟨b, hb⟩ := mem_span_range_iff_exists_fun.1 (hv.span.ge m)
    rintro (i | j)
    · refine (J.add_mem_iff_left (J.mul_mem_right (b i) (e.ge (mem_sup_right (mem_span_singleton_self s))))).1 (l (hv.indep (fun i => c (.inl i) + s * b i) ?_ i))
      simpa only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hb] using z
    · exact hw.mem_iff.1 (pow_succ' J n ▸ pow_right_mono l _ m) j

end BasisMod

theorem exists_basisMod (f : A →+* R) {J : Ideal A} {l : List A} (m : ∀ a ∈ l, a ∈ J) (h : IsWeaklyRegular R (l.map f)) (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (v : ι → A), Fintype.card ι = l.length.multichoose n ∧ (∀ i, v i ∈ J ^ n) ∧
      BasisMod (ofList (l.map f)) (ofList (l.map f) ^ n) (f ∘ v) := by
  have one (I : Ideal R) : BasisMod I (I ^ 0) (f ∘ fun _ : Unit => 1) := ⟨by simp [Function.comp_def], by simp +contextual⟩
  induction l using List.reverseRec generalizing n with
  | nil =>
    cases n
    · exact ⟨_, _, _, by simp, by simp, one _⟩
    · exact ⟨Empty, inferInstance, 0, by simp, by simp, by simp [Set.range_eq_empty], by simp⟩
  | append_singleton l s ih =>
    rw [List.map_append, List.map_singleton, isWeaklyRegular_concat] at h
    choose ι _ v c hv b using ih (by grind) h.1
    have r (n : ℕ) : ∀ a, f s * a ∈ ofList (l.map f) ^ n → a ∈ ofList (l.map f) ^ n := by
      induction n with
      | zero => simp
      | succ n r => rw [pow_succ']; exact (b n).cancel h.2 r
    induction n with
    | zero => exact ⟨_, _, _, by simp, by simp, one _⟩
    | succ n ih =>
      obtain ⟨κ, _, w, c', hw, b'⟩ := ih
      refine ⟨ι (n + 1) ⊕ κ, inferInstance, Sum.elim (v _) fun j => s * w j, by simp [c, c', Nat.multichoose_succ_succ],
        Sum.forall.2 ⟨hv _, fun j => pow_succ' J n ▸ mul_mem_mul (m s (by simp)) (hw j)⟩, ?_⟩
      convert (b _).step b' (by simp) (r _) using 1
      ext (_ | _) <;> simp

end RamanujanBound.Bundles
