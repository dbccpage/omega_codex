import Mathlib.RingTheory.AdicCompletion.Basic

namespace ChangeOfWeight.TateRestrictedSeries

variable {A : Type*} [CommRing A] (I : Ideal A) {J : Type*}

def IsNull (g : J → A) : Prop := ∀ k : ℕ, {j | g j ∉ I ^ k}.Finite

def IsLimSum (g : J → A) (L : A) : Prop :=
  ∀ k : ℕ, ∃ S : Finset J, (∀ j ∉ S, g j ∈ I ^ k) ∧ (∑ j ∈ S, g j) - L ∈ I ^ k

theorem smul_top_pow (k : ℕ) : (I ^ k • ⊤ : Submodule A A) = I ^ k := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top]

theorem eq_zero_of_forall_mem [IsHausdorff I A] {x : A} (h : ∀ k : ℕ, x ∈ I ^ k) : x = 0 := by
  apply IsHausdorff.haus (I := I) inferInstance x
  intro n
  rw [SModEq.sub_mem, sub_zero, smul_top_pow]
  exact h n

theorem eq_of_forall_sub_mem [IsHausdorff I A] {x y : A} (h : ∀ k : ℕ, x - y ∈ I ^ k) : x = y :=
  sub_eq_zero.mp (eq_zero_of_forall_mem I h)

variable {I}

theorem sum_sub_sum_mem_of_subset {g : J → A} {k : ℕ} {S U : Finset J} (hSU : S ⊆ U)
    (hS : ∀ j ∉ S, g j ∈ I ^ k) : (∑ j ∈ U, g j) - ∑ j ∈ S, g j ∈ I ^ k := by
  classical
  rw [← Finset.sum_sdiff hSU, add_sub_cancel_right]
  refine Submodule.sum_mem _ fun j hj => hS j ?_
  exact (Finset.mem_sdiff.mp hj).2

theorem sum_sub_sum_mem {g : J → A} {k : ℕ} {S U : Finset J}
    (hS : ∀ j ∉ S, g j ∈ I ^ k) (hU : ∀ j ∉ U, g j ∈ I ^ k) :
    (∑ j ∈ S, g j) - ∑ j ∈ U, g j ∈ I ^ k := by
  classical
  have h1 := sum_sub_sum_mem_of_subset (Finset.subset_union_left (s₂ := U)) hS
  have h2 := sum_sub_sum_mem_of_subset (Finset.subset_union_right (s₁ := S)) hU
  have := (I ^ k).sub_mem h2 h1
  rwa [sub_sub_sub_cancel_left] at this

theorem IsLimSum.sub_mem {g : J → A} {L : A} (h : IsLimSum I g L) {k : ℕ} {S : Finset J}
    (hS : ∀ j ∉ S, g j ∈ I ^ k) : (∑ j ∈ S, g j) - L ∈ I ^ k := by
  obtain ⟨T, hT, hTL⟩ := h k
  have := (I ^ k).add_mem (sum_sub_sum_mem hS hT) hTL
  rwa [sub_add_sub_cancel] at this

theorem IsLimSum.unique [IsHausdorff I A] {g : J → A} {L L' : A} (h : IsLimSum I g L)
    (h' : IsLimSum I g L') : L = L' := by
  apply eq_of_forall_sub_mem I
  intro k
  obtain ⟨T, hT, hTL⟩ := h k
  have := (I ^ k).sub_mem (h'.sub_mem hT) hTL
  rwa [sub_sub_sub_cancel_left] at this

theorem IsNull.exists_limSum [IsPrecomplete I A] {g : J → A} (hg : IsNull I g) :
    ∃ L, IsLimSum I g L := by
  let T : ℕ → Finset J := fun n => (hg n).toFinset
  have hT : ∀ n j, j ∉ T n → g j ∈ I ^ n := fun n j hj => by
    simpa [T] using hj
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) inferInstance
    (f := fun n => ∑ j ∈ T n, g j) (fun {m n} hmn => by
      rw [SModEq.sub_mem, smul_top_pow]
      exact sum_sub_sum_mem (hT m) fun j hj => Ideal.pow_le_pow_right hmn (hT n j hj))
  refine ⟨L, fun k => ⟨T k, hT k, ?_⟩⟩
  have := hL k
  rwa [SModEq.sub_mem, smul_top_pow] at this

end ChangeOfWeight.TateRestrictedSeries
