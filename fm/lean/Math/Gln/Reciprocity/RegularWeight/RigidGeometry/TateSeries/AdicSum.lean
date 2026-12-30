import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.NullFamilies

namespace ChangeOfWeight.TateRestrictedSeries

variable {A : Type*} [CommRing A] (I : Ideal A) {J : Type*}

open Classical in
noncomputable def adicSum₂ (g : J → A) : A :=
  if h : ∃ L, IsLimSum I g L then h.choose else 0

variable {I}

theorem isLimSum_nsum [IsPrecomplete I A] {g : J → A} (hg : IsNull I g) : IsLimSum I g (adicSum₂ I g) := by
  have h := hg.exists_limSum
  rw [adicSum₂, dif_pos h]
  exact h.choose_spec

theorem nsum_eq_of_isNull_of_isLimSum [IsAdicComplete I A] {g : J → A} {L : A} (hg : IsNull I g) (h : IsLimSum I g L) :
    adicSum₂ I g = L :=
  (isLimSum_nsum hg).unique h

theorem IsNull.mono {c g : J → A} (hc : IsNull I c) (h : ∀ k j, c j ∈ I ^ k → g j ∈ I ^ k) :
    IsNull I g := fun k => (hc k).subset fun j hj hcj => hj (h k j hcj)

theorem IsNull.add {g h : J → A} (hg : IsNull I g) (hh : IsNull I h) : IsNull I (g + h) :=
  fun k => ((hg k).union (hh k)).subset fun j hj => by
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    exact hj ((I ^ k).add_mem hn.1 hn.2)

theorem IsNull.mul_left {g : J → A} (hg : IsNull I g) (r : A) : IsNull I (fun j => r * g j) :=
  hg.mono fun _ _ h => Ideal.mul_mem_left _ _ h

theorem IsLimSum.add {g h : J → A} {L M : A} (hg : IsLimSum I g L) (hh : IsLimSum I h M) :
    IsLimSum I (g + h) (L + M) := by
  classical
  intro k
  obtain ⟨S, hS, -⟩ := hg k
  obtain ⟨T, hT, -⟩ := hh k
  have hS' : ∀ j ∉ S ∪ T, g j ∈ I ^ k := fun j hj => hS j fun h => hj (Finset.mem_union_left _ h)
  have hT' : ∀ j ∉ S ∪ T, h j ∈ I ^ k := fun j hj => hT j fun h => hj (Finset.mem_union_right _ h)
  refine ⟨S ∪ T, fun j hj => (I ^ k).add_mem (hS' j hj) (hT' j hj), ?_⟩
  have := (I ^ k).add_mem (hg.sub_mem hS') (hh.sub_mem hT')
  convert this using 1
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  ring

theorem IsLimSum.mul_left {g : J → A} {L : A} (hg : IsLimSum I g L) (r : A) :
    IsLimSum I (fun j => r * g j) (r * L) := by
  intro k
  obtain ⟨S, hS, hSL⟩ := hg k
  refine ⟨S, fun j hj => Ideal.mul_mem_left _ _ (hS j hj), ?_⟩
  rw [← Finset.mul_sum, ← mul_sub]
  exact Ideal.mul_mem_left _ _ hSL

theorem isLimSum_of_support {g : J → A} (S : Finset J) (hS : ∀ j ∉ S, g j = 0) :
    IsLimSum I g (∑ j ∈ S, g j) := fun k =>
  ⟨S, fun j hj => by rw [hS j hj]; exact zero_mem _, by rw [sub_self]; exact zero_mem _⟩

theorem IsNull.of_support {g : J → A} (S : Finset J) (hS : ∀ j ∉ S, g j = 0) : IsNull I g :=
  fun _ => S.finite_toSet.subset fun j hj => by
    by_contra hn
    exact hj (by rw [hS j hn]; exact zero_mem _)

variable [IsAdicComplete I A]

theorem nsum_add_of_isNull {g h : J → A} (hg : IsNull I g) (hh : IsNull I h) :
    adicSum₂ I (g + h) = adicSum₂ I g + adicSum₂ I h :=
  nsum_eq_of_isNull_of_isLimSum (hg.add hh) ((isLimSum_nsum hg).add (isLimSum_nsum hh))

theorem nsum_mul_left_of_isNull {g : J → A} (hg : IsNull I g) (r : A) :
    adicSum₂ I (fun j => r * g j) = r * adicSum₂ I g :=
  nsum_eq_of_isNull_of_isLimSum (hg.mul_left r) ((isLimSum_nsum hg).mul_left r)

theorem nsum_eq_sum_of_support_subset {g : J → A} (S : Finset J) (hS : ∀ j ∉ S, g j = 0) :
    adicSum₂ I g = ∑ j ∈ S, g j :=
  nsum_eq_of_isNull_of_isLimSum (IsNull.of_support S hS) (isLimSum_of_support S hS)

theorem nsum_mem_pow {g : J → A} (hg : IsNull I g) {k : ℕ} (h : ∀ j, g j ∈ I ^ k) : adicSum₂ I g ∈ I ^ k := by
  have := (isLimSum_nsum hg).sub_mem (S := ∅) (k := k) fun j _ => h j
  simpa using this

theorem nsum_sub_nsum_mem_pow {g h : J → A} (hg : IsNull I g) (hh : IsNull I h) {k : ℕ}
    (hgh : ∀ j, g j - h j ∈ I ^ k) : adicSum₂ I g - adicSum₂ I h ∈ I ^ k := by
  have hn : IsNull I (fun j => g j - h j) := by
    have := hg.add (hh.mul_left (-1))
    convert this using 1
    ext j; simp [sub_eq_add_neg]
  have e : g = (fun j => g j - h j) + h := by ext j; simp
  rw [e, nsum_add_of_isNull hn hh, add_sub_cancel_right]
  exact nsum_mem_pow hn hgh

end ChangeOfWeight.TateRestrictedSeries
