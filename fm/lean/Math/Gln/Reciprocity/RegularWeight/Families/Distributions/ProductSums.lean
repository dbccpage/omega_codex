import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.AdicSum
section

namespace PhiModuleTheory.D.ProductIndexAdicSums
open ChangeOfWeight.TateRestrictedSeries

variable {R : Type*} [CommRing R] {I : Ideal R}

theorem lim_congr {X : Type*} {g g' : X → R} {L L' : R} (h : IsLimSum I g L) (hg : ∀ x, g x = g' x)
    (hL : L = L') : IsLimSum I g' L' := by
  have e : g = g' := funext hg
  subst e; subst hL; exact h

theorem null_comp {X Y : Type*} {g : X → R} (hg : IsNull I g) {f : Y → X} (hf : Function.Injective f) :
    IsNull I (fun y => g (f y)) :=
  fun k => (hg k).preimage (fun _ _ _ _ h => hf h)

theorem null_sub {X : Type*} {g h : X → R} (hg : IsNull I g) (hh : IsNull I h) :
    IsNull I (fun j => g j - h j) := by
  have := hg.add (hh.mul_left (-1))
  convert this using 1
  ext j; simp [sub_eq_add_neg]

theorem lim_mem {X : Type*} {g : X → R} {L : R} {k : ℕ} (h : IsLimSum I g L) (hg : ∀ x, g x ∈ I ^ k) :
    L ∈ I ^ k := by
  have := h.sub_mem (S := ∅) (k := k) fun x _ => hg x
  simpa using this

theorem lim_fintype {X : Type*} [Fintype X] (g : X → R) : IsLimSum I g (∑ x, g x) :=
  isLimSum_of_support Finset.univ (by simp)

variable {X Y : Type*}

theorem null_swap {g : X × Y → R} (hg : IsNull I g) : IsNull I (fun p : Y × X => g p.swap) :=
  null_comp hg Prod.swap_injective

theorem lim_swap {g : X × Y → R} {L : R} (h : IsLimSum I g L) :
    IsLimSum I (fun p : Y × X => g p.swap) L := by
  intro k
  obtain ⟨S, hS, hSL⟩ := h k
  refine ⟨S.map (Equiv.prodComm X Y).toEmbedding, fun p hp => hS _ fun h' => hp ?_, ?_⟩
  · exact Finset.mem_map_equiv.mpr (by simpa using h')
  · simpa [Finset.sum_map] using hSL

theorem lim_rows {g : X × Y → R} {L : R} {r : X → R} (hg : IsNull I g) (hL : IsLimSum I g L)
    (hr : ∀ x, IsLimSum I (fun y => g (x, y)) (r x)) : IsLimSum I r L := by
  classical
  intro k
  set F := (hg k).toFinset with hF
  have hmem : ∀ p, g p ∉ I ^ k → p ∈ F := fun p hp => by simpa [F] using hp
  refine ⟨F.image Prod.fst, fun x hx => ?_, ?_⟩
  · refine lim_mem (hr x) fun y => ?_
    by_contra hn
    exact hx (Finset.mem_image.mpr ⟨(x, y), hmem _ hn, rfl⟩)
  · have hS : ∀ p ∉ F.image Prod.fst ×ˢ F.image Prod.snd, g p ∈ I ^ k := fun p hp => by
      by_contra hn
      exact hp (Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ (hmem _ hn), Finset.mem_image_of_mem _ (hmem _ hn)⟩)
    have h1 := hL.sub_mem hS
    have h2 : ∀ x ∈ F.image Prod.fst, r x - ∑ y ∈ F.image Prod.snd, g (x, y) ∈ I ^ k := fun x _ => by
      have := (hr x).sub_mem (S := F.image Prod.snd) (k := k)
        (fun y hy => hS (x, y) fun h => hy (Finset.mem_product.mp h).2)
      rw [← neg_sub]; exact neg_mem this
    have h3 := Submodule.sum_mem (I ^ k) h2
    have h4 : ∑ p ∈ F.image Prod.fst ×ˢ F.image Prod.snd, g p =
        ∑ x ∈ F.image Prod.fst, ∑ y ∈ F.image Prod.snd, g (x, y) := Finset.sum_product _ _ _
    rw [Finset.sum_sub_distrib, ← h4] at h3
    have := (I ^ k).add_mem h3 h1
    rwa [sub_add_sub_cancel] at this

theorem null_of_deg {ι : Type*} (deg : ι → ℕ) (hfin : ∀ n, {i | deg i ≤ n}.Finite) (g : ι → R) (d : ℕ)
    (hg : ∀ i, g i ∈ I ^ (deg i - d)) : IsNull I g := fun k =>
  (hfin (k + d)).subset fun i hi => by
    by_contra h
    simp only [Set.mem_ofPred_eq, not_le] at h
    exact hi (Ideal.pow_le_pow_right (by omega) (hg i))

theorem null_of_deg2 (dx : X → ℕ) (dy : Y → ℕ) (hx : ∀ n, {i | dx i ≤ n}.Finite)
    (hy : ∀ n, {i | dy i ≤ n}.Finite) (g : X × Y → R) (d : ℕ)
    (h1 : ∀ x y, g (x, y) ∈ I ^ (dx x - d)) (h2 : ∀ x y, g (x, y) ∈ I ^ (dy y - d)) : IsNull I g :=
  fun k => ((hx (k + d)).prod (hy (k + d))).subset fun p hp => by
    obtain ⟨x, y⟩ := p
    simp only [Set.mem_prod, Set.mem_ofPred_eq]
    by_contra h
    rw [not_and_or, not_le, not_le] at h
    rcases h with h | h
    · exact hp (Ideal.pow_le_pow_right (by omega) (h1 x y))
    · exact hp (Ideal.pow_le_pow_right (by omega) (h2 x y))

end PhiModuleTheory.D.ProductIndexAdicSums
end
section

namespace PhiModuleTheory.O.RestrictionSubExactSequence
open ChangeOfWeight.TateRestrictedSeries

section
variable {B : Type} [CommRing B] (I : Ideal B) {J : Type} (Q : J → Prop)

theorem limSum_sub_of_supp {g : J → B} (hg : ∀ j, ¬ Q j → g j = 0) {L : B}
    (h : IsLimSum I g L) : IsLimSum I (fun l : {j // Q j} => g l.1) L := by
  classical
  intro k
  obtain ⟨S, hS, hSL⟩ := h k
  refine ⟨S.subtype Q, fun l hl => hS l.1 (fun h' => hl (by simpa using h')), ?_⟩
  have e : (∑ l ∈ S.subtype Q, g l.1) = ∑ j ∈ S, g j := by
    rw [show (∑ l ∈ S.subtype Q, g l.1) = ∑ j ∈ (S.subtype Q).map (Function.Embedding.subtype Q), g j from
      by rw [Finset.sum_map]; rfl, Finset.subtype_map]
    exact Finset.sum_filter_of_ne fun j _ hj => by
      by_contra hq
      exact hj (hg j hq)
  rw [e]
  exact hSL

theorem limSum_of_sub_supp {g : J → B} (hg : ∀ j, ¬ Q j → g j = 0) {L : B}
    (h : IsLimSum I (fun l : {j // Q j} => g l.1) L) : IsLimSum I g L := by
  classical
  intro k
  obtain ⟨S, hS, hSL⟩ := h k
  refine ⟨S.map (Function.Embedding.subtype Q), fun j hj => ?_, ?_⟩
  · by_cases hq : Q j
    · exact hS ⟨j, hq⟩ fun h' => hj (Finset.mem_map.2 ⟨⟨j, hq⟩, h', rfl⟩)
    · rw [hg j hq]; exact zero_mem _
  · rw [Finset.sum_map]
    exact hSL

theorem nsum_eq_nsum_subtype_of_support [IsHausdorff I B] {g : J → B} (hg : ∀ j, ¬ Q j → g j = 0) :
    adicSum₂ I g = adicSum₂ I (fun l : {j // Q j} => g l.1) := by
  classical
  unfold adicSum₂
  by_cases h : ∃ L, IsLimSum I g L
  · have h' : ∃ L, IsLimSum I (fun l : {j // Q j} => g l.1) L :=
      ⟨h.choose, limSum_sub_of_supp I Q hg h.choose_spec⟩
    rw [dif_pos h, dif_pos h']
    exact IsLimSum.unique (limSum_sub_of_supp I Q hg h.choose_spec) h'.choose_spec
  · have h' : ¬ ∃ L, IsLimSum I (fun l : {j // Q j} => g l.1) L :=
      fun ⟨L, hL⟩ => h ⟨L, limSum_of_sub_supp I Q hg hL⟩
    rw [dif_neg h, dif_neg h']

theorem nsum_eq_zero_of_forall_eq_zero [IsAdicComplete I B] {g : J → B} (hg : ∀ j, g j = 0) : adicSum₂ I g = 0 := by
  rw [nsum_eq_sum_of_support_subset (I := I) ∅ fun j _ => hg j]
  simp

end
end PhiModuleTheory.O.RestrictionSubExactSequence
end
section

namespace PhiModuleTheory.O.CoordinateReindexEquiv
open ChangeOfWeight.TateRestrictedSeries

section
variable {B : Type} [CommRing B] (I : Ideal B) {J J' : Type}

theorem limSum_equiv (e : J ≃ J') {g : J' → B} {L : B} (h : IsLimSum I g L) :
    IsLimSum I (fun j => g (e j)) L := by
  classical
  intro k
  obtain ⟨S, hS, hSL⟩ := h k
  refine ⟨S.map e.symm.toEmbedding, fun j hj => hS (e j) fun h' => hj ?_, ?_⟩
  · exact Finset.mem_map.2 ⟨e j, h', by simp⟩
  · rw [Finset.sum_map]
    simpa using hSL

theorem limSum_equiv_iff (e : J ≃ J') {g : J' → B} {L : B} :
    IsLimSum I (fun j => g (e j)) L ↔ IsLimSum I g L := by
  refine ⟨fun h => ?_, limSum_equiv I e⟩
  have := limSum_equiv I e.symm h
  simpa using this

theorem adicSum_equiv₂ [IsHausdorff I B] (e : J ≃ J') (g : J' → B) :
    adicSum₂ I (fun j => g (e j)) = adicSum₂ I g := by
  classical
  unfold adicSum₂
  by_cases h : ∃ L, IsLimSum I g L
  · have h' : ∃ L, IsLimSum I (fun j => g (e j)) L := ⟨h.choose, limSum_equiv I e h.choose_spec⟩
    rw [dif_pos h, dif_pos h']
    exact IsLimSum.unique h'.choose_spec (limSum_equiv I e h.choose_spec)
  · have h' : ¬ ∃ L, IsLimSum I (fun j => g (e j)) L :=
      fun ⟨L, hL⟩ => h ⟨L, (limSum_equiv_iff I e).1 hL⟩
    rw [dif_neg h, dif_neg h']

end
end PhiModuleTheory.O.CoordinateReindexEquiv
end
