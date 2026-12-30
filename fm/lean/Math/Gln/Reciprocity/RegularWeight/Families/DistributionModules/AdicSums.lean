import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.AdicSum
section

namespace PhiModuleTheory.D.AdicLimitSum
open ChangeOfWeight.TateRestrictedSeries

variable {B : Type*} [CommRing B] {I : Ideal B} {J L : Type*}

theorem isNull_of_isLimSum {g : J → B} {s : B} (h : IsLimSum I g s) : IsNull I g := fun k => by
  obtain ⟨S, hS, -⟩ := h k
  exact S.finite_toSet.subset fun j hj => by
    by_contra hn
    exact hj (hS j hn)

theorem isLimSum_mul_right₂ {g : J → B} {s : B} (h : IsLimSum I g s) (r : B) :
    IsLimSum I (fun j => g j * r) (s * r) := by
  rw [show (fun j => g j * r) = fun j => r * g j from funext fun j => mul_comm _ _, mul_comm]
  exact h.mul_left r

theorem isLimSum_comp_equiv (e : L ≃ J) {g : J → B} {s : B} (h : IsLimSum I g s) :
    IsLimSum I (fun j' => g (e j')) s := by
  intro k
  obtain ⟨S, hS, hSL⟩ := h k
  refine ⟨S.map e.symm.toEmbedding, fun j' hj' => hS _ ?_, ?_⟩
  · intro hm
    apply hj'
    exact Finset.mem_map.mpr ⟨e j', hm, by simp⟩
  · rw [Finset.sum_map]
    simpa using hSL

theorem null_equiv (e : L ≃ J) {g : J → B} (h : IsNull I g) : IsNull I (fun j' => g (e j')) :=
  fun k => (h k).preimage e.injective.injOn

theorem isLimSum_row_sums [IsAdicComplete I B] {d : J × L → B} (hd : IsNull I d) {R : J → B}
    (hR : ∀ k, IsLimSum I (fun l => d (k, l)) (R k)) : IsLimSum I R (adicSum₂ I d) := by
  classical
  intro n
  set S := (hd n).toFinset with hSdef
  have hS : ∀ p, p ∉ S → d p ∈ I ^ n := fun p hp => by
    by_contra h
    exact hp ((hd n).mem_toFinset.mpr h)
  refine ⟨S.image Prod.fst, fun k hk => ?_, ?_⟩
  · have h0 := (hR k).sub_mem (S := ∅) (k := n) fun l _ =>
      hS _ fun hp => hk (Finset.mem_image.mpr ⟨_, hp, rfl⟩)
    rw [Finset.sum_empty, zero_sub] at h0
    exact (I ^ n).neg_mem_iff.mp h0
  · have hT : ∀ p ∉ S.image Prod.fst ×ˢ S.image Prod.snd, d p ∈ I ^ n := fun p hp =>
      hS p fun h => hp (Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ h, Finset.mem_image_of_mem _ h⟩)
    have h1 := (isLimSum_nsum hd).sub_mem hT
    have h2 : ∑ k ∈ S.image Prod.fst, R k - ∑ p ∈ S.image Prod.fst ×ˢ S.image Prod.snd, d p
        ∈ I ^ n := by
      rw [Finset.sum_product, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun k _ => ?_
      have := (hR k).sub_mem (S := S.image Prod.snd) (k := n) fun l hl =>
        hS _ fun h => hl (Finset.mem_image_of_mem Prod.snd h)
      rw [← neg_sub]
      exact (I ^ n).neg_mem this
    have := (I ^ n).add_mem h2 h1
    rwa [sub_add_sub_cancel] at this

theorem isLimSum_col_sums [IsAdicComplete I B] {d : J × L → B} (hd : IsNull I d) {C : L → B}
    (hC : ∀ l, IsLimSum I (fun k => d (k, l)) (C l)) : IsLimSum I C (adicSum₂ I d) := by
  have hd' : IsNull I (fun p : L × J => d (Equiv.prodComm L J p)) := null_equiv _ hd
  have := isLimSum_row_sums hd' hC
  rwa [nsum_eq_of_isNull_of_isLimSum hd' (isLimSum_comp_equiv (Equiv.prodComm L J) (isLimSum_nsum hd))] at this

theorem pow_map {B' : Type*} [CommRing B'] (f : B →+* B') (x : B) (k : ℕ) {b : B}
    (hb : b ∈ Ideal.span {x} ^ k) : f b ∈ Ideal.span {f x} ^ k := by
  have := Ideal.mem_map_of_mem f hb
  rwa [Ideal.map_pow, Ideal.map_span, Set.image_singleton] at this

theorem isLimSum_map₂ {B' : Type*} [CommRing B'] (f : B →+* B') {x : B} {g : J → B} {s : B}
    (h : IsLimSum (Ideal.span {x}) g s) : IsLimSum (Ideal.span {f x}) (fun j => f (g j)) (f s) := by
  intro k
  obtain ⟨S, hS, hSL⟩ := h k
  exact ⟨S, fun j hj => pow_map f x k (hS j hj), by
    rw [← map_sum, ← map_sub]
    exact pow_map f x k hSL⟩

theorem span_map {B' : Type*} [CommRing B'] (f : B →+* B') {x b : B} (n : ℕ)
    (h : b ∈ Ideal.span {x ^ n}) : f b ∈ Ideal.span {f x ^ n} := by
  rw [Ideal.mem_span_singleton] at h ⊢
  rw [← map_pow]
  exact map_dvd f h

end PhiModuleTheory.D.AdicLimitSum
end
section

namespace PhiModuleTheory.D.AdicSumInterchange
open ChangeOfWeight.TateRestrictedSeries

variable {B : Type} [CommRing B] {I : Ideal B} {X Y : Type}

theorem null_slice {β : Type} {g : Y × β → B} (hg : IsNull I g) (b : β) :
    IsNull I (fun y => g (y, b)) := fun k =>
  ((hg k).preimage (f := fun y => (y, b)) fun _ _ _ _ h => (Prod.ext_iff.mp h).1).subset fun _ hy => hy

theorem row_null {F : X → Y → B} (hF : IsNull I (fun q : X × Y => F q.1 q.2)) (x : X) :
    IsNull I (F x) := fun k =>
  ((hF k).preimage (f := fun y => (x, y)) fun _ _ _ _ h => (Prod.ext_iff.mp h).2).subset fun _ hy => hy

theorem null_swap {F : X → Y → B} (hF : IsNull I (fun q : X × Y => F q.1 q.2)) :
    IsNull I (fun q : Y × X => F q.2 q.1) := fun k =>
  ((hF k).preimage (f := Prod.swap) fun _ _ _ _ h => Prod.swap_injective h).subset fun _ hy => hy

theorem lim_swap {F : X → Y → B} {L : B} (hL : IsLimSum I (fun q : X × Y => F q.1 q.2) L) :
    IsLimSum I (fun q : Y × X => F q.2 q.1) L := by
  classical
  intro k
  obtain ⟨S, hS, hSL⟩ := hL k
  refine ⟨S.image Prod.swap, fun q hq => hS q.swap fun h =>
    hq (Finset.mem_image.mpr ⟨q.swap, h, Prod.swap_swap q⟩), ?_⟩
  rw [Finset.sum_image fun a _ b _ h => Prod.swap_injective h]
  exact hSL

theorem prod_null {T : X → B} {K : X → Y → B} (hT : IsNull I T) (hK : ∀ x, IsNull I (K x)) :
    IsNull I (fun q : X × Y => T q.1 * K q.1 q.2) := fun k => by
  have hfin : (⋃ x ∈ {x | T x ∉ I ^ k}, (fun y => (x, y)) '' {y | K x y ∉ I ^ k}).Finite :=
    (hT k).biUnion fun x _ => (hK x k).image _
  refine hfin.subset fun q hq => ?_
  simp only [Set.mem_ofPred_eq] at hq
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨q.1, fun h => hq (Ideal.mul_mem_right _ _ h), q.2, fun h => hq (Ideal.mul_mem_left _ _ h), rfl⟩

theorem lim_fin {β : Type} [Fintype β] {G : X → β → B} {L : β → B}
    (h : ∀ b, IsLimSum I (fun x => G x b) (L b)) :
    IsLimSum I (fun q : X × β => G q.1 q.2) (∑ b, L b) := by
  classical
  intro k
  choose S hS _ using fun b => h b k
  let U := Finset.univ.biUnion S
  have hU : ∀ b, ∀ x ∉ U, G x b ∈ I ^ k := fun b x hx =>
    hS b x fun hm => hx (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, hm⟩)
  refine ⟨U ×ˢ Finset.univ, fun q hq => hU q.2 q.1 fun hm =>
    hq (Finset.mem_product.mpr ⟨hm, Finset.mem_univ _⟩), ?_⟩
  rw [Finset.sum_product, Finset.sum_comm, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun b _ => (h b).sub_mem (hU b)

variable [IsAdicComplete I B]

theorem isNull_row_sums {F : X → Y → B} (hF : IsNull I (fun q : X × Y => F q.1 q.2)) :
    IsNull I (fun x => adicSum₂ I (F x)) := fun k =>
  ((hF k).image Prod.fst).subset fun x hx => by
    simp only [Set.mem_ofPred_eq] at hx
    by_contra hn
    apply hx
    apply nsum_mem_pow (row_null hF x)
    intro y
    by_contra hy
    exact hn ⟨(x, y), hy, rfl⟩

theorem isLimSum_row_adicSum {F : X → Y → B} (hF : IsNull I (fun q : X × Y => F q.1 q.2))
    {L : B} (hL : IsLimSum I (fun q : X × Y => F q.1 q.2) L) :
    IsLimSum I (fun x => adicSum₂ I (F x)) L := by
  classical
  intro k
  let S0 := (hF k).toFinset
  have hS0 : ∀ x y, F x y ∉ I ^ k → (x, y) ∈ S0 := fun x y h => by simpa [S0] using h
  refine ⟨S0.image Prod.fst, fun x hx => ?_, ?_⟩
  · apply nsum_mem_pow (row_null hF x)
    intro y
    by_contra hy
    exact hx (Finset.mem_image.mpr ⟨(x, y), hS0 x y hy, rfl⟩)
  · have hsub : ∀ x, (∑ y ∈ S0.image Prod.snd, F x y) - adicSum₂ I (F x) ∈ I ^ k := fun x =>
      (isLimSum_nsum (row_null hF x)).sub_mem fun y hy => by
        by_contra h
        exact hy (Finset.mem_image.mpr ⟨(x, y), hS0 x y h, rfl⟩)
    have hprod := hL.sub_mem (k := k) (S := S0.image Prod.fst ×ˢ S0.image Prod.snd) fun q hq => by
      by_contra h
      apply hq
      have : q ∈ S0 := hS0 q.1 q.2 h
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ this, Finset.mem_image_of_mem _ this⟩
    rw [Finset.sum_product] at hprod
    have e : (∑ x ∈ S0.image Prod.fst, adicSum₂ I (F x)) - L =
        ((∑ x ∈ S0.image Prod.fst, ∑ y ∈ S0.image Prod.snd, F x y) - L) -
          ∑ x ∈ S0.image Prod.fst, ((∑ y ∈ S0.image Prod.snd, F x y) - adicSum₂ I (F x)) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [e]
    exact (I ^ k).sub_mem hprod (Submodule.sum_mem _ fun x _ => hsub x)

theorem isNull_col_sums {F : X → Y → B} (hF : IsNull I (fun q : X × Y => F q.1 q.2)) :
    IsNull I (fun y => adicSum₂ I (fun x => F x y)) :=
  isNull_row_sums (F := fun y x => F x y) (null_swap hF)

theorem isLimSum_col_adicSum {F : X → Y → B} (hF : IsNull I (fun q : X × Y => F q.1 q.2))
    {L : B} (hL : IsLimSum I (fun q : X × Y => F q.1 q.2) L) :
    IsLimSum I (fun y => adicSum₂ I (fun x => F x y)) L :=
  isLimSum_row_adicSum (F := fun y x => F x y) (null_swap hF) (lim_swap hL)

theorem adicSum_comm₂ {F : X → Y → B} (hF : IsNull I (fun q : X × Y => F q.1 q.2)) :
    adicSum₂ I (fun x => adicSum₂ I (F x)) = adicSum₂ I (fun y => adicSum₂ I (fun x => F x y)) := by
  have hD := isLimSum_nsum hF
  rw [nsum_eq_of_isNull_of_isLimSum (isNull_row_sums hF) (isLimSum_row_adicSum hF hD), nsum_eq_of_isNull_of_isLimSum (isNull_col_sums hF) (isLimSum_col_adicSum hF hD)]

end PhiModuleTheory.D.AdicSumInterchange
end
