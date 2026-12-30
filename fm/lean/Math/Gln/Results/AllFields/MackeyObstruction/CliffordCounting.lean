import Mathlib

set_option autoImplicit false

open Multiset

namespace SectionsAndComplements.Close.Gu.Clif
variable {α β : Type}

def hom (p : Multiset α → Multiset β) (h : ∀ A B, p (A + B) = p A + p B) : Multiset α →+ Multiset β :=
  ⟨⟨p, by simpa using h 0 0⟩, h⟩

theorem mono (p : Multiset α →+ Multiset β) {A B} (h : A ≤ B) : p A ≤ p B := by
  obtain ⟨C, rfl⟩ := exists_add_of_le h
  exact map_add p A C ▸ Multiset.le_add_right ..

theorem eq_map (p : Multiset α →+ Multiset β) (f : α → β) (A : Multiset α) (h : ∀ ξ ∈ A, p {ξ} = {f ξ}) : p A = A.map f := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons ξ A ih => rw [map_cons, ← singleton_add, _root_.map_add, h ξ (mem_cons_self ..), ih fun η m => h η (mem_cons_of_mem m), singleton_add]

theorem single (r : β → ℕ) (pos : ∀ τ, 0 < r τ) {A : Multiset β} {τ} (m : τ ∈ A) (h : (A.map r).sum ≤ r τ) : A = {τ} := by
  obtain ⟨X, rfl⟩ := exists_cons_of_mem m
  obtain rfl : X = 0 := eq_zero_of_forall_notMem fun σ n => by
    have := le_sum_of_mem (mem_map_of_mem r n)
    have := pos σ
    rw [map_cons, sum_cons] at h
    omega
  rfl

variable [DecidableEq α] [DecidableEq β]

def Over (X : Multiset α) (m : ℕ) (A : Multiset α) : Prop := A ⊆ X ∧ (A.map (X.count ·)).sum = m

theorem bijection (p : Multiset α →+ Multiset β) (r : β → ℕ) (pos : ∀ τ, 0 < r τ) (X : Multiset α) {Y} (y : p X = Y) {c : ℕ} (hc : 0 < c)
    (hX : ∀ ξ ∈ X, ((p {ξ}).map r).sum = X.count ξ * c) (hY : ∀ τ ∈ Y, r τ = Y.count τ * c) (m : ℕ) {P : Multiset α → Prop} {Q : Multiset β → Prop}
    (hP : ∀ A, P A ↔ Over X m A) (hQ : ∀ A, Q A ↔ Over Y m A) [Nonempty α] [Nonempty β] :
    ∃ e : {A // P A} ≃ {A // Q A}, ∀ A, (e A).1 = p A.1 ∧ (e A).1.card = A.1.card := by
  have key (ξ) (h : ξ ∈ X) : ∃ τ, p {ξ} = {τ} := by
    obtain ⟨τ, n⟩ := exists_mem_of_ne_zero (s := p {ξ}) fun z => (Nat.mul_pos (count_pos.2 h) hc).ne (by rw [← hX ξ h, z]; rfl)
    have le := count_le_of_le τ (mono p (le_count_iff_replicate_le.1 (le_refl (X.count ξ))))
    rw [← nsmul_singleton, _root_.map_nsmul, count_nsmul, y] at le
    replace le := (Nat.le_mul_of_pos_right _ (count_pos.2 n)).trans le
    exact ⟨τ, single r pos n (by
      rw [hX ξ h, hY τ (count_pos.1 ((count_pos.2 h).trans_le le))]
      exact Nat.mul_le_mul_right _ le)⟩
  choose! f hf using key
  have pf {A} (h : A ⊆ X) : p A = A.map f := eq_map p f A fun ξ n => hf ξ (h n)
  obtain rfl : X.map f = Y := (pf (Subset.refl X)).symm.trans y
  have ct (ξ) (h : ξ ∈ X) : (X.map f).count (f ξ) = X.count ξ := Nat.eq_of_mul_eq_mul_right hc (by
    rw [← hY _ (mem_map_of_mem f h), ← hX ξ h, hf ξ h, map_singleton, sum_singleton])
  have inj : Set.InjOn f {ξ | ξ ∈ X} := fun ξ h η n e => by_contra fun ne => by
    have le : η ::ₘ replicate (X.count ξ) ξ ≤ X := (cons_le_of_notMem fun j => ne (eq_of_mem_replicate j).symm).2 ⟨n, le_count_iff_replicate_le.1 le_rfl⟩
    have := count_le_of_le (f ξ) (map_le_map (f := f) le)
    rw [ct ξ h, map_cons, map_replicate, ← e, count_cons_self, count_replicate_self] at this
    omega
  have sm {A} (h : A ⊆ X) : ((A.map f).map ((X.map f).count ·)).sum = (A.map (X.count ·)).sum := by
    rw [map_map]
    exact congrArg _ (map_congr rfl fun ξ n => ct ξ (h n))
  let g := Function.invFunOn f {ξ | ξ ∈ X}
  have gf {A} (h : A ⊆ X) : (A.map f).map g = A := by
    rw [map_map]
    exact (map_congr rfl fun ξ n => inj.leftInvOn_invFunOn (h n)).trans (map_id' A)
  have fg {A} (h : A ⊆ X.map f) : (A.map g).map f = A := by
    rw [map_map]
    exact (map_congr rfl fun τ n => Function.invFunOn_eq (mem_map.1 (h n))).trans (map_id' A)
  have sub {A} (h : A ⊆ X.map f) : A.map g ⊆ X := gf (Subset.refl X) ▸ map_subset_map h
  exact ⟨⟨fun A => ⟨A.1.map f, (hQ _).2 ⟨map_subset_map ((hP _).1 A.2).1, (sm ((hP _).1 A.2).1).trans ((hP _).1 A.2).2⟩⟩,
    fun A => ⟨A.1.map g, (hP _).2 ⟨sub ((hQ _).1 A.2).1, by rw [← sm (sub ((hQ _).1 A.2).1), fg ((hQ _).1 A.2).1, ((hQ _).1 A.2).2]⟩⟩,
    fun A => Subtype.ext (gf ((hP _).1 A.2).1), fun A => Subtype.ext (fg ((hQ _).1 A.2).1)⟩, fun A => ⟨(pf ((hP _).1 A.2).1).symm, card_map ..⟩⟩

theorem fibres (f : α → β) (P : Multiset α → Prop) (z : P 0) (add : ∀ A B, P A → P B → P (A + B)) (B : Multiset α) (h : ∀ π, P (B.filter (f · = f π))) : P B := by
  have e : ∑ d ∈ B.toFinset.image f, B.filter (f · = d) = B := ext.2 fun π => by
    simp only [count_sum', count_filter, Finset.sum_ite_eq]
    exact ite_eq_left_iff.2 fun n => (count_eq_zero.2 fun m => n (Finset.mem_image_of_mem f (mem_toFinset.2 m))).symm
  refine e ▸ Finset.sum_induction _ P add z fun d m => ?_
  obtain ⟨π, -, rfl⟩ := Finset.mem_image.1 m
  exact h π

theorem map_eq_iff (c : Equiv.Perm α) (B : Multiset α) : B = B.map c ↔ ∀ π, B.count (c π) = B.count π := by
  rw [ext, c.surjective.forall]
  simp only [count_map_eq_count' c B c.injective]

omit [DecidableEq α]
variable {G : Type} [Group G] (c : G →* Equiv.Perm α)

theorem range_eq (g π) : (Set.range fun h => c h (c g π)) = Set.range fun h => c h π :=
  let _ := MulAction.compHom α c
  MulAction.orbit_smul g π

theorem family (Q : α → α → Prop) (h : ∀ ρ, ∃ χ, Q ρ χ ∧ ∀ g, c g ρ = ρ → c g χ = χ) :
    ∃ χ : α → α, (∀ g π, χ (c g π) = c g (χ π)) ∧ ∀ π, ∃ g ρ, c g ρ = π ∧ Q ρ (χ ρ) := by
  let _ := MulAction.compHom α c
  choose χ q i using h
  let ρ (π : α) : α := (Quotient.mk (MulAction.orbitRel G α) π).out
  have o (π) : ∃ g : G, g • ρ π = π := (MulAction.orbitRel G α).symm (Quotient.mk_out π)
  choose s hs using o
  have e (g : G) (π) : ρ (g • π) = ρ π := congrArg Quotient.out (Quotient.sound ⟨g, rfl⟩)
  have k (π) (g : G) (j : g • ρ π = π) : s π • χ (ρ π) = g • χ (ρ π) := by
    have : (g⁻¹ * s π) • χ (ρ π) = χ (ρ π) := i _ _ (show (g⁻¹ * s π) • ρ π = ρ π by rw [mul_smul, hs, inv_smul_eq_iff, j])
    rwa [mul_smul, inv_smul_eq_iff] at this
  refine ⟨fun π => s π • χ (ρ π), fun g π => (k (g • π) (g * s π) (by rw [e, mul_smul, hs])).trans (by rw [e, mul_smul]; rfl), fun π => ⟨s π, ρ π, hs π, ?_⟩⟩
  have r : ρ (ρ π) = ρ π := by rw [← e (s π), hs]
  exact (congrArg (Q _) ((k _ 1 (by rw [one_smul, r])).trans (by rw [one_smul, r]))).mpr (q (ρ π))

theorem stabiliser {F K : Type} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [IsGalois F K] (c : Gal(K/F) →* Equiv.Perm α) (π : α) :
    ∃ M : IntermediateField F K, (∀ M' : IntermediateField F K, (∀ g, π = c g π ↔ g ∈ M'.fixingSubgroup) ↔ M' = M) ∧ (Set.range fun g => c g π).ncard = Module.finrank F M := by
  let _ := MulAction.compHom α c
  have e := IntermediateField.fixingSubgroup_fixedField (MulAction.stabilizer Gal(K/F) π)
  refine ⟨_, fun M' => ⟨fun h => ?_, fun h g => by rw [h, e]; exact eq_comm⟩, ?_⟩
  · rw [← IsGalois.fixedField_fixingSubgroup M']
    exact congrArg _ (Subgroup.ext fun g => (h g).symm.trans eq_comm)
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index, e]
    exact (MulAction.index_stabilizer ..).symm

end SectionsAndComplements.Close.Gu.Clif
