import Gln.Reciprocity.FontaineMazur.Traces.Size.Order

noncomputable section

open MvPolynomial Finset Filter

namespace FontaineMazurTheory.Traces.Size

section

variable {α : Type*} [CommMonoidWithZero α]

def IsChosenPrime (π : α) : Prop := Irreducible π ∧ Quot.out (Associates.mk π) = π

theorem exists_isChosenPrime {π : α} (h : Irreducible π) :
    ∃ π', IsChosenPrime π' ∧ Associated π' π :=
  ⟨_, ⟨(Associates.mk_quot_out π).symm.irreducible h, by rw [Associates.quot_out]⟩,
    Associates.mk_quot_out π⟩

theorem prod_dvd_of_isChosenPrime [DecompositionMonoid α] {t : Finset α} {f : α}
    (h : ∀ π ∈ t, IsChosenPrime π) (dvd : ∀ π ∈ t, π ∣ f) : t.val.prod ∣ f := by
  rw [prod_val]
  refine prod_dvd_of_isRelPrime (fun π hπ π' hπ' ne =>
    (h π hπ).1.isRelPrime_iff_not_dvd.2 fun d => ne ?_) dvd
  rw [← (h π hπ).2, ← (h π' hπ').2,
    Associates.mk_eq_mk_iff_associated.2 ((h π hπ).1.associated_of_dvd (h π' hπ').1 d)]

end

namespace Order

variable {K : Type} [CommRing K] {O : Order K} {a x x' : K} {D H : ℕ} {π y : O.Poly}

theorem Holds.mem_range (h : O.Holds x D H) : x ∈ O.val.range := h.imp fun _ h => h.1

theorem θ_mul_mem_range (y : O.Poly) (h : x ∈ O.val.range) : O.θ y * x ∈ O.val.range := by
  obtain ⟨v, rfl⟩ := h
  exact ⟨y • v, O.val_smul ..⟩

theorem mul_mem_range (h : x ∈ O.val.range) (h' : x' ∈ O.val.range) : x * x' ∈ O.val.range := by
  obtain ⟨D, h, h'⟩ := ((O.eventually_holds h).and (O.eventually_holds h')).exists
  exact (O.exists_holds_mul.choose_spec h h').mem_range

variable (O)

def regular (π : O.Poly) : AddSubgroup K where
  carrier := {x | ∃ y, IsRelPrime π y ∧ O.θ y * x ∈ O.val.range}
  zero_mem' := ⟨1, isRelPrime_one_right, by rw [mul_zero]; exact zero_mem _⟩
  neg_mem' := fun ⟨y, hy, h⟩ => ⟨y, hy, by rw [mul_neg]; exact neg_mem h⟩
  add_mem' := fun ⟨y, hy, h⟩ ⟨y', hy', h'⟩ => ⟨y * y', hy.mul_right hy', by
    convert add_mem (θ_mul_mem_range y' h) (θ_mul_mem_range y h') using 1
    rw [map_mul]; ring⟩

def IsPole (a : K) (π : O.Poly) : Prop := IsChosenPrime π ∧ ∃ i, a * O.e i ∉ O.regular π

open Classical in
def poles (a : K) : Finset O.Poly := if h : {π | O.IsPole a π}.Finite then h.toFinset else ∅

variable {O}

theorem θ_mul_mem_regular (y : O.Poly) (h : x ∈ O.regular π) : O.θ y * x ∈ O.regular π :=
  h.imp fun _ h => ⟨h.1, by rw [mul_left_comm]; exact θ_mul_mem_range y h.2⟩

theorem isPole_of_mem (h : π ∈ O.poles a) : O.IsPole a π := by
  unfold poles at h
  split_ifs at h <;> simp_all

theorem IsPole.dvd (h : O.IsPole a π) (hy : ∀ i, O.θ y * (a * O.e i) ∈ O.val.range) : π ∣ y := by
  obtain ⟨i, hi⟩ := h.2
  exact h.1.1.dvd_or_isRelPrime.resolve_right fun prime => hi ⟨y, prime, hy i⟩

theorem HasSize.card_le (h : O.HasSize a D) {t : Finset O.Poly} (ht : ∀ π ∈ t, O.IsPole a π) :
    #t ≤ D + Fintype.card O.σ * D := by
  obtain ⟨y, ne, hy, h⟩ := h
  exact hy.card_le ne (prod_dvd_of_isChosenPrime (fun π hπ => (ht π hπ).1)
    fun π hπ => (ht π hπ).dvd fun i => (h i).mem_range) fun π hπ => (ht π hπ).1.1

theorem HasSize.card_poles_le (h : O.HasSize a D) : #(O.poles a) ≤ D + Fintype.card O.σ * D :=
  h.card_le fun _ => isPole_of_mem

theorem HasSize.mem_poles (h : O.HasSize a D) : π ∈ O.poles a ↔ O.IsPole a π := by
  have : {π | O.IsPole a π}.Finite := by
    by_contra infinite
    obtain ⟨t, sub, card⟩ :=
      Set.Infinite.exists_subset_card_eq infinite (D + Fintype.card O.σ * D + 1)
    have := h.card_le (t := t) sub
    omega
  simp [poles, this]

theorem HasSize.mul_mem_regular (h : O.HasSize a D) (prime : IsChosenPrime π) (hπ : π ∉ O.poles a)
    (hx : x ∈ O.val.range) : a * x ∈ O.regular π := by
  obtain ⟨v, rfl⟩ := hx
  simp only [val_apply, mul_sum, mul_left_comm a]
  exact sum_mem fun i _ => θ_mul_mem_regular _ <| by_contra fun hi =>
    hπ (h.mem_poles.2 ⟨prime, i, hi⟩)

theorem mem_range_of_regular (h : x ∈ O.regular π) (ne : π ≠ 0) [IsDomain K]
    (h' : O.θ π * x ∈ O.val.range) : x ∈ O.val.range := by
  obtain ⟨y, prime, v, hv⟩ := h
  obtain ⟨w, hw⟩ := h'
  have eq : y • w = π • v := O.val_injective (by rw [val_smul, val_smul, hv, hw]; ring)
  choose u hu using fun i => prime.dvd_of_dvd_mul_left (z := w i) ⟨v i, congrFun eq i⟩
  refine ⟨u, mul_left_cancel₀ (O.θ_ne_zero ne) ?_⟩
  rw [← val_smul, ← hw]
  exact congrArg _ (_root_.funext hu).symm

variable [IsDomain K]

theorem pow_mul_mem_range {t : Multiset O.Poly} (h : O.θ t.prod * x ∈ O.val.range)
    (ht : ∀ π ∈ t, π ≠ 0 ∧ (π ∣ y ∨ x ∈ O.regular π)) : O.θ (y ^ t.card) * x ∈ O.val.range := by
  induction t using Multiset.induction generalizing x with
  | empty => simpa using h
  | cons π t ih =>
    rw [Multiset.forall_mem_cons] at ht
    rw [Multiset.prod_cons, map_mul, mul_assoc] at h
    rw [Multiset.card_cons, pow_succ, map_mul, mul_assoc]
    refine ih ?_ fun π hπ => (ht.2 π hπ).imp_right (Or.imp_right (θ_mul_mem_regular y))
    rw [mul_left_comm]
    rcases ht.1.2 with ⟨z, rfl⟩ | regular
    · rw [mul_comm π, map_mul, mul_assoc]
      exact θ_mul_mem_range z h
    · exact θ_mul_mem_range y (mem_range_of_regular (θ_mul_mem_regular _ regular) ht.1.1 h)

theorem HasSize.pow_mul_mem_range (h : O.HasSize a D) (dvd : ∀ π ∈ O.poles a, π ∣ y) (i : O.ι) :
    O.θ (y ^ (D + Fintype.card O.σ * D)) * (a * O.e i) ∈ O.val.range := by
  obtain ⟨z, ne, hz, holds⟩ := id h
  obtain ⟨t, irreducible, prod⟩ := WfDvdMonoid.exists_factors z ne
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (hz.card_le ne prod.dvd irreducible)
  rw [hn, pow_add, map_mul, mul_assoc]
  refine θ_mul_mem_range _ (Order.pow_mul_mem_range ?_ fun π hπ => ⟨(irreducible π hπ).ne_zero, ?_⟩)
  · obtain ⟨u, hu⟩ := prod.symm.dvd
    rw [hu, mul_comm z, map_mul, mul_assoc]
    exact θ_mul_mem_range u (holds i).mem_range
  · obtain ⟨π', prime, same⟩ := exists_isChosenPrime (irreducible π hπ)
    by_cases pole : π' ∈ O.poles a
    · exact .inl (same.symm.dvd.trans (dvd π' pole))
    · exact .inr ((h.mul_mem_regular prime pole (O.holds_e (D := 0) (H := 0) i).mem_range).imp
        fun _ h => ⟨h.1.of_dvd_left same.symm.dvd, h.2⟩)

variable (O)

theorem exists_denominator : ∃ C, ∀ {D} {A : Set K} {t : Finset O.Poly}, #t ≤ D →
    (∀ a ∈ A, O.HasSize a D ∧ O.poles a ⊆ t) →
    ∃ y : K, y ≠ 0 ∧ ∀ a ∈ A, ∀ i, O.Holds (y * (a * O.e i)) ((D + 2) ^ C) ((D + 2) ^ C) := by
  set d := Fintype.card O.σ
  obtain ⟨C, hC⟩ : IsModerate fun D =>
      (D + 2) * ((D + d * D) * (D * D) + D + 1) ^ d + ((D + d * D) * (D * D) + D) := by moderate
  refine ⟨C, fun {D A t} card h => ?_⟩
  have this (π) : ∃ y : O.Poly, y ≠ 0 ∧ Bounded y D D ∧ ∀ a ∈ A, π ∈ O.poles a → π ∣ y := by
    by_cases pole : ∃ a ∈ A, π ∈ O.poles a
    · obtain ⟨a, ha, pole⟩ := pole
      exact (h a ha).1.imp fun y hy =>
        ⟨hy.1, hy.2.1, fun _ _ _ => (isPole_of_mem pole).dvd fun i => (hy.2.2 i).mem_range⟩
    · exact ⟨1, one_ne_zero, .one, fun a ha h => (pole ⟨a, ha, h⟩).elim⟩
  choose y ne hy dvd using this
  have bounded := ((Bounded.prod (s := t) fun π _ => hy π).mono (Nat.mul_le_mul_right D card)
    (Nat.mul_le_mul_right D card)).pow (D + d * D)
  refine ⟨O.θ ((∏ π ∈ t, y π) ^ (D + d * D)),
    O.θ_ne_zero (pow_ne_zero _ (prod_ne_zero_iff.2 fun π _ => ne π)), fun a ha i => ?_⟩
  obtain ⟨v, hv⟩ := (h a ha).1.pow_mul_mem_range (y := ∏ π ∈ t, y π)
    (fun π hπ => (dvd π a ha hπ).trans (dvd_prod_of_mem y ((h a ha).2 hπ))) i
  obtain ⟨z, z0, hz, holds⟩ := (h a ha).1
  obtain ⟨w, hw, small⟩ := (holds i).θ_mul bounded
  obtain rfl : z • v = w := O.val_injective (by rw [val_smul, hv, hw, mul_left_comm])
  refine ⟨v, hv, fun j => ?_⟩
  have := small j
  rw [Pi.smul_apply, smul_eq_mul, mul_comm z] at this
  exact (this.of_mul hz z0).mono ((Nat.le_add_left _ _).trans (hC D)) (hC D)

theorem exists_card_cancelled_le : ∃ c, ∀ {x D H τ} {t : Finset O.Poly}, O.Holds x D H → x ≠ 0 →
    (∀ n : ℤ, C n ∈ t → 2 ^ τ ≤ n.natAbs) → (∀ π ∈ t, ∃ a, π ∈ O.poles a ∧ a * x ∈ O.regular π) →
    τ * #t ≤ c * (H + 1 + τ * (D + 1)) := by
  obtain ⟨c, hc⟩ := O.exists_norm
  refine ⟨c + Fintype.card O.σ * c, fun {x D H τ t} h ne large ht => ?_⟩
  obtain ⟨y, y0, hy, hz⟩ := hc h ne
  refine (hy.mul_card_le (t := t.val) y0 (prod_dvd_of_isChosenPrime (fun π hπ => ?_)
    fun π hπ => ?_) large).trans
    (by linarith [Nat.zero_le (c * (τ * (D + 1)) + Fintype.card O.σ * c * (H + 1))])
  · exact (isPole_of_mem (ht π hπ).choose_spec.1).1
  · obtain ⟨a, pole, y', prime, mem⟩ := ht π hπ
    refine prime.dvd_of_dvd_mul_left ((isPole_of_mem pole).dvd fun i => ?_)
    obtain ⟨z, hz, eq⟩ := hz i
    convert mul_mem_range mem hz.mem_range using 1
    rw [map_mul]
    linear_combination O.θ y' * a * eq

end Order

end FontaineMazurTheory.Traces.Size
