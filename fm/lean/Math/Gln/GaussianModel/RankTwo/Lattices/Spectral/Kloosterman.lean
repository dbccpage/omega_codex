import Mathlib

noncomputable section
namespace RankTwoForms.Lattices.Spectral
open Finset
variable {R : Type} [CommRing R] [Fintype R] [DecidableEq R] {t t' : R} {s : Finset (R × R)} {ψ : AddChar R ℂ}

def killed (u : R) : ℕ := #{w | u * w = 0}

theorem card_le_killed {ι : Type} {s : Finset ι} (f : ι → R) {u} (i : Set.InjOn f s) (h : ∀ x ∈ s, ∀ y ∈ s, u * f x = u * f y) : #s ≤ killed u := by
  obtain rfl | ⟨y, m⟩ := s.eq_empty_or_nonempty
  · simp
  exact card_le_card_of_injOn (f · - f y) (fun x k => by simp [mul_sub, h x k y m]) fun a b c d e => i b d (by simpa using e)

theorem killed_mul (u v : R) : killed (u * v) ≤ killed v * killed u :=
  card_le_mul_card_image_of_maps_to (f := (v * ·)) (by simp [mul_assoc]) _ fun t _ => card_le_killed id (by simp) (by simp +contextual)

theorem killed_mul_card (u : R) : killed u * Nat.card (Ideal.span {u}) = Fintype.card R := by
  rw [← Nat.card_eq_fintype_card, ← (AddMonoidHom.mulLeft u).ker.card_mul_index, AddSubgroup.index_ker]
  congr 1
  · simp [killed, Fintype.card_subtype]
  · exact Nat.card_congr (Equiv.subtypeEquivRight (by simp [Ideal.mem_span_singleton', mul_comm]))

theorem killed_eq (u : R) : killed u = Nat.card (R ⧸ Ideal.span {u}) := Nat.eq_of_mul_eq_mul_right Nat.card_pos <|
  (killed_mul_card u).trans (by rw [← Nat.card_eq_fintype_card, (Ideal.span {u}).card_eq_card_quotient_mul_card, mul_comm])

omit [DecidableEq R] in
theorem sum_le_ideals {f : R → ℕ} {n} (h : ∀ (u) (s : Finset R), (∀ w ∈ s, Ideal.span {w} = .span {u}) → ∑ w ∈ s, f w ≤ n) : ∑ u, f u ≤ Nat.card (Ideal R) * n := by
  classical
  have := Fintype.ofFinite (Ideal R)
  rw [← sum_fiberwise univ (Ideal.span {·}), Nat.card_eq_fintype_card]
  refine sum_le_card_nsmul _ _ _ fun I _ => ?_
  by_cases! e : ∃ u, Ideal.span {u} = I
  · exact e.elim fun u e => h u _ (by simp [e])
  · simp [e]

theorem sum_killed : ∑ u : R, killed u ≤ Nat.card (Ideal R) * Fintype.card R := sum_le_ideals fun u s h => by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.card_pos (α := Ideal.span {u}))
  rw [sum_mul, sum_congr rfl fun w m => h w m ▸ killed_mul_card w, sum_const, smul_eq_mul, mul_comm, ← Set.ncard_coe_finset]
  gcongr
  exact Set.ncard_le_ncard (t := (Ideal.span {u} : Set R)) fun w m => h w m ▸ Ideal.mem_span_singleton_self w

theorem card_le_units : Fintype.card R ≤ Nat.card (Ideal R) * Fintype.card Rˣ := by
  refine Fintype.card_eq_sum_ones.trans_le (sum_le_ideals fun u s h => (card_eq_sum_ones s).ge.trans (card_le_card_of_surjOn (·.1 * u) fun w m => ?_))
  obtain ⟨a, rfl⟩ := Ideal.span_singleton_le_span_singleton.1 (h w m).le
  obtain ⟨b, k⟩ := Ideal.span_singleton_le_span_singleton.1 (h _ m).ge
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  obtain ⟨e, ⟨⟨c, x⟩, y⟩, z⟩ := exists_idempotent_in_compact_subsemigroup (fun _ => continuous_of_discreteTopology) {e | a ∣ e ∧ e * u = u}
    ⟨a * b, dvd_mul_right .., by linear_combination -k⟩ (Set.toFinite _).isCompact fun _ x _ y => ⟨x.1.mul_right _, by rw [mul_assoc, y.2, x.2]⟩
  exact ⟨.mkOfMulEqOne (a * e + 1 - e) (c * e + 1 - e) (by clear h; grind), by simp, by simp; linear_combination (a - 1) * y⟩

theorem card_quadruples (h : ∀ x ∈ s, t' * (x.1 * x.2) = t) :
    #{x ∈ (s ×ˢ s) ×ˢ s ×ˢ s | x.1.1 + x.1.2 = x.2.1 + x.2.2} ≤ killed t ^ 3 * (killed (2 * t) * (∑ u : R, killed u) ^ 2) := by
  refine card_le_mul_card_image_of_maps_to (f := fun x => ((x.1.1.1 - x.2.1.1, x.1.2.1 - x.2.1.1), x.2.1.1))
    (t := {p : (R × R) × R | p.1.2 * p.1.1 * (2 * t) * p.2 = -(t * p.1.1 * p.1.2 * (p.1.1 + p.1.2))}) ?_ (killed t ^ 3) (fun ((u, v), c) _ => ?_) |>.trans ?_
  · rintro ⟨⟨⟨a, a'⟩, b, b'⟩, ⟨c, c'⟩, d, d'⟩ m
    simp only [mem_filter, mem_product, Prod.mk_add_mk, Prod.mk.injEq, mem_univ, true_and] at m ⊢
    obtain ⟨⟨⟨A, B⟩, C, D⟩, e, f⟩ := m
    have k : t * (a + b) * c * d = t * (c + d) * a * b := by
      linear_combination t' * a * b * c * d * f - b * c * d * h _ A - a * c * d * h _ B + a * b * d * h _ C + a * b * c * h _ D
    linear_combination -k - t * (c * (a + b) - a * b) * e
  · have k a : #{x ∈ s | x.1 = a} ≤ killed t := card_le_killed (·.2) (by grind [Set.InjOn]) fun x m y n => by
      rw [mem_filter] at m n
      linear_combination y.2 * h x m.1 - x.2 * h y n.1 + t' * x.2 * y.2 * (n.2 - m.2)
    refine (card_le_card_of_injOn (t := {x ∈ s | x.1 = u + c} ×ˢ {x ∈ s | x.1 = v + c} ×ˢ {x ∈ s | x.1 = c}) (fun x => (x.1.1, x.1.2, x.2.1)) ?_ ?_).trans ?_
    · intro x m; simp only [mem_coe, mem_filter, mem_product, Prod.mk.injEq] at m ⊢; clear h k; grind
    · rintro ⟨⟨a, b⟩, c, d⟩ m ⟨⟨a', b'⟩, c', d'⟩ n ⟨⟩
      simpa using (mem_filter.1 (mem_filter.1 m).1).2.symm.trans (mem_filter.1 (mem_filter.1 n).1).2
    · grw [card_product, card_product, k, k, k, pow_three]
  · rw [card_filter, Fintype.sum_prod_type, sq, sum_mul_sum, ← Fintype.sum_prod_type' fun u v : R => killed u * killed v, mul_sum _ _ (killed _)]
    refine Nat.mul_le_mul_left _ (sum_le_sum fun p _ => ?_)
    exact (card_filter ..).ge.trans ((card_le_killed (u := p.2 * p.1 * (2 * t)) id (by simp) (by simp +contextual)).trans
      ((killed_mul ..).trans (Nat.mul_le_mul_left _ (killed_mul ..))))

theorem parseval (h : ψ.IsPrimitive) {ι : Type} (s : Finset ι) (a : ι → R × R) :
    ∑ p : R × R, ‖∑ i ∈ s, ψ (p.1 * (a i).1 + p.2 * (a i).2)‖ ^ 2 = #{x ∈ s ×ˢ s | a x.1 = a x.2} * Fintype.card R ^ 2 := by
  apply Complex.ofReal_injective
  rw [card_filter]; push_cast
  simp only [← Complex.mul_conj', map_sum, sum_mul_sum, ← sum_product' s s]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun (i, j) _ => ?_
  trans (∑ m, ψ (m * ((a i).1 - (a j).1))) * ∑ n, ψ (n * ((a i).2 - (a j).2))
  · simp only [sum_mul_sum, Fintype.sum_prod_type, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr! 3; ring
  · simp only [AddChar.sum_mulShift _ h, sub_eq_zero, Prod.ext_iff]
    split_ifs <;> simp_all [sq]

variable (ψ s) in
def kloostermanSum (m n : R) : ℂ := ∑ x ∈ s, ψ (m * x.1 + n * x.2)

theorem kloostermanSum_pow_le (p : ψ.IsPrimitive) (h : ∀ x ∈ s, t' * (x.1 * x.2) = t) {U : Subgroup Rˣ} (i : ∀ u ∈ U, ∀ x ∈ s, (u⁻¹.1 * x.1, u.1 * x.2) ∈ s) (m n) :
    ‖kloostermanSum s ψ m n‖ ^ 4 ≤ U.index * killed n * killed t ^ 3 * killed (2 * t) * (Nat.card (Ideal R) * Fintype.card R) ^ 3 := by
  classical
  have k m n : ‖kloostermanSum s ψ m n‖ ^ 4 = ‖∑ x ∈ s ×ˢ s, ψ (m * (x.1 + x.2).1 + n * (x.1 + x.2).2)‖ ^ 2 := by
    rw [pow_mul _ 2 2, ← norm_pow, sq (kloostermanSum ..), kloostermanSum, sum_mul_sum, sum_product]
    congr! 4; rw [← AddChar.map_add_eq_mul]; congr 1; dsimp; ring
  let f (u : U) := (m * u.1⁻¹.1, n * u.1.1)
  have b : Fintype.card U ≤ killed n * #(univ.image f) := card_le_mul_card_image _ _ fun p _ =>
    card_le_killed (·.1.1) (Units.val_injective.comp Subtype.val_injective).injOn fun x a y b => congrArg Prod.snd ((mem_filter.1 a).2.trans (mem_filter.1 b).2.symm)
  have c : ∀ p ∈ univ.image f, ‖kloostermanSum s ψ p.1 p.2‖ ^ 4 = ‖kloostermanSum s ψ m n‖ ^ 4 := forall_mem_image.2 fun u _ => by
    congr 2
    exact sum_equiv (.prodCongr u.1⁻¹.mulLeft u.1.mulLeft) (fun z => ⟨i _ u.2 z, fun e => by simpa using i _ (inv_mem u.2) _ e⟩) (by simp [f, mul_assoc])
  have d := sum_le_univ_sum_of_nonneg (s := univ.image f) (f := fun p => ‖kloostermanSum s ψ p.1 p.2‖ ^ 4) fun _ => by positivity
  rw [sum_congr rfl c, sum_const, nsmul_eq_mul, sum_congr rfl fun _ _ => k .., parseval p] at d
  have e := card_le_units (R := R)
  rw [← Nat.card_eq_fintype_card (α := Rˣ), ← U.index_mul_card, Nat.card_eq_fintype_card (α := U)] at e
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 (Fintype.card_pos (α := R)))
  nth_grw 1 [e]; grw [b]
  simp only [Nat.cast_mul, mul_assoc]
  grw [d, card_quadruples h, sum_killed]
  apply le_of_eq; push_cast; ring

end RankTwoForms.Lattices.Spectral
