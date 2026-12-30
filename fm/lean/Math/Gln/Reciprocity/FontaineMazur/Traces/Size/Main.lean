import Gln.Reciprocity.FontaineMazur.Traces.Size.SparsePoleChoice
import Gln.Reciprocity.FontaineMazur.Traces.Size.TraceField

noncomputable section

open Finset Real Filter

namespace FontaineMazurTheory.Traces.Rep

open Size

variable {R : Rep} {O : Size.Order ℤ_[R.ℓ]} {c₄ : ℕ}

open Classical in
variable (R O) in
def dyadicPoles (x : ℕ) : Finset O.Poly :=
  {p ∈ Icc (2 ^ x) (2 * 2 ^ x) | R.Good p}.biUnion fun p => O.poles (R.trace p 1)

theorem smallTraces_of_isModerateSection_dyadicPoles (sizes : ∀ x, R.SizesLE O x ((x + 2) ^ c₄))
    (few : IsModerate fun x => #(R.dyadicPoles O x)) : R.SmallTraces := by
  classical
  intro J
  obtain ⟨c₅, few⟩ := few
  obtain ⟨c, small⟩ := O.exists_isSmall
  obtain ⟨C, hC⟩ := Filter.Eventually.exists <| IsModerate.eventually_le_pow (f := fun x =>
    ((x + 2) ^ c₄ + ((x + 1) * (x + 2) ^ c₅ + J * ((x + 2) ^ c₄ + Fintype.card O.σ * (x + 2) ^ c₄)) +
      2) ^ c) (by moderate)
  refine ⟨C, ?_⟩
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 2, eventually_gt_atTop 0] with X two pos t ht
  obtain ⟨x, ge, le⟩ : ∃ x : ℕ, 2 * log X ≤ x ∧ x < 2 * log X + 1 :=
    ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by linarith)⟩
  have hX : X ≤ 2 ^ x := by
    grw [le_pow_iff_log_le pos two_pos, ← log_two_gt_d9]
    linarith
  refine small (A := {a | ∃ p j, R.Good p ∧ 1 ≤ j ∧ p ^ j ≤ 2 ^ x ∧ (j = 1 ∨ (p, j) ∈ t) ∧
      a = R.trace p j})
    (t := (Iic x).biUnion (R.dyadicPoles O) ∪
      {q ∈ t | O.HasSize (R.trace q.1 q.2) ((x + 2) ^ c₄)}.biUnion fun q => O.poles (R.trace q.1 q.2))
    ?_ ?_ (hC x _ two (by linarith)) (.inl ?_)
  · refine (card_union_le ..).trans (le_add_left (add_le_add ?_ ?_))
    · simpa using card_biUnion_le_card_mul (Iic x) (R.dyadicPoles O) ((x + 2) ^ c₅)
        fun i hi => (few i).trans (by grw [mem_Iic.1 hi])
    · exact (card_biUnion_le_card_mul _ _ _ fun q hq => (mem_filter.1 hq).2.card_poles_le).trans
        (by grw [filter_subset, ht])
  · rintro _ ⟨p, j, hp, hj, le, cases, rfl⟩
    have size := sizes x p j hp hj le
    refine ⟨size.mono (Nat.le_add_right ..), fun ϖ hϖ => ?_⟩
    rcases cases with rfl | mem
    · have ge := Nat.pow_log_le_self 2 hp.1.ne_zero
      refine mem_union_left _ (mem_biUnion.2 ⟨Nat.log 2 p, mem_Iic.2 ?_, ?_⟩)
      · exact (Nat.pow_le_pow_iff_right one_lt_two).1 (ge.trans (by simpa using le))
      · simp only [dyadicPoles, mem_biUnion, mem_filter, mem_Icc, ← pow_succ']
        exact ⟨p, ⟨⟨ge, (Nat.lt_pow_succ_log_self one_lt_two p).le⟩, hp⟩, hϖ⟩
    · exact mem_union_right _ (mem_biUnion.2 ⟨(p, j), mem_filter.2 ⟨mem, size⟩, hϖ⟩)
  · rintro _ ⟨p, j, hp, hj, le, cases, rfl⟩
    exact ⟨_, ⟨p, j, hp, hj, mod_cast le.trans hX, cases, rfl⟩, rfl⟩

variable (R O) in
theorem eventually_isSmall_mul : ∀ᶠ C in atTop, ∀ X D : ℕ, 2 ≤ X → D ≤ X →
    (∀ q, R.Good q → q ≤ X ^ 2 → O.HasSize (R.trace q 1) D) → IsSmall ((X : ℝ) ^ C)
      {a : ℚ_[R.ℓ] | ∃ q i, R.Good q ∧ q ≤ (X : ℝ) ^ 2 ∧ a = ↑(R.trace q 1 * O.monomials D i)} := by
  classical
  obtain ⟨c, small⟩ := O.exists_isSmall
  filter_upwards [IsModerate.eventually_le_pow
    (f := fun X => (X + (X ^ 2 + 1) * (X + Fintype.card O.σ * X) + 2) ^ c) (by moderate)]
    with C hC X D two le sizes
  refine small (A := {a | ∃ q, R.Good q ∧ q ≤ X ^ 2 ∧ a = R.trace q 1})
    (t := {q ∈ Iic (X ^ 2) | R.Good q}.biUnion fun q => O.poles (R.trace q 1)) (le_add_left ?_) ?_
    (hC X X (mod_cast two) (by norm_cast; omega)) (.inr ?_)
  · exact (card_biUnion_le_card_mul _ _ _ fun q hq =>
      ((sizes q (mem_filter.1 hq).2 (mem_Iic.1 (mem_filter.1 hq).1)).mono le).card_poles_le).trans
      (by grw [filter_subset, Nat.card_Iic])
  · rintro _ ⟨q, hq, le', rfl⟩
    exact ⟨(sizes q hq le').mono (le_add_right le), fun ϖ hϖ => mem_biUnion.2 ⟨q, by simp [*], hϖ⟩⟩
  · rintro _ ⟨q, i, hq, le', rfl⟩
    exact ⟨_, ⟨q, hq, mod_cast le', rfl⟩, _, (O.holds_monomials i).mono (le_add_right le) le_rfl, rfl⟩

theorem nonempty_rarePoles (sizes : ∀ x, R.SizesLE O x ((x + 2) ^ c₄)) :
    ∃ C, ∀ ε > 0, ∃ F, IsModerate F ∧
      ∀ᶠ x in atTop, F x < #(R.dyadicPoles O x) → Nonempty (R.RarePoles C ε (2 ^ x)) := by
  classical
  obtain ⟨D₀, _, sizes⟩ : ∃ D₀, IsModerate D₀ ∧ ∀ x, R.SizesLE O (x ^ 2) (D₀ x) :=
    ⟨fun x => (x ^ 2 + 2) ^ c₄, by moderate, fun x => sizes _⟩
  obtain ⟨c₁, keeps⟩ := O.exists_nearlyKeeps
  obtain ⟨c, c0, cancels⟩ := O.exists_card_filter_le
  obtain ⟨C, small, rank, length⟩ := ((eventually_isSmall_mul R O).and <|
    (IsModerate.eventually_le_pow
      (f := fun x => Fintype.card O.ι * (x * D₀ x + 1) ^ Fintype.card O.σ) (by moderate)).and <|
    IsModerate.eventually_le_pow (f := fun x => x * (x * (x * D₀ x + 1)) * (x + 1))
      (by moderate)).exists
  refine ⟨C, fun ε hε => ?_⟩
  obtain ⟨N, N0, hN⟩ := exists_nat_pos_inv_lt hε
  refine ⟨fun x => 2 * (x * 2) ^ (2 * c * N ^ 2) +
    (D₀ x + Fintype.card O.σ * D₀ x) * (4 * (2 * x + 1)) * (N * (x * (x * D₀ x + 1))) +
    x * (x * D₀ x + 1) * (D₀ x + Fintype.card O.σ * D₀ x), by moderate, ?_⟩
  filter_upwards [eventually_ge_atTop 4, eventually_ge_atTop N, eventually_ge_atTop (c₁ * N),
    eventually_ge_atTop (2 * c * N),
    IsModerate.eventually_le_two_pow (f := fun x => x * D₀ x) (by moderate)] with x four x₀ x₁ x₂ hD many
  have two : 2 ≤ 2 ^ x := Nat.le_self_pow (by omega) 2
  have log_le (k : ℕ) : log (2 ^ k) ≤ k := by
    grw [log_pow, log_two_lt_d9]; linarith [k.cast_nonneg (α := ℝ)]
  have four' : (4 : ℝ) ≤ x := mod_cast four
  have le_log : x / 2 ≤ log (2 ^ x) := by grw [log_pow, ← log_two_gt_d9]; linarith
  replace rank := rank x (log (2 ^ x)) (by linarith) (by linarith)
  replace length := length x (log (2 ^ x)) (by linarith) (by linarith)
  set D := x * D₀ x with eD
  set n := x * (D + 1) with en
  set m := Nat.log 2 x + 1
  have m0 : 0 < m := Nat.succ_pos _
  have size (q) (hq : R.Good q) (le : q ≤ (2 ^ x) ^ 2) : O.HasSize (R.trace q 1) (D₀ x) :=
    (sizes x).prime hq (le.trans (by rw [← pow_mul, sq]; gcongr <;> omega))
  have hW : weight {q ∈ Iic ((2 ^ x) ^ 2) | R.Good q} ≤ (4 * (2 * x + 1) : ℕ) := by
    push_cast
    refine Primes.sum_weight_le (u := 0) (by positivity) fun q hq => ?_
    rw [mem_filter, mem_Iic] at hq
    refine ⟨hq.2.1, by positivity, ?_⟩
    have le : (q : ℝ) ≤ (2 ^ x) ^ 2 := mod_cast hq.1
    grw [log_le_log (Nat.cast_pos.2 hq.2.1.pos) le, log_pow, log_le]
    simp
  obtain ⟨bad, card, cancels⟩ := cancels (m * (2 * c * N ^ 2)) (by positivity)
  have hm : 2 ^ m ≤ x * 2 := Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 (by omega))
  grw [pow_mul, hm] at card
  obtain ⟨t, sub, ϖ, ht, injective, mem⟩ := exists_rare (f := fun q => O.poles (R.trace q 1))
    (s := {p ∈ Icc (2 ^ x) (2 * 2 ^ x) | R.Good p}) (n := n) (Λ := N * n) bad
    (filter_subset_filter _ fun p hp => mem_Iic.2 ((mem_Icc.1 hp).2.trans (by rw [sq]; gcongr)))
    (fun q hq => (size q (mem_filter.1 hq).2 (mem_Iic.1 (mem_filter.1 hq).1)).card_poles_le) hW
    (by positivity) (lt_of_le_of_lt (by grw [card]) many)
  have keeps {a} (h : O.HasSize a (D₀ x)) : NearlyKeeps (O.monomials D) (2 ^ (N * n * m)) ε a :=
    (keeps h N0 (Nat.mul_le_mul_right _ x₁) ((Nat.mul_le_mul_right _ x₁).trans
      ((Nat.le_mul_of_pos_left n N0).trans (Nat.le_mul_of_pos_right _ m0)))).mono hN.le
  refine ⟨{
    ι := O.Index D, μ := O.monomials D, B := 2 ^ (N * n * m), primes := t
    regular := fun p => O.regular (ϖ p)
    independent := O.linearIndependent_monomials D
    one_le := one_le_pow₀ one_le_two
    mem := fun p hp => ⟨(mem_filter.1 (sub hp)).2, mod_cast mem_Icc.1 (mem_filter.1 (sub hp)).1⟩
    rank_le := by rwa [O.card_index]
    log_le := (log_le _).trans (le_trans (by gcongr; exact Nat.succ_le_succ (Nat.log_le_self ..)) length)
    le_card := (log_le _).trans (Nat.cast_le.2 (ht ▸ Nat.le_mul_of_pos_right x D.succ_pos))
    card_le := ?_
    keeps_one := keeps O.hasSize_one
    keeps := fun q hq le => keeps ((sizes x).prime hq ?_)
    cancels := fun ψ hψ ne => ?_
    rare := fun p hp => ⟨_, (mem p hp).2.2.trans ?_, fun q hq le out i => ?_⟩
    small := ?_ }⟩
  · grw [log_le_log (x := log (2 ^ x)) (y := 2 ^ m) (by linarith)
      ((log_le x).trans (mod_cast (Nat.lt_pow_succ_log_self one_lt_two x).le)), log_pow, log_pow, ← hN, ht]
    simp only [Nat.cast_mul]
    exact le_of_eq (by field_simp)
  · rify
    grw [le_pow_iff_log_le (mod_cast hq.1.pos) two_pos, le, log_pow, mul_pow, Nat.cast_pow]
    gcongr
    nlinarith [log_two_gt_d9, log_two_lt_d9]
  · have := cancels (a := fun p => R.trace p 1) injective (fun p hp => ⟨(mem p hp).1, (mem p hp).2.1⟩)
      ψ hψ ne
    grw [← hN, ht, le_inv_mul_iff₀ (by positivity), ← Nat.cast_mul, Nat.cast_le]
    refine Nat.le_of_mul_le_mul_left (c := 2 * c * N * m) ?_ (by positivity)
    have le : 2 * c * N * (D + 1) ≤ n := Nat.mul_le_mul_right _ x₂
    linarith [Nat.mul_le_mul_left (c * N * m) le]
  · grw [← hN, ht, Nat.cast_mul N, mul_inv, div_eq_mul_inv]
  · have le : q ≤ (2 ^ x) ^ 2 := mod_cast le
    exact (size q hq le).mul_mem_regular (Size.Order.isPole_of_mem (mem p hp).1).1
      (fun h => out (by simp [le, hq, h])) (O.holds_monomials i).mem_range
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using small (2 ^ x) D two hD fun q hq le =>
      (size q hq le).mono (Nat.le_mul_of_pos_left _ (by omega))

theorem BoundedConductor.frequently_rarePoles (h : R.BoundedConductor) (large : ¬R.SmallTraces) :
    ∃ C, ∀ ε > 0, ∃ᶠ X : ℝ in atTop, Nonempty (R.RarePoles C ε X) := by
  obtain ⟨O, c₄, sizes⟩ := h.exists_sizesLE
  refine (nonempty_rarePoles sizes).imp fun C hC ε pos none => ?_
  obtain ⟨F, hF, rare⟩ := hC ε pos
  refine large (smallTraces_of_isModerateSection_dyadicPoles sizes (hF.of_eventually_le ?_))
  filter_upwards [rare, (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually none] with x h h'
  exact not_lt.1 (mt h h')

end FontaineMazurTheory.Traces.Rep
