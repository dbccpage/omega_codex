import Gln.Reciprocity.FontaineMazur.Local.Periods.PeriodRing
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

open PeriodRingTheory Filter Topology WittVector Finset

namespace FontaineMazurTheory.Local.Periods

variable {ℓ : ℕ} [Fact ℓ.Prime] {i j : ℕ} {x P : Bmax ℓ}

local notation "ι" => ιb ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)
local notation "val" => ev ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)

theorem norm_ev_root (i j : ℕ) : ‖val i (root ℓ j)‖ = ‖root ℓ j‖ ^ ℓ ^ i := by
  rw [root, ev_teich, norm_pow, norm_ιb_teichmuller]

theorem norm_root_pow (j : ℕ) : ‖root ℓ j‖ ^ ℓ ^ j = ‖(ℓ : PadicComplexCompletion ℓ)‖ := by rw [← norm_pow, root_pow, norm_root_zero]

theorem norm_root_pos (j : ℕ) : 0 < ‖root ℓ j‖ :=
  (norm_nonneg _).lt_of_ne' fun h => (norm_ell_pos (ℓ := ℓ)).ne' <| by
    rw [← norm_root_pow j, h, zero_pow (NeZero.ne _)]

theorem strictAnti_norm_root_pow (j : ℕ) : StrictAnti fun i : ℕ => ‖root ℓ j‖ ^ ℓ ^ i := fun _ _ h =>
  pow_lt_pow_right_of_lt_one₀ (norm_root_pos (ℓ := ℓ) j) (norm_root_lt (ℓ := ℓ) j)
    (Nat.pow_lt_pow_right (Fact.out : ℓ.Prime).one_lt h)

theorem root_dvd_root (h : i ≤ j) : root ℓ j ∣ root ℓ i := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [← root_succ_pow j] at ih; exact (dvd_pow_self _ (NeZero.ne ℓ)).trans ih

variable (ℓ) in
def xi (i : ℕ) : Bmax ℓ := ℓ - root ℓ i

theorem ev_xi_self (i : ℕ) : val i (xi ℓ i) = 0 := by
  rw [xi, map_sub, map_natCast, root, ev_teich, ← map_pow, tiltRoot_pow₃, sharp_pFlat₂, sub_self]

theorem le_norm_ev_xi (h : i ≠ j) : ‖(ℓ : PadicComplexCompletion ℓ)‖ ≤ ‖val i (xi ℓ j)‖ := by
  rw [xi, map_sub, map_natCast, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm]
  · exact le_max_left ..
  · rw [norm_neg, norm_ev_root, ← norm_root_pow j]
    exact (strictAnti_norm_root_pow (ℓ := ℓ) j).injective.ne h.symm

theorem ev_xi_ne_zero (h : i ≠ j) : val i (xi ℓ j) ≠ 0 :=
  norm_pos_iff.1 ((norm_ell_pos (ℓ := ℓ)).trans_le (le_norm_ev_xi (ℓ := ℓ) h))

theorem norm_xi_le (i : ℕ) : ‖xi ℓ i‖ ≤ 1 :=
  (norm_sub_le_max' _ _).trans (max_le norm_p_tiltCompletion_lt_one.le (norm_root_lt (ℓ := ℓ) i).le)

theorem le_norm_xi (i : ℕ) : ‖root ℓ i‖ ≤ ‖xi ℓ i‖ := by
  have := norm_ιb_add_mul (C := PadicComplexCompletion ℓ) (rt i (pFlat₂ ℓ ℤ_[ℓ] ℚ_[ℓ])) (-1)
  rw [neg_one_mul, ← sub_eq_add_neg, map_sub, map_natCast] at this
  rw [xi, norm_sub_rev, root, this, norm_ιb_teichmuller]
  exact le_max_left ..

theorem le_norm_prod_xi (s : Finset ℕ) : ‖(ℓ : PadicComplexCompletion ℓ)‖ ^ 2 ≤ ‖∏ i ∈ s, xi ℓ i‖ := by
  have key (n : ℕ) : ‖(ℓ : PadicComplexCompletion ℓ)‖ ^ 2 ≤ (∏ i ∈ range n, ‖xi ℓ i‖) * ‖root ℓ n‖ ^ 2 := by
    induction n with
    | zero => simp [norm_root_zero]
    | succ n ih =>
      refine ih.trans ?_
      rw [prod_range_succ, mul_assoc, sq]
      gcongr _ * (?_ * ?_)
      · exact le_norm_xi n
      · rw [← root_succ_pow n, norm_pow]
        exact pow_le_pow_of_le_one (norm_nonneg _) (norm_root_lt (ℓ := ℓ) _).le (Fact.out : ℓ.Prime).two_le
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  grw [key n, (norm_root_lt (ℓ := ℓ) n).le, one_pow, mul_one, norm_prod]
  exact prod_le_prod_of_subset_of_le_one₀ hn (fun _ _ => norm_nonneg _) fun i _ _ => norm_xi_le i

theorem xi_dvd (h : val i x = 0) : xi ℓ i ∣ x := by
  refine (isClosed_dvd (xi ℓ i)).closure_subset (Metric.mem_closure_iff.2 fun ε pos => ?_)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one pos (norm_p_tiltCompletion_lt_one (p := ℓ) (R := PadicAlgClosureIntegers₄ ℓ) (C := PadicComplexCompletion ℓ))
  obtain ⟨g, hg⟩ := exists_near_xi_mul (sharp_pFlat₂ ℓ ℤ_[ℓ] ℚ_[ℓ]) i (k := k) (x := x) (by rw [h, norm_zero]; positivity)
  refine ⟨_, ⟨-g, ?_⟩, (dist_eq_norm _ _).trans_lt (hg.trans_lt hk)⟩
  rw [xi, root, map_sub, map_natCast]; ring

theorem prod_xi_dvd (s : Finset ℕ) (h : ∀ i ∈ s, val i x = 0) : ∏ i ∈ s, xi ℓ i ∣ x := by
  induction s using Finset.induction generalizing x with
  | empty => simp
  | insert j s hj ih =>
    obtain ⟨y, rfl⟩ := xi_dvd (h j (mem_insert_self ..))
    rw [prod_insert hj]
    refine mul_dvd_mul_left _ (ih fun i hi => ?_)
    have := h i (mem_insert_of_mem hi)
    rw [map_mul, mul_eq_zero] at this
    exact this.resolve_left (ev_xi_ne_zero (ℓ := ℓ) (ne_of_mem_of_not_mem hi hj))

theorem exists_interpolant (s : Finset ℕ) (z : ℕ → PadicComplexCompletion ℓ) (h : ∀ i ∈ s, ‖z i‖ ≤ ‖(ℓ : PadicComplexCompletion ℓ)‖ ^ #s) :
    ∃ a : Bmax ℓ, ‖a‖ ≤ 1 ∧ ∀ i ∈ s, val i a = z i := by
  have pos := norm_ell_pos (ℓ := ℓ)
  induction s using Finset.induction generalizing z with
  | empty => exact ⟨0, by simp⟩
  | insert j s hj ih =>
    rw [card_insert_of_notMem hj, forall_mem_insert] at h
    obtain ⟨a, le, same, all⟩ : ∃ a : Bmax ℓ, ‖a‖ ≤ 1 ∧ val j a = z j ∧ ∀ i, ‖val i a‖ ≤ ‖(ℓ : PadicComplexCompletion ℓ)‖ ^ (#s + 1) := by
      obtain ⟨c, hc⟩ := exists_sharp (p := ℓ) (R := PadicAlgClosureIntegers₄ ℓ) (z j / ℓ ^ (#s + 1))
        (by rw [norm_div, norm_pow]; exact div_le_one_of_le₀ h.1 (by positivity))
      refine ⟨ι (ℓ ^ (#s + 1) * teichmuller ℓ (rt j c)), norm_ιb_le _, ?_, fun i => ?_⟩ <;>
        simp only [map_mul, map_pow, map_natCast, ev_teich]
      · rw [← map_pow, tiltRoot_pow₃, hc, mul_div_cancel₀ _ (pow_ne_zero _ (norm_pos_iff.1 pos))]
      · grw [← map_pow, norm_mul, norm_sharp_le, mul_one, norm_pow]
    obtain ⟨b, le', hb⟩ := ih (fun i => (z i - val i a) / val i (xi ℓ j)) fun i hi => by
      grw [norm_div, ← le_norm_ev_xi (ℓ := ℓ) (ne_of_mem_of_not_mem hi hj), div_le_iff₀ pos, ← pow_succ]
      exact (norm_sub_le_max' _ _).trans (max_le (h.2 i hi) (all i))
    refine ⟨a + xi ℓ j * b, (IsUltrametricDist.norm_add_le_max ..).trans (max_le le ?_), ?_⟩
    · grw [norm_mul, le', mul_one, norm_xi_le]
    · simp only [forall_mem_insert, map_add, map_mul, ev_xi_self, zero_mul, add_zero, same, true_and]
      intro i hi
      rw [hb i hi, mul_div_cancel₀ _ (ev_xi_ne_zero (ℓ := ℓ) (ne_of_mem_of_not_mem hi hj)), add_sub_cancel]

theorem ev_fr_iterate (i n : ℕ) (x : Bmax ℓ) : val i (fr^[n] x) = val (i + n) x := by
  rw [ev_apply, ev_apply, Function.iterate_add_apply]

theorem ev_algebraMap (i : ℕ) (c : ℚ_[ℓ]) : val i (algebraMap _ _ c) = qC ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ) c := by
  rw [ev_apply, Function.iterate_fixed (fr_algebraMap c), jB_algebraMap_eq_qp]; rfl

def IsRecurrent (P : Bmax ℓ) : Prop := P ∈ Submodule.span ℚ_[ℓ] (Set.range fun a : ℕ => fr^[a + 1] P)

theorem eventually_exists_next (h : x ∈ Submodule.span ℚ_[ℓ] (Set.range fun a : ℕ => fr^[a + 1] P)) :
    ∀ᶠ b in atTop, ∀ i, ∃ a < b, ‖(ℓ : PadicComplexCompletion ℓ)‖ ^ b * ‖val i x‖ ≤ ‖val (i + (a + 1)) P‖ := by
  have lt := norm_ell_lt (ℓ := ℓ)
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a, rfl⟩ := h
    filter_upwards [eventually_gt_atTop a] with b hb i
    exact ⟨a, hb, by grw [lt.le, one_pow, one_mul, ev_fr_iterate]⟩
  | zero => filter_upwards [eventually_gt_atTop 0] with b hb i using ⟨0, hb, by simp⟩
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy] with b hx hy i
    rw [map_add]
    rcases le_max_iff.1 (IsUltrametricDist.norm_add_le_max (val i x) (val i y)) with h | h
    · exact (hx i).imp fun a k => ⟨k.1, by grw [h, k.2]⟩
    · exact (hy i).imp fun a k => ⟨k.1, by grw [h, k.2]⟩
  | smul c x _ hx =>
    obtain ⟨b₀, hx⟩ := hx.exists
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) lt).mul_const ‖qC ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ) c‖
    rw [zero_mul] at this
    filter_upwards [eventually_gt_atTop b₀, this.eventually_le_const (pow_pos (norm_ell_pos (ℓ := ℓ)) b₀)] with b hb le i
    refine (hx i).imp fun a k => ⟨k.1.trans hb, ?_⟩
    grw [Algebra.smul_def, map_mul, ev_algebraMap, norm_mul, ← mul_assoc, le, k.2]

theorem IsRecurrent.exists_poles (hP : IsRecurrent P) (ne : val 0 P ≠ 0) :
    ∃ b : ℕ, ∀ h : ℕ, ∃ s : Finset ℕ, #s = h ∧ ∀ i ∈ s, i ≤ b * h ∧ ‖(ℓ : PadicComplexCompletion ℓ)‖ ^ (b * h) ≤ ‖val i P‖ := by
  have lt := norm_ell_lt (ℓ := ℓ)
  obtain ⟨b, next, first⟩ := ((eventually_exists_next hP).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) lt).eventually_le_const (norm_pos_iff.2 ne))).exists
  choose a ha next using next
  obtain ⟨f, f0, fs⟩ : ∃ f : ℕ → ℕ, f 0 = 0 ∧ ∀ n, f (n + 1) = f n + (a (f n) + 1) :=
    ⟨Nat.rec 0 fun _ i => i + (a i + 1), rfl, fun _ => rfl⟩
  have key (n : ℕ) : f n ≤ b * (n + 1) ∧ ‖(ℓ : PadicComplexCompletion ℓ)‖ ^ (b * (n + 1)) ≤ ‖val (f n) P‖ := by
    induction n with
    | zero => simpa [f0] using first
    | succ n ih =>
      rw [fs, mul_add_one b (n + 1)]
      exact ⟨add_le_add ih.1 (ha _), by grw [pow_add, ih.2, mul_comm, next]⟩
  have mono : StrictMono f := strictMono_nat_of_lt_succ fun n => by rw [fs]; omega
  refine ⟨b, fun h => ⟨(range h).image f, by rw [card_image_of_injective _ mono.injective, card_range], ?_⟩⟩
  simp only [forall_mem_image, mem_range]
  intro n hn
  have le : b * (n + 1) ≤ b * h := Nat.mul_le_mul_left _ hn
  exact ⟨(key n).1.trans le, (pow_le_pow_of_le_one (norm_nonneg _) lt.le le).trans (key n).2⟩

structure IsBezout (P : Bmax ℓ) (j h : ℕ) (a y z : Bmax ℓ) : Prop where
  norm_a : ‖a‖ ≤ ‖(ℓ : PadicComplexCompletion ℓ)‖
  norm_y : ‖y‖ ≤ ‖(ℓ : PadicComplexCompletion ℓ)‖
  norm_z : ‖z‖ ≤ 1
  dvd_a : root ℓ j ∣ a
  dvd_y : root ℓ j ∣ y
  eq : a * P + (ℓ ^ j + y) * twoPiI ℓ = ℓ ^ (j + h) * z

attribute [local irreducible] root xi twoPiI ev in
theorem exists_isBezout (le : ‖P‖ ≤ 1) (s : Finset ℕ) (n : ℕ) (hs : ∀ i ∈ s, i ≤ n ∧ ‖(ℓ : PadicComplexCompletion ℓ)‖ ^ n ≤ ‖val i P‖) :
    ∃ a y z, IsBezout P (n + 4) #s a y z := by
  have pos := norm_ell_pos (ℓ := ℓ)
  have lt := (norm_ell_lt (ℓ := ℓ)).le
  have hB : ‖(ℓ : Bmax ℓ)‖ ≤ ‖(ℓ : PadicComplexCompletion ℓ)‖ := norm_p_tiltCompletion_le
  have hr := (norm_root_lt (ℓ := ℓ) (n + 4)).le
  have big (i) (hi : i ∈ s) : ‖(ℓ : PadicComplexCompletion ℓ)‖ ^ (n + 1) ≤ ‖val i (root ℓ (n + 4) * P)‖ := by
    rw [map_mul, norm_mul, pow_succ', norm_ev_root]
    gcongr ?_ * ?_
    · rw [← norm_root_pow (n + 4)]
      exact (strictAnti_norm_root_pow (ℓ := ℓ) _).antitone ((hs i hi).1.trans le_self_add)
    · exact (hs i hi).2
  obtain ⟨a, na, ha⟩ := exists_interpolant (ℓ := ℓ) s (fun i => (ℓ : PadicComplexCompletion ℓ) ^ (#s + (n + 1)) / val i (root ℓ (n + 4) * P)) fun i hi => by
    grw [norm_div, ← big i hi, div_le_iff₀ (by positivity), ← pow_add, norm_pow]
  have zero (i) (hi : i ∈ s) : val i ((ℓ : Bmax ℓ) ^ (#s + (n + 1)) - a * (root ℓ (n + 4) * P)) = 0 := by
    have ne := (pow_pos pos (n + 1)).trans_le (big i hi)
    rw [norm_pos_iff] at ne
    rw [RingHom.map_sub, RingHom.map_mul, RingHom.map_pow, map_natCast (val i), ha i hi, div_mul_cancel₀ _ ne, sub_self]
  obtain ⟨b, hb⟩ := prod_xi_dvd (ℓ := ℓ) s zero
  obtain ⟨z, hz⟩ := prod_xi_dvd (ℓ := ℓ) (x := twoPiI ℓ) s fun i _ => ev_twoPiI i
  obtain ⟨c, hc⟩ : root ℓ (n + 4) ∣ ∏ i ∈ s, xi ℓ i - ℓ ^ #s := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, ← prod_const, map_prod, map_prod]
    refine prod_congr rfl fun i hi => ?_
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, xi, sub_sub_cancel_left, dvd_neg]
    exact root_dvd_root ((hs i hi).1.trans le_self_add)
  have nb : ‖(ℓ : PadicComplexCompletion ℓ)‖ ^ 2 * ‖b‖ ≤ 1 := by
    grw [le_norm_prod_xi (ℓ := ℓ) s, ← norm_mul, ← hb, norm_sub_le_max', norm_mul, norm_mul, norm_pow, na, hr, le, hB, lt]
    simp
  have nz : ‖z‖ ≤ ‖(ℓ : PadicComplexCompletion ℓ)‖ := by
    refine le_of_mul_le_mul_left ?_ (pow_pos pos 2)
    grw [← pow_succ, ← norm_twoPiI, hz, norm_mul, le_norm_prod_xi (ℓ := ℓ) s]
  refine ⟨root ℓ (n + 4) * (ℓ ^ 3 * a * z), ℓ ^ 3 * b - ℓ ^ (n + 4), z, ?_, ?_, nz.trans lt, dvd_mul_right .., ?_, ?_⟩
  · simp only [norm_mul, norm_pow]
    grw [hr, hB.trans lt, na, nz]
    simp
  · grw [norm_sub_le_max', norm_mul, norm_pow, norm_pow, hB]
    exact max_le (by nlinarith) (pow_le_of_le_one pos.le lt (by omega))
  · refine ((isUnit_ell (ℓ := ℓ)).pow #s).dvd_mul_left.1 ⟨-ℓ ^ 3 * (a * P + c * b), ?_⟩
    linear_combination (-ℓ ^ 3 : Bmax ℓ) * hb - ℓ ^ 3 * b * hc
  · linear_combination (-ℓ ^ 3 : Bmax ℓ) * z * hb + ℓ ^ 3 * b * hz

theorem IsRecurrent.exists_isBezout (hP : IsRecurrent P) (le : ‖P‖ ≤ 1) (ne : val 0 P ≠ 0) :
    ∃ b > 0, ∀ h : ℕ, ∃ a y z, IsBezout P (b * h) h a y z := by
  have lt := (norm_ell_lt (ℓ := ℓ)).le
  obtain ⟨b, hb⟩ := hP.exists_poles ne
  refine ⟨b + 4, by omega, ?_⟩
  rintro (_ | h)
  · exact ⟨0, 0, twoPiI ℓ, by simp, by simp, (norm_twoPiI_le (ℓ := ℓ)).trans lt, dvd_zero _, dvd_zero _, by simp⟩
  obtain ⟨s, card, hs⟩ := hb (h + 1)
  have := Periods.exists_isBezout le s (b * (h + 1) + 4 * h) fun i hi =>
    ⟨(hs i hi).1.trans le_self_add, (pow_le_pow_of_le_one (norm_nonneg _) lt le_self_add).trans (hs i hi).2⟩
  rwa [card, show b * (h + 1) + 4 * h + 4 = (b + 4) * (h + 1) by ring] at this

end FontaineMazurTheory.Local.Periods
