import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.LargeSieve.BesselAdditiveLargeSieve

noncomputable section

namespace SteinbergRankThree.Analysis.Sieve.Hybrid

open Finset ComplexConjugate Automorphic.Fourth.Large
open scoped Real Classical

variable {ι ι' J κ : Type} {s : Finset ι} {s' : Finset ι'} {t : Finset J} {M : ι → J → ℂ} {C D : ℝ}

theorem pull (h : Bessel s t M C) (p : 0 ≤ D) (χ : ι' → ι) (z : ι' → ℂ) (m : ∀ i ∈ s', χ i ∈ s)
    (le : ∀ u ⊆ s', ∀ i ∈ u, (∀ k ∈ u, χ k = χ i) → ∑ k ∈ u, ‖z k‖ ^ 2 ≤ D) : Bessel s' t (fun i n => M (χ i) n * z i) (D * C) := fun b => by
  grw [mul_assoc, ← h b, mul_sum, ← sum_fiberwise_of_maps_to m]
  refine sum_le_sum fun a _ => ?_
  simp only [← mul_assoc, ← sum_mul, norm_mul, mul_pow]
  rw [sum_congr rfl fun i k => by rw [(mem_filter.1 k).2], ← mul_sum, mul_comm]
  gcongr
  obtain e | ⟨i, e⟩ := eq_empty_or_nonempty {i ∈ s' | χ i = a}
  · simpa [e]
  · exact le _ (filter_subset ..) i e (by simp_all)

theorem columns (h : Bessel s t M C) (p : 0 ≤ C) (z : J → ℂ) (le : ∀ n ∈ t, ‖z n‖ ≤ 1) : Bessel s t (fun i n => z n * M i n) C := fun b => by
  simp only [← mul_assoc]
  refine (h _).trans ?_
  gcongr with n m
  grw [norm_mul, le n m, mul_one]

theorem tensor [Fintype κ] {E : ι' → κ → ℂ} (h : Bessel s' univ E D) (p : 0 ≤ D) (k : J → κ)
    (cell : ∀ u ⊆ t, ∀ m ∈ u, (∀ n ∈ u, k n = k m) → Bessel s u M C) : Bessel (s ×ˢ s') t (fun i n => M i.1 n * E i.2 (k n)) (D * C) := fun b => by
  have this (a) : Bessel s {n ∈ t | k n = a} M C := by
    obtain e | ⟨i, e⟩ := eq_empty_or_nonempty {n ∈ t | k n = a}
    · simp [e, Bessel]
    · exact cell _ (filter_subset ..) i e (by simp_all)
  grw [mul_assoc, ← sum_fiberwise t k, mul_sum, ← sum_le_sum fun a _ => this a b, sum_comm, mul_sum, sum_product]
  refine sum_le_sum fun i _ => le_trans (le_of_eq ?_) (h _)
  congr! 3 with j
  simp only [← sum_fiberwise t k, sum_mul, mul_assoc]
  exact sum_congr rfl fun a _ => sum_congr rfl fun n m => by rw [(mem_filter.1 m).2]

theorem orthogonal [Fintype κ] (L : κ → ℕ) [∀ w, NeZero (L w)] :
    Bessel univ univ (fun m k : ∀ w, ZMod (L w) => ∏ w, ZMod.stdAddChar (m w * k w)) (∏ w, L w) := bessel_of_orthogonal fun a _ b _ => by
  simp only [map_prod, ← prod_mul_distrib, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
  rw [← Fintype.prod_sum fun w m => ZMod.stdAddChar (m * (a w - b w))]
  simp [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _), sub_eq_zero, prod_ite_zero, funext_iff]

theorem near_of_floor {L : ℕ} {a b : ℝ} (l : (2 : ℝ) ≤ L) (ha : |a| ≤ L / 4) (hb : |b| ≤ L / 4) (e : (⌊a⌋ : ZMod L) = ⌊b⌋) : |a - b| < 1 := by
  refine Int.abs_sub_lt_one_of_floor_eq_floor (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 e) ?_)).symm
  rify
  rw [abs_le] at ha hb
  rw [abs_lt]
  constructor <;> linarith [Int.floor_le a, Int.floor_le b, Int.lt_floor_add_one a, Int.lt_floor_add_one b]

theorem gallagher (κ : Type) [Fintype κ] : ∃ K ≥ (0 : ℝ), ∀ {ι ι' J : Type} {s : Finset ι} {s' : Finset ι'} {t : Finset J} {M} {C D : ℝ}
    (P T : κ → ℝ) (x : J → κ → ℝ) (χ : ι' → ι) (ξ : ι' → κ → ℝ), 0 ≤ C → 0 ≤ D → (∀ w, 1 ≤ P w) → (∀ w, 1 ≤ T w) →
    (∀ n ∈ t, ∀ w, |x n w| ≤ P w) → (∀ i ∈ s', χ i ∈ s) → (∀ i ∈ s', ∀ w, |ξ i w| ≤ T w) →
    (∀ u ⊆ t, ∀ m ∈ u, (∀ n ∈ u, ∀ w, T w * |x n w - x m w| ≤ 1) → Bessel s u M C) →
    (∀ u ⊆ s', ∀ i ∈ u, (∀ k ∈ u, χ k = χ i ∧ ∀ w, P w * |ξ k w - ξ i w| < 1) → #u ≤ D) →
      Bessel s' t (fun i n => M (χ i) n * cis (∑ w, ξ i w * x n w)) (K * D * (∏ w, P w) * (∏ w, T w) * C) := by
  refine ⟨(4 * (1 + 2 * 8) ^ 2) ^ Fintype.card κ * (4 * (1 + 2 * 1) ^ 2) ^ Fintype.card κ * 9 ^ Fintype.card κ, by positivity, ?_⟩
  intro ι ι' J s s' t M C D P T x χ ξ c d hP hT hx hχ hξ cell few
  have p (w) : 0 < P w := one_pos.trans_le (hP w)
  have one (w) := one_le_mul_of_one_le_of_one_le (hP w) (hT w)
  obtain ⟨L, lo, up⟩ : ∃ L : κ → ℕ, (∀ w, 8 * (P w * T w) ≤ L w) ∧ ∀ w, L w ≤ 9 * (P w * T w) :=
    ⟨_, fun w => Nat.le_ceil _, fun w => by linarith [one w, Nat.ceil_lt_add_one (a := 8 * (P w * T w)) (by linarith [one w])]⟩
  have two (w) : (2 : ℝ) ≤ L w := by linarith [one w, lo w]
  have l (w) : (0 : ℝ) < L w := two_pos.trans_le (two w)
  have _ (w) : NeZero (L w) := ⟨mod_cast (l w).ne'⟩
  let α i w := P w * ξ i w
  let β n w := L w / (2 * π) * (x n w / P w)
  have ha (i) (m : i ∈ s') (w) : |α i w| ≤ L w / 4 := by rw [abs_mul, abs_of_pos (p w)]; nlinarith [lo w, l w, p w, hξ i m w]
  have hp (w n) (m : n ∈ t) : |x n w / P w| ≤ 1 := by rw [abs_div, abs_of_pos (p w), div_le_one (p w)]; exact hx n m w
  have hb (n) (m : n ∈ t) (w) : |β n w| ≤ L w / 4 := by
    grw [abs_mul, hp w n m, mul_one, abs_of_nonneg (by positivity)]; gcongr; linarith [Real.two_le_pi]
  have h := tensor (s := s) (t := t) (M := M) (C := C) (orthogonal L) (by positivity) (fun n w => ⌊β n w⌋) fun u sub m a e => cell u sub m a fun n b w => by
    have := near_of_floor (two w) (hb n (sub b) w) (hb m (sub a) w) (congrFun (e n b) w)
    have p := p w
    simp only [β, ← mul_sub, ← sub_div] at this
    rw [abs_mul, abs_of_nonneg (by positivity), abs_div, abs_of_pos p] at this
    grw [Real.pi_le_four, ← lo w] at this
    exact le_trans (le_of_eq (by field_simp; ring)) this.le
  replace h := pull (s' := s') h d (fun i => (χ i, fun w => ⌊α i w⌋)) 1 (by simpa) fun u sub i a e => by
    simpa using few u sub i a fun k b => ⟨congrArg Prod.fst (e k b), fun w => by
      simpa [α, ← mul_sub, abs_of_pos (p w)] using near_of_floor (two w) (ha k (sub b) w) (ha i (sub a) w) (congrArg (·.2 w) (e k b))⟩
  replace h := h.waves (by positivity) zero_le_one (T := 1) (u := fun w i => Int.fract (α i w)) (by simp)
    (fun _ _ _ => Int.abs_fract.trans_le (Int.fract_lt_one _).le) hp univ
  replace h := h.waves (P := 8) (by positivity) (by simp) (T := 1) (u := fun w i => ⌊α i w⌋ / L w) (p := fun w n => 2 * π * Int.fract (β n w)) (by simp)
    (fun w i m => by
      have := abs_le.1 (ha i m w)
      rw [abs_div, abs_of_pos (l w), Pi.one_apply, div_le_one (l w), abs_le]
      constructor <;> linarith [two w, Int.floor_le (α i w), Int.lt_floor_add_one (α i w)])
    (fun w n _ => by grw [abs_of_nonneg (by positivity), Int.fract_lt_one, Real.pi_le_four]; norm_num) univ
  refine (h.rows (D := 1) fun i _ => ⟨1, by simp, fun n _ => ?_⟩).mono ?_
  · simp only [← Int.cast_mul, ZMod.stdAddChar_coe, Pi.one_apply, mul_one, Complex.ofReal_one, one_pow, div_one, mul_assoc (M _ _), cis, ← Complex.exp_sum,
      ← Complex.exp_add, Complex.ofReal_sum, sum_mul, ← sum_add_distrib]
    congr! 3 with w
    have : (P w : ℂ) ≠ 0 := mod_cast (p w).ne'
    have : (L w : ℂ) ≠ 0 := NeZero.ne _
    simp only [Int.fract]
    generalize ⌊α i w⌋ = a, ⌊β n w⌋ = b
    simp only [α, β]; push_cast; field_simp; ring
  · have : ∏ w, (L w : ℝ) ≤ ∏ w, 9 * (P w * T w) := by gcongr with w; exact up w
    grw [this]
    simp only [prod_mul_distrib, prod_const, card_univ]
    exact le_of_eq (by ring)

end SteinbergRankThree.Analysis.Sieve.Hybrid
