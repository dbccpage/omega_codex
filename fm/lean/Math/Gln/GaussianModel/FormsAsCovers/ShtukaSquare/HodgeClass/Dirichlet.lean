import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Place

noncomputable section
namespace FormsAsCovers.Blur.Hodge
open Grand Chain 𝔸 Filter Finset
open Matrix hiding vec
variable {n q : ℕ} [HasField n] [prime : Fact q.Prime]

theorem dirichlet {α : Type} [Fintype α] {w : α → ℚ_[q]} (h : ∀ a, ‖w a‖ ≤ 1) {o} (one : w o = 1) {L : ℕ} (p : 0 < L) (l : L ^ Fintype.card α < q) :
    ∃ (z : α → ℤ) (t : ℤ), z o ≠ 0 ∧ ∀ a, |(z a / q : ℝ)| ≤ (L : ℝ)⁻¹ ∧ ‖z a - t * w a‖ < 1 := by
  classical
  choose W near using fun a => exists_digit (h a)
  have P : (0 : ℝ) < L := mod_cast p
  have Q := q_pos (q := q)
  obtain ⟨s, -, t, -, z, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := (univ : Finset (Fin q))) (t := Fintype.piFinset fun _ : α => Ico (0 : ℤ) L)
    (f := fun t a => ⌊L * Int.fract (t.1 * (W a).1 / q : ℝ)⌋) (by simpa using l) fun t _ => Fintype.mem_piFinset.2 fun a =>
      mem_Ico.2 ⟨Int.floor_nonneg.2 (by positivity), Int.floor_lt.2 (mod_cast mul_lt_of_lt_one_right P (Int.fract_lt_one _))⟩
  set m := fun a => ⌊(s.1 * (W a).1 / q : ℝ)⌋ - ⌊(t.1 * (W a).1 / q : ℝ)⌋
  have k (a) : ‖(((s.1 - t.1) * (W a).1 - q * m a : ℤ) : ℚ_[q]) - (s.1 - t.1 : ℤ) * w a‖ < 1 := by
    rw [Int.cast_sub, sub_right_comm, Int.cast_mul, ← mul_sub]
    refine (ultra_sub _ _).trans_lt (max_lt ?_ (Padic.norm_intCast_lt_one_iff.2 (dvd_mul_right ..)))
    rw [norm_mul, norm_sub_rev, Int.cast_natCast]; exact mul_lt_one_of_nonneg_of_lt_one_right (Padic.norm_int_le_one _) (norm_nonneg _) (near a)
  refine ⟨_, _, fun e => z (digit_eq ?_), fun a => ⟨?_, k a⟩⟩
  · have := k o; rw [e, norm_sub_rev] at this; simpa [one] using this
  have := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun e a)
  rw [← mul_sub, abs_mul, abs_of_pos P, ← lt_inv_mul_iff₀ P, mul_one] at this
  refine le_of_eq_of_le (congrArg _ ?_) this.le
  simp only [m, Int.fract]; push_cast; rw [sub_div, mul_div_cancel_left₀ _ Q.ne']; ring

theorem sum_multIn {K : Type} [Field K] [CharZero K] (ι : Fld n →+* K) :
    ∑ a, (fieldBasisSign n a * ι (fieldBasis n a)) • multIn n K (fieldBasis n a) = (twistIn n K).1 * ((proj ι)ᵀ * proj ι) := by
  ext i j
  obtain ⟨⟨i, b⟩, rfl⟩ := (restrictionIndexEquiv n).surjective i
  obtain ⟨⟨j, d⟩, rfl⟩ := (restrictionIndexEquiv n).surjective j
  rw [val_twistIn, diagonal_mul]
  obtain rfl | z := eq_or_ne i j
  swap; · simp [Matrix.sum_apply, multIn_apply, mult_restrictionIndexEquiv, Matrix.mul_apply, proj_restrictionIndexEquiv, z, z.symm]
  have e (a) : (fieldBasis n).repr (fieldBasis n a * fieldBasis n d) b = fieldBasisSign n b * (fieldBasisSign n a * (fieldBasis n).repr (fieldBasis n b * fieldBasis n d) a) := by
    rw [← fieldLinearForm_mul_basis, mul_comm (_ * _) (fieldBasis n a), mul_comm (fieldBasis n b), ← mul_assoc (fieldBasis n a), fieldLinearForm_mul_basis, ← mul_assoc]; simp
  have := congrArg (fieldBasisSign n b * ι ·) ((fieldBasis n).sum_repr (fieldBasis n b * fieldBasis n d))
  simp only [map_sum, Rat.smul_def, map_mul, map_ratCast, Finset.mul_sum] at this
  simp [Matrix.sum_apply, multIn_apply, mult_restrictionIndexEquiv, Matrix.mul_apply, proj_restrictionIndexEquiv]
  refine (sum_congr rfl fun a _ => ?_).trans this
  rw [e a]; obtain k | k := fieldBasisSign_eq n a <;> simp [k] <;> ring

def Shrinks (ι : Fld n →+* ℚ_[q]) (ε : ℝ) : Prop := ∃ b, ∀ x, ‖real ((multGL n b).1 *ᵥ x)‖ ≤ ε * ‖real x‖ ∧
  (finite x ∈ lattice (Fin n) 1 → ‖part ι x‖ < 1 → finite ((multGL n b).1 *ᵥ x) ∈ lattice (Fin n) 1)

variable (n) in
theorem eventually_shrinks {ε : ℝ} (p : 0 < ε) : ∀ᶠ q in atTop, ∀ [Fact q.Prime] (ι : Fld n →+* ℚ_[q]), Shrinks ι ε := by
  let M (a) := multIn n 𝔸 (fieldBasis n a)
  obtain ⟨N, o, den⟩ := (divisible_ne_zero.and <| eventually_all.2 fun a => eventually_all.2 fun i => eventually_all.2 fun j => eventually_mem_multiples (M a i j).2).exists
  have o : (N : ℚ) ≠ 0 := mod_cast o
  obtain ⟨L, l, pos⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (∑ a, N * ‖realMap (M a)‖)).eventually_le_const p).and (eventually_gt_atTop 0)).exists
  filter_upwards [eventually_isClean n, eventually_gt_atTop (L ^ fdeg n)] with q h large prime ι
  have h := h ι
  let w (a) := fieldBasisSign n a * ι (fieldBasis n a)
  obtain ⟨z, t, ne, k⟩ := dirichlet (w := w) (fun a => by obtain k | k := fieldBasisSign_eq n a <;> simp [w, k, h.basis]) (o := 0) (by simp [w]) pos (by simpa using large)
  refine ⟨.mk0 (∑ a, (z a / q * N : ℚ) • fieldBasis n a) fun e => ?_, fun x => ?_⟩
  · simpa [ne, o, prime.out.ne_zero] using Fintype.linearIndependent_iff.1 (fieldBasis n).linearIndependent _ e 0
  rw [show (multGL n _).1 *ᵥ x = ∑ a, (z a / q : ℚ) • (N : ℚ) • M a *ᵥ x by simp only [val_multGL, Units.val_mk0, map_sum, map_smul, sum_mulVec, smul_mulVec, mul_smul, M]]
  refine ⟨?_, fun m small => mem_lattice_one.2 fun j => mem_Zhat_iff.2 fun r _ => ?_⟩
  · grw [← l]; rw [sum_div, Finset.sum_mul, map_sum]
    refine norm_sum_le_of_le _ fun a _ => ?_
    simp only [map_smul, real_mulVec]; simp only [← Rat.cast_smul_eq_qsmul ℝ, norm_smul]; push_cast
    rw [Real.norm_natCast, Real.norm_eq_abs]; grw [(k a).1, (realMap (M a)).le_opNorm]; exact le_of_eq (by ring)
  let v (a) := N * ev r ((M a *ᵥ x) j).2
  have u (a) : ‖v a‖ ≤ 1 := by
    have : finite (M a *ᵥ x) ∈ lattice (Fin n) ((N : ℚ)⁻¹ * 1) := by rw [finite_mulVec]; exact mulVec_mem_lattice (den a) m
    simpa [v] using mem_Zhat_iff.1 (mem_lattice_one.1 ((smul_mem_lattice_iff o).2 this) j) r
  rw [show ev r (finite (∑ a, (z a / q : ℚ) • (N : ℚ) • M a *ᵥ x) j) = (∑ a, z a * v a) / q by
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, ev_smul, sum_div]; simp [v, div_mul_eq_mul_div], norm_div]
  obtain rfl | d := eq_or_ne r q
  swap
  · rw [Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out prime.out).2 d), div_one]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun a _ => (norm_mul_le_of_le (Padic.norm_int_le_one _) (u a)).trans (by simp)
  have e : ∑ a, w a * v a = N * (restrictionCoordinateSign n j * ((proj ι)ᵀ *ᵥ part ι x) j) := by
    have := congrArg (fun M => (M *ᵥ fun j => ev r (x j).2) j) (sum_multIn ι)
    simp only [← mulVec_mulVec, twistIn_mulVec, sum_mulVec, smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [part_apply, ← this, Finset.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_left_comm, ← map_multIn n ((ev r).comp (.snd ℝ 𝔸f))]; congr 2; exact ((ev r).comp (.snd ℝ 𝔸f)).map_mulVec ..
  rw [Padic.norm_p, div_inv_eq_mul, mul_comm, ← norm_lt_one_iff,
    show ∑ a, z a * v a = (fun a => z a - t * w a) ⬝ᵥ v + t * ∑ a, w a * v a by simp [dotProduct, sub_mul, Finset.mul_sum, mul_assoc], e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((norm_dot_le _ _).trans_lt ?_) ?_)
  · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) ((pi_norm_lt_iff one_pos).2 fun a => (k a).2) ((pi_norm_le_iff_of_nonneg zero_le_one).2 u)
  simp only [norm_mul]
  grw [Padic.norm_int_le_one, Padic.norm_int_le_one, IsUltrametricDist.norm_natCast_le_one, norm_le_pi_norm _ j, norm_mulVec_le (M := (proj ι)ᵀ) fun i j => h.norm_proj j i]
  simpa using small

end FormsAsCovers.Blur.Hodge
