import Gln.GaussianModel.Foundations.SlidingFunctions.MaximumPrinciple.Cube

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Max
open GaussianFoundations.Flag GaussianFoundations.Motives Finset Real Matrix Polynomial
variable {L : Lin} [World L] {ℓ N n m : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  {Φ : Z → ℝ} {β K K' η ξ : ℝ} {E : Chart Φ} (C : Cube ℓ E β K m N) (T : Tower D Z) {c : Lead R} {M : Coefs ℓ} {B : Frame M} (x : Fin M.s → ℤ_[ℓ])
  {θ z : Z} {Q : ℤ[X]} {U : ℕ → ℝ} {a : Controls ℓ → ℝ}

def Cube.step (z : Z) (a : ℝ) (b : ℤ) : Change ℓ M.s E.d := (b • vec T x z, fun j => ⌊C.grid⁻¹ * -(a * Φ (E.pt j * z))⌋)

def Cube.γ (n : ℕ) (a : Controls ℓ → ℝ) (z : Z) : Gate Digit (Fin ℓ) := C.gate n fun u => C.step T x z (a u) ⌊ℓ ^ n * a u⌋

theorem Cube.step_snd (z a b j) : |C.grid * (C.step T x z a b).2 j + a * Φ (E.pt j * z)| ≤ C.grid := by
  simpa only [sub_neg_eq_add, div_inv_eq_mul, one_mul, mul_comm C.grid, step] using abs_floor_div_sub_le (inv_pos.2 C.pos) (-(a * Φ (E.pt j * z)))

theorem Cube.rounds_step {a} (h : |a| * exp (β * Z.pos z) ≤ K) (b) : C.Rounds T x z a b (C.step T x z a b) :=
  ⟨h, rfl, fun j => (C.step_snd T x z a b j).trans (le_mul_of_one_le_left C.pos.le (by simp))⟩

variable {C T x}

theorem sum_vec (h : aeval (M.act (T.galois θ)) Q = 0) (d : Q.natDegree ≤ m) : ∑ i ∈ range (m + 1), Q.coeff i • vec T x (z * θ ^ i) = 0 := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le d)] at h
  simpa only [sum_mulVec, mulVec_sum, smul_mulVec, mulVec_smul, vec, map_mul, map_pow, ← mulVec_mulVec, zero_mulVec, mulVec_zero]
    using congr(M.act (T.galois z) *ᵥ $h *ᵥ x)

theorem Still.moved_le [Averaging L] (st : Still c C T B x η ξ n) (rel : Relation Φ β m K' θ Q U) (kills : aeval (M.act (T.galois θ)) Q = 0)
    (r : RealShift C.shift) (p : 0 < N) (l : N + M.slack ≤ n) (far : ξ ≤ Z.pos z) (θ0 : 0 ≤ Z.pos θ) (K1 : 1 ≤ K') (off : C.reg.Off a)
    (le : ∀ u, K' * (|a u| * exp (β * Z.pos z)) ≤ K) (fine : ∀ i ≤ m, K' * exp (K' * |Z.pos θ|) / ℓ ^ n * exp (β * Z.pos (z * θ ^ i)) ≤ η / 2) (v d) :
    let Y := T.box c B N n C.shift 0
    moved v d (R.gate (C.γ T x n a z)) (Y (z * θ)) ≤ (8 * m + 40) * B.top * err c N +
      2 * ∑ i ∈ range m, rampDist v d (Y (z * θ ^ (i + 1))) (Y (z * θ)) + 4 * rampDist v d (T.box c B N n 0 0 z) (T.box c B N n 0 0 (z * θ)) := by
  intro Y
  have n0 := pow_pos' ℓ n
  choose P dvd deg near using fun t => rel.round (ℓ ^ n * t)
  have far' (i : ℕ) : ξ ≤ Z.pos (z * θ ^ i) := by rw [Z.pos_mul, Z.pos_pow]; exact le_add_of_le_of_nonneg far (by positivity)
  replace near (t i) (k : i ≤ m) : |(P t).coeff i / ℓ ^ n - t * U i| * exp (β * Z.pos (z * θ ^ i)) ≤ η / 2 := by
    grw [div_sub' n0.ne', abs_div, abs_of_pos n0, ← mul_assoc, near t i k, fine i k]
  have η0 : 0 ≤ η / 2 := le_trans (by positivity) (near 0 0 m.zero_le)
  let g (i : ℕ) (t : ℝ) := C.step T x (z * θ ^ i) (t * U i) ((P t).coeff i)
  let ν (g : ℝ → Change ℓ M.s E.d) := moved v d (R.gate (C.gate n fun u => g (a u))) (Y (z * θ))
  have higher (i) (k : i ≤ m) : ν (g i) ≤ 8 * B.top * err c N + 2 * rampDist v d (Y (z * θ ^ i)) (Y (z * θ)) := by
    refine (Max.moved_le v d _ _ (Y (z * θ ^ i))).trans (add_le_add (st.box (far' i) (off.comp (g i))
      fun u => ⟨_, _, C.rounds_step T x ?_ _, (near _ i k).trans (by linarith)⟩) le_rfl)
    grw [← le u, abs_mul, rel.le k, Z.pos_mul, mul_add, exp_add, exp_neg]; field_simp; rfl
  have part (k) (h : k ≤ m) : ν (g 0) ≤ ν (∑ i ∈ range (k + 1), g i ·) + k * (8 * B.top * err c N) + 2 * ∑ i ∈ range k, rampDist v d (Y (z * θ ^ (i + 1))) (Y (z * θ)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have : ν (∑ i ∈ range (k + 1), g i ·) ≤ ν (∑ i ∈ range (k + 1 + 1), g i ·) + ν (g (k + 1)) := by
        simp only [ν, sum_range_succ _ (k + 1)]
        grw [Cube.gate_add_eq_mul (off.comp (∑ i ∈ range (k + 1), g i ·)) (off.comp (g _)), ← moved_inv v d (R.gate (C.gate n fun u => g (k + 1) (a u))), ← moved_mul,
          map_mul, mul_inv_cancel_right]
      rw [sum_range_succ _ k]; push_cast; linarith [ih (by omega), higher _ h]
  have total : ν (∑ i ∈ range (m + 1), g i ·) ≤ 8 * B.top * err c N := by
    refine (rampDist_le_l2Dist ..).trans (st.box (pow_one θ ▸ far' 1) (off.comp (∑ i ∈ range (m + 1), g i ·)) fun u => ⟨0, 0, ⟨?_, ?_, fun j => ?_⟩, ?_⟩)
    · grw [← le u, abs_zero, zero_mul]; positivity
    · rw [zero_smul, Prod.fst_sum]
      exact sum_vec (by obtain ⟨V, e⟩ := dvd (a u); rw [e, map_mul, kills, zero_mul]) (deg _)
    · have := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := range (m + 1)) fun i _ => C.step_snd T x (z * θ ^ i) (a u * U i) ((P (a u)).coeff i) j)
      simp only [sum_add_distrib, mul_assoc (a u), ← mul_sum, ← mul_assoc (E.pt j), rel.kills] at this
      simpa [Prod.snd_sum] using this
    · simpa using show 0 ≤ η by linarith
  let b (t : ℝ) := ⌊ℓ ^ n * t⌋ - (P t).coeff 0
  have split : C.γ T x n a z = (C.gate n fun u => g 0 (a u)) * push 0 n fun u => b (a u) • vec T x z := by
    convert Cube.gate_add_eq_mul (n := n) (off.comp (g 0)) (off.comp fun t => (b t • vec T x z, 0)) using 2
    · simp only [Cube.γ, g, b, Cube.step, rel.zero, pow_zero, mul_one, Prod.mk_add_mk, ← add_smul, add_sub_cancel, add_zero]
    · exact (C.gate_eq_push_zero _).symm
  have plain := st.plain far (off.comp b).finitary fun u => by
    have h1 := near (a u) 0 m.zero_le
    have h2 := fine 0 m.zero_le
    simp only [rel.zero, pow_zero, mul_one] at h1 h2
    grw [← one_le_mul_of_one_le_of_one_le K1 (one_le_exp (x := K' * |Z.pos θ|) (by positivity)), ← abs_floor_div_sub_le n0 (a u)] at h2
    grw [Int.cast_sub, sub_div, abs_sub_le _ (a u), abs_sub_comm (a u)]; linarith
  have ⟨S, out, dep⟩ := off.comp (b · • vec T x z)
  grw [split, map_mul, moved_mul, moved_push_le v d (T.marked_main c B p l r) (T.marked_main c B p l .zero) p l C.dependsOn_shift ⟨S, dep⟩ (dep.mono out),
    Max.moved_le v d _ (T.box c B N n 0 0 (z * θ)) (T.box c B N n 0 0 z), plain]
  linarith [part m le_rfl]

end GaussianFoundations.SlidingFunctions.Max
