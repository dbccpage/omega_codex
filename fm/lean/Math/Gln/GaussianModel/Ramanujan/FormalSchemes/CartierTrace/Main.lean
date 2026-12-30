import Gln.GaussianModel.Ramanujan.FormalSchemes.CartierTrace.Jets

namespace RamanujanBound.Formal
open TopologicalSpace Space Filter MvPowerSeries Finset SetLike
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] {𝔛 : Space k p}

namespace Trace

theorem isGerm_mul {n m l : ℤ} {x : 𝔛.Z} {F : 𝔛.Z → 𝔛.Series} {g : 𝔛.O ⊤} (h : 𝔛.IsGerm n x F) (mg : g ∈ 𝔛.deg ⊤ m) (e : n + m = l) :
    𝔛.IsGerm l x fun z => F z * 𝔛.taylor z g :=
  let ⟨U, h, f, mf, t⟩ := h
  ⟨U, h, f * 𝔛.res le_top g, mem_of_eq (mul_mem_graded mf (𝔛.res_mem _ mg)) e, fun z h => by simp [t]⟩

theorem exists_frame (J : 𝔛.Jacobian) {n b : ℕ} (pos : 0 < n) (eb : J.weight + p * 𝔛.d * n = b) {Y : Fin 𝔛.d → 𝔛.O ⊤} {D h : 𝔛.O ⊤}
    (mY : ∀ i, Y i ∈ 𝔛.deg ⊤ (p * n)) (mD : D ∈ 𝔛.deg ⊤ b) (mh : h ∈ 𝔛.deg ⊤ n) (nD : D ≠ 0) (nh : h ≠ 0)
    (eD : ∀ x, 𝔛.taylor x D = factor J x * jacobi fun i => 𝔛.taylor x (Y i)) : ∃ F : 𝔛.Frame, F.s = (D * h) ^ p := by
  have hp := NeZero.pos p
  have zD (x) := mt (𝔛.eq_zero_of_taylor x mD) nD
  have zh (x) := mt (𝔛.eq_zero_of_taylor x mh) nh
  have zJ (x) := right_ne_zero_of_mul (eD x ▸ zD x)
  let c (α : Fin 𝔛.d → Fin p) := ∏ i, D ^ p * h ^ (p - α i)
  have M (α : Fin 𝔛.d → Fin p) : ∏ i, (Y i * D ^ p) ^ (α i : ℕ) * ((D * h) ^ p) ^ (p - α i) = c α ^ p * mono Y α := by
    simp only [c, mono, ← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    conv_rhs => rw [← pow_mul_pow_sub D (α i).2.le]
    ring
  refine ⟨⟨p * (b + n), 1, by positivity, (D * h) ^ p, fun i => Y i * D ^ p, mem_of_eq (pow_mem_graded p (mul_mem_graded mD mh)) (by push_cast; ring),
    fun i => mem_of_eq (mul_mem_graded (mY i) (pow_mem_graded p mD)) (by push_cast; ring), fun x φ e => funext fun α => ?_, fun {l x F} g => ?_⟩, rfl⟩
  · have := eq_zero_of_sum (zJ x) (f := fun α => φ α * 𝔛.taylor x (c α))
      (.trans (sum_congr rfl fun α _ => by rw [M, map_mul, map_pow, map_mono]; ring) e) α
    exact (mul_eq_zero.1 this).resolve_right (by simp [c, prod_eq_zero_iff, zD, zh])
  let q (α : Fin 𝔛.d → Fin p) := D ^ (p - 1) * h ^ p * ∏ i, h ^ (α i : ℕ)
  refine ⟨fun α z => trace p (factor J z) 1 (F z * 𝔛.taylor z (mono Y (Fin.rev ∘ α) * D)) * 𝔛.taylor z (q α), fun α => ?_, .of_forall fun z => ?_⟩
  · refine isGerm_mul (isGerm_trace J (n := l + p * 𝔛.d * n - (∑ i, (α i : ℤ)) * n)
      (isGerm_mul g (mul_mem_graded (prod_pow_mem_graded _ _ _ _ fun i _ => mY i) mD) ?_))
      (mul_mem_graded (mul_mem_graded (pow_mem_graded _ mD) (pow_mem_graded _ mh)) (prod_pow_mem_graded _ _ _ _ fun i _ => mh)) ?_
    · simp [← sum_mul, ← eb, fun i => Nat.cast_sub (R := ℤ) (show (α i : ℕ) + 1 ≤ p from (α i).2), sum_add_distrib]; ring
    · simp [← sum_mul, ← eb, Nat.cast_pred hp]; ring
  obtain ⟨K, K₁, K₂⟩ : ∃ K, (∀ α, q α * c α = K) ∧ ((D * h) ^ p) ^ (1 + 𝔛.d) = K * D := by
    refine ⟨D ^ (p - 1) * h ^ p * (D ^ p * h ^ p) ^ 𝔛.d, fun α => ?_, by rw [mul_pow D h, ← pow_sub_one_mul hp.ne' D]; ring⟩
    rw [mul_assoc (_ * _), ← prod_mul_distrib, prod_congr rfl fun i _ => by rw [mul_left_comm, pow_mul_pow_sub h (α i).2.le]]
    simp
  calc _ = (𝔛.taylor z K * factor J z) ^ p * ((jacobi fun i => 𝔛.taylor z (Y i)) ^ p * F z) := by rw [pow_mul', ← map_pow, K₂, map_mul, eD]; ring
    _ = _ := by
      rw [← sum_coord (zJ z), mul_sum]
      refine sum_congr rfl fun α _ => ?_
      beta_reduce
      rw [M, ← K₁ α, map_mul _ (q α), map_mul _ _ D, map_mul _ (c α ^ p), map_mono, map_mono, map_pow, eD, trace_apply, Function.iterate_one,
        mul_left_comm (mono _ _), mul_left_comm (F z) (factor J z), Units.inv_mul_cancel_left, coord]
      ring

end Trace
open Trace

theorem Space.Jacobian.full [IsLocallyFinite k p] (J : 𝔛.Jacobian) : 𝔛.Full where
  generates x := (eventually_values J {x} 1).mono fun _ ⟨f, m, e⟩ => ⟨f, m, by simp [e]⟩
  separates {x y} ne := by
    classical
    obtain ⟨n, f, m, e⟩ := (eventually_values J {x, y} (Pi.single x 1)).exists
    exact ⟨n, f, m, by simp [e, ne.symm]⟩
  exists_frame x := by
    have hp := NeZero.pos p
    obtain ⟨n, large, ⟨h, mh, eh⟩, jets⟩ := ((eventually_gt_atTop J.weight.natAbs).and ((eventually_values J {x} 1).and
      ((tendsto_id.const_mul_atTop' hp).eventually (eventually_jets J {x} two_pos)))).exists
    choose Y mY eY using fun i => jets fun _ => X i
    obtain ⟨D, mD, eD⟩ := exists_global_jacobi J (n := n) mY
    obtain ⟨b, eb⟩ := Int.eq_ofNat_of_zero_le (a := J.weight + p * 𝔛.d * n) (by
      have := Nat.le_mul_of_pos_left n (Nat.mul_pos hp (show 0 < 𝔛.d by have := 𝔛.d_eq; have := 𝔛.two_le; omega))
      zify at this; omega)
    have nh : 𝔛.ev (Opens.mem_top x) h ≠ 0 := by simp [eh]
    have nD : 𝔛.ev (Opens.mem_top x) D ≠ 0 := by
      rw [← constantCoeff_series, eD, map_mul, constantCoeff_jacobi fun i j => eY i x (mem_singleton_self x) _ fun l => by
        rw [Finsupp.single_apply]; split_ifs <;> omega, mul_one]
      exact ((factor J x).isUnit.map _).ne_zero
    obtain ⟨F, e⟩ := Trace.exists_frame J (by omega) eb mY (eb ▸ mD) mh (ne_zero_of_map nD) (ne_zero_of_map nh) eD
    exact ⟨F, by simp [e, nD, nh]⟩

end RamanujanBound.Formal
