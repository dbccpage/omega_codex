import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.FrequencyAverage

noncomputable section

open Finset Real Filter FontaineMazurTheory.Traces CatZeroCone EuclideanCone
open scoped RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.DeRham.Integral

variable {A Ω R : Type} [Finite A] [Nonempty A] [AddCommGroup Ω] [Finite Ω] [AddCommGroup R] [Finite R] {M : Model}
  {F : ∀ q, M.Place q → Equiv.Perm Ω} {ϑ d x r : ℝ} {Θ : ℝ → M.Point Ω} {T : ℕ} [NeZero T]
  {y : M.Point (ZMod T)} {f : ZMod T → Ω} {Z : Ω → R} {z : ℕ → R}

theorem abs_expect_pair_sub_inner_le {q : ℕ} (prime : q.Prime) {δ : ℝ} (hδ : 0 < δ) (pos : 0 < ϑ) (one : ϑ ≤ 1)
    {H : M.Place q → M.Point A} {H' u : M.Point A} (hH : ∀ v, ‖H v‖ ≤ 2 * r) (hu : ‖u‖ ≤ r)
    (constant : M.HeightLE u 0) (height : M.HeightLE H' (ϑ ^ 4 * log q * r ^ 2 * δ)) :
    |𝔼 v, (M.atDepth v (ϑ * δ)).pair (H v) u - ⟪H', u⟫| ≤
      r * 𝔼 v, (M.atDepth v δ).dis (H v) H' + 4 * ϑ * r ^ 2 := by
  have u0 := EuclideanCone.norm_nonneg u
  have r0 := u0.trans hu
  have small : 0 ≤ ϑ * r ^ 2 := by positivity
  have change (v) {δ'} (h : 0 < δ') (le : δ' ≤ δ) := abs_le.1 <|
    ((M.atDepth v δ').abs_pair_sub_le_norm_mul_pairingDist u (H v) H').trans
      (mul_le_mul hu (M.atDepth_dis_mono v h le ..) (Points.Pairing.inducedDist_nonneg ..) r0)
  have low : ⟪H', u⟫ - ϑ * r ^ 2 ≤ 𝔼 v, ((M.atDepth v (ϑ * δ)).pair (H v) u + r * (M.atDepth v δ).dis (H v) H') :=
    le_expect univ_nonempty fun v _ => by
      have := M.swap v pos (mul_pos pos hδ) le_rfl u (H v)
      grw [hu] at this
      linarith [(change v hδ le_rfl).1, (M.atDepth v δ).inner_le_pair u H', EuclideanCone.inner_comm u H']
  have high : 𝔼 v, (M.atDepth v (ϑ * δ)).pair (H v) u ≤
      𝔼 v, ((M.atDepth v (ϑ * (ϑ * (ϑ * δ)))).pair H' u + r * (M.atDepth v δ).dis (H v) H' + 3 * ϑ * r ^ 2) :=
    expect_le_expect fun v _ => by
      have := EuclideanCone.norm_nonneg (H v)
      have h₁ := M.swap v (δ := ϑ * δ) pos (by positivity) le_rfl (H v) u
      have h₂ := M.swap v (δ := ϑ * (ϑ * δ)) pos (by positivity) le_rfl u H'
      grw [hH v] at h₁
      grw [hu] at h₂
      linarith [(change v (δ' := ϑ * (ϑ * δ)) (by positivity) (by grw [one, one_mul, one, one_mul])).2]
  have liouville := M.liouville (s := {q}) (δ := ϑ * (ϑ * (ϑ * δ))) (by simpa) (by positivity) height constant
  have hq : 0 < log q := log_pos (mod_cast prime.one_lt)
  simp only [sum_singleton, mul_zero, sqrt_zero, add_zero] at liouville
  have : 𝔼 v : M.Place q, (M.atDepth v (ϑ * (ϑ * (ϑ * δ)))).pair H' u - ⟪H', u⟫ ≤ ϑ * r ^ 2 :=
    le_of_mul_le_mul_left (a := ϑ ^ 3 * δ * log q) (by linarith) (by positivity)
  simp only [expect_add_distrib, ← mul_expect, Fintype.expect_const] at low high
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem log_mem_of_mem_window {q : ℕ} (h : q ∈ window x (exp x)) : log q ∈ Set.Icc x (2 * x) := by
  obtain ⟨-, ge, lt⟩ := mem_window.1 h
  have := (exp_pos x).trans_le ge
  exact ⟨(le_log_iff_exp_le this).2 ge, (log_le_iff_le_exp this).2 (by rw [two_mul, exp_add]; exact lt.le)⟩

theorem exp_mem {u : ℝ} (h : 0 ≤ u) (h' : u ≤ 4 * x) : exp u ∈ Set.Icc 1 (exp (4 * x)) :=
  ⟨one_le_exp h, exp_le_exp.2 h'⟩

variable (F ϑ d x r Θ y f Z z) in
structure Setting : Prop where
  moving : IsMoving M F 1 (ϑ ^ 4) d x (r ^ 2) Θ
  pos : 0 < ϑ
  one : ϑ ≤ 1
  r_pos : 0 < r
  x_pos : 0 < x
  weight_le : weight (window x (exp x)) ≤ 2 * x
  log_le : log T ≤ r ^ 2
  norm_le : ‖y‖ ≤ r
  height : M.HeightLE y 0
  order_le : ∀ q ∈ window x (exp x), addOrderOf (z q) ≤ T
  carry : ∃ K : Set R, √(log K.ncard) ≤ ϑ * r ∧ ∀ q ∈ window x (exp x), ∀ v ω ω' e,
    Z (ω + F q v (ω' + f e)) - Z ω - Z (F q v ω') - e.val • z q ∈ K

namespace Setting

variable (h : Setting F ϑ d x r Θ y f Z z)
include h

theorem nsmul (D : ℕ) : Setting F ϑ d x r Θ y f (D • Z ·) (D • z ·) := by
  obtain ⟨K, small, carry⟩ := h.carry
  exact { h with
    order_le := fun q hq => (Nat.le_of_dvd (addOrderOf_pos _) (addOrderOf_smul_dvd D)).trans (h.order_le q hq)
    carry := ⟨(D • ·) '' K, (sqrt_le_sqrt <| by
      obtain rfl | ne := K.eq_empty_or_nonempty
      · simp
      exact log_le_log (mod_cast (Set.ncard_pos).2 (ne.image _)) (mod_cast Set.ncard_image_le)).trans small,
      fun q hq v ω ω' e => ⟨_, carry q hq v ω ω' e, by simp only [smul_sub, smul_comm D]⟩⟩ }

theorem norm_family {μ : ℝ} (hμ : μ ∈ Set.Icc 1 (exp (4 * x))) : ‖Θ μ‖ ≤ r := by
  simpa [h.r_pos.le] using h.moving.norm_le μ hμ

theorem norm_point {H : M.Point Ω} (hH : ‖H‖ ≤ r) : ‖M.sum (M.sum H (0 : M.Point A)) y‖ ≤ 2 * r := by
  grw [M.norm_sum_le, M.norm_sum_zero, hH, h.norm_le, two_mul]

theorem norm_graph_le [AddCommGroup A] (g : ZMod T → A) : ‖graph M.toPoints g‖ ≤ r := by
  rw [norm_graph, Nat.card_zmod]
  exact sqrt_le_iff.2 ⟨h.r_pos.le, h.log_le⟩

theorem log_le_of_le {m : ℕ+} (le : (m : ℕ) ≤ T) : log m ≤ r ^ 2 :=
  (log_le_log (mod_cast m.pos) (mod_cast le)).trans h.log_le

variable [IsAddCyclic R]

theorem sum_le {m : ℕ+} (le : (m : ℕ) ≤ T) {U : ℝ} (hU : U ∈ Set.Icc (2 * x) (4 * x)) {s : Finset ℕ}
    (sub : s ⊆ window x (exp x)) : ∑ q ∈ s, log q / q * (share M.innerPairing y f m (Θ (exp (U - log q))) -
      share M.innerPairing y f (order ((m : ℕ) • z q) * m) (Θ (exp (U - log q)))) ≤
      r * √(overlap (window x (exp x)) fun q => addOrderOf ((m : ℕ) • z q)) + 47 * ϑ * x * r ^ 2 := by
  have pos := h.pos
  have hr := h.r_pos
  have hx := h.x_pos
  have hd := h.moving.pos
  have hX : exp U ∈ Set.Icc 1 (exp (4 * x)) := exp_mem (by linarith [hU.1]) hU.2
  have four : ϑ ^ 4 ≤ ϑ := pow_le_of_le_one pos.le h.one (by simp)
  obtain ⟨K, small, carry⟩ := h.carry
  let e (q) (v : M.Place q) := (M.atDepth v (d * exp U / q)).dis (Θ (exp U)) (M.relabel (F q v) (Θ (exp U / q)))
  rw [← M.integral_of_primes]
  refine (M.integral_mono_mean (g := fun q v => poles (M.atDepth v (ϑ * (d * exp U) / q)) Z
    (.zmultiples ((m : ℕ) • z q)) (Θ (exp U)) + 2 * r * e q v + 22 * ϑ * r ^ 2) fun q hq => ?_).trans ?_
  · have prime := (mem_window.1 (sub hq)).1
    have q0 := prime.pos
    obtain ⟨q₁, q₂⟩ := log_mem_of_mem_window (sub hq)
    have hμ : exp (U - log q) ∈ Set.Icc 1 (exp (4 * x)) := exp_mem (by linarith [hU.1]) (by linarith [hU.2])
    rw [exp_sub, exp_log (by positivity)] at hμ ⊢
    have near (k : ℕ+) : |𝔼 v, share (M.atDepth v (ϑ * (d * exp U) / q)) y f k (M.relabel (F q v).symm (Θ (exp U))) -
        share M.innerPairing y f k (Θ (exp U / q))| ≤ r * 𝔼 v, e q v + 4 * ϑ * r ^ 2 := by
      simp only [share, Points.innerPairing_pair, mul_div_assoc ϑ]
      refine (abs_expect_pair_sub_inner_le prime (by positivity) pos h.one
        (fun v => h.norm_point (by simpa using h.norm_family hX)) (h.norm_graph_le _) (height_graph ..)
        (M.height_mono (M.height_sum (M.height_sum (h.moving.height _ hμ) M.height_zero) h.height) ?_)).trans_eq ?_
      · grw [add_zero, add_zero, mul_div_assoc, q₁]
      · congr! 3 with v
        rw [Points.Pairing.dis_sum_sum_left, Points.Pairing.dis_sum_sum_left, ← Points.Pairing.dis_relabel_relabel _ (F q v),
          M.relabel_relabel_symm]
    have root : √(log (order ((m : ℕ) • z q) * m : ℕ+) + log T) ≤ 2 * r := by
      refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [PNat.mul_coe, Nat.cast_mul, log_mul (mod_cast PNat.ne_zero _) (mod_cast PNat.ne_zero _)]
      linarith [h.log_le_of_le le, h.log_le, sq_nonneg r,
        h.log_le_of_le (m := order ((m : ℕ) • z q)) ((h.nsmul m).order_le q (sub hq))]
    have main := expect_le_expect (s := univ) fun v _ => share_sub_share_le M v (ϑ * (d * exp U) / q) (F q v)
      (Θ (exp U)) y Z (z q) m f (carry q (sub hq) v)
    simp only [expect_add_distrib, expect_sub_distrib, Fintype.expect_const] at main ⊢
    grw [h.moving.shear _ hX, root, h.norm_family hX, h.norm_le, small, four, sqrt_sq hr.le] at main
    rw [← mul_expect]
    linarith [(abs_le.1 (near m)).1, (abs_le.1 (near (order ((m : ℕ) • z q) * m))).2]
  have congruent : M.integral s e ≤ ϑ ^ 4 * x * √(r ^ 2) := by
    refine le_trans ?_ (h.moving.congruent (exp U) ⟨exp_le_exp.2 hU.1, hX.2⟩)
    exact sum_le_sum_of_subset_of_nonneg sub fun q _ _ =>
      mul_nonneg (by positivity) (expect_nonneg fun _ _ => Points.Pairing.inducedDist_nonneg ..)
  have cheap : ϑ ^ 4 * x * r ^ 2 * (d * exp U) / (ϑ * (d * exp U)) ≤ ϑ * x * r ^ 2 := calc
    _ = ϑ ^ 3 * x * r ^ 2 := by field_simp
    _ ≤ _ := by grw [pow_le_of_le_one pos.le h.one (n := 3) (by simp)]
  rw [M.integral_add, M.integral_add, M.integral_const_mul, M.integral_const]
  grw [integral_poles_le M (fun q hq => (mem_window.1 (sub hq)).1) (by positivity) Z _ (h.moving.height _ hX),
    cheap, congruent, four, h.norm_family hX, overlap_mono sub, Window.weight_mono sub, h.weight_le, sqrt_sq hr.le]
  simp only [Nat.card_zmultiples]
  linarith

theorem exists_common {c : ℝ} (hc : 0 < c) (large : 2 ≤ c * r)
    (line : ∀ μ ∈ Set.Icc 1 (exp (4 * x)), 4 * c * r ^ 2 ≤ ⟪M.sum (Θ μ) y, graph M.toPoints f⟫) :
    ∃ D, 0 < D ∧ rare (window x (exp x)) z D ≤ 300 / c * ϑ * x * r ^ 2 ∧
      log D ≤ (16 / c ^ 2 * log (1 + c / ϑ) + 1) * r ^ 2 := by
  have pos := h.pos
  have hr := h.r_pos
  have hx := h.x_pos
  have T0 := NeZero.pos T
  obtain ⟨J, hJ⟩ := exists_nat_one_div_lt (half_pos pos)
  obtain ⟨I, _, _, u, mem, mean⟩ := exists_mean (window x (exp x)) hx (log ·) (fun _ => log_mem_of_mem_window) J
  have hμ (i) : exp (u i) ∈ Set.Icc 1 (exp (4 * x)) := exp_mem (by linarith [(mem i).1]) (by linarith [(mem i).2])
  let ψ (m : ℕ+) := 𝔼 i, share M.innerPairing y f m (Θ (exp (u i)))
  have one : (1 : ℕ+) ∈ {m : ℕ+ | (m : ℕ) ≤ T * T} := Nat.mul_pos T0 T0
  obtain ⟨m, hm : (m : ℕ) ≤ T * T, best⟩ := Set.exists_max_image {m : ℕ+ | (m : ℕ) ≤ T * T}
    (fun m => ψ m + c * log m) ((Set.finite_le_nat _).preimage PNat.coe_injective.injOn) ⟨1, one⟩
  have le : (m : ℕ) ≤ T := by
    by_contra! lt
    have h₁ : 4 * c * r ^ 2 ≤ ψ 1 := le_expect univ_nonempty fun i _ => by
      have (e : ZMod T) : (e.val : ZMod (1 : ℕ+)) = 0 := Subsingleton.elim (α := ZMod 1) ..
      simpa only [share, Points.innerPairing_pair, this, inner_graph_zero] using line _ (hμ i)
    have h₂ : ψ m ≤ 2 * r := expect_le univ_nonempty fun i _ => by
      grw [share, Points.innerPairing_pair, inner_graph_comm, inner_graph_le, inner_zero_graph_le _ lt.le, h.norm_le]
    have h₃ : log m ≤ log (T * T) := log_le_log (mod_cast m.pos) (mod_cast hm)
    grw [log_mul (by positivity) (by positivity), h.log_le] at h₃
    have := best 1 one
    simp only [PNat.one_coe, Nat.cast_one, log_one] at this
    nlinarith
  have bound (k i) : |share M.innerPairing y f k (Θ (exp (u i)))| ≤ 2 * r * r :=
    (Points.Pairing.abs_pair_le ..).trans (mul_le_mul (h.norm_point (h.norm_family (hμ i))) (h.norm_graph_le _)
      (EuclideanCone.norm_nonneg _) (by positivity))
  obtain ⟨D, D0, few, size⟩ := exists_rare_le (s := window x (exp x)) (z := ((m : ℕ) • z ·)) (A := 2 * r / c)
    (δ := 100 / c * ϑ * x * r ^ 2) (by positivity) (by positivity) fun D => by
      have main := mean (fun q u => log q / q * (share M.innerPairing y f m (Θ (exp u)) -
        share M.innerPairing y f (order ((m : ℕ) • D • z q) * m) (Θ (exp u)))) (fun q => log q / q * (4 * r ^ 2)) _
        (fun q _ i => mul_le_mul_of_nonneg_left (by
          linarith [(abs_le.1 (bound m i)).2, (abs_le.1 (bound (order ((m : ℕ) • D • z q) * m) i)).1]) (by positivity))
        fun U hU s sub => (h.nsmul D).sum_le le hU sub
      simp only [← mul_expect, expect_sub_distrib] at main
      grw [← sum_mul, ← weight, h.weight_le, div_eq_mul_one_div _ (J + 1 : ℝ), hJ.le] at main
      simp only [rare, smul_comm D]
      refine le_of_mul_le_mul_left (le_trans ?_ (main.trans ?_)) hc
      · rw [mul_sum]
        refine sum_le_sum fun q hq => ?_
        have := best (order ((m : ℕ) • D • z q) * m) (Nat.mul_le_mul (((h.nsmul D).nsmul m).order_le q hq) le)
        rw [PNat.mul_coe, Nat.cast_mul, log_mul (mod_cast PNat.ne_zero _) (mod_cast PNat.ne_zero _), coe_order] at this
        simp only [ψ] at this
        linear_combination (log q / q) * this
      · field_simp
        nlinarith [show 0 < ϑ * x * r by positivity]
  refine ⟨D * m, Nat.mul_pos D0 m.pos, ?_, ?_⟩
  · simp only [rare, mul_smul] at few ⊢
    linear_combination few
  have n := rare_nonneg (window x (exp x)) ((m : ℕ) • z ·) 1
  have start : rare (window x (exp x)) ((m : ℕ) • z ·) 1 ≤ weight (window x (exp x)) * r ^ 2 := by
    rw [weight, sum_mul]
    exact sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
      (h.log_le_of_le (m := order _) (((h.nsmul m).nsmul 1).order_le q hq)) (by positivity)
  have : rare (window x (exp x)) ((m : ℕ) • z ·) 1 / (100 / c * ϑ * x * r ^ 2) ≤ c / ϑ := by
    grw [start, h.weight_le]
    field_simp
    norm_num
  grw [Nat.cast_mul, log_mul (by positivity) (mod_cast m.ne_zero), size, this, h.log_le_of_le le]
  exact le_of_eq (by ring)

end Setting

end FontaineMazurTheory.DeRham.Integral
