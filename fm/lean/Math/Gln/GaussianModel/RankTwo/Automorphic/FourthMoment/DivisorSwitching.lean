import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.DifferenceKernel
import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.Generators

noncomputable section
namespace Automorphic.Fourth.Switch
open NumberField Finset Module Filter ComplexConjugate
open Family (box ball mem_box mem_ball)
open Real (exp log)
open scoped Classical
variable (F : Type) [Field F] [NumberField F]

def window : ContDiffBump (1 : Point F) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

variable {F} (a : Ideal (𝓞 F) → ℂ) (𝔞 : Ideal (𝓞 F)) (g : ℝ → ℂ) {ν q : 𝓞 F} {c j m y : ℝ}

def scaled (m : ℝ) (q : 𝓞 F) : Point F := fun v => v.embedding q / exp (m / finrank ℚ F)

def gate (m : ℝ) (q : 𝓞 F) : ℝ := window F (scaled m q)

def variance (y : ℝ) (𝔮 : Ideal (𝓞 F)) : ℂ := pair 𝔮 (packet a 𝔞 g y 0) (packet a 𝔞 g y 0)

def off (m y : ℝ) : ℂ := ∑ q ∈ box F 1 (m / finrank ℚ F), gate m q * (variance a 𝔞 g y (𝔞 * .span {q}) - variance a 𝔞 g y ⊥)

variable {a 𝔞 g}

theorem norm_scaled (v) : ‖scaled m q v‖ = v q / exp (m / finrank ℚ F) := by
  rw [scaled, norm_div, v.norm_embedding_eq, Complex.norm_of_nonneg (Real.exp_nonneg _)]

theorem mem_box_of_cutoff_ne_zero (h : gate m q ≠ 0) : q ∈ box F 1 (m / finrank ℚ F) := Family.mem_box'.2 fun v => by
  have : dist (scaled m q) 1 < 1 / 2 := not_le.1 (mt (window F).zero_of_le_dist h)
  have := abs_le.1 ((dist_norm_norm_le _ _).trans ((dist_eq_norm ..).symm.trans_le ((dist_le_pi_dist _ _ v).trans this.le)))
  rw [norm_scaled, Pi.one_apply, norm_one] at this
  rw [← div_eq_inv_mul]
  constructor <;> linarith [Real.exp_one_gt_d9, Real.exp_neg_one_lt_d9]

theorem pair_eq {f f' : 𝓞 F → ℂ} {s : Finset (𝓞 F)} (h : ∀ ν ∉ s, f ν = 0) (k : ∀ ν ∉ s, f' ν = 0) (𝔮) :
    pair 𝔮 f f' = ∑ p ∈ s ×ˢ s, (if p.1 - p.2 ∈ 𝔮 then 1 else 0) * (f p.1 * conj (f' p.2)) := by
  rw [pair, sum_product, tsum_eq_sum fun μ n => by simp [h μ n]]
  congr 1 with μ
  rw [tsum_eq_sum (s := s) fun ν n => by simp [k ν n]]; simp

theorem packet_eq (ξ) : packet a 𝔞 g y ξ ν = packet a 𝔞 g y 0 ν * plane ξ (logs y ν) := by
  simp only [packet, show plane 0 (logs y ν) = 1 by simp [plane]]; ring

variable (a 𝔞 g) in
def Confined (c : ℝ) : Prop := ∀ y ν, packet a 𝔞 g y 0 ν ≠ 0 → ν ≠ 0 ∧ logs y ν ∈ sector F c

variable (a 𝔞) in
theorem exists_confined (h : HasCompactSupport g) : ∃ c ≥ 0, Confined a 𝔞 g c := by
  obtain ⟨c, p, le⟩ := h.isCompact.isBounded.exists_pos_norm_le
  refine ⟨1 + c / finrank ℚ F, by positivity, fun y ν n => ?_⟩
  simp only [packet, mul_ne_zero_iff] at n
  obtain ⟨z, -, l⟩ := of_spread_ne_zero n.1.1.1
  have l (v) := (norm_le_pi_norm _ v).trans l.le
  refine ⟨z, mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun v => ?_), Set.mem_iInter.2 fun v => ?_⟩
  · have : logs y ν v = logs (pos ν) ν v + ((pos ν - y) / finrank ℚ F : ℝ) := by simp only [logs, sub_div, Complex.ofReal_sub]; ring
    grw [this, norm_add_le, l, Complex.norm_real, norm_div, le _ (subset_tsupport _ n.1.2), Real.norm_natCast]
  · simpa [logs] using (Complex.abs_im_le_norm _).trans (l v)

theorem Confined.zero (h : Confined a 𝔞 g c) (y ξ) : ∀ ν ∉ box F c (y / finrank ℚ F), packet a 𝔞 g y ξ ν = 0 := fun ν n => by
  rw [packet_eq, not_not.1 (mt (h y ν) fun k => n (mem_box_logs k.1 (mem_closedBall_zero_iff.1 k.2.1))), zero_mul]

variable (𝔞) in
def cofactors (t : ℝ) : Finset (𝓞 F) := {h ∈ ball F (exp t) | h ≠ 0 ∧ h ∈ 𝔞}

theorem switch {x : 𝓞 F} (b : x ∈ ball F (2 * exp (c + (m + j) / finrank ℚ F))) :
    ∑ q ∈ box F 1 (m / finrank ℚ F), (gate m q : ℂ) * ((if x ∈ 𝔞 * .span {q} then 1 else 0) - if x ∈ (⊥ : Ideal (𝓞 F)) then 1 else 0) =
      ∑ h ∈ cofactors 𝔞 (2 + c + j / finrank ℚ F), (if x ∈ Ideal.span {h} then 1 else 0) * (window F (scaled (m + j) x / scaled j h) : ℂ) := by
  trans ∑ q ∈ box F 1 (m / finrank ℚ F), ∑ h ∈ cofactors 𝔞 (2 + c + j / finrank ℚ F), if h * q = x then (gate m q : ℂ) else 0
  · refine sum_congr rfl fun q k => ?_
    have n := (mem_box.1 k).1
    by_cases d : x ∈ 𝔞 * .span {q}
    swap
    · rw [ite_eq_right d, ite_eq_right fun z => d (bot_le (α := Ideal (𝓞 F)) z), sub_zero, mul_zero,
        sum_eq_zero fun h k => ite_eq_right fun e => d (Ideal.mem_mul_span_singleton.2 ⟨h, (mem_filter.1 k).2.2, e⟩)]
    obtain ⟨h, mem, rfl⟩ := Ideal.mem_mul_span_singleton.1 d
    obtain rfl | z := eq_or_ne h 0
    · simp [n, cofactors]
    have : h ∈ ball F (exp (2 + c + j / finrank ℚ F)) := mem_ball.2 fun v => Real.le_exp_of_log_le <| by
      have := Real.log_le_log (v.pos_iff.2 (by simp [n, z])) (mem_ball.1 b v)
      simp [Real.log_mul, n, z, add_div] at this
      linarith [(abs_le.1 ((mem_box.1 k).2 v)).1, Real.log_two_lt_d9]
    simp [n, z, d, cofactors, mem, this]
  refine sum_comm.trans (sum_congr rfl fun h k => ?_)
  have n := (mem_filter.1 k).2.1
  by_cases d : x ∈ Ideal.span {h}
  swap
  · rw [ite_eq_right d, zero_mul, sum_eq_zero fun q _ => ite_eq_right fun e => d (Ideal.mem_span_singleton.2 ⟨q, e.symm⟩)]
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 d
  have : scaled (m + j) (h * q) / scaled j h = scaled m q := funext fun v => by
    have : v.embedding h ≠ 0 := by simpa
    simp only [scaled, Pi.div_apply, add_div, Real.exp_add]; push_cast; rw [map_mul]; field_simp
  rw [this, ← gate]
  simpa [n, d, eq_comm (a := (0 : ℂ))] using not_imp_comm.1 (mem_box_of_cutoff_ne_zero (m := m) (q := q))

theorem exp_logs (n : ν ≠ 0) (v) : (logs y ν v).exp = scaled y ν v := by
  rw [logs, Complex.exp_sub, Complex.exp_log (by simpa), scaled, Complex.ofReal_exp]

variable (a 𝔞 g) in
def entry (y : ℝ) (h : 𝓞 F) (p : 𝓞 F × 𝓞 F) : ℂ :=
  (if p.1 - p.2 ∈ Ideal.span {h} then 1 else 0) * (packet a 𝔞 g y 0 p.1 * conj (packet a 𝔞 g y 0 p.2))

theorem of_entry {p} (h : entry a 𝔞 g y q p ≠ 0) : packet a 𝔞 g y 0 p.1 ≠ 0 ∧ packet a 𝔞 g y 0 p.2 ≠ 0 := by
  simpa using right_ne_zero_of_mul h

theorem Confined.off_eq (k : Confined a 𝔞 g c) (e : y = m + j) : off a 𝔞 g m y = ∑ h ∈ cofactors 𝔞 (2 + c + j / finrank ℚ F),
    ∑ p ∈ box F c (y / finrank ℚ F) ×ˢ box F c (y / finrank ℚ F),
      entry a 𝔞 g y h p * window F fun v => ((logs y p.1 v).exp - (logs y p.2 v).exp) / scaled j h v := by
  simp only [off, variance, pair_eq (k.zero y 0) (k.zero y 0), ← sum_sub_distrib, ← sub_mul, mul_sum]
  refine sum_comm.trans ((sum_congr rfl fun p mem => ?_).trans sum_comm)
  have := switch (𝔞 := 𝔞) (e ▸ Family.sub_mem_ball (mem_filter.1 (mem_product.1 mem).1).1 (mem_filter.1 (mem_product.1 mem).2).1)
  simp only [← mul_assoc (gate m _ : ℂ)]
  rw [← sum_mul, this, sum_mul, ← e]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_right_comm, ← entry]
  refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun n => ?_)
  congr 2 with v
  rw [exp_logs (k _ _ (of_entry n).1).1, exp_logs (k _ _ (of_entry n).2).1]; simp [scaled, sub_div]

theorem prod_scaled : ∏ v, ‖scaled j q v‖ ^ v.mult = (Ideal.span {q}).absNorm / exp j := by
  simp only [norm_scaled, div_pow, prod_div_distrib, Family.prod_place, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (by linarith [one_le_degree F])]

theorem recurrence (sh : Short a 𝔞 g) (k : HasCompactSupport g) (n : 𝔞 ≠ ⊥) {l} (kills : Kills l) :
    ∃ C ≥ 0, ∀ j ≥ 0, ∀ m ≥ 1.9 * j, ‖∑ i, l i * off a 𝔞 g (m + i) (m + j + i)‖ ≤ C * exp (-1.04 * j) := by
  obtain ⟨c, p, k⟩ := exists_confined a 𝔞 k
  obtain ⟨C, sh⟩ := sh l kills (finrank ℚ F * (2 + c))
  obtain ⟨D, ex⟩ := expand_difference (w := fun z => window F z) (Complex.ofRealCLM.contDiff.comp (window F).contDiff)
    ((window F).hasCompactSupport.comp_left Complex.ofReal_zero) c (Real.exp_nonneg (2 + c))
  obtain ⟨M, M0, few⟩ := card_generators_ball F
  refine ⟨|D| * M * exp ((2 + c) / 100) * |C|, by positivity, fun j j0 m le => ?_⟩
  obtain ⟨B, B0, sum, sh⟩ := sh j j0 (m + j) (by linarith)
  choose! 𝔮 eq using fun h (m : h ∈ cofactors 𝔞 (2 + c + j / finrank ℚ F)) => Ideal.dvd_span_singleton.2 (mem_filter.1 m).2.2
  have small (h) (m : h ∈ cofactors 𝔞 (2 + c + j / finrank ℚ F)) (v) : ‖scaled j h v‖ ∈ Set.Ioc 0 (exp (2 + c)) := by
    rw [norm_scaled]
    exact ⟨div_pos (v.pos_iff.2 (by simpa using (mem_filter.1 m).2.1)) (Real.exp_pos _),
      by grw [mem_ball.1 (mem_filter.1 m).1 v, ← Real.exp_sub, add_sub_cancel_right]⟩
  have norm (h) (m : h ∈ cofactors 𝔞 (2 + c + j / finrank ℚ F)) : (𝔮 h).absNorm ≤ (∏ v, ‖scaled j h v‖ ^ v.mult) * exp j := by
    grw [prod_scaled, div_mul_cancel₀ _ (Real.exp_ne_zero _), eq h m, map_mul, Nat.cast_mul, ← one_le_absNorm n, one_mul]
  have mem (h) (m : h ∈ cofactors 𝔞 (2 + c + j / finrank ℚ F)) : 𝔮 h ∈ ideals F (exp (j + finrank ℚ F * (2 + c))) := by
    refine mem_ideals.2 ⟨(GaussianFoundations.Statement.Hecke.ne_bot_of_mul (eq h m).symm (mem_filter.1 m).2.1).2, (norm h m).trans ?_⟩
    rw [add_comm j, Real.exp_add, Real.exp_nat_mul, ← InfinitePlace.sum_mult_eq, ← prod_pow_eq_pow_sum]
    gcongr with v; exact (small h m v).2
  have one (h) (hm : h ∈ cofactors 𝔞 (2 + c + j / finrank ℚ F)) := ex _ (small h hm)
    (univ.sigma fun i : Fin 7 => box F c ((m + j + i) / finrank ℚ F) ×ˢ box F c ((m + j + i) / finrank ℚ F))
    (fun x => logs (m + j + x.1) x.2.1) (fun x => logs (m + j + x.1) x.2.2) (fun x => l x.1 * entry a 𝔞 g (m + j + x.1) h x.2) (B (𝔮 h))
    (fun x n => (of_entry (right_ne_zero_of_mul n)).imp (k _ _ · |>.2) (k _ _ · |>.2)) fun R o ξ ξ' u v => by
      have (ξ : Point F) (u : (∏ v, ‖scaled j h v‖ ^ v.mult) * size ξ ≤ R) : (𝔮 h).absNorm * size ξ ≤ R * exp j := by
        have : 0 ≤ size ξ := by unfold size; positivity
        grw [norm h hm, mul_right_comm, u]
      refine le_of_eq_of_le ?_ (sh _ (mem h hm) R o ξ ξ' (this ξ u) (this ξ' v))
      simp only [← eq h hm, pair_eq (k.zero _ ξ) (k.zero _ ξ'), sum_sigma, mul_sum]
      congr! 3
      rw [packet_eq ξ, packet_eq ξ', entry, map_mul]; ring
  rw [sum_congr rfl fun (i : Fin 7) _ => by rw [k.off_eq (add_right_comm m j i), mul_sum], sum_comm]
  refine (norm_sum_le_of_le (n := fun h => D * B (𝔮 h)) _ fun h m => by simpa only [sum_sigma, mul_sum, mul_assoc] using one h m).trans ?_
  have := sum_fibres_le 𝔮 B0 mem fun b => (few (2 + c + j / finrank ℚ F) (by positivity) (𝔞 * b)).trans' <| Nat.cast_le.2 <| card_le_card fun h m => by
    rw [mem_filter] at m; obtain ⟨m, rfl⟩ := m
    exact mem_filter.2 ⟨(mem_filter.1 m).1, (mem_filter.1 m).2.1, eq h m⟩
  rw [← mul_sum]
  refine (mul_le_mul (le_abs_self D) this (sum_nonneg fun _ _ => B0 _) (abs_nonneg D)).trans ?_
  grw [sum.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _)), div_le_self j0 (one_le_degree F),
    show -1.04 * j = j / 100 + -1.05 * j by ring, add_div _ j, Real.exp_add, Real.exp_add]
  exact le_of_eq (by ring)

end Automorphic.Fourth.Switch
