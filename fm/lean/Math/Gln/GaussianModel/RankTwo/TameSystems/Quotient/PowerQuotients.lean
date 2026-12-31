import Gln.GaussianModel.RankTwo.TameSystems.Quotient.TaylorFormula
import Gln.GaussianModel.RankTwo.TameSystems.GeneralSubspaces.FrameIndependence
import Gln.GaussianModel.RankTwo.TameSystems.GeneralSubspaces.ClassMonotonicity
import Gln.GaussianModel.RankTwo.TameSystems.Norm.Main
import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Roofs.SummableErrors

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {N M Q T X W : ∀ n, Sys (Ω n)} {j : I → ℕ} {κ : I → ℝ} {b c t σ τ : ℝ} {k : ℕ}

@[irreducible] def quotientConst : ℝ := 1000

theorem quotientConst_pos : 0 < quotientConst := by norm_num [quotientConst]

theorem NormLe.hasCut_pow {θ : ℝ} (x : 𝓕.NormLe N b) (pad : 𝓕.IsPad T κ fun _ => t) (time : 𝓕.Timed N j τ) (a : ∀ r : ℕ, 𝓕.Absorbed (T * N ^ r) κ)
    (lt : τ < k) (far : 4 * τ ≤ (k - τ) ^ 2) (big : 11 * τ * b ^ 2 < θ * t ^ 2) : 𝓕.HasCut N j ((1 - θ) * Real.exp (-τ)) (T * N ^ k) := by
  by_contra no
  have t0 : 0 < t := pad.pos 0
  have b0 := x.nonneg
  have τ0 := time.nonneg
  have k0 := sub_pos.2 lt
  have e := pad.box.even
  have r := x.rational
  have θ0 : 0 ≤ θ * t ^ 2 := big.le.trans' (by positivity)
  let q := θ * t ^ 2 / 2 / (k - τ) ^ 2
  have q0 : 0 ≤ q := by positivity
  have eq : q * (k - τ) ^ 2 = θ * t ^ 2 / 2 := div_mul_cancel₀ _ (by positivity)
  have sum := (Cut.hasSum_poly τ (t ^ 2 + 2 * τ * b ^ 2 - θ * t ^ 2 / 2) (t * (𝓕.deg N 0 + 𝓕.deg N 1) + b ^ 2)
    (𝓕.deg N 0 ^ 2 + 𝓕.deg N 1 ^ 2 + q) 0).mul_right (Real.exp (-τ))
  simp only [mul_assoc _ _ (Real.exp (-τ)), ← Real.exp_add, add_neg_cancel, Real.exp_zero] at sum
  have := Quotients.le_of_cuts (D := (t + t + b) ^ 2) e.over pad.unit_pos time (fun m Λ l => ?_) (fun m σ C c Λ l => ?_) sum (sq_nonneg t)
  · rw [pad.hullIn_eq (sq_nonneg t), Fin.prod_const, min_self] at this
    have d (i) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (deg_nonneg N i) (x.upperLe.deg_le i) 2) τ0
    linarith [d 0, d 1, mul_le_mul_of_nonneg_left far q0]
  · have u := e.normLe.upperLe.mul (x.upperLe.pow m)
    refine ((a m).hullIn_le_of_hull pad.unit_pos u.rational.over (fun _ l => (u.hull_le_dim l).trans u.dim_le) l).trans_lt ((half_lt_self (by positivity)).trans_le ?_)
    rw [show (4 : ℝ) ^ m = (2 ^ m) ^ 2 by rw [pow_right_comm]; norm_num, ← mul_pow, add_mul _ b]
    gcongr (?_ + ?_) ^ 2
    exacts [le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two), by rw [mul_comm]; gcongr; exact_mod_cast Nat.lt_two_pow_self.le]
  refine (a m).hullIn_sub_le_of_hull pad.unit_pos c.over c.isSub c.share
    (fun Λ l => (c.hull_le_spread time (e.spread.mul (x.upperLe.spread.pow m)) x.lowerLe t l).trans ?_) l
  have fail : Real.exp (-τ) * (θ * t ^ 2 / 2 - q * (m - τ) ^ 2) ≤ (Real.exp (-τ) - σ) * t ^ 2 / 2 := by
    obtain le | le := le_total m k
    · have : σ ≤ (1 - θ) * Real.exp (-τ) := le_of_not_ge fun h => no (by
        simpa only [mul_assoc, ← pow_add, add_tsub_cancel_of_le le] using (c.hasCut.mul_right (r.over.pow (k - m))).mono h)
      linarith [mul_le_mul_of_nonneg_right this (sq_nonneg t), show 0 ≤ Real.exp (-τ) * (q * (m - τ) ^ 2) by positivity]
    · have := sub_nonneg.2 (c.share_le time)
      exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by rw [← eq, sub_nonpos]; gcongr)).trans (by positivity)
  simp only [deg_mul e.rational (r.pow m), deg_pow r, e.deg_eq]
  linarith

theorem Timed.numLe_of_cuts {θ : ℕ → ℝ} {u w : ℕ} (time : 𝓕.Timed N j τ) (v : 𝓕.Rational N) (x : 𝓕.Rational X) (o : 𝓕.Rational W)
    (cuts : ∀ i, 𝓕.HasCut N j ((1 - θ i) * Real.exp (-τ)) (X * W ^ i)) (sum : HasSum θ c) (first : θ 0 < 1) (lo : u < τ) (hi : c < w) :
    (u : ℝ) • 𝓕.cls N ≼ 𝓕.cls X + (w : ℝ) • 𝓕.cls W := by
  choose s C le cut using cuts
  have p := Real.exp_pos (-τ)
  replace le (i) : 1 - s i / Real.exp (-τ) ≤ θ i := sub_le_comm.1 ((le_div_iff₀ p).2 (le i))
  have sum' := (sum.summable.of_nonneg_of_le (fun i => sub_nonneg.2 (div_le_one_of_le₀ ((cut i).share_le time) p.le)) le).hasSum
  obtain ⟨L, -, S, supply, -, long, -⟩ := Printed.Roofs.exists_long (C := C) time o.over (fun i => by simpa using cut i) sum' ((le 0).trans_lt first)
  rw [← cls_pow v, ← cls_pow o, ← cls_mul x (o.pow w)]
  refine Order.IsCoveredByLineBundle.numLe (fun ε e => ?_) (v.pow u) (x.mul (o.pow w))
  obtain ⟨δ, d0, d1⟩ := exists_between (lt_min one_pos e)
  rw [lt_min_iff] at d1
  filter_upwards [long δ d0, supply.eventually_le_const ((hasSum_le le sum' sum).trans_lt hi), eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (τ / (τ - u) ^ 2)).eventually_lt_const (sub_pos.2 d1.2)] with m ⟨σ, c, share⟩ supply m0 small
  have m0 : (0 : ℝ) < m := by positivity
  obtain ⟨r, eq⟩ := exists_add_of_le (show L m ≤ w * m by exact_mod_cast (div_le_iff₀ m0).1 supply)
  refine .of_covers ?_ (by positivity)
  rw [mul_pow, ← pow_mul, ← pow_mul, eq, pow_add, ← mul_assoc]
  refine ((c.hasCut.mul_right (o.over.pow r)).mono ?_).covers (time.mul m) d1.1 (by rw [Nat.cast_mul, mul_comm]; gcongr) ?_
  · rwa [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  · refine lt_sub_iff_add_lt'.1 (small.trans_eq' ?_)
    push_cast; field_simp

theorem NormLe.cls_le_quotient (x : 𝓕.NormLe N b) (m : 𝓕.Over M) (q : 𝓕.Rational Q) (s : 0 < σ)
    (h : ∀ᶠ n in 𝓕.𝒰, Cut.IsQuot (Q n) (N n ^ k * M n) ∧ σ * (N n ^ k * M n).rank ≤ (Q n).rank) :
    (k : ℝ) • 𝓕.cls N ≼ 𝓕.cls Q + (quotientConst * b * √(k / σ)) • 𝓕.rulings := by
  obtain rfl | k0 := k.eq_zero_or_pos
  · simpa using NumLe.of_le (Nef.cls (𝓕 := 𝓕) Q).nonneg
  have b0 := x.nonneg
  have r := x.rational
  have s1 : σ ≤ 1 := by
    obtain ⟨n, ⟨⟨P, A, B, l, e, f⟩, h⟩, o⟩ := (h.and ((r.over.pow k).mul m)).exists
    refine (mul_le_iff_le_one_left o.pos).1 (h.trans ?_)
    simpa [← e, ← f] using excess_mono₃ (le_refl P) l
  have root : 1 ≤ √k := Real.one_le_sqrt.2 (Nat.one_le_cast.2 k0)
  obtain ⟨a, lo, hi⟩ : ∃ a : ℕ, √k ≤ a ∧ a ≤ 2 * √(k / σ) := ⟨_, Nat.le_ceil _, by
    linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg k), Real.sqrt_le_sqrt (le_div_self k.cast_nonneg s s1)]⟩
  suffices ((k - 3 * a : ℕ) : ℝ) • 𝓕.cls N ≼ 𝓕.cls Q + (15 * b * √(k / σ)) • 𝓕.rulings from fun α n => by
    have := this n
    have d := (Nef.cls (𝓕 := 𝓕) N).numLe_rulings n
    have p := n.dot_nonneg 𝓕.nef_rulings
    have l : (k : ℝ) ≤ (k - 3 * a : ℕ) + 3 * a := by exact_mod_cast le_tsub_add
    simp only [map_add, map_smul, smul_eq_mul, quotientConst, dot_rulings_cls r] at this d ⊢
    grw [x.upperLe.deg_le, x.upperLe.deg_le] at d
    linarith [mul_le_mul_of_nonneg_right l (n.dot_nonneg (.cls N)), mul_le_mul hi d (n.dot_nonneg (.cls N)) (by positivity),
      mul_nonneg (mul_nonneg b0 (Real.sqrt_nonneg (k / σ))) p]
  obtain small | big := le_total k (3 * a)
  · simpa [Nat.sub_eq_zero_of_le small] using NumLe.of_le ((Nef.cls Q).add (𝓕.nef_rulings.smul (t := 15 * b * √(k / σ)) (by positivity))).nonneg
  refine .of_forall ((3 : ℝ) • 𝓕.rulings) fun ε e => ?_
  have big' : 3 * (a : ℝ) ≤ k := by exact_mod_cast big
  have w0 : 0 < 5 * b * √(k / σ) + ε := by positivity
  have wide : 25 * k * b ^ 2 < σ * (5 * b * √(k / σ) + ε) ^ 2 := calc
    _ = σ * (5 * b * √(k / σ) + 0) ^ 2 := by rw [add_zero, mul_pow, Real.sq_sqrt (by positivity)]; field_simp; ring
    _ < _ := by gcongr
  obtain ⟨W, w⟩ := 𝓕.exists_box fun _ => w0.le
  obtain ⟨Z, z, thin⟩ := 𝓕.exists_thin
  have y : 𝓕.NormLe (N * Z) b := by simpa using x.mul z.normLe
  obtain ⟨j, time⟩ := exists_timed (τ := k - 2 * a) y.rational.over (thin N) (by linarith)
  obtain ⟨O, κ, o, -, absorbed, pad⟩ := exists_base fun p : ℕ × ℕ => (w.even.over.pow (p.1 + 1)).mul (y.rational.over.pow p.2)
  have oz := o.even.mul (z.pow k)
  have sum : HasSum (fun i : ℕ => 1 / (i + 1 : ℝ) - 1 / ((i + 1 : ℕ) + 1)) 1 := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun i => sub_nonneg.2 (by gcongr; simp)) _).2 ?_
    simp only [Finset.sum_range_sub' fun i : ℕ => 1 / (i + 1 : ℝ)]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  have := time.numLe_of_cuts (u := k - 3 * a) (w := 2) y.rational ((q.mul oz.rational).mul w.even.rational) w.even.rational (fun i => ?_) sum (by norm_num)
    (by push_cast [big]; linarith) (by norm_num)
  · rw [cls_mul r z.rational, cls_mul (q.mul oz.rational) w.even.rational, cls_mul q oz.rational, cls_eq_zero (congrFun z.deg_eq),
      cls_eq_zero (X := O * Z ^ k) (by simp [oz.deg_eq]), w.cls_eq, ← Finset.smul_sum, ← rulings] at this
    exact this.congr (by module)
  have box := w.even.over.pow (i + 1)
  replace pad := pad (i, 0) _ (by simpa only [pow_zero, mul_one] using Stable.box_pow w (i + 1)) fun _ => by positivity
  simp only [pow_zero, mul_one] at pad
  have cut := y.hasCut_pow (k := k) (θ := (1 / (i + 1 : ℝ) - 1 / ((i + 1 : ℕ) + 1)) * σ) pad time (fun r => by simpa only [mul_assoc] using absorbed (i, r))
    (by linarith) (by nlinarith [Real.sq_sqrt k.cast_nonneg]) (by
      generalize 5 * b * √(k / σ) + ε = ω at wide
      push_cast; field_simp
      nlinarith [mul_le_mul_of_nonneg_left wide.le i.cast_nonneg, show 0 ≤ a * b ^ 2 * (i + 2) by positivity, show 0 ≤ k * b ^ 2 by positivity,
        show 0 ≤ i * (k * b ^ 2) by positivity])
  have := (cut.mul_right m).quot time (((q.over.mul oz.over).mul w.even.over).mul (w.even.over.pow i)) s (h.mono fun n h => by
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [show O n * W n ^ (i + 1) * (N n * Z n) ^ k * M n = N n ^ k * M n * (O n * Z n ^ k * W n * W n ^ i) by rw [mul_pow, pow_succ]; ac_rfl,
      show Q n * (O n * Z n ^ k) * W n * W n ^ i = Q n * (O n * Z n ^ k * W n * W n ^ i) by ac_rfl, Sys.rank_mul (Q n), Sys.rank_mul (_ * M n), ← mul_assoc σ]
    exact ⟨h.1.mul_right _, mul_le_mul_of_nonneg_right h.2 (Sys.rank_nonneg _)⟩)
  rwa [mul_div_cancel_right₀ _ s.ne'] at this

end
end Maass.Varieties
