import Gln.GaussianModel.RankTwo.Square.FarImages.LocalImages
import Gln.GaussianModel.RankTwo.Square.Functions
import Gln.GaussianModel.RankTwo.Square.Kernels.Energy

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs GaussianFoundations.Sheaf Lin.Sub Filter Topology MeasureTheory Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings]
  {X Y U : L.Sub ι} {H H' c τ ε : ℝ} {f g : PrimePlace L → ℝ}

def Rare (H : ℝ) (f : PrimePlace L → ℝ) : Prop :=
  ∃ g : L.Place → ℝ, 0 ≤ g ∧ Integrable g ∧ ∫ v, g v ≤ H ∧ ∀ᵐ v, ∀ p, 0 < Q.unit (p, v) → f (p, v) ≤ g v / Q.unit (p, v)

namespace Rare
variable {Q}

theorem mono (r : Q.Rare H f) (l : H ≤ H') (k : ∀ x, 0 < Q.unit x → g x ≤ f x) : Q.Rare H' g :=
  r.imp fun _ ⟨a, b, c, d⟩ => ⟨a, b, c.trans l, d.mono fun _ h p u => (k _ u).trans (h p u)⟩

theorem add : Q.Rare H f → Q.Rare H' g → Q.Rare (H + H') fun x => f x + g x := fun ⟨f, a, b, c, d⟩ ⟨g, a', b', c', d'⟩ =>
  ⟨f + g, add_nonneg a a', b.add b', (integral_add b b').trans_le (add_le_add c c'),
    (d.and d').mono fun _ h p u => (add_le_add (h.1 p u) (h.2 p u)).trans_eq (add_div ..).symm⟩

theorem mul (r : Q.Rare H f) (n : 0 ≤ c) : Q.Rare (c * H) fun x => c * f x :=
  have ⟨f, a, b, l, d⟩ := r
  ⟨(c * f ·), fun v => mul_nonneg n (a v), b.const_mul c, by rw [integral_const_mul]; gcongr, d.mono fun _ h p u => by grw [mul_div_assoc, ← h p u]⟩

theorem sum {α : Type*} {s : Finset α} {f : α → PrimePlace L → ℝ} (r : ∀ a ∈ s, Q.Rare H (f a)) : Q.Rare (s.card * H) fun x => ∑ a ∈ s, f a x := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, by simp⟩
  | cons a s m h => exact ((r a (by simp)).add (h fun a m => r a (by simp [m]))).mono (by simp; linarith) (by simp)

end Rare

theorem rare_loss (a : Bdl X) (b : Bdl Y) (p : 0 < τ) : Q.Rare ((ht X + ht Y) / τ) (Q.loss · τ X Y) := by
  refine ⟨(locLen (sheaf X ⊔ sheaf Y) · / τ), fun v => div_nonneg (by simp) p.le, (integrable_locLen _).div_const _, ?_,
    (ae_rk_mul_le (sheaf X ⊔ sheaf Y)).mono fun v h q u => ?_⟩
  · rw [integral_div, integral_locLen, height_sheaf_sup a b]; gcongr ?_ / _; linarith [hiddenDegree_nonneg (sheaf X ⊔ sheaf Y), ht_nonneg (Bdl.inf a b)]
  · have h := h (τ * Q.unit (q, v)); have e := Q.excTo_eq_reductionRankModulo (q, v) τ X Y
    rw [excTo_eq a b _ (by positivity)] at e; rw [Hom.map_sup, sat_sheaf a, sat_sheaf b] at h
    dsimp only [loss, exc] at *; rw [div_div, le_div_iff₀ (by positivity)]; linarith

theorem likely_of_comparable {R : PrimePlace L → Prop} (h : ∀ c > 0, ∀ᶠ x in likely Θ.primes,
    0 < Q.unit x → c * (log x.1 * order (Θ.primes.div x.1) x.2) ≤ Q.unit x → R x) : ∀ᶠ x in likely Θ.primes, R x := by
  refine likely_iff.2 (ENNReal.tendsto_nhds_zero.2 fun ε e => ?_)
  obtain ⟨c, p, k⟩ := Crossings.comparable (Q := Q) (ε / 2) (ENNReal.half_pos e.ne')
  filter_upwards [k, ENNReal.tendsto_nhds_zero.1 (likely_iff.1 ((h c p).and likely_order_pos)) _ (ENNReal.half_pos e.ne')] with q a b
  refine le_trans (measure_mono fun v n => ?_) ((measure_union_le ..).trans ((add_le_add a b).trans_eq (ENNReal.add_halves _)))
  refine not_and_or.1 fun ⟨m, r, o⟩ => n ?_
  have o := mul_pos (log_prime_pos q) o; have m := (le_div_iff₀ o).1 m.1
  exact r ((mul_pos p o).trans_le m) m

variable {Q} in
theorem Rare.likely (r : Q.Rare H f) (e : 0 < ε) : ∀ᶠ x in likely Θ.primes, f x < ε := by
  obtain ⟨g, n, i, l, h⟩ := r
  have b p v : ‖order (Θ.primes.div p) v * (g v / order (Θ.primes.div p) v)‖ ≤ g v := by
    obtain z | z := eq_or_ne (order (Θ.primes.div p) v) 0
    exacts [by simpa [z] using n v, by rw [mul_div_cancel₀ _ z, norm_of_nonneg (n v)]]
  have t : Tendsto (fun x : PrimePlace L => g x.2 / order (Θ.primes.div x.1) x.2 / log x.1) (Integers.likely Θ.primes) (𝓝 0) := by
    refine tendsto_likely (fun p => Integrable.div_const (f := fun v => g v / order (Θ.primes.div p) v) ?_ (log p))
      (fun x => div_nonneg (div_nonneg (n _) (order_nonneg ..)) (log_prime_pos _).le) (squeeze_zero_norm (fun p => ?_) (tendsto_log_prime.const_div_atTop H))
    · have m := measurable_order (L := L) (Θ.primes.div p)
      rw [placesOver, integrable_withDensity_iff_integrable_smul' m.ennreal_ofReal (by simp)]
      simp only [ENNReal.toReal_ofReal (order_nonneg ..)]
      exact i.mono' (m.aemeasurable.mul (i.aemeasurable.div m.aemeasurable)).aestronglyMeasurable (.of_forall (b p))
    · have := log_prime_pos p
      dsimp only; grw [integral_div, norm_div, integral_placesOver, norm_integral_le_of_norm_le i (.of_forall (b p)), l, norm_of_nonneg this.le]
  refine Q.likely_of_comparable fun c p => ?_
  filter_upwards [t.eventually_lt_const (mul_pos e p), likely_order_pos,
    likely_of_ae (Q := fun x => 0 < Q.unit x → f x ≤ g x.2 / Q.unit x) (.of_forall fun p => (placesOver_ac ..).ae_le (h.mono fun _ h => h p))] with x a o h u k
  rw [div_div, div_lt_iff₀ (mul_pos o (log_prime_pos _))] at a
  grw [h u, div_lt_iff₀ u, ← k]; linarith

theorem likely_le_huge : likely Θ.primes ≤ Q.huge := by
  refine le_inf (le_inf (Tendsto.le_comap fun _ h => likely_of_ae (Eventually.mono h fun _ m => ae_of_all _ fun _ => m))
    (le_principal_iff.2 (Q.likely_of_comparable fun _ _ => .of_forall fun _ u _ => u))) <|
    le_iInf₂ fun n X => le_iInf₂ fun Y θ => le_iInf fun ⟨_, _, p⟩ => tendsto_iff_comap.1 <| Metric.tendsto_nhds.2 fun ε e => ?_
  have e : 0 < ε / 5 := by positivity
  obtain ⟨A, a, d⟩ := Degrees.dense.exists_dist_lt X e
  obtain ⟨B, b, d'⟩ := Degrees.dense.exists_dist_lt Y e
  filter_upwards [(Q.rare_loss a b p).likely e] with x (h : _ - _ < _)
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (reductionRankModulo_le_excess ..))]
  linarith [(abs_le.1 (Q.abs_reductionRankModulo_sub_le x θ X Y A B)).1, excess_triangle₄ X A Y, excess_triangle₄ A B Y, excess_le_dist₂ X A, excess_le_dist₂ B Y, dist_comm B Y]

instance Far.infinite_primes : Infinite RayPrime := .of_not_fintype fun _ => by
  obtain ⟨f, k, n, z⟩ := exists_continuous_nonneg_pos (0 : Posn)
  refine (f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) k n z).ne' (tendsto_nhds_unique (l := Posn.atTop) (tendsto_frob f f.continuous k) ?_)
  simp only [tsum_fintype]
  exact (tendsto_finsetSum _ fun p _ => ((k.is_zero_at_infty.mono_left Posn.atBot_le_cocompact).comp
    (Posn.tendsto_atBot.2 (tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp Posn.tendsto_fst_atTop)))).const_mul _).trans_eq (by simp)

instance (P : SubField L) : (Q.hugeFor P).NeBot := forall_mem_nonempty_iff_neBot.1 fun s m =>
  have ⟨p, v, h⟩ := (exists_of_likely (Q := (· ∈ s)) (Q.likely_le_huge (Q.huge_le m))).exists; ⟨(p, v), h⟩

variable {Q} in
theorem Factor.rare_layerLoss (F : Q.Factor) {χ ψ} {N : ℕ} (u : Bdl U) (p : 0 < τ) (q : Profile ψ)
    (k : ∀ c ∈ Icc (0 : ℝ) 1, Bdl (F.K (χ + c • ψ)) ∧ ht (F.K (χ + c • ψ)) ≤ H) :
    Q.Rare (F.width / mass ψ * (N * ((ht U + 2 * Nat.card ι * H) / τ))) (F.layerLoss · τ χ ψ N U) := by
  nth_rw 1 [← Finset.card_range N]
  refine .mul (.sum fun j m => ?_) (div_nonneg F.width_pos.le q.mass_nonneg)
  have m := Finset.mem_range.1 m
  obtain ⟨a, l⟩ := k (j / N) ⟨by positivity, div_le_one_of_le₀ (mod_cast m.le) (by simp)⟩
  obtain ⟨b, l'⟩ := k ((j + 1) / N) ⟨by positivity, div_le_one_of_le₀ (mod_cast m) (by simp)⟩
  refine (Q.rare_loss (Bdl.inf u (Bdl.pow a)) (Bdl.pow b) p).mono ?_ fun _ _ => le_rfl
  grw [ht_inf_le u (Bdl.pow a), ht_pow a, ht_pow b, l, l']; apply le_of_eq; ring

instance farImages [Q.Kernels] : Q.FarImages := by
  obtain ⟨D, d, tame⟩ := Kernels.strips (Q := Q)
  obtain ⟨C, big, lD⟩ := ((eventually_ge_atTop (4 * boxDim + 20)).and ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop (D + 36))).exists
  refine ⟨C, fun ι _ F U ξ ℓ h θ ε H u e card long short pos thin wide sum => ?_⟩
  have c : (0 : ℝ) ≤ Nat.card ι := by simp
  have half : ε ≤ 1 / 2 := by nlinarith
  have thick : 0 < θ := pos_of_mul_pos_right (pos.trans_le thin) (by positivity)
  have four : ε ^ C ≤ ε ^ 4 := pow_le_pow_of_le_one e.le (by linarith) (by omega)
  have small : ε ^ 4 ≤ ε * ε / 4 := by nlinarith [show ε ^ 2 * ε ^ 2 ≤ ε ^ 2 * (1 / 2) ^ 2 by gcongr]
  have s : F.Scales (ε ^ 4) 0 ℓ θ h ⌈θ / (ε ^ 4 * h)⌉₊ :=
    ⟨.zero, by nlinarith, long, sideOf_le (by positivity) (by nlinarith) (short.trans <| pow_mul ε _ _ ▸ pow_le_pow_of_le_one e.le (by linarith) (by omega)),
      pos, by grw [thin, four], (div_le_iff₀' (by positivity)).1 (Nat.le_ceil _), by simpa⟩
  have w := F.width_pos
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ : ht U ≤ H ∧ F.width ≤ H ∧ θ ≤ H ∧ h⁻¹ ≤ H ∧ ℓ⁻¹ ≤ H ∧ exp |ξ.1| ≤ H := by
    have := ht_nonneg u; have := inv_pos.2 pos; have := inv_pos.2 long; have := exp_pos |ξ.1|
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have large : D + 36 ≤ H := by grw [lD, ← h₅, le_inv_comm₀ (by positivity) long, short, half]; simp
  have one : 1 ≤ H := by linarith
  have h₇ : θ⁻¹ ≤ H := (inv_anti₀ pos (by linarith [s.two_le])).trans h₄
  have h₈ : exp ξ.1 ≤ H := by grw [← h₆, ← le_abs_self]
  have l1 : ℓ ≤ 1 := by linarith [s.volume_le, s.small]
  suffices Q.Rare (H ^ C) fun x => F.jets (strip ξ ℓ θ) U ⊥ - ε - F.width * Q.reductionRankModulo x (θ * exp ξ.1) U ((F.K (strip (ξ + x.1.frob) ℓ h)).pow ι) / (ℓ * h) from
    this.imp fun g ⟨a, b, c, d⟩ => ⟨a, b, c, d.mono fun v h p u => sub_le_comm.1 (h p u)⟩
  refine (F.rare_layerLoss (χ := 0) (N := ⌈θ / (ε ^ 4 * h)⌉₊) (H := 4 * H ^ 6) (τ := h * exp ξ.1 / 2) u (by positivity)
    (profile_strip (ξ := ξ) (ℓ := ℓ) thick.le) fun c ⟨n, l⟩ => ?_).mono ?_ fun x u => ?_
  · obtain ⟨t, E⟩ := tame ξ ℓ (c * θ) long.le l1 (by positivity)
    have k : c * θ ≤ H := by nlinarith
    have i : F.width⁻¹ ≤ H * H := by grw [← wide, ← le_add_of_nonneg_right pos.le, mul_inv, h₅, h₇]
    rw [zero_add, smul_strip]; refine ⟨F.bundle_K t, ?_⟩
    grw [F.ht_K_le t, E, comass_strip_le long.le (by positivity), exp_add, div_eq_mul_inv, i, k, h₈, sideOf_le_one l1, l1, show D ≤ H by linarith, exp_one_lt_three.le]
    linarith [pow_le_pow_right₀ one (show 2 ≤ 6 by simp)]
  · have i : (ε ^ 4)⁻¹ ≤ H := (inv_anti₀ long s.volume_le).trans h₅
    have j : (exp ξ.1)⁻¹ ≤ H := by grw [← h₆, ← exp_neg, neg_le_abs]
    have k : Nat.card ι ≤ H := by grw [← i, ← one_div, le_div_iff₀ (by positivity), show ε ^ 4 ≤ ε by nlinarith]; linarith
    have := ht_nonneg u
    grw [mass_strip long.le, (Nat.ceil_lt_add_one (by positivity)).le, ← pow_le_pow_right₀ one (le_of_add_le_right big)]; simp only [div_eq_mul_inv, mul_inv, inv_inv]
    grw [h₁, h₂, h₄, h₄, h₅, h₇, h₃, i, j, k]
    have m {n : ℕ} (l : n ≤ 19) : 36 * H ^ n ≤ H ^ 20 := by grw [pow_le_pow_right₀ one l, show 36 ≤ H by linarith, ← pow_succ']
    linarith [m (n := 15) (by simp), m (n := 12) (by simp), m (n := 9) (by simp), m (n := 6) (by simp)]
  · have m : min ξ.1 (ξ + x.1.frob).1 = ξ.1 := by simp [(log_prime_pos _).le]
    have := s.far_image (U := U) (t := ξ + x.1.frob) (ξ := ξ) (n := 1) (τ := h * exp ξ.1 / 2) u (by simp) one_ne_zero (by rw [m]; linarith) (by simp)
    rw [m, Factor.jetsOver_zero, zero_add, div_mul_eq_mul_div] at this
    linear_combination this + 4 * Nat.card ι * small + ε * card + 2 * sq_nonneg ε

end RankTwoForms.Square
