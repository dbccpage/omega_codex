import Gln.GaussianModel.RankTwo.Automorphic.Primes.CorrelationResidues
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.MeanSquare

noncomputable section
namespace Automorphic
open Filter Topology Finset ComplexConjugate Primes
open Complex (I)
variable {F : Type} [Field F] [NumberField F] {A : Tempered F} {f : Eigenform F}

variable (F) in
theorem Primes.higher {σ : ℝ} (h : 1 / 2 < σ) :
    Summable fun x : Place F × ℕ => if x.2 = 0 ∧ (pnorm x.1).Prime then 0 else (((pnorm x.1 ^ (x.2 + 1) : ℕ) : ℝ) ^ σ)⁻¹ := by
  have z : 0 < σ := by linarith
  have g : Summable fun k : ℕ => ((2 : ℝ) ^ σ)⁻¹ ^ (k - 1) :=
    (summable_nat_add_iff 1).1 (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two z)))
  refine (((summable_higher F h).add (summable_pnorm F (σ := σ * (2 : ℕ)) (by push_cast; linarith))).mul_of_nonneg g (fun _ => by dsimp; positivity)
    fun _ => by dsimp; positivity).of_nonneg_of_le (fun _ => by positivity) ?_
  rintro ⟨v, _ | k⟩
  · simp; positivity
  rw [ite_eq_right (by simp), Nat.cast_pow, ← Real.rpow_pow_comm (pnorm_pos v).le, Real.rpow_mul_natCast (pnorm_pos v).le, pow_add _ k 2, mul_inv_rev, inv_pow]
  dsimp only [Nat.add_one_sub_one]
  gcongr
  exacts [le_add_of_nonneg_left (by positivity), two_le_pnorm v]

theorem Primes.euler_of_moment {c : Place F → ℕ → ℂ} (one : ∀ v, c v 0 = 1) (m : Moment (euler c) 2) :
    ∀ᶠ S in atTop, Euler (c · 1) fun s => ∑' 𝔫, euler (without S c) 𝔫 / (𝔫.absNorm : ℂ) ^ s := by
  classical
  let n (v : Place F) (k : ℕ) := pnorm v ^ (k + 1)
  let z (v : Place F) (k : ℕ) := if k = 0 ∧ (pnorm v).Prime then 0 else c v (k + 1)
  have all {j σ} (l : j ≤ 2) (o : (1 : ℝ) < σ) : Summable fun x : Place F × ℕ => ‖c x.1 (x.2 + 1)‖ ^ j / (n x.1 x.2 : ℝ) ^ σ :=
    ((moment_iff.1 (m.of_le l) σ o).comp_injective (GaussianFoundations.HeckeCharacters₂.pow_injective.comp (Function.injective_id.prodMap Nat.succPNat_injective))).congr
      fun x => by simp [euler_pow one, n]
  have first {j σ} (l : j ∈ Icc 1 2) (o : (1 : ℝ) < σ) : Summable fun v => ‖onPrimes (c · 1) v‖ ^ j / (pnorm v : ℝ) ^ σ :=
    ((all (mem_Icc.1 l).2 o).comp_injective (Prod.mk_left_injective 0)).of_nonneg_of_le (fun _ => by positivity) fun v => by
      simp only [Function.comp, n, zero_add, pow_one, onPrimes]; gcongr; split_ifs <;> simp
  have rest : Summable fun x : Place F × ℕ => ‖z x.1 x.2‖ / (n x.1 x.2 : ℝ) ^ (7 / 8 : ℝ) :=
    ((all le_rfl (σ := 9 / 8) (by norm_num)).add (higher F (σ := 5 / 8) (by norm_num))).of_nonneg_of_le (fun _ => by positivity) fun (v, k) => by
      have o : (0 : ℝ) < n v k := mod_cast pow_pos (one_lt_pnorm v).pos _
      dsimp only [z]; split_ifs; · rw [norm_zero, zero_div]; positivity
      change _ ≤ _ + ((n v k : ℝ) ^ _)⁻¹
      rw [show (9 / 8 : ℝ) = 5 / 8 + 1 / 4 + 1 / 4 by norm_num, show (7 / 8 : ℝ) = 5 / 8 + 1 / 4 by norm_num]
      simp only [Real.rpow_add o]; field_simp
      nlinarith [sq_nonneg (‖c v (k + 1)‖ - (n v k : ℝ) ^ (1 / 4 : ℝ))]
  have top : Summable fun v => (‖onPrimes (c · 1) v‖ / (pnorm v : ℝ) ^ (7 / 8 : ℝ)) ^ 2 :=
    (first (j := 2) (σ := 7 / 8 * (2 : ℕ)) (by simp) (by norm_num)).congr fun v => by rw [Real.rpow_mul_natCast (pnorm_pos v).le, div_pow]
  have le {s : ℂ} (l : 7 / 8 < s.re) (a : ℂ) (n : ℕ) : ‖a / n ^ s‖ ≤ ‖a‖ / (n : ℝ) ^ (7 / 8 : ℝ) :=
    (norm_div_cpow (by linarith) ..).trans_le (div_rpow_le (norm_nonneg _) (by norm_num) l.le n)
  have sum {s : ℂ} (l : 7 / 8 < s.re) (v) := tsum_of_norm_bounded (rest.prod_factor v).hasSum fun k => le l (z v k) (n v k)
  filter_upwards [eventually_outside ((rest.prod.tendsto_cofinite_zero.eventually_lt_const (u := 1 / 2) (by simp)).and
    (top.tendsto_cofinite_zero.eventually_le_const (u := (1 / 2) ^ 2) (by simp)))] with S o
  refine .of_factors (σ := 7 / 8) (E := fun v s => if v ∈ S then 1 else 1 + (onPrimes (c · 1) v / pnorm v ^ s + ∑' k, z v k / n v k ^ s))
    (by norm_num) (by norm_num) (fun σ l => by simpa using first (j := 1) (by simp) l) (rest.prod.add top) (fun v s l => ?_)
    (S.eventually_cofinite_notMem.mono fun v i s l => ?_) fun s l =>
      (hasProd_euler (without_zero one) (Complex.ne_zero_of_one_lt_re l) ((m.without one S).summable one_le_two l)).congr_fun fun v => ?_
  · split_ifs with i; · simp
    refine ⟨((hasDerivAt_div_cpow (by linarith) _ _).differentiableAt.add
      (dirichlet_deriv (a := z v) (N := n v) (rest.prod_factor v) (by norm_num) l).1.differentiableAt).const_add 1, fun e => ?_⟩
    have := norm_add_le_of_le ((le l _ _).trans (le_of_sq_le_sq (o v i).2 (by simp))) (sum l v)
    rw [eq_neg_of_add_eq_zero_right e, norm_neg, norm_one] at this
    linarith [(o v i).1]
  · rw [ite_eq_right i, add_sub_cancel_left, add_sub_cancel_left]
    exact ⟨le_add_of_le_of_nonneg (sum l v) (sq_nonneg _), le_add_of_nonneg_of_le (by positivity) (by grw [le l])⟩
  split_ifs with i; · simp [i, zero_pow_eq]
  have h := (hasSum_ite_eq 0 (onPrimes (c · 1) v / pnorm v ^ s)).add
    ((rest.prod_factor v).of_norm_bounded fun k => le (s := s) (by linarith) (z v k) (n v k)).hasSum
  refine .trans (by simp [i, one]) (HasSum.zero_add (h.congr_fun fun k => ?_)).tsum_eq.symm
  rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  by_cases P : (pnorm v).Prime <;> by_cases e : k = 0 <;> simp [i, z, onPrimes, P, e, Complex.cpow_neg, div_eq_mul_inv]

theorem RankinSelbergContinues.dichotomy [HasFourth] (h : RankinSelbergContinues A f) (τ : ℝ) :
    (∀ᶠ v in cofinite, A.α v + A.β v = (f.α v + f.β v) * osc τ v ∧ A.α v * A.β v = f.α v * f.β v * osc τ v ^ 2) ∨
      ∃ m : ℕ, Residue (fun v => (A.α v + A.β v) * conj (f.α v + f.β v)) τ (-m) := or_iff_not_imp_right.2 fun no => h.mono fun v h => by
  obtain ⟨R, m⟩ := (HasFourth.moment f).exists
  let c (S v k) := A.c v k * conj (without S (fun v => sym (f.α v) (f.β v)) v k)
  have o (S v) : conj (without S (fun v => sym (f.α v) (f.β v)) v 0) = 1 := by simp [without_zero]
  have e (S 𝔫) (n : 𝔫 ≠ ⊥) : euler (c S) 𝔫 = euler A.c 𝔫 * conj (coeff f S 𝔫) := by rw [coeff_eq, conj_euler, euler_mul_euler A.one (o S) n]
  have m : Moment (euler (c R)) 2 := ((A.moment _).mul (j := 2) m).mono fun _ n => by simp [e _ _ n]
  obtain ⟨S, ⟨h, l⟩, E⟩ := ((h.and (eventually_ge_atTop R)).and (euler_of_moment (by simp [c, o, A.one]) m)).exists
  have w : without S (c R) = c S := by
    ext v k; by_cases i : v ∈ S
    exacts [by by_cases z : k = 0 <;> simp [c, i, sym_zero_zero, z, A.one], by simp [c, i, mt (@l v) i]]
  have k {P : ℂ → ℂ} (h : Continues fun s => P s * convolution (euler A.c) (coeff f S) s) (d : Differentiable ℂ P) : P (1 + τ * I) = 0 := by
    obtain ⟨σ, l, G, g, x⟩ := h
    by_contra n
    have z := analyticOrderAt_eq_zero.2 (.inr n)
    refine no ⟨analyticOrderNatAt G (1 + τ * I), residue_congr (E.residue (d.analyticAt _) (by simp [z]) (g.analyticAt (eventually_re (by simpa)))
      fun s l => (x s l).trans (congrArg _ (tsum_congr fun 𝔫 => ?_))) (degOne_le ?_) (by simp [analyticOrderNatAt, z])⟩
    · by_cases n : 𝔫 = ⊥ <;> simp [w, e, n, Complex.ne_zero_of_one_lt_re l]
    filter_upwards [A.roots, R.eventually_cofinite_notMem] with v a b
    simp [c, a, b]
  have d : Differentiable ℂ fun s : ℂ => (pnorm v : ℂ) ^ (s - 1) := (differentiable_id.sub_const 1).const_cpow (.inl (mod_cast (one_lt_pnorm v).ne_bot))
  simpa [sub_eq_zero, osc] using And.intro (k h.1 ((d.const_mul _).const_sub _)) (k h.2 (((d.fun_pow 2).const_mul _).const_sub _))

end Automorphic
