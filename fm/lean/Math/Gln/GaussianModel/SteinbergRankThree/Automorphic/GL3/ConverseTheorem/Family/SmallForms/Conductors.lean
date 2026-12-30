import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.AdelicHypotheses
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.LFunctionHypotheses
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.PrimePowers

noncomputable section
namespace AutomorphicGLn.Family.Small
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MvPolynomial Real

theorem norm_le_of_esymm {s : Multiset ℂ} {R : ℝ} (hR : 0 ≤ R) (h : ∀ l ∈ Finset.Icc 1 s.card, ‖s.esymm l‖ ≤ R ^ l)
    {a : ℂ} (ha : a ∈ s) : ‖a‖ ≤ s.card * R := by
  obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := ⟨s.card - 1, by have := Multiset.card_pos_iff_exists_mem.2 ⟨a, ha⟩; omega⟩
  rcases le_or_gt ‖a‖ R with le | lt
  · rw [hn]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have e := congrArg (Polynomial.eval (-a)) (Multiset.prod_X_add_C_eq_sum_esymm s)
  rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero (by simp only [Multiset.map_map, Multiset.mem_map]; exact ⟨a, ha, by simp⟩),
    Polynomial.eval_finsetSum, hn, Finset.sum_range_succ'] at e
  have e0 : s.esymm 0 = 1 := by simp [Multiset.esymm]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, e0, one_mul,
    Nat.add_sub_add_right, Nat.sub_zero] at e
  have key : ‖a‖ ^ (n + 1) ≤ ∑ _j ∈ Finset.range (n + 1), R * ‖a‖ ^ n := by
    rw [← norm_neg a, ← norm_pow, eq_neg_of_add_eq_zero_right e.symm, norm_neg, norm_neg]
    refine norm_sum_le_of_le _ fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    rw [norm_mul, norm_pow, norm_neg]
    calc _ ≤ R ^ (j + 1) * ‖a‖ ^ (n - j) := by gcongr; exact h _ (by simp; omega)
      _ ≤ R * ‖a‖ ^ j * ‖a‖ ^ (n - j) := by rw [pow_succ']; gcongr
      _ = _ := by rw [mul_assoc, ← pow_add]; congr 2; omega
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, pow_succ'] at key
  exact hn ▸ le_of_mul_le_mul_right key (pow_pos (hR.trans_lt lt) n)

variable {k : Type} [Field k] [NumberField k] {F : Forms k} {V : ∀ n, F.Form → Submodule ℂ (G k n → ℂ)} {r : ℕ}
  {e : Place k →₀ ℕ} {τ : Multiset (F.Form × ℝ)}

def levelIdeal (e : Place k →₀ ℕ) : Ideal (𝓞 k) := e.prod fun v l => v.asIdeal ^ l

omit [NumberField k] in
theorem levelIdeal_ne (e : Place k →₀ ℕ) : levelIdeal e ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ v.ne_bot

omit [NumberField k] in
theorem pow_dvd_levelIdeal (e : Place k →₀ ℕ) (v : Place k) : v.asIdeal ^ e v ∣ levelIdeal e := by
  by_cases h : e v = 0
  · simp only [h, pow_zero, one_dvd]
  · exact Finset.dvd_prod_of_mem (fun v : Place k => v.asIdeal ^ e v) (Finsupp.mem_support_iff.2 h)

def levelNorm (e : Place k →₀ ℕ) : ℕ := Ideal.absNorm (levelIdeal e)

theorem levelNorm_pos (e : Place k →₀ ℕ) : 0 < levelNorm e :=
  Nat.pos_of_ne_zero fun h => levelIdeal_ne e (Ideal.absNorm_eq_zero_iff.1 h)

theorem levelNorm_eq (e : Place k →₀ ℕ) : levelNorm e = e.prod fun v l => ResidueFieldSize v ^ l := by
  simp [levelNorm, levelIdeal, map_finsuppProd, ResidueFieldSize]

theorem dvd_of_not_pow_dvd {I J : Ideal (𝓞 k)} (hI : I ≠ ⊥) (l : Place k → ℕ) (h : ∀ v : Place k, ¬v.asIdeal ^ (l v + 1) ∣ I)
    (h' : ∀ v : Place k, v.asIdeal ^ l v ∣ J) : I ∣ J := by
  refine (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hI).2 fun p hp => ?_
  let v : Place k := ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
  refine le_trans ?_ (le_emultiplicity_of_pow_dvd (h' v))
  exact Order.le_of_lt_add_one (by exact_mod_cast emultiplicity_lt_iff_not_dvd.2 (h v))

theorem rank_le (hτ : τ ∈ Adelic.spectrum F V r e) {x} (hx : x ∈ τ) : F.rank x.1 ≤ r :=
  hτ.1 ▸ Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun x : F.Form × ℝ => F.rank x.1) hx)

theorem card_exponents (hF : F.ImaginaryQuadraticCuspFormHypotheses) (hτ : τ ∈ Adelic.spectrum F V r e) (ε) : (exponents F τ ε).card = r := by
  simp [exponents, Multiset.card_bind, hF.card_arch, ← hτ.1]

theorem conductor_le (hF : F.ImaginaryQuadraticCuspFormHypotheses) (hV : Adelic.AdelicCuspFormHypotheses F V) (hτ : τ ∈ Adelic.spectrum F V r e) {R : ℝ} (hR : 1 ≤ R)
    (h : ∀ ε, ∀ l ∈ Finset.Icc 1 r, ‖(exponents F τ ε).esymm l‖ ≤ R ^ l) {x} (hx : x ∈ τ) :
    F.conductor x.1 ≤ (levelNorm e * ((2 + 2 * r) * R) ^ 2) ^ r := by
  have r0 : (0 : ℝ) ≤ r := by positivity
  obtain ⟨ha, φ, hφ, ne, lev⟩ := hτ.2 x hx
  have fin : Ideal.absNorm (F.cond x.1) ≤ levelNorm e ^ F.rank x.1 := by
    refine Nat.le_of_dvd (pow_pos (levelNorm_pos e) _) ?_
    rw [levelNorm, ← map_pow]
    refine map_dvd _ (dvd_of_not_pow_dvd (hF.cond_ne _) _ (fun v => (hV.meaning _ _).cond_level v e φ hφ ne lev) fun v => ?_)
    rw [pow_mul']; exact pow_dvd_pow_of_dvd (pow_dvd_levelIdeal e v) _
  have one (ε : ℤˣ) {y} (hy : y ∈ F.arch x.1) : 2 + ‖y.2 + (ε : ℤ) * y.1‖ / 2 ≤ (2 + 2 * r) * R := by
    have c := card_exponents hF hτ ε
    have := norm_le_of_esymm (s := exponents F τ ε) (by linarith) (c ▸ h ε)
      (Multiset.mem_bind.2 ⟨x, hx, Multiset.mem_map_of_mem _ hy⟩)
    have t := norm_sub_le ((y.2 + (ε : ℤ) * y.1) / 2 + x.2) (x.2 : ℂ)
    rw [c] at this
    simp only [add_sub_cancel_right, norm_div, Complex.norm_ofNat, Complex.norm_real, norm_eq_abs] at t
    nlinarith
  have inf : F.archConductor x.1 ≤ (((2 + 2 * r) * R) ^ 2) ^ F.rank x.1 := by
    refine (Multiset.prod_map_le_prod_map₀ _ (fun _ => ((2 + 2 * r) * R) ^ 2) (fun _ _ => by positivity) fun y hy => ?_).trans
      (by simp [hF.card_arch])
    rw [sq]
    exact mul_le_mul (by simpa using one 1 hy) (by simpa [sub_eq_add_neg] using one (-1) hy) (by positivity) (by positivity)
  have e1 : (1 : ℝ) ≤ levelNorm e := by exact_mod_cast levelNorm_pos e
  calc F.conductor x.1 ≤ (levelNorm e * ((2 + 2 * r) * R) ^ 2) ^ F.rank x.1 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg (by exact_mod_cast fin) inf (by positivity) (by positivity)
    _ ≤ _ := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le e1 (one_le_pow₀ (by nlinarith))) (rank_le hτ hx)

theorem powerSums_params (τ : Multiset (F.Form × ℝ)) :
    powerSums (params F τ) = (τ.map fun x => shift (F.seq x.1) x.2).sum := by
  induction τ using Multiset.induction with
  | empty => ext n; simp [powerSums, params]
  | cons x τ ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ← ih]
    ext n
    simp only [powerSums, params, Multiset.cons_bind, Multiset.map_add, Multiset.sum_add, Pi.add_apply, add_left_inj,
      Multiset.map_map, Function.comp, mul_pow, Multiset.sum_map_mul_right, shift, Forms.seq]
    rw [rpow_def_of_pos (placeNorm_pos₈ _), Complex.ofReal_exp, ← Complex.exp_nat_mul, deg_eq]
    congr 2; push_cast; ring

theorem norm_powerSums_le (hF : F.ImaginaryQuadraticCuspFormHypotheses) (hτ : τ ∈ Adelic.spectrum F V r e) (n : Power k) :
    ‖powerSums (params F τ) n‖ ≤ exp ((2 * r + 1) * deg n) := by
  have N1 : (1 : ℝ) ≤ ResidueFieldSize n.1 := by exact_mod_cast one_le_two.trans (two_le_placeNorm₃ n.1)
  have each : ∀ z ∈ params F τ n.1, ‖z ^ (n.2 : ℕ)‖ ≤ exp ((r + 1) * deg n) := by
    simp only [params, Multiset.mem_bind, Multiset.mem_map]
    rintro _ ⟨x, hx, z, hz, rfl⟩
    rw [deg_eq, mul_left_comm, exp_nat_mul, norm_pow, mul_comm (r + 1 : ℝ), ← rpow_def_of_pos (placeNorm_pos₈ _)]
    gcongr
    rw [norm_mul, Complex.norm_real, norm_of_nonneg (by positivity), add_comm, rpow_add (placeNorm_pos₈ _)]
    refine mul_le_mul ((hF.bound _ _ z hz).trans ?_) ?_ (by positivity) (by positivity) <;> apply rpow_le_rpow_of_exponent_le N1
    · have : (0 : ℝ) ≤ 1 / (F.rank x.1 ^ 2 + 1) := by positivity
      linarith [hF.θ_le x.1]
    · linarith [(abs_le.1 (hτ.2 x hx).1).1, Nat.cast_nonneg (α := ℝ) r]
  have card : (params F τ n.1).card = r := by simp [params, Multiset.card_bind, hF.card_α, ← hτ.1]
  have le : (r : ℝ) ≤ exp (r * deg n) := by
    rw [exp_nat_mul, exp_deg]; exact_mod_cast (Nat.lt_pow_self (two_le_size n)).le
  refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ (exp ((r + 1) * deg n)) ?_).trans ?_)
  · simpa only [Multiset.forall_mem_map_iff] using each
  · rw [Multiset.card_map, Multiset.card_map, card, nsmul_eq_mul]
    grw [show (r : ℝ) * exp ((r + 1) * deg n) ≤ exp (r * deg n) * exp ((r + 1) * deg n) by gcongr]
    rw [← exp_add]; apply le_of_eq; ring_nf

theorem norm_eval_le {a : Power k → ℂ} {c y : ℝ} (hc : 0 ≤ c) (ha : ∀ n, ‖a n‖ ≤ exp (c * deg n)) {b : Poly k}
    (hb : HasDegreeLE y b) : ‖eval a b‖ ≤ mass b * exp (c * y) := by
  rw [eval_eq, mass, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun m hm => ?_
  rw [norm_mul]
  gcongr
  refine le_trans ?_ (exp_le_exp.2 (mul_le_mul_of_nonneg_left (hb m hm) hc))
  rw [monomialDegree, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, exp_sum, norm_prod]
  gcongr with n
  rw [nsmul_eq_mul, mul_left_comm, exp_nat_mul, norm_pow]
  gcongr; exact ha n

end AutomorphicGLn.Family.Small
