import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.Entire
import Gln.Reciprocity.FontaineMazur.Character.Reduction.EulerFactors

noncomputable section

open MeasureTheory Complex Set Filter Topology
open ArithmeticFunction (vonMangoldt)

namespace FontaineMazurTheory.Automorphy.Completion

open Character Character.Euler

def point (p j : ℕ) : ℝ := Real.log (p ^ (j + 1) : ℕ)

def atoms (b : ℕ → ℕ → ℂ) : ℝ → ℂ := Function.extend (fun x : Nat.Primes × ℕ => point x.1 x.2) (fun x => b x.1 (x.2 + 1)) 0

def SumsLE (b : ℕ → ℕ → ℂ) (C : ℝ) : Prop := ∀ p, p.Prime → ∀ j > 0, ‖b p j‖ ≤ C

def dirichlet (B : ℝ → ℂ) (s : ℂ) : ℂ := ∫ u : ℝ, exp (-s * u) * B u ∂primeMeasure

variable {b : ℕ → ℕ → ℂ} {B : ℝ → ℂ} {C σ : ℝ} {p : ℕ} {s : ℂ}

theorem point_eq (p j : ℕ) : point p j = (j + 1) * Real.log p := by simp [point]

theorem ae_of_points {P : ℝ → Prop} (prime : ∀ p, p.Prime → ∀ j, P (point p j)) (arch : ∀ᵐ u ∂archMeasure, P u) :
    ∀ᵐ u ∂placeMeasure, P u := by
  refine ae_add_measure_iff.2 ⟨ae_primeMeasure_iff.2 fun n hn => ?_, arch⟩
  obtain ⟨p, j, hp, rfl⟩ := (isPrimePow_iff_pow_succ n).1 hn
  exact prime p hp.nat_prime j

theorem point_of_ae {P : ℝ → Prop} (h : ∀ᵐ u ∂placeMeasure, P u) (hp : p.Prime) (j : ℕ) : P (point p j) :=
  (ae_placeMeasure_iff.1 h).1 _ (hp.isPrimePow.pow j.succ_ne_zero)

private theorem power_injective : Function.Injective fun x : Nat.Primes × ℕ => (x.1 : ℕ) ^ (x.2 + 1) :=
  Subtype.val_injective.comp Nat.Primes.prodNatEquiv.injective

theorem atoms_point (b : ℕ → ℕ → ℂ) (hp : p.Prime) (j : ℕ) : atoms b (point p j) = b p (j + 1) :=
  Function.Injective.extend_apply (f := fun x : Nat.Primes × ℕ => point x.1 x.2) (fun x y e => power_injective <|
    Nat.cast_injective (Real.log_injOn_pos (mem_Ioi.2 (Nat.cast_pos.2 (pow_pos x.1.2.pos _)))
      (mem_Ioi.2 (Nat.cast_pos.2 (pow_pos y.1.2.pos _))) e)) _ _ (⟨p, hp⟩, j)

private theorem countable_atoms (b : ℕ → ℕ → ℂ) : {u | atoms b u ≠ 0}.Countable := by
  refine Countable.mono ?_ (countable_range fun x : Nat.Primes × ℕ => point x.1 x.2)
  exact fun u h => by_contra fun no => h (Function.extend_apply' _ _ _ no)

theorem measurable_atoms (b : ℕ → ℕ → ℂ) : Measurable (atoms b) :=
  (measurable_const (a := 0)).measurable_of_countable_ne (by simpa only [ne_comm] using countable_atoms b)

theorem atoms_arch (b : ℕ → ℕ → ℂ) : ∀ᵐ u ∂archMeasure, atoms b u = 0 :=
  ae_archMeasure_iff.2 ((ae_iff.2 ((countable_atoms b).measure_zero _)).mono fun _ h _ => h)

theorem SumsLE.nonneg (h : SumsLE b C) : 0 ≤ C := (norm_nonneg _).trans (h 2 Nat.prime_two 1 one_pos)

theorem SumsLE.norm_atoms (h : SumsLE b C) (u : ℝ) : ‖atoms b u‖ ≤ C := by
  classical
  rw [atoms, Function.extend_def]
  split_ifs with k
  exacts [h _ k.choose.1.2 _ (Nat.succ_pos _), by simpa using h.nonneg]

private theorem hasSum_points {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ → X} {a : X} :
    HasSum (fun x : Nat.Primes × ℕ => Real.log (x.1 : ℕ) • f (point x.1 x.2)) a ↔
      HasSum (fun n : ℕ => vonMangoldt n • f (Real.log n)) a := by
  rw [← power_injective.hasSum_iff fun n hn => smul_eq_zero_of_left (ArithmeticFunction.vonMangoldt_eq_zero_iff.2 fun h =>
    hn ⟨_, congrArg Subtype.val (Nat.Primes.prodNatEquiv.apply_symm_apply ⟨n, h⟩)⟩) _]
  congr! 2 with x
  rw [Function.comp_apply, ArithmeticFunction.vonMangoldt_apply_pow (by simp), ArithmeticFunction.vonMangoldt_apply_prime x.1.2, point]

private theorem integrable_points {f : ℝ → ℝ} :
    Integrable f primeMeasure ↔ Summable fun x : Nat.Primes × ℕ => Real.log (x.1 : ℕ) * ‖f (point x.1 x.2)‖ :=
  integrable_primeMeasure_iff.trans (exists_congr fun _ => (hasSum_points (f := (‖f ·‖))).symm)

theorem Converges.of_finite (hB : Measurable B) (hC : ∀ u, ‖B u‖ ≤ C) (h : ∀ᶠ p in cofinite, p.Prime → ∀ j, B (point p j) = 0) :
    Converges B 4⁻¹ := by
  refine ⟨by norm_num, hB, .add_measure (integrable_points.2 ((summable_prod_of_nonneg fun _ => mul_nonneg
    (Real.log_natCast_nonneg _) (norm_nonneg _)).2 ⟨fun p => ?_, summable_zero.of_norm_bounded_eventually ?_⟩)) ?_⟩
  · have pos : 0 < Real.log (p : ℕ) := Real.log_pos (mod_cast p.2.one_lt)
    refine (((summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul 1 (r := 4⁻¹ * Real.log (p : ℕ)) (by positivity))).mul_left
      (Real.log (p : ℕ) ^ 2 * C)).of_nonneg_of_le (fun _ => by positivity) fun j => ?_
    grw [point_eq, Real.norm_of_nonneg (by positivity), hC]
    push_cast; exact le_of_eq (by ring_nf)
  · filter_upwards [Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually h] with p hp
    simp [hp p.2]
  · simpa using (integrable_arch one_pos (σ := 4⁻¹) (by norm_num)).mul_bdd (c := C) hB.norm.aestronglyMeasurable (by simp [hC])

private theorem ae_term_le (hC : ∀ u, ‖B u‖ ≤ C) (hs : σ ≤ s.re) : ∀ᵐ u : ℝ ∂primeMeasure, ‖exp (-s * u) * B u‖ ≤ Real.exp (-σ * u) * C :=
  (ae_add_measure_iff.1 ae_pos).1.mono fun u hu => norm_mul_le_of_le (norm_cexp_le hu.le hs) (hC u)

private theorem integrable_term (hB : Measurable B) (hC : ∀ u, ‖B u‖ ≤ C) (hs : 1 < s.re) :
    Integrable (fun u : ℝ => exp (-s * u) * B u) primeMeasure :=
  ((integrable_prime hs).mul_const C).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_term_le hC le_rfl)

theorem SumsLE.converges (h : SumsLE b C) (hσ : 1 < σ) (le : σ ≤ 2) : Converges (atoms b) σ :=
  .of_bounded (measurable_atoms b) h.norm_atoms hσ le

theorem SumsLE.hasDerivAt (h : SumsLE b C) (hs : 1 < s.re) :
    HasDerivAt (eulerProduct b) (eulerProduct b s * (laplace (atoms b) s - dirichlet (atoms b) 2)) s := by
  have int {s : ℂ} := integrable_term (s := s) (measurable_atoms b) h.norm_atoms
  obtain ⟨σ, hσ, lt⟩ := exists_between (lt_min hs one_lt_two)
  rw [lt_min_iff] at lt
  have val : laplace (atoms b) s - dirichlet (atoms b) 2 = -dirichlet (atoms b) s := by
    have i := (h.converges hσ lt.2.le).integrable_sub (s := 2) lt.2.le lt.1.le
    rw [laplace, placeMeasure, integral_add_measure i.left_of_add_measure i.right_of_add_measure,
      integral_eq_zero_of_ae (μ := archMeasure) ((atoms_arch b).mono fun u hu => by simp [hu])]
    simp only [sub_mul, integral_sub (int (s := 2) (by simp)) (int hs), dirichlet]; ring
  have term_eq (x : Nat.Primes × ℕ) (z : ℂ) : term (b x.1) x.1 z x.2 = exp (-z * point x.1 x.2) * atoms b (point x.1 x.2) / (x.2 + 1) := by
    rw [atoms_point b x.1.2, term, cpow_def_of_ne_zero (mod_cast x.1.2.ne_zero), point_eq]; push_cast; ring_nf
  have le (x : Nat.Primes × ℕ) {z : ℂ} (hz : σ < z.re) :
      ‖exp (-z * point x.1 x.2) * atoms b (point x.1 x.2)‖ ≤ Real.exp (-σ * point x.1 x.2) * C :=
    norm_mul_le_of_le (norm_cexp_le (Real.log_natCast_nonneg _) hz.le) (h.norm_atoms _)
  have bound := (integrable_points.1 (integrable_prime hσ)).mul_right C
  simp only [Real.norm_eq_abs, Real.abs_exp, mul_assoc] at bound
  have C0 := h.nonneg
  have sum {z : ℂ} (hz : σ < z.re) : Summable fun x : Nat.Primes × ℕ => term (b x.1) x.1 z x.2 := by
    refine (bound.mul_left 2).of_norm_bounded fun x => ?_
    rw [term_eq, norm_div, ← mul_assoc]
    refine (div_le_self (norm_nonneg _) (by norm_cast; simp)).trans ((le x hz).trans (le_mul_of_one_le_left (by positivity) ?_))
    linarith [Real.log_two_gt_d9, Real.log_le_log two_pos (Nat.ofNat_le_cast.2 x.1.2.two_le)]
  have d := hasDerivAt_tsum_of_isPreconnected (g := fun (x : Nat.Primes × ℕ) z => term (b x.1) x.1 z x.2)
    (g' := fun x z => -(Real.log (x.1 : ℕ) • (exp (-z * point x.1 x.2) * atoms b (point x.1 x.2)))) bound
    (isOpen_lt continuous_const continuous_re) (convex_halfSpace_re_gt σ).isPreconnected (fun x z _ => by
      simp only [term_eq]
      refine (((hasDerivAt_cexp_neg_mul _ z).mul_const _).div_const _).congr_deriv ?_
      rw [div_eq_iff (Nat.cast_add_one_ne_zero _), real_smul, point_eq]; push_cast; ring)
    (fun x z hz => by grw [norm_neg, norm_smul, le x hz, Real.norm_of_nonneg (Real.log_natCast_nonneg _)]) lt.1 (sum lt.1) lt.1
  have near : eulerProduct b =ᶠ[𝓝 s] fun z => exp (∑' x : Nat.Primes × ℕ, term (b x.1) x.1 z x.2) :=
    ((continuous_re.tendsto s).eventually_const_lt lt.1).mono fun z hz => congrArg exp (sum hz).tsum_prod.symm
  refine (d.cexp.congr_of_eventuallyEq near).congr_deriv ?_
  rw [val, near.eq_of_nhds, tsum_neg, dirichlet, integral_primeMeasure]
  congr 2
  exact ((hasSum_points (f := fun u : ℝ => exp (-s * u) * atoms b u)).2 ((integrable_primeMeasure_iff.1 (int hs)).of_norm_bounded fun n => by
    rw [norm_smul, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]).hasSum).tsum_eq

theorem exists_euler_bound (C : ℝ) : ∃ M, ∀ b, SumsLE b C → ‖dirichlet (atoms b) 2‖ ≤ M ∧ ∀ s : ℂ, 2 ≤ s.re → ‖eulerProduct b s‖ ≤ M := by
  refine ⟨max _ (Real.exp (∑' p : Nat.Primes, C * (2 * ((p : ℕ) : ℝ) ^ (-2 : ℝ)))), fun b h =>
    ⟨le_max_of_le_left (norm_integral_le_of_norm_le ((integrable_prime one_lt_two).mul_const C) (ae_term_le h.norm_atoms le_rfl)),
      fun s hs => le_max_of_le_right ?_⟩⟩
  have := h.nonneg
  rw [eulerProduct_eq]
  refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 (tsum_of_norm_bounded (summable_bound (s := 2) (by simp) C).hasSum fun p =>
    (norm_localLog_le p.2 (h p p.2) (by linarith)).trans ?_))
  gcongr _ * (_ * ?_)
  exact Real.rpow_le_rpow_of_exponent_le (mod_cast p.2.one_le) (neg_le_neg hs)

theorem exists_gamma (hB : Measurable B) (hC : ∀ u, ‖B u‖ ≤ C) : ∃ Γ : ℂ → ℂ, Γ 2 = 1 ∧
    (∀ s, 1 < s.re → HasDerivAt Γ (Γ s * laplace B s) s) ∧
    ∀ A : ℝ, ∃ M, ∀ s : ℂ, 2 ≤ s.re → s.re ≤ A → ‖Γ s‖ ≤ M * Real.exp (s.im ^ 2 / 2) := by
  have nhds {σ : ℝ} {s : ℂ} (h : σ < s.re) := (isOpen_lt continuous_const continuous_re).mem_nhds h
  obtain ⟨g, hg⟩ := (convex_halfSpace_re_gt 1).exists_forall_hasDerivWithinAt (f := laplace B) fun s (hs : 1 < s.re) => by
    obtain ⟨σ, hσ, lt⟩ := exists_between (lt_min hs one_lt_two)
    rw [lt_min_iff] at lt
    exact ((Converges.of_bounded hB hC hσ lt.2.le).differentiableOn.differentiableAt (nhds lt.1)).differentiableWithinAt
  replace hg (s : ℂ) (hs : 1 < s.re) := (hg s hs).hasDerivAt (nhds hs)
  have int : Integrable (fun u => √u * Real.exp (-2 * u)) placeMeasure := by
    refine .add_measure (((integrable_prime one_lt_two).add (integrable_place one_lt_two).left_of_add_measure).mono' (by fun_prop)
      ((ae_add_measure_iff.1 ae_pos).1.mono fun u hu => ?_)) (by simpa only [Real.sqrt_eq_rpow] using integrable_arch one_half_pos two_pos)
    rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, ← one_add_mul]
    gcongr; exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  obtain ⟨K, hK⟩ : ∃ K, ∀ (s : ℂ) (x : ℝ), 2 ≤ s.re → ‖s - 2‖ ≤ x → ‖laplace B s‖ ≤ 2 * √x * K := by
    refine ⟨_, fun s x hs hx => (norm_integral_le_of_norm_le ((int.mul_const C).const_mul (2 * √x))
      (ae_pos.mono fun u hu => ?_)).trans_eq (integral_const_mul ..)⟩
    rw [← mul_assoc, norm_mul, norm_sub_rev, ← norm_mul]
    refine norm_mul_le_of_le ?_ (hC u)
    rcases le_total 1 (√x * √u) with h | h
    · grw [norm_sub_le, norm_cexp_le hu.le hs, norm_cexp_le (s := 2) (σ := 2) hu.le le_rfl]
      nlinarith [Real.exp_pos (-2 * u)]
    · grw [norm_cexp_sub_le (s' := 2) hu.le hs le_rfl, hx, ← mul_assoc, ← mul_assoc]
      gcongr ?_ * _
      rw [← show (√x * √u) ^ 2 = x * u by rw [mul_pow, Real.sq_sqrt hu.le, Real.sq_sqrt ((norm_nonneg _).trans hx)]]
      nlinarith [mul_nonneg x.sqrt_nonneg u.sqrt_nonneg]
  refine ⟨fun s => exp (g s - g 2), by simp, fun s hs => ((hg s hs).sub_const _).cexp,
    fun A => ⟨Real.exp (A ^ 2 + 16 * K ^ 4), fun s h2 hA => (norm_exp_le_exp_norm _).trans ?_⟩⟩
  have mean := ((convex_halfSpace_re_ge 2).inter (convex_closedBall 2 ‖s - 2‖)).norm_image_sub_le_of_norm_hasDerivWithin_le (x := 2) (y := s)
    (fun z hz => (hg z (one_lt_two.trans_le hz.1)).hasDerivWithinAt) (fun z hz => hK z _ hz.1 (mem_closedBall_iff_norm.1 hz.2))
    (by simp) ⟨h2, mem_closedBall_iff_norm.2 le_rfl⟩
  have sq : ‖s - 2‖ ^ 2 ≤ A ^ 2 + s.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; simp; nlinarith
  have root := Real.sq_sqrt (norm_nonneg (s - 2))
  generalize √‖s - 2‖ = y at mean root
  rw [← root] at mean sq
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [sq_nonneg (y ^ 2 / 2 - 2 * K * y), sq_nonneg (y ^ 2 / 2 - 4 * K ^ 2), sq_nonneg A]

theorem exists_bound {D : ℝ → ℂ} (hD : Measurable D) (hC : ∀ u, ‖D u‖ ≤ C) (R : ℝ) :
    ∃ Γ : ℂ → ℂ, DifferentiableOn ℂ Γ {s | 1 < s.re} ∧ Γ 2 = 1 ∧ ∀ A ≥ (1 : ℝ), ∃ M,
      (∀ s : ℂ, 2 ≤ s.re → s.re ≤ A → ‖Γ s‖ ≤ M * Real.exp (s.im ^ 2 / 2)) ∧
      ∀ B c b, IsCompletion B c 0 → SumsLE b R → B - atoms b =ᵐ[placeMeasure] D → ∃ Z, Differentiable ℂ Z ∧
        (∀ s, 1 < s.re → Z s = Γ s * eulerProduct b s) ∧
        ∀ s : ℂ, |s.re| ≤ A → ‖Z s‖ ≤ M * Real.exp (2 * A * c) * Real.exp (s.im ^ 2 / 2) := by
  obtain ⟨Γ, one, deriv, growth⟩ := exists_gamma hD hC
  obtain ⟨K, hK⟩ := exists_euler_bound R
  refine ⟨Γ, fun s hs => (deriv s hs).differentiableAt.differentiableWithinAt, one, fun A hA => ?_⟩
  obtain ⟨M, hM⟩ := growth (A + 1)
  refine ⟨max M (Real.exp (4 * A * K) * M * K), fun s h1 h2 => by grw [hM s h1 (by linarith), ← le_max_left], fun B c b hB hb eq => ?_⟩
  obtain ⟨Z, diff, val, le⟩ := hB.exists_entire (F := fun s => Γ s * eulerProduct b s) (κ := -dirichlet (atoms b) 2) fun s hs => by
    have lt := lt_min hs one_lt_two
    refine ((deriv s hs).fun_mul (hb.hasDerivAt hs)).congr_deriv ?_
    rw [← laplace_congr eq, (hB.converges lt (by simp)).laplace_sub (hb.converges lt (by simp)) (by simp)]; ring
  refine ⟨Z, diff, val, fun s hs => ?_⟩
  have re : (s + (A + 1 - s.re : ℝ)).re = A + 1 := by simp
  have h1 := norm_mul_le_of_le (hM (s + (A + 1 - s.re : ℝ)) (by linarith) re.le) ((hK b hb).2 (s + (A + 1 - s.re : ℝ)) (by linarith))
  rw [← val _ (by linarith), add_im, ofReal_im, add_zero] at h1
  have h2 : (A + 1 - s.re) * (c / 2 - (-dirichlet (atoms b) 2).re) ≤ 2 * A * c + 4 * A * K := by
    rw [neg_re]
    nlinarith [hB.nonneg, (re_le_norm _).trans (hK b hb).1, (norm_nonneg _).trans (hK b hb).1, (abs_le.1 hs).1, (abs_le.1 hs).2]
  grw [le s (A + 1 - s.re) (by clear * - hs; grind), h2, h1, ← le_max_right, Real.exp_add]
  linarith

end FontaineMazurTheory.Automorphy.Completion
