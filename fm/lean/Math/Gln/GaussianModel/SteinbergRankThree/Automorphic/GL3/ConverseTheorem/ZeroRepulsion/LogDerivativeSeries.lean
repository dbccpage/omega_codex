import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Basic

noncomputable section
namespace AutomorphicGLn.Converse.Zeros
open AutomorphicGLn.Statement Filter Topology Real ComplexConjugate

variable {k : Type} [Field k] [NumberField k] {a : Power k → ℂ} {x : ℝ} {s : ℂ}

def dir (a : Power k → ℂ) (s : ℂ) : ℂ := ∑' n, shift a s n

def Conv (a : Power k → ℂ) (x : ℝ) : Prop := ∀ y > x, Summable fun n => ‖a n‖ * exp (-y * deg n)

def mangoldt (a : Power k → ℂ) (n : Power k) : ℂ := (log (ResidueFieldSize n.1) : ℝ) * a n

theorem Conv.summable (h : Conv a x) (hs : x < s.re) : Summable (shift a s) :=
  .of_norm (by simpa only [norm_shift] using h _ hs)

theorem Conv.mul_deg (h : Conv a x) : Conv (fun n => a n * deg n) x := fun y hy => by
  have d0 : 0 < (y - x) / 2 := by linarith
  refine ((h ((x + y) / 2) (by linarith)).div_const ((y - x) / 2)).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  have : deg n ≤ exp ((y - x) / 2 * deg n) / ((y - x) / 2) := by
    rw [le_div_iff₀ d0]; linarith [add_one_le_exp ((y - x) / 2 * deg n)]
  rw [norm_mul, Complex.norm_of_nonneg (deg_pos n).le]
  calc _ ≤ ‖a n‖ * (exp ((y - x) / 2 * deg n) / ((y - x) / 2)) * exp (-y * deg n) := by gcongr
    _ = _ := by rw [mul_assoc, div_mul_eq_mul_div, ← exp_add, mul_div_assoc]; congr 3; ring

theorem Conv.mul_pow (h : Conv a x) : ∀ l : ℕ, Conv (fun n => a n * (deg n : ℂ) ^ l) x
  | 0 => by simpa using h
  | l + 1 => by simpa only [pow_succ, mul_assoc] using (h.mul_pow l).mul_deg

theorem Conv.hasDerivAt (h : Conv a x) (hs : x < s.re) : HasDerivAt (dir a) (-dir (fun n => a n * deg n) s) s := by
  obtain ⟨y, hy, hy'⟩ := exists_between hs
  rw [dir, ← tsum_neg]
  refine hasDerivAt_tsum_of_isPreconnected (g := fun n s => shift a s n) (g' := fun n s => -shift (fun n => a n * deg n) s n)
    (h.mul_deg y hy) (isOpen_lt continuous_const Complex.continuous_re) (convex_halfSpace_re_gt y).isPreconnected
    (fun n z _ => ?_) (fun n z hz => ?_) hy' (h.summable hs) hy'
  · exact (((hasDerivAt_neg' z).mul_const _).cexp.const_mul _).congr_deriv (by simp only [shift]; ring)
  · have := deg_pos n
    rw [norm_neg, norm_shift]; gcongr; exact le_of_lt hz

theorem Conv.analyticAt (h : Conv a x) (hs : x < s.re) : AnalyticAt ℂ (dir a) s :=
  DifferentiableOn.analyticAt (s := {z | x < z.re}) (fun _ hz => (h.hasDerivAt hz).differentiableAt.differentiableWithinAt)
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)

theorem conv_of_sum_le {B : ℝ} (h : ∀ T : Finset (Power k), ∑ n ∈ T, ‖a n‖ * exp (-x * deg n) ≤ B) :
    Conv a x ∧ ∀ s : ℂ, x ≤ s.re → ‖dir a s‖ ≤ B := by
  have S := summable_of_sum_le (fun _ => by positivity) h
  have le (y) (hy : x ≤ y) (n) : ‖a n‖ * exp (-y * deg n) ≤ ‖a n‖ * exp (-x * deg n) := by have := deg_pos n; gcongr
  exact ⟨fun y hy => S.of_nonneg_of_le (fun _ => by positivity) (le y hy.le), fun s hs =>
    (tsum_of_norm_bounded S.hasSum fun n => (norm_shift _ _ _).trans_le (le _ hs n)).trans (S.tsum_le_of_sum_le h)⟩

theorem norm_powerSums_le {β : Place k → Multiset ℂ} {θ : ℝ} (h : ∀ v, ∀ z ∈ β v, ‖z‖ ≤ (ResidueFieldSize v : ℝ) ^ θ) (n : Power k) :
    ‖powerSums β n‖ ≤ (β n.1).card * exp (θ * deg n) := by
  refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ (exp (θ * deg n)) ?_).trans (by simp))
  simp only [Multiset.forall_mem_map_iff, norm_pow]
  intro z hz
  grw [h _ z hz, rpow_def_of_pos (placeNorm_pos₈ _), ← exp_nat_mul, deg_eq]
  exact le_of_eq (by ring_nf)

omit [NumberField k] in
theorem powerSums_tensor {α α' β : Place k → Multiset ℂ} {n : Power k} (h : β n.1 = tensor (α n.1) ((α' n.1).map conj)) :
    powerSums β n = powerSums α n * conj (powerSums α' n) := by
  simp only [powerSums, h, tensor]
  induction α n.1 using Multiset.induction_on with
  | empty => simp
  | cons z t ih =>
    simp only [Multiset.cons_product, Multiset.map_add, Multiset.sum_add, ih, Multiset.map_cons, Multiset.sum_cons, add_mul]
    simp [mul_pow, Multiset.sum_map_mul_left, map_multiset_sum]

variable (k) in
theorem sum_dvd_le {ε : ℝ} (hε : 0 < ε) : ∃ C ≥ 0, ∀ f : Ideal (NumberField.RingOfIntegers k), f ≠ ⊥ → ∀ T : Finset (Power k),
    (∀ n ∈ T, n.1.asIdeal ∣ f) → ∑ n ∈ T, log (ResidueFieldSize n.1) * exp (-ε * deg n) ≤ log (Ideal.absNorm f) * C := by
  classical
  have S : Summable fun j : ℕ+ => exp (-(ε * log 2)) ^ (j : ℕ) :=
    (summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.2 (neg_neg_of_pos (by positivity)))).comp_injective PNat.coe_injective
  refine ⟨∑' j : ℕ+, exp (-(ε * log 2)) ^ (j : ℕ), by positivity, fun f hf T hT => ?_⟩
  have dvd : ∏ v ∈ T.image Prod.fst, v.asIdeal ∣ f :=
    Finset.prod_dvd_of_coprime (fun v _ w _ h => v.isCoprime_of_ne w h) (Finset.forall_mem_image.2 hT)
  have le : ∑ v ∈ T.image Prod.fst, log (ResidueFieldSize v) ≤ log (Ideal.absNorm f) := by
    rw [← log_prod fun v _ => (placeNorm_pos₈ v).ne']
    refine log_le_log (Finset.prod_pos fun v _ => placeNorm_pos₈ v) ?_
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hf)) (map_dvd Ideal.absNorm dvd)
    rw [map_prod] at this
    exact_mod_cast this
  refine le_trans ?_ (mul_le_mul le (S.sum_le_tsum (T.image Prod.snd) fun _ _ => by positivity) (by positivity) (by positivity))
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine le_trans (Finset.sum_le_sum fun n _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_product fun _ _ _ => by positivity)
  rw [← exp_nat_mul, deg_eq, neg_mul, mul_left_comm ε, mul_neg]
  gcongr; exact mod_cast two_le_placeNorm₃ _

variable {F : Forms k} {σ τ : F.Form} {θ : ℝ} {β : Place k → Multiset ℂ} {L : ℂ → ℂ}

theorem term_eq (a : Power k → ℂ) (s : ℂ) (n : Power k) :
    a n / ((n.2 : ℕ) * (size n : ℂ) ^ s) = shift (fun n => a n / (n.2 : ℕ)) s n := by
  rw [shift, size_cpow, neg_mul, Complex.exp_neg]; ring

theorem mangoldt_eq (a : Power k → ℂ) : mangoldt a = fun n => a n / (n.2 : ℕ) * deg n := by
  ext n; simp only [mangoldt, deg_eq, Complex.ofReal_mul, Complex.ofReal_natCast]; field_simp

theorem conv_log (h : F.IsRankinSelberg σ τ θ β L) : Conv (fun n => powerSums β n / (n.2 : ℕ)) 1 := fun y hy => by
  simpa only [term_eq, norm_shift, Complex.ofReal_re] using (h.summable y hy).norm

theorem conv_true (h : F.IsRankinSelberg σ τ θ β L) : Conv (mangoldt (powerSums β)) 1 :=
  mangoldt_eq (powerSums β) ▸ (conv_log h).mul_deg

theorem dir_true (h : F.IsRankinSelberg σ τ θ β L) (hs : 1 < s.re) : dir (mangoldt (powerSums β)) s = -logDeriv L s := by
  have e : L =ᶠ[𝓝 s] fun s => Complex.exp (dir (fun n => powerSums β n / (n.2 : ℕ)) s) :=
    ((isOpen_lt continuous_const Complex.continuous_re).eventually_mem hs).mono fun z hz => by
      simp only [h.eq z hz, euler, term_eq, dir]
  rw [logDeriv_apply, e.deriv_eq, e.eq_of_nhds, ((conv_log h).hasDerivAt hs).cexp.deriv, mangoldt_eq]
  field_simp

variable (F) in
def naive (σ τ : F.Form) : Power k → ℂ := mangoldt fun n => F.seq σ n * conj (F.seq τ n)

variable (P : F.ImaginaryQuadraticCuspFormHypotheses) {K : ℕ}

theorem norm_true_le (h : F.IsRankinSelberg σ τ (P.θ σ + P.θ τ) β L) (hσ : F.rank σ ≤ K) (hτ : F.rank τ ≤ K) (n : Power k) :
    ‖powerSums β n‖ ≤ K * K * exp ((1 - 2 * (1 / (K ^ 2 + 1))) * deg n) := by
  have := deg_pos n
  refine (norm_powerSums_le h.bound n).trans ?_
  rw [h.card, Nat.cast_mul]; gcongr
  linarith [P.θ_le_of_rank hσ, P.θ_le_of_rank hτ]

theorem sum_change_le (K : ℕ) : ∃ C ≥ 0, ∀ Y, ∀ σ ∈ F.small K Y, ∀ τ ∈ F.small K Y, ∀ β L,
    F.IsRankinSelberg σ τ (P.θ σ + P.θ τ) β L → ∀ T : Finset (Power k),
    ∑ n ∈ T, ‖(naive F σ τ - mangoldt (powerSums β)) n‖ * exp (-(1 - 1 / (K ^ 2 + 1)) * deg n) ≤ C * log Y := by
  classical
  obtain ⟨C, C0, hC⟩ := sum_dvd_le k (ε := 1 / (K ^ 2 + 1)) (by positivity)
  refine ⟨2 * (K * K) * (2 * C), by positivity, fun Y σ hσ τ hτ β L h T => ?_⟩
  have pos (σ) : (0 : ℝ) < Ideal.absNorm (F.cond σ) := mod_cast P.one_le_cond σ
  have H := hC _ (mul_ne_zero (P.cond_ne σ) (P.cond_ne τ)) {n ∈ T | n.1.asIdeal ∣ F.cond σ * F.cond τ}
    fun n hn => (Finset.mem_filter.1 hn).2
  rw [map_mul, Nat.cast_mul, log_mul (pos σ).ne' (pos τ).ne'] at H
  grw [log_le_log (pos σ) ((F.cond_le σ).trans hσ.2.2), log_le_log (pos τ) ((F.cond_le τ).trans hτ.2.2)] at H
  rw [← Finset.sum_filter_of_ne (p := fun n : Power k => n.1.asIdeal ∣ F.cond σ * F.cond τ) fun n _ => not_imp_comm.1 fun e => by
    simp [naive, mangoldt, powerSums_tensor (h.unramified n.1 fun d => e (d.mul_left _)), Forms.seq]]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left H (show (0 : ℝ) ≤ 2 * (K * K) by positivity)).trans (le_of_eq (by ring)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [Pi.sub_apply, naive, mangoldt, mangoldt, ← mul_sub, norm_mul, Complex.norm_of_nonneg (by positivity)]
  grw [norm_sub_le, norm_true_le P h hσ.2.1 hτ.2.1, norm_mul, Complex.norm_conj, P.norm_seq_le_of_rank hσ.2.1, P.norm_seq_le_of_rank hτ.2.1]
  generalize (1 / (K ^ 2 + 1) : ℝ) = ε
  rw [show -ε * deg n = (1 - 2 * ε) * deg n + -(1 - ε) * deg n by ring, exp_add,
    show (1 - 2 * ε) * deg n = (1 / 2 - ε) * deg n + (1 / 2 - ε) * deg n by ring, exp_add]
  exact le_of_eq (by ring)

theorem exists_lower [IsImaginaryQuadratic k] (K : ℕ) : ∃ c > 0, ∀ σ τ, F.IsNormalised σ → F.IsNormalised τ → F.rank σ ≤ K →
    F.rank τ ≤ K → ∀ s : ℂ, s.re = 2 → c ≤ ‖P.L σ τ s‖ := by
  obtain ⟨A, hA⟩ := (summable_deg k (s := 1 + 2 * (1 / (K ^ 2 + 1))) (lt_add_of_pos_right _ (by positivity))).mul_left (K * K : ℝ)
  refine ⟨exp (-A), exp_pos _, fun σ τ nσ nτ hσ hτ s hs => ?_⟩
  obtain ⟨β, h⟩ := P.rankinSelberg σ τ nσ nτ
  rw [h.eq s (by linarith), euler, Complex.norm_exp, exp_le_exp]
  refine neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans (tsum_of_norm_bounded hA fun n => ?_))
  rw [term_eq, norm_shift, norm_div, Complex.norm_natCast, hs]
  grw [div_le_self (norm_nonneg _) (Nat.one_le_cast.2 n.2.pos), norm_true_le P h hσ hτ, mul_assoc, ← exp_add]
  exact le_of_eq (by ring_nf)

theorem ne_zero_of_one_le (nσ : F.IsNormalised σ) (nτ : F.IsNormalised τ) (hs : 1 ≤ s.re) (ne : σ ≠ τ ∨ s ≠ 1) : P.L σ τ s ≠ 0 := by
  obtain ⟨c, h⟩ := P.zeroFree (max (F.rank σ) (F.rank τ))
  obtain ⟨Y, h, hY⟩ := (h.and (eventually_ge_atTop (max |s.im| (max (F.conductor σ) (F.conductor τ))))).exists
  simp only [max_le_iff] at hY
  exact h σ ⟨nσ, by simp, hY.2.1⟩ τ ⟨nτ, by simp, hY.2.2⟩ s
    (by linarith [rpow_nonneg ((abs_nonneg _).trans hY.1) (-c)]) hY.1 ne

end AutomorphicGLn.Converse.Zeros
