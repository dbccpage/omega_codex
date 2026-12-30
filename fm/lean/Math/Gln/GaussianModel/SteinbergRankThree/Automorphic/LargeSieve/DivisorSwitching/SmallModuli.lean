import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.Basic

noncomputable section

namespace SteinbergRankThree.Analysis.Sieve.Switch

open NumberField Finset ComplexConjugate MeasureTheory
open Complex (I)
open scoped Classical ENNReal

variable {F : Type} [Field F] [NumberField F] {ε X Z T : ℝ} {N : ℕ} {a b : Ideal (𝓞 F) → ℂ} {𝔡 : Ideal (𝓞 F)}

def Means (N : ℕ) (Z X : ℝ) (a b : Ideal (𝓞 F) → ℂ) (T : ℝ) : Prop := ∃ M : Ideal (𝓞 F) → Ideal (𝓞 F) → ℝ,
  ∑ 𝔡 ∈ ideals F Z, ∑ 𝔵 ∈ ideals F (Z / 𝔡.absNorm), M 𝔡 𝔵 / (𝔡.absNorm * 𝔵.absNorm) ≤ T ∧
    ∀ 𝔡 ∈ ideals F Z, ∀ 𝔵 ∈ ideals F (Z / 𝔡.absNorm), 0 ≤ M 𝔡 𝔵 ∧ ∀ u : ℝ, ∀ Y ≥ (1 : ℝ),
      total Y (fun ψ t => ‖part X a 𝔡 𝔵 ψ t‖ * ‖part X b 𝔡 𝔵 ψ (t + u)‖) ≤ M 𝔡 𝔵 * (1 + |u|) ^ N * Y * (1 + 𝔡.absNorm * 𝔵.absNorm / Z * Y) ^ N

theorem Means.nonneg : Means N Z X a b T → 0 ≤ T
  | ⟨_, l, h⟩ => l.trans' (sum_nonneg fun _ d => sum_nonneg fun _ x => div_nonneg (h _ d _ x).1 (by positivity))

theorem one_le_condAt (ψ : Hecke F) (t) : 1 ≤ condAt ψ t := one_le_mul_of_one_le_of_one_le (Automorphic.one_le_absNorm ψ.ne_bot) (one_le_archSize ψ t)

variable (F) in
theorem exists_totient (p : 0 < ε) : ∃ C > 0, ∀ 𝔪 : Ideal (𝓞 F), 𝔪 ≠ ⊥ → 𝔪.absNorm / (C * (𝔪.absNorm : ℝ) ^ ε) ≤ totient 𝔪 := by
  obtain ⟨C, c, h⟩ := Automorphic.prod_mult_le F p
  refine ⟨C, c, fun 𝔪 n => ?_⟩
  rw [Automorphic.Fourth.Resolve.totient_eq n fun _ => (Automorphic.mem_primeFactors n).2]
  grw [← h 𝔪 n]
  rw [div_eq_mul_inv, ← prod_inv_distrib]
  gcongr with v m
  rw [Automorphic.mem_primeFactors n] at m
  grw [ite_eq_left m, ← Automorphic.two_le_pnorm v, ← show (1 : ℝ) ≤ multiplicity v.asIdeal 𝔪 from mod_cast (dvd_iff_multiplicity_pos (Automorphic.finite_mult v n)).2 m]
  norm_num

def shift (u : ℝ) (b : Ideal (𝓞 F) → ℂ) (𝔫 : Ideal (𝓞 F)) : ℂ := b 𝔫 * Complex.exp ((-(u * Real.log 𝔫.absNorm) : ℝ) * I)

theorem norm_part_shift (n : 𝔡 ≠ ⊥) (𝔵 ψ t u) : ‖part X (shift u b) 𝔡 𝔵 ψ t‖ = ‖part X b 𝔡 𝔵 ψ (t + u)‖ := by
  suffices part X (shift u b) 𝔡 𝔵 ψ t = part X b 𝔡 𝔵 ψ (t + u) * Complex.exp ((-(u * Real.log 𝔡.absNorm) : ℝ) * I) by
    rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  simp only [part, poly_eq, sum_mul]
  refine sum_congr rfl fun 𝔫 m => ?_
  simp only [coprimeRestrict, shift, twistedChar_eq, map_mul, Nat.cast_mul, Real.log_mul (absNorm_pos n).ne' (absNorm_pos (mem_ideals.1 m).1).ne',
    mul_add, add_mul, neg_add, Complex.ofReal_add, Complex.exp_add]
  split_ifs <;> ring

def upper (f : Hecke F → ℝ → ℝ) (ψ : Hecke F) : ℝ≥0∞ := if ψ.Primitive ∧ Normal ψ then ∫⁻ t, .ofReal (f ψ t) else 0

theorem weight_le {d c A P : ℝ} (p : 0 < ε) (l : ε ≤ 1) (hd : 1 ≤ d) (hc : 0 < c) (hA : 0 < A) (hP : 0 < P) (z : 0 < Z) (h : d * c ≤ P * Z) :
    P / (1 + P * A) ^ (N + 2) ≤ Z ^ ε / (A * (c * A) ^ ε * (1 + d / Z * (c * A)) ^ N) := by
  have x : d / Z * (c * A) ≤ P * A := by field_simp; linarith
  have y : (c * A / Z) ^ ε ≤ 1 + P * A := by
    refine le_trans ?_ (Real.rpow_le_self_of_one_le (le_add_of_nonneg_right (by positivity)) l)
    gcongr
    grw [← x, ← hd]; linarith [show 1 / Z * (c * A) = c * A / Z by ring]
  calc _ ≤ P / ((1 + d / Z * (c * A)) ^ N * (c * A / Z) ^ ε * (P * A)) := by rw [pow_succ, pow_succ]; gcongr _ / ((_ + ?_) ^ _ * ?_ * ?_); simp
    _ = _ := by rw [Real.div_rpow (by positivity) z.le]; field_simp

theorem sum_triples_le {P : ℝ} (l : P ≤ Z) (g : _ → ℝ≥0∞) : ∑ 𝔥 ∈ ideals F P, ∑ x ∈ triples 𝔥, g x ≤
    ∑ 𝔡 ∈ ideals F Z, ∑ 𝔵 ∈ ideals F (Z / 𝔡.absNorm), ∑ 𝔠 ∈ ideals F Z, g ((𝔡, 𝔵), 𝔠) := by
  simp only [sum_sigma']
  refine sum_le_sum_of_injOn (fun x => ⟨x.2.1.1, x.2.1.2, x.2.2⟩) ?_ (image_subset_iff.2 ?_) (fun _ _ => le_rfl) (by simp)
  · rintro ⟨_, x⟩ m ⟨_, y⟩ n e
    simp only [mem_coe, mem_sigma, mem_ideals] at m n
    obtain rfl : x = y := by grind
    simp [← (mem_triples m.1.1).1 m.2, ← (mem_triples n.1.1).1 n.2]
  rintro ⟨_, ⟨𝔡, 𝔵⟩, 𝔠⟩ m
  simp only [mem_sigma, mem_ideals] at m ⊢
  obtain rfl := (mem_triples m.1.1).1 m.2
  have le {𝔪} (d : 𝔪 ∣ _) := ((Automorphic.absNorm_le_of_dvd m.1.1 d).trans m.1.2).trans l
  obtain ⟨⟨d, x⟩, c⟩ : (𝔡 ≠ ⊥ ∧ 𝔵 ≠ ⊥) ∧ 𝔠 ≠ ⊥ := by simpa using m.1.1
  exact ⟨⟨d, le ((dvd_mul_right ..).mul_right _)⟩, ⟨x, (le_div_iff₀' (absNorm_pos d)).2 (by simpa using le (dvd_mul_right ..))⟩, c, le (dvd_mul_left ..)⟩

variable [IsTotallyReal F] [HasHybrid F]

omit [HasHybrid F] in
theorem compact_below (ψ : Hecke F) (Y) : IsCompact {t | condAt ψ t ≤ Y} := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  refine (isCompact_closedBall (ψ.t w) Y).of_isClosed_subset (isClosed_le (by unfold condAt; fun_prop) continuous_const) fun t h => ?_
  refine le_trans (le_trans ?_ (le_mul_of_one_le_left (archSize_pos ψ t).le (Automorphic.one_le_absNorm ψ.ne_bot))) h
  rw [archSize_eq, ← mul_prod_erase _ _ (mem_univ w)]
  exact le_trans (by simp [Real.dist_eq]) (le_mul_of_one_le_right (by positivity) (one_le_prod₀ fun v _ => by linarith [abs_nonneg (t - ψ.t v)]))

variable (F) in
theorem dyadic (p : 0 < ε) (N : ℕ) : ∃ C ≥ 0, ∀ f : Hecke F → ℝ → ℝ, (∀ ψ, Continuous (f ψ)) → (∀ ψ t, 0 ≤ f ψ t) → ∀ M ≥ 0, ∀ r ≥ 0,
    (∀ Y ≥ 1, total Y f ≤ M * Y * (1 + r * Y) ^ N) →
      ∑' ψ, upper (fun ψ t => f ψ t / (condAt ψ t * condAt ψ t ^ ε * (1 + r * condAt ψ t) ^ N)) ψ ≤ .ofReal (C * M) := by
  have s := summable_geometric_of_lt_one (r := (2 ^ ε)⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two p))
  refine ⟨(∑' i : ℕ, ((2 : ℝ) ^ ε)⁻¹ ^ i) * 2 ^ (N + 1), by positivity, fun f k z M m r o h => ?_⟩
  let c (i : ℕ) : ℝ := (2 ^ i * ((2 : ℝ) ^ i) ^ ε * (1 + r * 2 ^ i) ^ N)⁻¹
  let B (ψ : Hecke F) (i : ℕ) := {t | condAt ψ t ≤ 2 ^ (i + 1)}
  have one (ψ) : upper (fun ψ t => f ψ t / (condAt ψ t * condAt ψ t ^ ε * (1 + r * condAt ψ t) ^ N)) ψ ≤
      ∑' i : ℕ, if ψ ∈ below F (2 ^ (i + 1)) then .ofReal (c i * ∫ t in B ψ i, f ψ t) else 0 := by
    unfold upper; split_ifs with n; swap; simp
    refine (lintegral_mono (g := fun t => ∑' i, (B ψ i).indicator (fun t => .ofReal (c i * f ψ t)) t) fun t => ?_).trans ?_
    · obtain ⟨i, l, u⟩ := exists_nat_pow_near (one_le_condAt ψ t) one_lt_two
      refine le_trans ?_ (ENNReal.le_tsum i)
      have := one_le_condAt ψ t
      rw [Set.indicator_of_mem (show t ∈ B ψ i from u.le), ← div_eq_inv_mul]
      dsimp only; gcongr; exact z ..
    rw [lintegral_tsum fun i => (Measurable.indicator (by have := k ψ; fun_prop) (compact_below ..).measurableSet).aemeasurable]
    gcongr with i
    rw [lintegral_indicator (compact_below ..).measurableSet]
    split_ifs with m
    · rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (((k ψ).const_mul _).continuousOn.integrableOn_compact (compact_below ..))
        (.of_forall fun t => mul_nonneg (by positivity) (z ..))]
    · simp [show {t | condAt ψ t ≤ 2 ^ (i + 1)} = ∅ from Set.eq_empty_of_forall_notMem fun t l => m (HasHybrid.mem_below.2 ⟨n.1, n.2, t, l⟩)]
  grw [ENNReal.tsum_le_tsum one]
  rw [ENNReal.tsum_comm, mul_assoc, ← tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (s.mul_right _)]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [tsum_eq_sum fun _ => (ite_eq_right ·), sum_ite_mem, inter_self, ← ENNReal.ofReal_sum_of_nonneg fun ψ _ => mul_nonneg (by positivity) (integral_nonneg (z ψ)), ← mul_sum]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (h _ (one_le_pow₀ one_le_two)) (by positivity)).trans ?_)
  grw [show 1 + r * 2 ^ (i + 1) ≤ 2 * (1 + r * 2 ^ i) by rw [pow_succ]; linarith]
  simp only [c, mul_pow, inv_pow, ← Real.rpow_pow_comm zero_le_two, pow_succ]
  field_simp; rfl

variable (F) in
theorem sum_moduli [HasExpansion F] [HasSigned F] (p : 0 < ε) (l : ε ≤ 1) (N : ℕ) : ∃ C ≥ 0, ∀ Z > 0, ∀ {X a b T}, Means N Z X a b T → ∀ P ∈ Set.Ioc (0 : ℝ) 1,
    ∀ D ≥ 0, ∀ {k}, IsTest k → (∀ (ψ : Hecke F) t, ‖hat k ψ t‖ ≤ D * (P / (1 + P * archSize ψ t) ^ (N + 2))) → ∀ e, (∀ w, e w = 0 ∨ e w = 1) → ∀ u,
      ∑ 𝔥 ∈ ideals F (P * Z), ‖pairBy (fun γ => sign e γ * k fun w => Real.log (w γ)) X a (shift u b) 𝔥‖ ≤ C * D * (Z ^ ε) ^ 2 * (1 + |u|) ^ N * T := by
  obtain ⟨A, hA, tot⟩ := exists_totient F p
  obtain ⟨B, hB, dy⟩ := dyadic F p N
  have := HasExpansion.density_pos (F := F)
  refine ⟨density F * A * B, by positivity, fun Z z X a b T h P ⟨hP, one⟩ D hD k test le e par u => ?_⟩
  have := h.nonneg
  obtain ⟨M, sum, h⟩ := h
  let c (𝔡 𝔵 : Ideal (𝓞 F)) := density F * A * D * (Z ^ ε) ^ 2 / (𝔡.absNorm * 𝔵.absNorm)
  let f (𝔡 𝔵 ψ t) := ‖part X a 𝔡 𝔵 ψ t‖ * ‖part X b 𝔡 𝔵 ψ (t + u)‖ / (condAt ψ t * condAt ψ t ^ ε * (1 + 𝔡.absNorm * 𝔵.absNorm / Z * condAt ψ t) ^ N)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
  refine (sum_le_sum fun 𝔥 m => ?_).trans ((sum_triples_le (mul_le_of_le_one_left z.le one)
    fun x => .ofReal (c x.1.1 x.1.2) * ∑' ψ, if ψ.𝔪 = x.2 then upper (f x.1.1 x.1.2) ψ else 0).trans ?_)
  · obtain ⟨n, m⟩ := mem_ideals.1 m
    rw [ofReal_norm, HasSigned.pair_eq _ _ _ _ test n]
    refine enorm_sum_le_of_le _ fun ⟨⟨𝔡, 𝔵⟩, 𝔠⟩ mem => ?_
    obtain rfl := (mem_triples n).1 mem
    obtain ⟨⟨d, x⟩, n⟩ : (𝔡 ≠ ⊥ ∧ 𝔵 ≠ ⊥) ∧ 𝔠 ≠ ⊥ := by simpa using n
    rw [← tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine enorm_tsum_le_tsum_enorm.trans ((ENNReal.tsum_le_tsum ?_).trans (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _))
    rintro ⟨ψ, ⟨(rfl : ψ.𝔪 = 𝔠), rfl, first⟩, prim⟩
    dsimp only
    rw [ite_eq_left rfl, upper, ite_eq_left ⟨prim, first, par⟩, ← integral_const_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t => ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    have hd := Automorphic.one_le_absNorm d
    have hx := Automorphic.one_le_absNorm x
    have hc := absNorm_pos n
    have ha := archSize_pos ψ t
    replace tot := tot _ (mul_ne_zero x n)
    simp only [map_mul, Nat.cast_mul] at m tot
    replace tot : 𝔵.absNorm * ψ.𝔪.absNorm / (A * Z ^ ε) ≤ totient (𝔵 * ψ.𝔪) := tot.trans' (by gcongr; grw [one, ← hd] at m; simpa using m)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, norm_part_shift d, Complex.norm_of_nonneg (by positivity)]
    grw [le, weight_le p l (one_le_mul_of_one_le_of_one_le hd hx) hc ha hP z m, ← tot]
    simp only [c, f, condAt]
    field_simp; rfl
  grw [← sum]
  simp only [mul_sum, sum_sigma' (ideals F Z) fun 𝔡 => ideals F (Z / 𝔡.absNorm)]
  rw [ENNReal.ofReal_sum_of_nonneg fun x m => by have := (h _ (mem_sigma.1 m).1 _ (mem_sigma.1 m).2).1; positivity]
  refine sum_le_sum fun ⟨𝔡, 𝔵⟩ m => ?_
  obtain ⟨pos, h⟩ := h 𝔡 (mem_sigma.1 m).1 𝔵 (mem_sigma.1 m).2
  rw [← mul_sum, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  grw [ENNReal.tsum_le_tsum (g := upper (f 𝔡 𝔵)) fun ψ => by rw [sum_ite_eq]; split_ifs <;> simp,
    dy _ (fun _ => by unfold part; fun_prop) (fun _ _ => by positivity) _ (by positivity) _ (by positivity) (h u)]
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by simp only [c]; ring))

end SteinbergRankThree.Analysis.Sieve.Switch
