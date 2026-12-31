import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.LocalContinuation
import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.ConductorScale
import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.Pole.Main

noncomputable section
namespace Automorphic.Rankin
open NumberField Filter Topology ComplexConjugate GaussianFoundations.Ideles RankTwoForms.Statement
open MeasureTheory hiding integral
open Complex (I)
open mixedEmbedding (mixedSpace)
open scoped SchwartzMap Classical
variable {F : Type} [Field F] [NumberField F]
variable (f : Eigenform F) (S : Finset (Place F)) (ψ : Hecke F) {s : ℂ}

theorem drift_le_conductor (t : ℝ) : 1 + |t - drift ψ| ≤ ψ.𝔪.absNorm * archSize ψ t := by
  have one (w : InfinitePlace F) : 1 + |t - ψ.t w / w.mult| ≤ 2 + |t - ψ.t w / w.mult| + if w.IsReal then 0 else |(ψ.n w : ℝ)| :=
    le_add_of_le_of_nonneg (by simp) (by positivity)
  have one' (w) := (le_add_of_nonneg_right (abs_nonneg _)).trans (one w)
  have le (w : InfinitePlace F) : |t * w.mult - ψ.t w| ≤ (archSize ψ t - 1) * w.mult := by
    have p : (0 : ℝ) < w.mult := mod_cast w.mult_pos
    rw [← div_mul_cancel₀ (ψ.t w) p.ne', ← sub_mul, abs_mul, abs_of_pos p, mul_le_mul_iff_left₀ p, le_sub_iff_add_le']
    exact ((one w).trans (le_self_pow₀ (one' w) w.mult_ne_zero)).trans (by
      simpa [archSize] using Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ {w}) (fun _ _ => by positivity) fun w _ _ => one_le_pow₀ (n := w.mult) (one' w))
  have n : (0 : ℝ) < Module.finrank ℚ F := mod_cast Module.finrank_pos
  have := (Finset.abs_sum_le_sum_abs _ .univ).trans (Finset.sum_le_sum fun w _ => le w)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at this
  rw [← div_mul_cancel₀ (∑ w, ψ.t w) n.ne', ← sub_mul, abs_mul, abs_of_pos n, mul_le_mul_iff_left₀ n, le_sub_iff_add_le'] at this
  exact this.trans (le_mul_of_one_le_left (this.trans' (by positivity)) (mod_cast ψ.absNorm_pos))

def enlarge : Finset (Place F) := S ∪ (Ideal.finite_factors ψ.ne_bot).toFinset

theorem mem_enlarge (v) : v ∈ enlarge S ψ ↔ v ∈ S ∨ v.asIdeal ∣ ψ.𝔪 := by simp [enlarge]
theorem subset_enlarge : S ⊆ enlarge S ψ := Finset.subset_union_left

variable {S} (l : ∀ v ∉ S, ¬v.asIdeal ∣ f.level)
include l

theorem hasProd_hecke (h : 3 < s.re) :
    HasProd (fun v : {v // v ∉ S} => rankinFactor f v.1 (ψ.χ v.1.asIdeal) s) (product f (enlarge S ψ) (idelic ψ) s) := by
  have := (hasProd_subtype_iff_mulIndicator (s := {v | v ∉ enlarge S ψ}) (f := fun v => rankinFactor f v (idelic ψ (primeClass v)) s)).1
    (hasProd_product f (idelic ψ) (fun v n => l v (mt (subset_enlarge S ψ ·) n)) h)
  refine (hasProd_subtype_iff_mulIndicator (s := {v | v ∉ S}) (f := fun v => rankinFactor f v (ψ.χ v.asIdeal) s)).2 (this.congr_fun fun v => ?_)
  by_cases d : v.asIdeal ∣ ψ.𝔪
  · simp [Set.mulIndicator, mem_enlarge, d, ψ.eq_zero _ (mt GaussianFoundations.HeckeCharacters₂.coprime_iff.1 (not_not.2 d)), rankinFactor, eulerFactor, Finset.prod_range_succ]
  · simp [Set.mulIndicator, mem_enlarge, d, idelic_prime ψ d]

theorem product_inv (h : 3 < s.re) : product f (enlarge S ψ⁻¹) (idelic ψ⁻¹) s = conj (product f (enlarge S ψ) (idelic ψ) (conj s)) := by
  refine (hasProd_hecke f _ l h).unique (((hasProd_hecke f ψ l (s := conj s) h).map (starRingEnd ℂ) Complex.continuous_conj).congr_fun fun v => ?_)
  have : conj ((v.1.asIdeal.absNorm : ℂ) ^ (-conj s)) = (v.1.asIdeal.absNorm : ℂ) ^ (-s) := by
    simpa using (Complex.conj_cpow (v.1.asIdeal.absNorm : ℂ) (-s) (by simpa using Real.pi_ne_zero.symm)).symm
  simp [rankinFactor, eulerFactor, Finset.prod_range_succ, this, mul_comm (conj (f.α _)), mul_comm (conj (f.β _))]; ring

theorem nonempty_quartic : Nonempty (Quartic f S) := by
  obtain ⟨P, K, lt, near⟩ := exists_near f l
  choose D near using near
  choose C scale using exists_scale S
  have mem {A : ℕ} {s : ℂ} (h : |s.re| ≤ A) : s ∈ strip (A + 5) := show |s.re - 4| < A + 5 from (abs_sub ..).trans_lt (by norm_num; linarith)
  choose m large slow size using fun (A : ℕ) ψ s => scale A ψ _ s (mem_enlarge S ψ)
  choose T L dT dL ne line le quad dvd using fun A ψ s h => near A (subset_enlarge S ψ) (large A ψ s h) (slow A ψ s h) (idelic_real ψ) (mem h)
  choose R dR eR using fun ψ => exists_entire fun s => have h := Nat.le_ceil |s.re|; ⟨_, _, _, mem h, dT _ ψ s h, dL _ ψ s h, ne _ ψ s h, line _ ψ s h⟩
  have agree (A ψ s h) := eqOn_of_line (isOpen_strip _) (convex_strip _) (four_mem_strip (mem h)) (dL A ψ s h)
    ((dT A ψ s h).fun_mul (dR ψ)).differentiableOn fun z r => by rw [line A ψ s h z r, eR ψ z r]
  have l' (ψ v) (n : v ∉ enlarge S ψ) := l v (mt (subset_enlarge S ψ ·) n)
  have pole {τ s} (h : 3 < s.re) : poles τ s ≠ 0 :=
    mul_ne_zero (Complex.ne_zero_of_re_pos (by simp; linarith)) (Complex.ne_zero_of_re_pos (by simp; linarith))
  refine ⟨R, dR, fun ψ s h => ?_, fun ψ n => ?_, fun ε p => ?_, P.length, fun i => pos (P[i.1].1 : Class F),
    fun i => P[i.1].2 * Complex.exp (pos (P[i.1].1 : Class F)), fun i => neg_pos.2 (Real.log_neg (inorm_pos _) (lt _ (by simp))), fun ψ prim => ?_⟩
  · rw [eqOn_of_line (isOpen_lt continuous_const Complex.continuous_re) (convex_halfSpace_re_gt 3) (by norm_num) (dR ψ).differentiableOn
      (.fun_mul (by unfold poles; fun_prop) (differentiableOn_product f _ (l' ψ))) (eR ψ) h, ← poles, mul_div_cancel_left₀ _ (pole h)]
    exact hasProd_hecke f ψ l h
  · have h : |(1 + drift ψ * I).re| ≤ (1 : ℕ) := by simp
    have q := quad 1 ψ _ h ((agree _ _ _ _ (mem h)).trans_ne (mul_ne_zero (ne _ _ _ _) n))
    intro 𝔫
    induction 𝔫 using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => simp
    | h₂ _ u => simp [Ideal.isUnit_iff.1 u]
    | h₃ 𝔞 𝔭 _ p h =>
      obtain ⟨v, rfl⟩ : ∃ v : Place F, v.asIdeal = 𝔭 := ⟨⟨𝔭, Ideal.isPrime_of_prime p, p.ne_zero⟩, rfl⟩
      simp only [map_mul, mul_ne_zero_iff, mul_pow, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
      intro n
      rw [h n.2, ← idelic_prime ψ (GaussianFoundations.HeckeCharacters₂.coprime_iff.1 (ψ.ne_zero_iff.1 n.1).2), ← Circle.coe_pow, q,
        Complex.cpow_def_of_ne_zero (x := v.asIdeal.absNorm) (mod_cast (one_lt_pnorm v).ne_bot), Circle.coe_exp]
      congr 2; simp; ring
  · filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop ((K + 6) / ε)] with A n big
    refine ⟨|D ⌈A⌉₊ * C ⌈A⌉₊ ^ (4 * ⌈A⌉₊ + K)|, fun ψ s h => ?_⟩
    replace h := h.trans (Nat.le_ceil A)
    have b := le _ ψ s h
    have d := drift_le_conductor ψ s.im
    have one : 1 ≤ ψ.𝔪.absNorm * archSize ψ s.im := d.trans' (by simp)
    rw [agree _ _ _ _ (mem h), mul_div_cancel_left₀ _ (ne _ _ _ _), size, mul_pow, ← mul_assoc] at b
    generalize ψ.𝔪.absNorm * archSize ψ s.im = X at b d one
    grw [b, mul_assoc _ (X ^ _)]
    refine mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
    grw [d, ← pow_add, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le one ?_
    push_cast; linarith [Nat.ceil_lt_add_one n, (div_le_iff₀ p).1 big]
  have nR : R ψ ≠ 0 := Function.ne_iff.2 ⟨4, (eR ψ 4 rfl).trans_ne (mul_ne_zero (pole (by norm_num)) (product_ne_zero f _ (l' ψ) (by norm_num)))⟩
  have neg : drift ψ⁻¹ = -drift ψ := by simp [drift, neg_div]
  have inv : (idelic ψ⁻¹)⁻¹ = idelic ψ := by rw [idelic_inv]; exact inv_inv (idelic ψ)
  have bar := eqOn_of_line (g := fun s => conj (R ψ (conj s))) isOpen_univ convex_univ trivial (dR ψ⁻¹).differentiableOn
    (fun s _ => (differentiableAt_conj_conj_iff.2 (dR ψ _)).differentiableWithinAt) fun s r => by
      rw [eR _ s r, eR _ (conj s) r, product_inv f ψ l (by linarith)]; simp [poles, neg]
  obtain ⟨γ, dγ, eγ⟩ := DvdAt.glue (U := {s | 0 < s.re}) (g := fun s => (P.map fun p => 1 - p.2 * power (idelic ψ) (s - 1) p.1).prod * R ψ⁻¹ (1 - s))
    (dR ψ) nR fun s p => by
      have h := Nat.le_ceil |(1 - s).re|
      have := dvd _ ψ⁻¹ _ h
      rw [inv, neg, neg_neg, sub_sub_cancel] at this
      obtain ⟨k, a, e⟩ := this (fun v n => by rw [idelic_unramified_iff prim]; simp [mem_enlarge, n]) (by simpa) _ (dR ψ) nR (eR ψ)
      have t := ((dT _ ψ⁻¹ _ h).comp (differentiable_id.const_sub 1)).analyticAt s
      refine ⟨_, a.fun_div t (ne _ _ _ _), ?_⟩
      filter_upwards [e, t.continuousAt.eventually_ne (ne _ _ _ _), (continuous_sub_left 1).continuousAt.eventually ((isOpen_strip _).eventually_mem (mem h))]
        with z e n o
      rw [div_mul_eq_mul_div, ← e, agree _ _ _ _ o, eq_div_iff n]
      simp only [Function.comp_apply, id]; ring
  refine ⟨fun i => idelic ψ P[i.1].1, γ, dγ, fun s p => ?_⟩
  rw [← eγ s p, bar trivial, ← Fin.prod_univ_fun_getElem]
  refine congrArg₂ _ (Finset.prod_congr rfl fun i _ => ?_) (by simp)
  simp only [power_apply, neg_sub, sub_eq_add_neg 1 s, add_mul, Complex.exp_add]; ring_nf

omit l in
instance : HasQuartic := ⟨nonempty_quartic⟩

end Automorphic.Rankin
