import Gln.Reciprocity.FontaineMazur.Automorphy.Poles.Dichotomy
import Gln.Reciprocity.FontaineMazur.Automorphy.Poles.Characters

open Filter Topology Real Finset

namespace FontaineMazurTheory.Automorphy.Poles

variable {K : Type} [Field K] [NumberField K] {n k k' p N m : ℕ} {a : Place K → Fin n → ℂ} {β : Place K → Fin k → ℂ}
  {v : Place K} {I : Type} {rank : I → ℕ}

def Separates (τ : ∀ i, Place K → Fin (rank i) → ℂ) (v : Place K) : Prop :=
  ∀ s ⊆ above K (under v), v ∈ s → ∀ (e : Place K → ℕ) (x : Place K → ℂ), 0 < e v →
    (∀ i, ∑ w ∈ s, x w * ∑ r, τ i w r ^ e w = 0) → x v = 0

private theorem vandermonde {V J : Type} (y : J → V → ℂ) (v : V) (s : Finset V) (sep : ∀ w ∈ s, ∃ j, y j v ≠ y j w) (x : V → ℂ)
    (h : ∀ L : List J, L.length ≤ #s → x v * (L.map (y · v)).prod + ∑ w ∈ s, x w * (L.map (y · w)).prod = 0) : x v = 0 := by
  induction s using Finset.cons_induction generalizing x with
  | empty => simpa using h []
  | cons w s hw ih =>
    obtain ⟨⟨j, ne⟩, sep⟩ := (forall_mem_cons ..).1 sep
    refine (mul_eq_zero.1 (ih sep (fun u => x u * (y j u - y j w)) fun L hL => ?_)).resolve_right (sub_ne_zero.2 ne)
    have h₁ := h (j :: L) (by simpa)
    have h₂ := h L (by rw [card_cons]; omega)
    simp only [sum_cons, List.map_cons, List.prod_cons] at h₁ h₂
    simp only [mul_sub, sub_mul, sum_sub_distrib, mul_assoc, mul_left_comm _ (y j w), ← mul_sum]
    linear_combination h₁ - y j w * h₂

theorem exists_separating (h : HasAuxiliaryForms K) (k : ℕ) :
    ∃ (I : Type) (_ : Finite I) (_ : Nonempty I) (rank : I → ℕ) (τ : ∀ i, Place K → Fin (rank i) → ℂ),
      (∀ i, k ≤ rank i ∧ IsUnitary (τ i) ∧ IsCuspidal (τ i)) ∧ ∀ᶠ v in cofinite, Separates τ v := by
  classical
  obtain ⟨l, rank, τ, hτ, sums⟩ := h k
  obtain ⟨J, _, χ, hχ, sep⟩ := exists_characters K
  have := (List.finite_length_le J (Module.finrank ℚ K)).to_subtype
  have tw (L : List J) : (L.map χ).prod ∈ unitaryTwistFunctions K := list_prod_mem (List.forall_mem_map.2 fun j _ => hχ j)
  refine ⟨Fin l × {L : List J | L.length ≤ Module.finrank ℚ K}, inferInstance, ⟨(sums.exists.choose_spec 0).choose, [], by simp⟩,
    fun i => rank i.1, fun i v r => (i.2.1.map χ).prod v * τ i.1 v r, fun i => ⟨(hτ _).1,
      fun v r => by simp only [norm_mul, (tw _).1, (hτ _).2.1 v, mul_one], (tw _).2 _ _ (hτ _).2.2⟩,
    sums.mono fun v sums s sub mem e x pos zero => ?_⟩
  obtain ⟨i, ne⟩ := sums (e v)
  refine (mul_eq_zero.1 (vandermonde (fun j w => χ j w ^ e w) v (s.erase v)
    (fun w hw => sep v w (ne_of_mem_erase hw).symm _ pos _) (fun w => x w * ∑ r, τ i w r ^ e w) fun L hL => ?_)).resolve_right ne
  have pow (L : List J) (w) : (L.map fun j => χ j w ^ e w).prod = (L.map χ).prod w ^ e w := by
    induction L with
    | nil => simp
    | cons j L ih => simp [ih, mul_pow]
  rw [← zero (i, ⟨L, hL.trans ((card_le_card ((erase_subset ..).trans sub)).trans (card_above_prime K (under_prime v)))⟩),
    ← add_sum_erase _ _ mem]
  simp only [pow, mul_pow, ← mul_sum, mul_assoc, mul_comm (∑ _, _ : ℂ)]

section

variable {τ : Place K → Fin k' → ℂ} (le : induced p (tensor τ β⁻¹) ≤ induced p (tensor a τ)) (pos : 0 < k')
include le pos

theorem norm_eq_one_of_le (ha : IsUnitary a) (hτ : IsUnitary τ) (hv : v ∈ above K p) (i : Fin k) : ‖β v i‖ = 1 := by
  obtain ⟨γ, mem, eq⟩ := exists_mem_induced hv (tensor τ β⁻¹) (⟨0, pos⟩, i)
  obtain ⟨w, -, j, eq'⟩ := mem_induced.1 (Multiset.mem_of_le le mem)
  have one := unitary_tensor ha hτ w j
  rw [← eq', norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) (inertia_pos w).ne'] at one
  simpa [one, tensor, hτ v] using congrArg norm eq.symm

theorem rank_le_of_le (hp : p.Prime) : k ≤ n := by
  have := Multiset.card_le_card le
  simp only [card_induced, Fintype.card_prod, Fintype.card_fin, mul_comm n] at this
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left this (sum_pos (fun v _ => inertia_pos v) (above_nonempty K hp))) pos

end

theorem Separates.eq {τ : ∀ i, Place K → Fin (rank i) → ℂ} (h : Separates τ v) {b : Place K → Fin n → ℂ}
    (le : ∀ i, induced (under v) (tensor (τ i) b) ≤ induced (under v) (tensor a (τ i))) :
    univ.val.map (b v) = univ.val.map (a v) := by
  refine multiset_eq_of_sums fun e => ?_
  simp only [Multiset.map_map, sum_map_val, Function.comp_apply]
  rcases e.eq_zero_or_pos with rfl | he
  · simp
  have f0 := (inertia_pos v).ne'
  have := h {w ∈ above K (under v) | inertia w ∣ e * inertia v} (filter_subset _ _) (by simp [mem_above_under])
    (fun w => e * inertia v / inertia w)
    (fun w => inertia w * (∑ j, b w j ^ (e * inertia v / inertia w) - ∑ j, a w j ^ (e * inertia v / inertia w)))
    (by simpa [f0]) fun i => by
      have eq := congrArg (fun A => (A.map (· ^ (e * inertia v))).sum)
        (Multiset.eq_of_le_of_card_le (le i) (by simp [card_induced, mul_comm n]))
      simp only [sum_induced, tensor, mul_pow, Fintype.sum_prod_type, ← sum_mul_sum] at eq
      rw [← sub_eq_zero.2 eq, ← sum_sub_distrib]
      exact sum_congr rfl fun w _ => by ring
  simpa [f0, sub_eq_zero] using this

theorem rank_ge_of_large (ha : IsUnitary a) (irr : IsIrreducible a) (cusp : IsCuspidal β) (hk : 0 < k) (hN : 0 < N)
    (unit : ∀ v, ¬Divides v N → ∀ i, ‖β v i‖ = 1) {c : ℝ} (hc : 0 < c)
    (large : ∀ᶠ σ : ℝ in 𝓝[>] 1, c ≤ (σ - 1) * ‖euler (off N (tensor a β)) σ‖) : n ≤ k := by
  by_contra! lt
  have lt : (k : ℝ) + 1 ≤ n := mod_cast lt
  have most := (finite_divides (K := K) hN).eventually_cofinite_notMem
  have norm {n} {x : Fin n → ℂ} (h : ∀ i, ‖x i‖ = 1) : ‖∑ i, x i‖ ≤ n := (norm_sum_le ..).trans (by simp [h])
  have L := (tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).comp
    (show Tendsto (fun σ : ℝ => σ - 1) (𝓝[>] 1) (𝓝[>] 0) from tendsto_nhdsWithin_iff.2
      ⟨tendsto_sub_nhds_zero_iff.2 nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun _ h => sub_pos (α := ℝ).2 h⟩)
  have lim := (((Tendsto.add irr.mean (cusp.hasDirichletMean hk (most.mono unit))).sub_const 2).add
    (L.const_div_atTop (2 * (eulerBound K (Fin n × Fin k) - log c)))).const_mul 4
  rw [show (4 : ℝ) * (1 + 1 - 2 + 0) = 0 by norm_num] at lim
  refine irr.large (squeeze_zero' ((L.eventually_gt_atTop 0).mono fun σ h =>
    div_nonneg (tsum_nonneg fun v => by have := q_pos v; positivity) h.le) ?_ lim)
  filter_upwards [self_mem_nhdsWithin, large, L.eventually_gt_atTop 0] with σ (hσ : 1 < σ) large pos
  have sum (f : Place K → ℝ) (B : ℝ) (h : ∀ v, ¬Divides v N → |f v| ≤ B) : Summable fun v => f v * RamanujanSelberg.q v ^ (-σ) :=
    ((summable_q hσ).mul_left B).of_norm_bounded_eventually (most.mono fun v hv => by
      have := q_pos v
      grw [norm_mul, norm_of_nonneg (rpow_nonneg this.le _), norm_eq_abs, h v hv])
  have s₁ := sum (fun v => ‖∑ i, a v i‖ ^ 2) (n ^ 2) fun v _ => by grw [abs_sq, norm (ha v)]
  have s₂ := sum (fun v => ‖∑ i, β v i‖ ^ 2) (k ^ 2) fun v hv => by grw [abs_sq, norm (unit v hv)]
  have s₃ := sum (fun v => if (n : ℝ) - 1 / 2 < ‖∑ i, a v i‖ then 1 else 0) 1 fun v _ => by split_ifs <;> simp
  have bd : Bounded 0 (off N (tensor a β)) := .of_off fun v hv i => by simp [tensor, ha v, unit v hv]
  have upper := bd.log_norm_le hσ
    (f := fun v => (‖∑ i, a v i‖ ^ 2 + ‖∑ i, β v i‖ ^ 2 - (if (n : ℝ) - 1 / 2 < ‖∑ i, a v i‖ then 1 else 0) / 4) / 2)
    (fun v => by
      have k0 := k.cast_nonneg (α := ℝ)
      clear * - norm unit lt k0
      by_cases hv : Divides v N
      · simp only [off, hv, if_true, Pi.zero_apply, sum_const_zero, Complex.zero_re]
        split_ifs <;> nlinarith [sq_nonneg ‖∑ i, β v i‖, sq_nonneg ‖∑ i, a v i‖]
      · simp only [off, hv, if_false, tensor, Fintype.sum_prod_type, ← sum_mul_sum]
        grw [Complex.re_le_norm, norm_mul]
        have := norm (unit v hv)
        split_ifs
        · linarith [sq_nonneg (‖∑ i, a v i‖ - ‖∑ i, β v i‖ - 1 / 2)]
        · linarith [sq_nonneg (‖∑ i, a v i‖ - ‖∑ i, β v i‖)])
    ((((s₁.hasSum.add s₂.hasSum).sub (s₃.hasSum.div_const 4)).div_const 2).congr_fun fun v => by ring)
  have lower := log_le_log hc large
  rw [log_mul (sub_pos.2 hσ).ne' (norm_ne_zero_iff.2 (euler_ne_zero _ _))] at lower
  simp only [Function.comp_apply] at pos ⊢
  rw [div_le_iff₀ pos]
  simp only [mul_assoc, add_mul, sub_mul, div_mul_cancel₀ _ pos.ne']
  linarith [log_inv (σ - 1)]

theorem IsPole.mul_level {R : ℝ} {s : ℂ} {e M : ℕ} (h : IsPole R (euler (off N (tensor a β))) s) (hs : s.re = 1)
    (ha : IsUnitary a) (hβ : HasComplexity (N ^ e) m β) (he : 0 < e) (hM : 0 < M) :
    IsPole R (euler (off (N * M) (tensor a β))) s := by
  have bd := bounded_tensor ha hβ
  rw [off_pow he] at bd
  refine h.mul (differentiable_factor _ _) ?_ fun z hz => bd.euler_mul hM (by linarith)
  refine prod_ne_zero_iff.2 fun v _ => prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (ne_of_apply_ne norm (ne_of_gt ?_))
  by_cases hv : Divides v N
  · simp [off, hv]
  simpa [off, hv, tensor, ha v, norm_power, hs, rpow_neg_one, mul_inv_lt_iff₀ (q_pos v)] using
    lt_q_of_sq (hβ.norm_sq_lt (mt (divides_pow he).1 hv) i.2)

theorem isCuspidal_twist (h : IsCuspidal β) (hk : 0 < k) {w : ℂ} (hw : w.re = 0) : IsCuspidal (twist w β) := by
  obtain ⟨c, -, tw⟩ := exists_hasComplexity_twist K k
  obtain ⟨N, hβ, tw, large⟩ := ((h.hasComplexity hk 1).and
    (((tw 1).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop |w.im|)).filter_mono divisible_le_atTop)).exists
  rw [← w.re_add_im, hw, Complex.ofReal_zero, zero_add]
  exact (tw β hβ _ large).isCuspidal

theorem not_isPole [Finite I] [Nonempty I] {τ : ∀ i, Place K → Fin (rank i) → ℂ} (h : ∀ i, IsAuxiliary k a (τ i))
    (sep : ∀ᶠ v in cofinite, Separates τ v) (irr : IsIrreducible a) (not : ¬IsCuspidal a) :
    ∀ᶠ c : ℕ in atTop, ∀ R ≥ (20 : ℝ), ∀ᶠ m in atTop, ∀ᶠ N : ℕ in divisible, ∀ e > 0, ∀ β : Place K → Fin k → ℂ,
      HasComplexity (N ^ e) m β → ∀ p : ℕ, p.Prime → N ^ c < p → ∀ s, ¬IsPole R (euler (off (N * p) (tensor a β))) s := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have ⟨ha, hk, pos, hτ, _, _, _, _⟩ := h i₀
  filter_upwards [eventually_all.2 fun i => (h i).le_of_isPole, eventually_gt_atTop 0] with c le c0 R hR
  filter_upwards [eventually_all.2 fun i => le i R hR] with m le
  filter_upwards [eventually_multiples (eventually_all.2 le), eventually_two_le] with N le two e he β hβ p hp lt s pole
  have first := le N (by omega) dvd_rfl i₀ e he β hβ p hp lt s pole
  have re : (s - 1).re = 0 := by
    obtain ⟨v, hv⟩ := above_nonempty K hp
    have := prod_eq_one (s := univ) fun i _ => norm_eq_one_of_le first pos ha hτ hv i
    simp only [twist, norm_mul, prod_mul_distrib, norm_power, q_rpow, ← exp_sum, mul_one, exp_eq_one_iff,
      hβ.prod_norm_eq_one (not_divides hp (mt hp.dvd_of_dvd_pow (not_dvd_of_pow_lt two c0 lt)) hv)] at this
    simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_zero, hk.ne', mul_eq_zero, (log_q_pos v).ne', false_or,
      or_false, neg_eq_zero] using this
  have hs : s.re = 1 := sub_eq_zero.1 re
  have p0 := hp.pos
  have hβ : HasComplexity ((N * p) ^ e) m β := hβ.mono (by positivity) (pow_dvd_pow_of_dvd (dvd_mul_right ..) e) le_rfl
  have most := ((tendsto_under (K := K)).eventually_gt_atTop ((N * p) ^ c)).mono fun v hv i =>
    le (N * p) (by positivity) (dvd_mul_right ..) i e he β hβ _ (under_prime v) hv s
      (pole.mul_level hs ha hβ he (under_prime v).pos)
  have cusp := isCuspidal_twist hβ.isCuspidal hk re
  obtain ⟨M, unit, M0⟩ := ((eventually_of_cofinite (most.mono fun v hv =>
    norm_eq_one_of_le (hv i₀) pos ha hτ (mem_above_under v))).and eventually_two_le).exists
  have unit (v) (hv : ¬Divides v (N * p * M)) := unit v fun k => hv (divides_mul.2 (.inr k))
  have bd : Bounded 0 (off (N * p * M) (tensor a β)) := .of_off fun v hv i => by
    simpa [tensor, ha v, twist, norm_power, hs] using (unit v hv i.2).le
  obtain ⟨δ, δ0, large⟩ := (pole.mul_level (M := M) hs ha hβ he (by omega)).large hR hs (by simpa using bd.differentiableOn)
  obtain rfl : k = n := (rank_le_of_le first pos hp).antisymm <| rank_ge_of_large ha irr cusp hk (by positivity) unit δ0 <| by
    rw [eventually_nhdsWithin_iff] at large ⊢
    filter_upwards [(tendsto_sub_nhds_zero_iff.2 (tendsto_id (x := 𝓝 (1 : ℝ)))).eventually large] with σ k (hσ : 1 < σ)
    rw [euler_twist, show σ + (s - 1) = s + (σ - 1 : ℝ) by push_cast; ring]
    exact k (sub_pos.2 hσ)
  exact not ((cusp.inv hk).congr ((sep.and most).mono fun v k => k.1.eq k.2))

end FontaineMazurTheory.Automorphy.Poles
