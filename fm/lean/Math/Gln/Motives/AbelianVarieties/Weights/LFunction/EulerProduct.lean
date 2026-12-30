import Gln.Motives.AbelianVarieties.Weights.LFunction.DirichletSeries

noncomputable section
namespace Weights.LFunction
open Weights.Statement Filter Topology Complex Asymptotics

variable {K : Type} [Field K] [NumberField K] {r r' : Place K → Multiset ℂ} {S S' : Finset (Place K)} {a : ℝ}

def factor (r : Place K → Multiset ℂ) (v : Place K) (z : ℂ) : ℂ :=
  ((r v).map fun α => 1 - α * (ResidueFieldSize v : ℂ) ^ (-z)).prod

open Classical in
theorem hasEuler_iff {z L : ℂ} :
    HasEuler r S z L ↔ HasProd (fun v => if v ∈ S then 1 else (factor r v z)⁻¹) L := by
  refine (hasProd_subtype_iff_mulIndicator (s := {v | v ∉ S}) (f := fun v => (factor r v z)⁻¹)).trans ?_
  congr! with v
  simp [Set.mulIndicator]

structure Bounded (r : Place K → Multiset ℂ) (S : Finset (Place K)) (a : ℝ) : Prop where
  card : ∃ d, ∀ᶠ v in cofinite, (r v).card ≤ d
  size : ∀ v ∉ S, ∀ α ∈ r v, ‖α‖ ≤ (ResidueFieldSize v : ℝ) ^ a

theorem norm_sum_map_le {s : Multiset ℂ} {f : ℂ → ℂ} {d : ℕ} {B : ℝ} (hd : s.card ≤ d) (hB : 0 ≤ B)
    (h : ∀ α ∈ s, ‖f α‖ ≤ B) : ‖(s.map f).sum‖ ≤ d * B := by
  refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ B ?_).trans ?_)
  · simpa using h
  · simp only [Multiset.card_map, nsmul_eq_mul]
    gcongr

open Classical in
def traces (r : Place K → Multiset ℂ) (S : Finset (Place K)) (a : ℝ) (v : Place K) : ℂ :=
  if v ∈ S then 0 else (r v).sum / ((ResidueFieldSize v : ℝ) ^ a : ℝ)

theorem Bounded.card_le (h : Bounded r S a) : ∃ d, ∀ v, (r v).card ≤ d := by
  obtain ⟨d, hd⟩ := IsBoundedUnder.bddAbove_range_of_cofinite (f := fun v => (r v).card) h.card
  exact ⟨d, fun v => hd ⟨v, rfl⟩⟩

theorem Bounded.traces_le (h : Bounded r S a) : ∃ B, ∀ v, ‖traces r S a v‖ ≤ B := by
  obtain ⟨d, hd⟩ := h.card_le
  refine ⟨d, fun v => ?_⟩
  have pos := Real.rpow_pos_of_pos (placeNorm_pos₅ v) a
  unfold traces
  split_ifs with hv
  · simp
  · rw [norm_div, norm_real, Real.norm_of_nonneg pos.le, div_le_iff₀ pos]
    simpa using norm_sum_map_le (f := id) (hd v) pos.le (h.size v hv)

theorem Bounded.exists_log (h : Bounded r S a) : ∃ H : ℂ → ℂ, (∀ z, a + 1 / 2 < z.re → DifferentiableAt ℂ H z) ∧
    ∀ z, 1 + a < z.re → HasEuler r S z (cexp (H z + dirichlet (traces r S a) (z - a))) := by
  classical
  obtain ⟨d, hd⟩ := h.card_le
  obtain ⟨B, hB⟩ := h.traces_le
  let T (v : Place K) (z : ℂ) : ℂ := if v ∈ S then 0 else
    ((r v).map fun α => -(Complex.log (1 + -(α * (ResidueFieldSize v : ℂ) ^ (-z))) - -(α * (ResidueFieldSize v : ℂ) ^ (-z)))).sum
  have le {v α} {y : ℝ} {z : ℂ} (hv : v ∉ S) (hα : α ∈ r v) (hz : y ≤ z.re) :
      ‖-(α * (ResidueFieldSize v : ℂ) ^ (-z))‖ ≤ (ResidueFieldSize v : ℝ) ^ (a - y) := by
    rw [norm_neg, norm_mul, norm_placeNorm_cpow_neg, sub_eq_add_neg, Real.rpow_add (placeNorm_pos₅ v)]
    exact mul_le_mul (h.size v hv α hα) (Real.rpow_le_rpow_of_exponent_le (one_lt_placeNorm₅ v).le (by linarith))
      (by positivity) (by positivity)
  have lt {v α} {z : ℂ} (hv : v ∉ S) (hα : α ∈ r v) (hz : a < z.re) : ‖-(α * (ResidueFieldSize v : ℂ) ^ (-z))‖ < 1 :=
    (le hv hα le_rfl).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg (one_lt_placeNorm₅ v) (by linarith))
  have key {z : ℂ} (hz : a + 1 / 2 < z.re) := holomorphic_tsum (F := T) (x := a + 1 / 2) (fun v z hz => by
    by_cases hv : v ∈ S
    · simp [T, hv]
    simp only [T, hv, ite_false, Finset.sum_multiset_map_count]
    have dN := ((differentiable_placeNorm_cpow_neg v z).const_mul ·)
    exact .fun_sum fun α hα => (((((dN α).neg.const_add 1).clog (mem_slitPlane_of_norm_lt_one
      (lt hv (Multiset.mem_toFinset.1 hα) (by linarith)))).sub (dN α).neg).neg).const_smul _) (fun y hy => by
    have q : (2 : ℝ) ^ (a - y) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have q' := sub_pos.2 q
    refine ⟨fun v => d * ((ResidueFieldSize v : ℝ) ^ ((a - y) * 2) * (1 - (2 : ℝ) ^ (a - y))⁻¹ / 2),
      (((summable_placeNorm_rpow (by linarith)).mul_right _).div_const _).mul_left _, fun v z hz => ?_⟩
    by_cases hv : v ∈ S
    · simp only [T, hv, ite_true, norm_zero]
      positivity
    simp only [T, hv, ite_false]
    refine norm_sum_map_le (hd v) (by positivity) fun α hα =>
      (norm_neg _).trans_le ((norm_log_one_add_sub_self_le (lt (z := z) hv hα (by linarith))).trans ?_)
    have h1 := le hv hα hz.le
    have h2 := h1.trans (Real.rpow_le_rpow_of_nonpos two_pos (mod_cast two_le_placeNorm v) (by linarith))
    rw [Real.rpow_mul (placeNorm_pos₅ v).le, Real.rpow_two]
    gcongr
    exact inv_nonneg.2 (by linarith)) hz
  refine ⟨fun z => ∑' v, T v z, fun z hz => (key hz).2.1, fun z hz => ?_⟩
  refine hasEuler_iff.2 ((((key (by linarith)).1.hasSum.add
    (dirichlet_spec hB (s := z - a) (by simp; linarith)).1).cexp).congr_fun fun v => ?_)
  by_cases hv : v ∈ S
  · simp [T, traces, hv]
  have e : (r v).sum / ((ResidueFieldSize v : ℝ) ^ a : ℝ) * (ResidueFieldSize v : ℂ) ^ (-(z - a)) =
      ((r v).map fun α => α * (ResidueFieldSize v : ℂ) ^ (-z)).sum := by
    have : (ResidueFieldSize v : ℂ) ^ (a : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (.inl (placeNorm_cast_ne_zero v))
    rw [Multiset.sum_map_mul_right, Multiset.map_id', neg_sub, sub_eq_add_neg, cpow_add _ _ (placeNorm_cast_ne_zero v),
      ofReal_cpow (placeNorm_pos₅ v).le, ofReal_natCast]
    field_simp
  simp only [T, traces, hv, ite_false, Function.comp_apply]
  rw [e, ← Multiset.sum_map_add, exp_multiset_sum, Multiset.map_map, factor, ← Multiset.prod_map_inv]
  refine congrArg _ (Multiset.map_congr rfl fun α hα => ?_)
  rw [Function.comp_apply, sub_neg_eq_add, neg_add, neg_add_cancel_right, exp_neg,
    exp_log (slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one (lt hv hα (by linarith)))), sub_eq_add_neg]

def Continues (r : Place K → Multiset ℂ) (S : Finset (Place K)) (a c : ℝ) (m : ℕ) : Prop :=
  ∃ F : ℂ → ℂ, (∀ z, c < z.re → DifferentiableAt ℂ F z ∧ F z ≠ 0) ∧
    ∀ z, 1 + a < z.re → HasEuler r S z (F z / (z - (1 + a)) ^ m)

theorem Bounded.converges (h : Bounded r S a) : Continues r S a (1 + a) 0 := by
  obtain ⟨H, dH, hH⟩ := h.exists_log
  obtain ⟨B, hB⟩ := h.traces_le
  refine ⟨fun z => cexp (H z + dirichlet (traces r S a) (z - a)), fun z hz => ⟨?_, exp_ne_zero _⟩,
    fun z hz => by simpa using hH z hz⟩
  exact ((dH z (by linarith)).add ((dirichlet_spec hB (s := z - a) (by simp; linarith)).2.1.comp z
    (differentiableAt_id.sub_const _))).cexp

theorem Bounded.continues' (h : Bounded r S a) {m C : ℕ} {t : Place K → ℂ} (ht : ∀ᶠ v in cofinite, t v = (r v).sum)
    (hs : (fun x : ℝ => (∑ᶠ (v : Place K) (_ : ResidueFieldSize v ≤ x), t v * (Real.log (ResidueFieldSize v) / (ResidueFieldSize v : ℝ) ^ a : ℝ)) - m * x)
      =O[atTop] fun x : ℝ => √x * Real.log x ^ C) : Continues r S a (a + 1 / 2) m := by
  classical
  obtain ⟨H, dH, hH⟩ := h.exists_log
  obtain ⟨B, hB⟩ := h.traces_le
  obtain ⟨G, dG, hG⟩ := exists_exp_dirichlet hB (m := m) (C := C) (by
    have small (c : ℂ) : (fun _ : ℝ => c) =O[atTop] fun x : ℝ => √x * Real.log x ^ C := by
      refine .of_bound ‖c‖ ?_
      filter_upwards [eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1] with x h1 h2
      exact le_mul_of_one_le_right (norm_nonneg _)
        ((one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.2 h1) (one_le_pow₀ h2)).trans (le_abs_self _))
    let T := (eventually_cofinite.1 (ht.and S.eventually_cofinite_notMem)).toFinset
    have out {v} (hv : v ∉ T) : t v = (r v).sum ∧ v ∉ S := not_not.1 fun n => hv (Set.Finite.mem_toFinset _ |>.2 n)
    refine (hs.sub (small (∑ v ∈ T, (t v * (Real.log (ResidueFieldSize v) / (ResidueFieldSize v : ℝ) ^ a : ℝ) -
      traces r S a v * Real.log (ResidueFieldSize v))))).congr' ?_ .rfl
    filter_upwards [eventually_ge_atTop 0, T.eventually_all.2 fun v _ => eventually_ge_atTop (ResidueFieldSize v : ℝ)] with x hx hS
    have mem (v) : (ResidueFieldSize v : ℝ) ≤ x ↔ v ∈ (finite_placeNorm_le (K := K) ⌊x⌋₊).toFinset := by simp [Nat.le_floor_iff hx]
    rw [finsum_cond_eq_sum_of_cond_iff _ fun {v} _ => mem v, finsum_cond_eq_sum_of_cond_iff _ fun {v} _ => mem v,
      Finset.sum_subset (s₁ := T) (fun v hv => (mem v).1 (hS v hv)), Finset.sum_sub_distrib]
    · ring
    · intro v _ hv
      simp only [traces, out hv, ite_false, ofReal_div]
      ring)
  refine ⟨fun z => cexp (H z + G (z - a)), fun z hz => ⟨?_, exp_ne_zero _⟩, fun z hz => ?_⟩
  · exact ((dH z hz).add ((dG (z - a) (by simp only [sub_re, ofReal_re]; linarith)).comp z
      (differentiableAt_id.sub_const _))).cexp
  · have := hH z hz
    rwa [exp_add, hG _ (by simp; linarith), ← mul_div_assoc, ← exp_add, sub_sub, add_comm (a : ℂ)] at this

theorem Bounded.continues (h : Bounded r S a) {m C : ℕ}
    (hs : (fun x : ℝ => (∑ᶠ (v : Place K) (_ : ResidueFieldSize v ≤ x), (r v).sum * (Real.log (ResidueFieldSize v) / (ResidueFieldSize v : ℝ) ^ a : ℝ)) - m * x)
      =O[atTop] fun x : ℝ => √x * Real.log x ^ C) : Continues r S a (a + 1 / 2) m :=
  h.continues' (.of_forall fun _ => rfl) hs

end Weights.LFunction
