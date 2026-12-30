import Gln.GaussianModel.SteinbergRankThree.Automorphic.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Primes.HeckeResidues
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.MeanSquare

noncomputable section

namespace SteinbergRankThree.Analysis.Detect

open NumberField Filter Topology Finset Real Automorphic
open scoped Classical

variable (F : Type) [Field F] [NumberField F]

theorem mertens : ∀ᶠ L : ℝ in atTop, ∀ P : Finset (Place F), ∑ v ∈ P, log (pnorm v) / (pnorm v : ℝ) ^ (1 + L⁻¹) ≤ 2 * L := by
  obtain ⟨B, l, t, h⟩ := Primes.mean_one (F := F) 0
  have s := (summable_higher F (σ := 3 / 4) (by norm_num)).mul_left 4
  have a : Tendsto (fun L : ℝ => (B (L⁻¹ : ℝ)).re) atTop (𝓝 l.re) := (Complex.continuous_re.tendsto _).comp <| t.comp <| tendsto_nhdsWithin_iff.2
    ⟨by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal, (eventually_gt_atTop 0).mono fun L p => inv_pos.2 p⟩
  filter_upwards [a.eventually_le_const (lt_add_one _), eventually_gt_atTop 0, eventually_ge_atTop (l.re + 1 + s.choose)] with L b p u P
  have r := Complex.hasSum_re (h (L⁻¹ : ℝ) (inv_pos.2 p))
  simp only [mul_one, ite_true, Complex.ofReal_zero, zero_mul, sub_zero, one_div] at r
  simp only [Complex.add_re, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_inv, Complex.ofReal_re, inv_inv] at r
  refine ((sum_le_sum fun v _ => ?_).trans (sum_le_hasSum P (fun v _ => by have := primeWeight_nonneg v; positivity) (r.add s.choose_spec))).trans (by linarith)
  have n := pnorm_pos v
  have o : (1 : ℝ) ≤ pnorm v := one_le_two.trans (two_le_pnorm v)
  unfold primeWeight
  split
  · rw [rpow_add n, rpow_one, rpow_def_of_pos n, neg_mul, exp_neg]; ring_nf; rfl
  · grw [← show 1 / 4 + 3 / 4 ≤ 1 + L⁻¹ by linarith [inv_pos.2 p], log_le_rpow_div n.le (ε := 1 / 4) (by norm_num), rpow_add n]
    all_goals first | exact o | (simp only [zero_mul, zero_add]; field_simp; rfl)

theorem mertens_sum : ∀ᶠ x : ℝ in atTop, ∑ v ∈ primes F x, log (pnorm v) / pnorm v ≤ 6 * log x := by
  filter_upwards [tendsto_log_atTop.eventually (mertens F), eventually_gt_atTop 1] with x h l
  have := log_pos l
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (h (primes F x)) zero_le_three).trans (by linarith))
  rw [mul_sum]
  refine sum_le_sum fun v m => ?_
  have n := pnorm_pos v
  have : (pnorm v : ℝ) ^ (log x)⁻¹ ≤ 3 := by grw [mem_primes.1 m, rpow_inv_log_le_exp_one, exp_one_lt_d9]; norm_num
  grw [rpow_add n, rpow_one, this]; ring_nf; rfl

theorem density_ge {ε : ℝ} (p : 0 < ε) (C : ℝ) : ∀ᶠ x : ℝ in atTop, C ≤ x ^ ε * ∏ v ∈ primes F x, (1 - (pnorm v : ℝ)⁻¹) := by
  let P := primes F (exp (24 / ε))
  have a (v : Place F) : exp (-((if v ∈ P then 1 else 0) + ε / 12 * (log (pnorm v) / pnorm v))) ≤ 1 - (pnorm v : ℝ)⁻¹ := by
    have n := two_le_pnorm v
    have : 2 / pnorm v ≤ (if v ∈ P then 1 else 0) + ε / 12 * (log (pnorm v) / pnorm v) := by
      split_ifs with m
      · exact le_add_of_le_of_nonneg (div_le_one_of_le₀ n (by simp)) (by positivity)
      · grw [← (le_log_iff_exp_le (pnorm_pos v)).2 (le_of_not_ge (mt mem_primes.2 m))]; field_simp; norm_num
    grw [← this, exp_neg, ← add_one_le_exp]; field_simp; linarith
  filter_upwards [mertens_sum F, eventually_gt_atTop 0, (tendsto_log_atTop.const_mul_atTop p).eventually_ge_atTop (2 * (C + #P))] with x h l u
  grw [← prod_le_prod₀ (fun _ _ => exp_nonneg _) fun v _ => a v, ← exp_sum, sum_neg_distrib, sum_add_distrib, ← mul_sum, h, sum_boole,
    filter_mem_eq_inter, inter_subset_right, rpow_def_of_pos l, ← exp_add, ← add_one_le_exp]
  linarith

variable {F} in
def rough (S : Finset (Place F)) (X : ℝ) : Finset (Ideal (𝓞 F)) := {𝔮 ∈ ideals F X | ∀ v ∈ S, ¬v.asIdeal ∣ 𝔮}

theorem tendsto_rough : ∃ r > (0 : ℝ), ∀ S : Finset (Place F), Tendsto (fun X : ℝ => #(rough S X) / X) atTop (𝓝 (r * ∏ v ∈ S, (1 - (pnorm v : ℝ)⁻¹))) := by
  refine ⟨_, dedekindZeta_residue_pos F, fun S => ?_⟩
  induction S using Finset.induction with
  | empty =>
    rw [prod_empty, mul_one]
    refine (Ideal.tendsto_norm_le_div_atTop₀ F).congr fun X => ?_
    rw [← Nat.card_eq_finsetCard]
    congr 2
    exact Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _ fun 𝔫 : Ideal (𝓞 F) => 𝔫.absNorm ≤ X).trans
      (.subtypeEquivRight (by simp [rough, mem_ideals])))
  | insert v S n h =>
    have p := pnorm_pos v
    convert h.sub ((h.comp (tendsto_id.atTop_div_const p)).div_const (pnorm v)) using 2 with X
    swap; · rw [prod_insert n]; ring
    have e := sum_ideals_mul v.ne_bot (g := fun 𝔮 => if v.asIdeal ∣ 𝔮 ∧ ∀ v ∈ S, ¬v.asIdeal ∣ 𝔮 then (1 : ℝ) else 0) (by simp +contextual) X
    have f (𝔪) : (∀ w ∈ S, ¬w.asIdeal ∣ v.asIdeal * 𝔪) ↔ ∀ w ∈ S, ¬w.asIdeal ∣ 𝔪 :=
      forall₂_congr fun w m => by rw [w.prime.dvd_mul, place_dvd_iff, or_iff_right (ne_of_mem_of_not_mem m n)]
    have : (#(rough (insert v S) X) : ℝ) = #(rough S X) - #(rough S (X / pnorm v)) := by
      simp only [dvd_mul_right, true_and, f] at e
      simp only [rough, natCast_card_filter, ← e, ← sum_sub_distrib, forall_mem_insert]
      exact sum_congr rfl fun 𝔮 _ => by by_cases d : v.asIdeal ∣ 𝔮 <;> simp [d]
    simp only [this, Function.comp, id]; field_simp

theorem many_rough (S : Finset (Place F)) {ε : ℝ} (p : 0 < ε) (C : ℝ) : ∃ K > (0 : ℝ), S ⊆ primes F K ∧
    ∀ᶠ Q : ℝ in atTop, C / K ^ ε * Q ≤ #(rough (primes F K) (Q / exp 1) \ rough (primes F K) (Q / exp 3)) := by
  obtain ⟨r, _, t⟩ := tendsto_rough F
  have : 0 < (exp 1)⁻¹ - (exp 3)⁻¹ := sub_pos.2 (by gcongr; norm_num)
  obtain ⟨K, k, s, d⟩ := ((eventually_gt_atTop (0 : ℝ)).and (((eventually_all_finset S).2 fun v _ => eventually_ge_atTop (pnorm v : ℝ)).and
    (density_ge F p ((C + 1) / (r * ((exp 1)⁻¹ - (exp 3)⁻¹)))))).exists
  have u (x) := ((t (primes F K)).comp (tendsto_id.atTop_div_const (exp_pos x))).div_const (exp x)
  refine ⟨K, k, fun v m => mem_primes.2 (s v m), ?_⟩
  rw [div_le_iff₀ (by positivity)] at d
  filter_upwards [((u 1).sub (u 3)).eventually_const_le (u := C / K ^ ε) ((div_lt_iff₀ (by positivity)).2 (by linear_combination d)),
    eventually_gt_atTop 0] with Q h q
  grw [h]
  simp only [Function.comp, id]; field_simp
  exact sub_le_iff_le_add.2 (mod_cast card_le_card_sdiff_add_card)

end SteinbergRankThree.Analysis.Detect
