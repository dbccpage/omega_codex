import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Counting

noncomputable section
namespace Automorphic
open NumberField Finset Filter Topology RankTwoForms.Statement
variable {F : Type} [Field F] [NumberField F] {c : Place F → ℕ → ℂ} {s : ℂ}

theorem tsum_sym {α β z : ℂ} (h : Summable fun k => sym α β k * z ^ k) : ∑' k, sym α β k * z ^ k = (1 - α * z)⁻¹ * (1 - β * z)⁻¹ := by
  have := ((hasSum_nat_add_iff' 2).2 h.hasSum).unique (((((hasSum_nat_add_iff' 1).2 h.hasSum).mul_left ((α + β) * z)).sub
    (h.hasSum.mul_left (α * β * z ^ 2))).congr_fun fun k => by rw [sym_add_two]; ring)
  rw [← mul_inv]; refine eq_inv_of_mul_eq_one_left ?_
  simp only [sum_range_succ, sum_range_zero, sym_zero, sym_one] at this
  linear_combination this

theorem hasSum_sym {α β z : ℂ} (a : ‖α * z‖ < 1) (b : ‖β * z‖ < 1) : HasSum (fun k => sym α β k * z ^ k) ((1 - α * z)⁻¹ * (1 - β * z)⁻¹) := by
  have r : ‖max ‖α * z‖ ‖β * z‖‖ < 1 := (Real.norm_of_nonneg (by positivity)).trans_lt (max_lt a b)
  have s : Summable fun k => sym α β k * z ^ k := (summable_choose_mul_geometric_of_norm_lt_one 1 r).of_norm_bounded fun k => by
    grw [← sym_mul, norm_sym_le (le_max_left ..) (le_max_right ..)]; simp
  exact tsum_sym s ▸ s.hasSum

theorem eulerFactor_one (v : Place F) (α β s : ℂ) :
    eulerFactor 1 v α β s = (1 - α * (pnorm v : ℂ) ^ (-s))⁻¹ * (1 - β * (pnorm v : ℂ) ^ (-s))⁻¹ := by
  simp [eulerFactor, prod_range_succ]

def smoothIdeals (S : Finset (Place F)) : Set (Ideal (𝓞 F)) := {𝔫 | 𝔫 ≠ ⊥ ∧ ∀ v : Place F, v.asIdeal ∣ 𝔫 → v ∈ S}

theorem mem_smoothIdeals {𝔫 : Ideal (𝓞 F)} {S} (h : 𝔫 ≠ ⊥) (s : primeFactors 𝔫 ⊆ S) : 𝔫 ∈ smoothIdeals S := ⟨h, fun _ d => s ((mem_primeFactors h).2 d)⟩

section
variable {𝕜 : Type} [RCLike 𝕜] {g : Ideal (𝓞 F) → 𝕜} {d : Place F → ℕ → 𝕜} (top : g ⊤ = 1)
  (mul : ∀ (v : Place F) (k : ℕ) 𝔫, ¬v.asIdeal ∣ 𝔫 → g (v.asIdeal ^ k * 𝔫) = d v k * g 𝔫)
include top mul

theorem hasSum_smooth (h : ∀ v, Summable (d v)) (S) : HasSum (g ∘ (↑) : smoothIdeals S → 𝕜) (∏ v ∈ S, ∑' k, d v k) := by
  induction S using Finset.cons_induction with
  | empty =>
    have : smoothIdeals (F := F) ∅ = {⊤} := Set.eq_singleton_iff_unique_mem.2
      ⟨⟨top_ne_bot, fun v h => (v.prime.not_dvd_one (by simpa using h)).elim⟩, fun 𝔫 m => by simpa using (prod_pow_mult m.1 m.2).symm⟩
    rw [this, prod_empty, ← top]; exact hasSum_singleton ..
  | cons v S n ih =>
    have c (𝔫 : smoothIdeals S) := mt (𝔫.2.2 v) n
    let e (x : ℕ × smoothIdeals S) : smoothIdeals (cons v S n) := ⟨v.asIdeal ^ x.1 * x.2, mul_ne_zero (pow_ne_zero _ v.ne_bot) x.2.2.1,
      fun w d => mem_cons.2 ((w.prime.dvd_or_dvd d).imp eq_of_dvd_pow (x.2.2.2 w))⟩
    have b : e.Bijective := by
      refine ⟨fun ⟨k, 𝔫⟩ ⟨j, 𝔪⟩ q => ?_, fun ⟨𝔫, z, s⟩ => ?_⟩
      · have q : v.asIdeal ^ k * 𝔫 = v.asIdeal ^ j * 𝔪 := congrArg Subtype.val q
        obtain rfl : k = j := by rw [← mult_pow_mul (c 𝔫) k, q, mult_pow_mul (c 𝔪)]
        rw [Subtype.ext (mul_left_cancel₀ (pow_ne_zero k v.ne_bot) q)]
      obtain ⟨k, 𝔪, m, rfl⟩ := exists_pow_mul v z
      exact ⟨⟨k, 𝔪, ne_bot_of_not_dvd m, fun w d => (mem_cons.1 (s w (d.mul_left _))).resolve_left fun q => m (q ▸ d)⟩, rfl⟩
    rw [prod_cons, ← (Equiv.ofBijective e b).hasSum_iff]
    have s := summable_mul_of_summable_norm (h v).norm ih.summable.norm
    exact ((h v).hasSum.mul ih s).congr_fun fun x => mul _ _ _ (c x.2)

theorem summable_of_local (one : ∀ v, d v 0 = 1) (h : Summable fun x : Place F × ℕ => d x.1 (x.2 + 1)) : Summable g := by
  classical
  have l (v) : Summable (‖d v ·‖) := (summable_nat_add_iff 1).1 (h.norm.prod_factor v)
  refine .of_norm ((Set.finite_singleton ⊥).summable_compl_iff.1
    (summable_of_sum_le (c := Real.exp (∑' (v) (k), ‖d v (k + 1)‖)) (fun _ => norm_nonneg _) fun u => ?_))
  let S := u.biUnion (primeFactors ·.1)
  have s := hasSum_subtype_iff_indicator.1 (hasSum_smooth (g := (‖g ·‖)) (by simp [top]) (by simp +contextual [mul]) l S)
  refine le_trans (le_of_eq ?_) ((sum_le_hasSum (u.map (.subtype _)) (fun _ _ => Set.indicator_nonneg (fun _ _ => norm_nonneg _) _) s).trans ?_)
  · rw [sum_map]; refine sum_congr rfl fun 𝔫 m => ?_
    have : 𝔫.1 ∈ smoothIdeals S := mem_smoothIdeals (Set.mem_compl_singleton_iff.1 𝔫.2) fun v k => mem_biUnion.2 ⟨𝔫, m, k⟩
    simp [this]
  grw [← h.norm.prod.sum_le_tsum S fun _ _ => by positivity, Real.exp_sum]
  gcongr with v; grw [(l v).tsum_eq_zero_add, ← Real.add_one_le_exp, one, norm_one, add_comm]

end

theorem euler_div (one : ∀ v, c v 0 = 1) (s : ℂ) (v : Place F) (k : ℕ) (𝔫) (h : ¬v.asIdeal ∣ 𝔫) :
    (fun 𝔫 => euler c 𝔫 / (𝔫.absNorm : ℂ) ^ s) (v.asIdeal ^ k * 𝔫) = c v k * ((pnorm v : ℂ) ^ (-s)) ^ k * (euler c 𝔫 / (𝔫.absNorm : ℂ) ^ s) := by
  simp only [euler_pow_mul one h, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  rw [map_pow, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, Complex.cpow_neg]; ring

theorem summable_local (one : ∀ v, c v 0 = 1) (h : Summable fun 𝔫 => euler c 𝔫 / (𝔫.absNorm : ℂ) ^ s) :
    Summable fun x : Place F × ℕ => c x.1 (x.2 + 1) * ((pnorm x.1 : ℂ) ^ (-s)) ^ (x.2 + 1) :=
  (h.comp_injective (GaussianFoundations.HeckeCharacters₂.pow_injective.comp (Function.injective_id.prodMap Nat.succPNat_injective))).congr fun x => by
    simpa [euler_top one] using euler_div one s x.1 (x.2 + 1) 1 x.1.prime.not_dvd_one

theorem summable_euler (one : ∀ v, c v 0 = 1) (h : Summable fun x : Place F × ℕ => c x.1 (x.2 + 1) * ((pnorm x.1 : ℂ) ^ (-s)) ^ (x.2 + 1)) :
    Summable fun 𝔫 => euler c 𝔫 / (𝔫.absNorm : ℂ) ^ s :=
  summable_of_local (by simp [euler_top one]) (euler_div one s) (by simp [one]) h

theorem hasProd_euler (one : ∀ v, c v 0 = 1) (n : s ≠ 0) (h : Summable fun 𝔫 => euler c 𝔫 / (𝔫.absNorm : ℂ) ^ s) :
    HasProd (fun v => ∑' k, c v k * ((pnorm v : ℂ) ^ (-s)) ^ k) (∑' 𝔫, euler c 𝔫 / (𝔫.absNorm : ℂ) ^ s) := by
  have l (v : Place F) : Summable fun k => c v k * ((pnorm v : ℂ) ^ (-s)) ^ k := (summable_nat_add_iff 1).1 ((summable_local one h).prod_factor v)
  refine (tendsto_tsum_of_dominated_convergence h.norm (fun 𝔫 => tendsto_const_nhds.congr' ?_) (.of_forall fun _ _ => norm_indicator_le_norm_self ..)).congr
    fun S => (hasSum_subtype_iff_indicator.1 (hasSum_smooth (by simp [euler_top one]) (euler_div one s) l S)).tsum_eq
  filter_upwards [eventually_ge_atTop (primeFactors 𝔫)] with S m
  obtain rfl | z := eq_or_ne 𝔫 ⊥
  · simp [n, smoothIdeals]
  rw [Set.indicator_of_mem (mem_smoothIdeals z m)]

theorem hasProd_sym {α β : Place F → ℂ} (n : s ≠ 0) (h : Summable fun 𝔫 => euler (fun v => sym (α v) (β v)) 𝔫 / (𝔫.absNorm : ℂ) ^ s) :
    HasProd (fun v => eulerFactor 1 v (α v) (β v) s) (∑' 𝔫, euler (fun v => sym (α v) (β v)) 𝔫 / (𝔫.absNorm : ℂ) ^ s) := by
  have one (v) : sym (α v) (β v) 0 = 1 := sym_zero
  refine (hasProd_euler one n h).congr_fun fun v => ?_
  have := (summable_local one h).prod_factor v
  rw [eulerFactor_one, tsum_sym]
  rwa [← summable_nat_add_iff 1]

theorem hasProd_twist (one : ∀ v, c v 0 = 1) (m : Moment (euler c) 1) (ψ : Hecke F) (l : 1 < s.re) :
    HasProd (fun v => ∑' k, c v k * (ψ.χ v.asIdeal * (pnorm v : ℂ) ^ (-s)) ^ k) (∑' 𝔫, euler c 𝔫 * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ s) := by
  have n := Complex.ne_zero_of_one_lt_re l
  have e (𝔫) : euler (fun v k => c v k * ψ.χ v.asIdeal ^ k) 𝔫 / (𝔫.absNorm : ℂ) ^ s = euler c 𝔫 * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ s := by
    obtain rfl | z := eq_or_ne 𝔫 ⊥
    exacts [by simp [n], by rw [euler_twist one _ z]]
  simpa only [e, mul_pow, mul_assoc] using hasProd_euler (by simp [one]) n (((m.twist ψ).summable le_rfl l).congr fun 𝔫 => (e 𝔫).symm)

end Automorphic
