import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.PolynomialLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.Bertini

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Rays

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset

variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)}

section
open Products Products.Rough
open Submodule (mem_comap pi_top)
open Robustness.Hodge (cycles bounds)

theorem koszul_whole (a) : Rk (Whole.diff M 𝔸.cen 𝔸.h a).ker (Submodule.map (Whole.diff M 𝔸.cen 𝔸.h a) ⊤) = Generic.koszul 𝔸 M a := by
  have cyc (p : ℤ) := Robustness.Hodge.cycles_eq (𝔸 := 𝔸) (M := M) (p := p) (b := a + p • 𝔸.h) (c := a + (p + 1) • 𝔸.h) rfl (by module)
  have bd (p : ℤ) := Robustness.Hodge.bounds_eq (𝔸 := 𝔸) (M := M) (b := a + p • 𝔸.h) (a := a + (p - 1) • 𝔸.h) (sub_add_cancel p 1) (by module)
  rw [Generic.koszul, sum_range]
  simp only [← natCast_zsmul]
  simp only [Robustness.Hodge.homol, Transport.Frame.gauge_eq]
  refine .trans (.trans ?_ (Rk.comap_eq (f := .pi fun p : Fin (r + 2) => weight 𝔸 M a p) (fun w => (exists_weights (Nat.cast_injective.comp Fin.val_injective) w).imp fun _ => funext)
    (.pi .univ fun p => cycles 𝔸 M p _) (.pi .univ fun p => bounds 𝔸 M p _))) (Rk.pi ..)
  congr 1 <;> ext v <;> simp only [mem_comap, Submodule.mem_pi, Set.mem_univ, true_imp_iff, cyc, bd, LinearMap.pi_apply, LinearMap.mem_ker, ← weight_diff rfl]
  · refine ⟨fun h p => by rw [h, map_zero], fun h => weight_ext (Fin.cases (funext fun T => ?_) fun p => (h p.castSucc).trans (map_zero _).symm)⟩
    rw [weight_apply, Whole.diff_apply, sum_eq_zero fun i m => by simp [card_eq_zero.1 (Nat.cast_injective T.2)] at m]; rfl
  · refine ⟨fun ⟨w, _, e⟩ p => ⟨_, e ▸ (weight_diff (sub_add_cancel ..) w).symm⟩, fun h => ?_⟩
    choose w e using h
    obtain ⟨u, k⟩ := exists_weights (p := fun p : Fin (r + 2) => p - 1) (fun _ _ h => by simp only at h; omega) w
    exact ⟨u, trivial, weight_ext fun p => by rw [weight_diff (sub_add_cancel _ 1), k, e]⟩

theorem euler_le {k e} {z : Fin k → Subring.center B} (Z : GradedSubmodules M) (a) (fin : ∀ T : Finset (Fin k), Finite' K (M.obj (a + #T • e)))
    (twice : ∀ v, Whole.diff M z e a (Whole.diff M z e a v) = 0) : |(fwdDiff e)^[k] (fun a => dm (Z.1 a)) a| ≤ submoduleKoszulLength z e Z a := by
  let U (p : ℕ) : Submodule Kᵐᵒᵖ (∀ T : Finset (Fin k), M.obj (a + #T • e)) := .pi .univ fun T => if Even (#T + p) then Z.1 _ else ⊥
  have mem {p v} : v ∈ U p ↔ ∀ T : Finset (Fin k), v T ∈ Z.1 _ ∧ (¬Even (#T + p) → v T = 0) := forall_congr' fun T => by by_cases h : Even (#T + p) <;> simp +contextual [h]
  have le (p q) (o : Odd (p + q)) : dm (U p) - dm (U q) ≤ submoduleKoszulLength z e Z a := by
    have sup : chains e Z 0 a = U p ⊔ U q := by
      rw [chains_zero, ← Submodule.iSup_map_single]; simp only [U, ← Submodule.iSup_map_single, ← iSup_sup_eq, ← Submodule.map_sup]
      exact iSup_congr fun T => by split_ifs; exacts [by simp, by simp, by simp, by grind]
    have inf : U p ⊓ U q = ⊥ := eq_bot_iff.2 fun v m => funext fun T => by have := mem.1 m.1 T; have := mem.1 m.2 T; change v T = 0; grind
    have into : (U p).map (Whole.diff M z e a) ≤ U q ⊓ (Whole.diff M z e a).ker := by
      rintro _ ⟨v, m, rfl⟩
      refine ⟨mem.2 fun T => ⟨(mem_chains.1 (diff_mem (sup.ge (Submodule.mem_sup_left m))) T).1, fun h => (Whole.diff_apply ..).trans (sum_eq_zero fun i n => ?_)⟩, twice v⟩
      rw [(mem.1 m _).2 (by have := card_erase_add_one n; grind)]; simp
    have := ex_eq (U p) (U q)
    rw [inf, ex_eq', show dm ⊥ = 0 from Rk.real_self _] at this
    rw [submoduleKoszulLength, homol, sup, Submodule.map_sup]
    linarith [dim_submodule_mono into, dim_map_eq_sub_dim_inf_ker (Whole.diff M z e a) (U q), (ex_eq' ((U p).map (Whole.diff M z e a)) ((U q).map (Whole.diff M z e a))).ge.trans (ex_mono le_rfl bot_le)]
  refine (congrArg _ ?_).trans_le (abs_sub_le_iff.2 ⟨le k (k + 1) (by grind), le (k + 1) k (by grind)⟩)
  rw [dm, dm, ← Submodule.pi_univ_bot, ex_pi, ex_pi, ← sum_sub_distrib, ← powerset_univ,
    sum_congr rfl (g := fun T => (-1) ^ (k - #T) * dm (Z.1 (a + #T • e))) fun T _ => ?_, sum_powerset_apply_card fun n => (-1) ^ (k - n) * dm (Z.1 (a + n • e)), fwdDiff_iter_eq_sum_shift]
  · simp [mul_assoc, mul_left_comm]
  have := card_finset_fin_le T
  split_ifs
  exacts [by grind, by simp [ex, (show Even (k - #T) by grind).neg_one_pow], by simp [ex, (show Odd (k - #T) by grind).neg_one_pow], by grind]

theorem euler (a) (fin : ∀ n : ℕ, Finite' K (M.obj (a + n • 𝔸.h))) :
    .ofReal |(fwdDiff 𝔸.h)^[r + 1] (fun a => dm (⊤ : Submodule Kᵐᵒᵖ (M.obj a))) a| ≤ Generic.koszul 𝔸 M a := by
  have twice v : Whole.diff M 𝔸.cen 𝔸.h a (Whole.diff M 𝔸.cen 𝔸.h a v) = 0 := weight_ext fun p => by
    rw [weight_diff (sub_add_cancel _ 1), weight_diff (sub_add_cancel _ 1), map_zero]
    exact Robustness.Hodge.delta_delta (sub_add_cancel ..) (sub_add_cancel ..) (by module) (by module) _
  refine (ENNReal.ofReal_le_ofReal (euler_le ⊤ a (fin #·) twice)).trans_eq ?_
  rw [submoduleKoszulLength, show chains (k := r + 1) 𝔸.h (⊤ : GradedSubmodules M) 0 a = ⊤ from chains_zero.trans (pi_top _), homol_eq (U := ⊤) twice fun _ _ => trivial, top_inf_eq, Rk.ofReal_real, koszul_whole]
end

open Generic FormsAsCovers.Language Robustness.Ranks in
theorem exists_central [Module ℝ G] [Algebra ℚ Kᵐᵒᵖ] {A : Rich 𝔸} {V : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {a g q : G}
    (h : HasSkoda A) (nef : g ∈ A.nef) {k : ℕ} {ε} (lt : elen (V.obj a) < (k + 1) * ε) (room : q - a - ((r + 1) * (k + 1)) • g ∈ A.nef) :
    ∃ z : Subring.center B, z.1 ∈ 𝒜 g ∧ lost A q V a g z ≤ (r + 1) * ε := by
  obtain ⟨y, deg, skoda⟩ := h g nef
  let x (c : ℕ) := ∑ j : Fin (r + 1), c ^ j.1 • y j
  have eq c : (x c).1 = ∑ j : Fin (r + 1), c ^ j.1 • (y j).1 := map_sum (Subring.center B).subtype ..
  have mem c : (x c).1 ∈ 𝒜 g := eq c ▸ sum_mem fun j _ => nsmul_mem (deg j) _
  obtain ⟨c, S, apart, small⟩ := exists_greedy (Grand.ParametrisedFamilies.gauge Kᵐᵒᵖ) ((torsion A q V).kernel a g <| x ·) (elen_eq_top_bot (V.obj a) ▸ lt) (r + 1)
  refine ⟨_, mem c, ((Grand.ParametrisedFamilies.gauge Kᵐᵒᵖ).anti_right fun v m => ?_).trans (((Grand.ParametrisedFamilies.gauge Kᵐᵒᵖ).iInf_le_sum ..).trans ((sum_le_sum fun j _ => (small j).2).trans_eq (by simp)))⟩
  refine (torsion A q V).mem_of_disjoint mem ((r + 1) * k + 1) apart (Nat.lt_succ_of_le ((sum_le_sum fun j _ => (small j).1).trans_eq (by simp)))
    (fun i l b e c inj v z => mem_torsion.2 fun d late t o => ?_) fun j => Submodule.mem_sup_right ((Submodule.mem_iInf _).1 m j)
  have each := mem_of_vandermonde (T := (torsion A q V).row (b + g)) inj (w := fun j => V.act b (b + g) (y j) v) fun i => by
    simpa [-nsmul_eq_mul, eq, ModuleCat.hom_sum] using (Submodule.mem_iInf _).1 z i
  obtain ⟨u, p, rfl⟩ := skoda (d - (b + g)) (by convert add_mem (add_mem late room) (nef_sub nef (Nat.le_of_lt_succ l)) using 1; rw [← e]; module) t (by convert o using 2; abel)
  rw [act_sum]
  exact sum_eq_zero fun j _ => congr($(act_comp V (a := b) (b := b + g) (by simpa using deg j) d (u j)) v).trans (mem_torsion.1 (each j) d late _ (p j))

theorem exists_slow (k : ℕ) (m : ℝ) {ε : ℝ} (pos : 0 < ε) : ∃ T : ℕ, ∃ η > 0, ∀ f : ℕ → ℝ, (∀ j ≤ T, |f j| ≤ m ∧ |(fwdDiff 1)^[k + 1] f j| ≤ η) → |f 1 - f 0| ≤ ε := by
  induction k generalizing m ε with
  | zero => exact ⟨0, ε, pos, fun f l => (l 0 le_rfl).2⟩
  | succ k ih =>
  obtain ⟨n, big⟩ := exists_nat_gt (|4 * m| / ε)
  have n0 : (0 : ℝ) < n := big.trans_le' (by positivity)
  obtain ⟨T, η, η0, ih⟩ := ih (m + m) (ε := ε / 2 / n) (by positivity)
  refine ⟨T + n + 1, η, η0, fun f l => ?_⟩
  have near j (le : j ≤ n) : |fwdDiff 1 f j - fwdDiff 1 f 0| ≤ ε / 2 := by
    rw [← sum_range_sub]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (ε / 2 / n) fun i m => ?_).trans (by grw [card_range, nsmul_eq_mul, le, mul_div_cancel₀ _ n0.ne']))
    rw [mem_range] at m
    simpa only [add_comm 1, zero_add] using ih (fwdDiff 1 f <| · + i) fun t _ =>
      ⟨(abs_sub _ _).trans (add_le_add (l _ (by omega)).1 (l _ (by omega)).1), by rw [fwdDiff_iter_comp_add]; exact (l _ (by omega)).2⟩
  have sum := (abs_sum_le_sum_abs _ (range n)).trans (sum_le_sum fun j m => near j (mem_range.1 m).le)
  rw [sum_sub_distrib, show ∑ i ∈ range n, fwdDiff 1 f i = _ from sum_range_sub f n] at sum
  simp only [sum_const, card_range, nsmul_eq_mul, fwdDiff, zero_add] at sum
  have a := (l n (by omega)).1; have b := (l 0 (by omega)).1
  rw [div_lt_iff₀ pos] at big; rw [abs_le] at sum a b ⊢
  constructor <;> refine le_of_mul_le_mul_left ?_ n0 <;> linarith [le_abs_self (4 * m)]

end FormsAsCovers.Summit.Prime.Rays
