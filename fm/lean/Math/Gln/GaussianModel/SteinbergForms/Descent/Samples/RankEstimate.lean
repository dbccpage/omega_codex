import Gln.GaussianModel.SteinbergForms.Descent.Samples.MeanDefect

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations GaussianFoundations.Galois Maass SteinbergRankThree.Picard.Slices Angles Angle Angle.Form Real Finset

variable {Ω : Lin} [Tensor Ω] {h n s d : ℕ} {γ η μ δ : ℝ} {Z : Set Site} {C : CoinSiteAssignment Ω (Coin h n s)} {Y : Diagram Ω (Finset (Coin h n s))}
  {y : Coin h n s → Ω.Sub Unit} {P R S : Finset (Coin h n s)} {T : Finset (Fin h)}

variable (γ d P T R) in
def chance : ℝ := if R ∈ P.powerset then if #R ≤ d then (coef γ T R).exp.re else 0 else 0

theorem sum_chance (f : Finset (Coin h n s) → ℝ) : ∑ R, chance d γ P R T * f R = ∑ R ∈ P.powerset, if #R ≤ d then (coef γ T R).exp.re * f R else 0 := by
  simp only [chance, ite_mul, zero_mul, Fintype.sum_ite_mem]

theorem chance_ne (e : chance d γ P R T ≠ 0) : R ⊆ P ∧ #R ≤ d := by simp [chance] at e; tauto

theorem Slow.chance_mem (H : Slow γ h s d) : chance d γ P R T ∈ Set.Icc 0 (exp 1) := by
  unfold chance; split_ifs with _ l <;> try simp [exp_nonneg]
  obtain ⟨a, b⟩ := H.small T R l
  obtain ⟨_, _⟩ := abs_le.1 a
  rw [Complex.exp_re]
  exact ⟨mul_nonneg (exp_nonneg _) (cos_nonneg_of_mem_Icc (by constructor <;> linarith [pi_gt_three])), by grw [cos_le_one, mul_one]; gcongr; linarith⟩

variable (γ h n s) in
def reach : ℝ := ∑ T, ∑ R : Finset (Coin h n s), exp (coef γ T R).re

theorem reach_pos : 0 < reach h n s γ := by unfold reach; positivity

theorem sum_le_reach {f : Finset (Coin h n s) → ℝ} {x : ℝ} (p : 0 ≤ x) (l : ∀ R ⊆ P, f R ≤ exp (coef γ T R).re * x) : ∑ R ∈ P.powerset, f R ≤ reach h n s γ * x := by
  grw [sum_le_sum fun R m => l R (mem_powerset.1 m), ← sum_mul, reach, ← single_le_sum (fun _ _ => by positivity) (mem_univ T)]; gcongr; simp

theorem Slow.deg_le {X : Type 1} [Triangles X] (H : Slow γ h s d) (K : Conditions (Coin h n s) X) {E} {x : ℝ} (p : 0 ≤ x)
    (l : ∀ R ⊆ P, d < #R → (K.at (delta R) ∅).mass E ≤ x) :
    deg (K.at (vertex (.refl _) γ P T) ∅) E 0 ≤ ∑ R, chance d γ P R T * deg (K.at (delta R) ∅) E 0 + reach h n s γ * x := by
  grw [deg, h_le_h (vertex_le _ P T K H.pos ∅), sum_h, sum_chance, ← sub_le_iff_le_add', ← sum_sub_distrib]
  refine sum_le_reach (T := T) p fun R r => ?_
  rw [rot_h, map_refl, empty_sdiff]; split_ifs with u
  · grw [h_le_cos (h_delta K _ _ _) _ ((H.small T R u).1.trans (by linarith [pi_gt_three])), Complex.exp_re, mul_assoc, sub_self]; positivity
  · grw [h_le_mass, l R r (by omega), sub_zero]

variable (C Y y μ δ d) in
structure Reg : Prop where
  pos : 0 < μ
  err_pos : 0 < δ
  μ_eq : C.μ = fun _ => μ
  on_y (k) : On (C.sites k) (y k)
  rk_y (k) : rk (y k) = μ
  isIn : Y.toTwoTermComplex.In C.cls
  rank_le (U) : Y.rank U ≤ μ ^ #U * (1 + #U) ^ d
  regular : Y.Regular y pos d δ

variable (h n s) in
def loss : ℝ := 5 ^ Fintype.card (Coin h n s) + 1

theorem loss_pos : 0 < loss h n s := by unfold loss; positivity

namespace Reg
variable (r : Reg d μ δ C Y y)
include r

theorem size_le (S) : Y.toTwoTermComplex.size S ≤ μ ^ #S * ((1 + Fintype.card (Coin h n s)) ^ d * Y.unit) := by
  have := Y.unit_pos; have := r.pos
  grw [size_toComplex, r.rank_le, mul_assoc]; gcongr; exact card_le_univ _

theorem total_le : C.size Y.toTwoTermComplex ≤ Fintype.card (Finset (Coin h n s)) * ((1 + Fintype.card (Coin h n s)) ^ d * Y.unit) :=
  (sum_le_card_nsmul _ _ _ fun S _ => (div_le_iff₀' (C.unit_pos S)).2 (unit_eq r.μ_eq S ▸ r.size_le S)).trans_eq (nsmul_eq_mul ..)

variable (m : Disjoint S R)
include m

theorem h_eq : (Y.toTwoTermComplex.koszul y R.toList).h 0 S = (Y.restrict y r.pos R).rank S * (Y.unit * μ ^ #R) := by
  simpa only [toList_toFinset] using h_koszul (Y := Y) (y := y) r.pos R.nodup_toList (S := S) (by simpa)

theorem off_le : off (Y.toTwoTermComplex.koszul y R.toList) S ≤ (loss h n s - 1) * (δ * Y.unit) * (μ ^ #R * μ ^ #S) := by
  have := Y.unit_pos; have := r.pos; have := r.err_pos
  grw [off_koszul r.regular r.err_pos.le (sections_of r.on_y r.isIn) r.rk_y R.nodup_toList (by simpa), toList_toFinset, loss, ← card_le_univ R]
  exacts [le_of_eq (by ring), by simp]

theorem small (l : d < #R) : (Y.toTwoTermComplex.koszul y R.toList).size S ≤ loss h n s * (δ * Y.unit) * (μ ^ #R * μ ^ #S) := by
  have := Y.unit_pos; have := r.pos
  have a := r.off_le m; rw [off, r.h_eq m] at a
  linear_combination a + Y.unit * μ ^ #R * r.regular.small m l

theorem unit_union : C.unit (R ∪ S) = μ ^ #R * μ ^ #S := by rw [unit_eq r.μ_eq, card_union_of_disjoint m.symm, pow_add]

theorem off_div_le : off (Y.toTwoTermComplex.koszul y R.toList) S / C.unit (R ∪ S) ≤ loss h n s * (δ * Y.unit) := by
  have := Y.unit_pos; have := r.pos; have := r.err_pos
  grw [div_le_iff₀ (C.unit_pos _), r.off_le m, r.unit_union m]; gcongr; simp

variable [Complete Ω] [IsRich Ω]

theorem mass_le (l : d < #R) : ((cond C).at (delta R) S).mass (obj C Y.toTwoTermComplex) ≤ loss h n s * (δ * Y.unit) := by
  have := mass_delta_le_size (S := S) R.nodup_toList (by simpa using disjoint_right.1 m) (fun k _ => ⟨by simp [r.rk_y, r.μ_eq], r.on_y k⟩) r.isIn
  rw [toList_toFinset] at this
  grw [this, div_le_iff₀ (C.unit_pos _), r.small m l, r.unit_union m]

theorem deviation_le₂ : dev ((cond C).at (delta R) S) 0 (obj C Y.toTwoTermComplex) ≤ 2 * (loss h n s * (δ * Y.unit)) := by
  have := mass_delta_le_off (S := S) R.nodup_toList (by simpa using disjoint_right.1 m) (fun k _ => ⟨by simp [r.rk_y, r.μ_eq], r.on_y k⟩) r.isIn
  rw [toList_toFinset] at this
  grw [dev_le_two_mul_mass_sub_deg, this, r.off_div_le m, add_sub_cancel_left]

theorem charge : ‖((cond C).at (delta R) S).Z (obj C Y.toTwoTermComplex) - ((Y.restrict y r.pos R).rank S * Y.unit / μ ^ #S : ℝ)‖ ≤ loss h n s * (δ * Y.unit) := by
  have p := r.pos
  have e : ((cond C).at (delta R) S).Z (obj C Y.toTwoTermComplex) = ((Y.toTwoTermComplex.koszul y R.toList).euler S / C.unit (R ∪ S) : ℝ) := by
    rw [at_Z _ (stable_delta R), euler_koszul (sections_of r.on_y r.isIn) p r.rk_y R.nodup_toList (by simpa), toList_toFinset, sum_mul, sum_div, Complex.ofReal_sum,
      r.unit_union m]
    have k := disjoint_left.1 m
    simp only [ite_mul, mul_ite, zero_mul, mul_zero, one_mul]
    rw [← sum_filter]; symm; refine sum_nbij' (S ∪ ·) (· ∩ R) (by simp only [mem_filter_univ, Angle.sdiff_eq_iff]; simp only [delta_coins]; grind) (by simp) (by grind)
      (by simp only [mem_filter_univ, Angle.sdiff_eq_iff]; simp only [delta_coins]; grind) fun T t => ?_
    rw [mem_powerset] at t
    have : ((delta R).log (S ∪ T)).exp = (-1) ^ (#R - #T) := by
      rw [delta_log, sum_ite, show {k ∈ R | k ∉ S ∪ T} = R \ T by grind, ← card_sdiff_of_subset t]
      simp only [sum_const, smul_zero, zero_add, Complex.exp_nsmul, Complex.exp_neg_pi_mul_I]
    rw [this, Z_single r.isIn, unit_eq r.μ_eq, card_union_of_disjoint (m.mono_right t)]; norm_cast; push_cast; field
  grw [e, ← Complex.ofReal_sub, Complex.norm_real, ← r.off_div_le m, r.unit_union m, ← abs_euler_sub_le, r.h_eq m, ← abs_of_pos (by positivity : 0 < μ ^ #R * μ ^ #S),
    ← abs_div, abs_of_pos (by positivity : 0 < μ ^ #R * μ ^ #S)]
  exact (congrArg abs (by field)).le

variable (H : Slow γ h s d)
include H

theorem tails_le : ((cond C).at (vertex (.refl _) γ R T) S).above (1 / 4) (obj C Y.toTwoTermComplex) + ((cond C).at (vertex (.refl _) γ R T) S).below (-(1 / 4)) (obj C Y.toTwoTermComplex) ≤
    reach h n s γ * (4 * (loss h n s * (δ * Y.unit))) := by
  have p : 0 < loss h n s * (δ * Y.unit) := mul_pos loss_pos (mul_pos r.err_pos Y.unit_pos)
  have l := vertex_le (.refl _) R T (cond C) H.pos S
  grw [above_le_above l, below_le_below l, sum_above, sum_below, ← sum_add_distrib]
  refine sum_le_reach (T := T) (by positivity) fun U u => ?_
  simp only [rot_above, rot_below, map_refl, m.sdiff_eq_left, ← mul_add]; gcongr
  obtain l | l := le_or_gt #U d
  · obtain ⟨_, _⟩ := abs_le.1 (H.small T U l).1
    exact ((add_le_add (above_anti _ _ (by linarith)) (below_mono _ _ (by linarith))).trans (r.deviation_le₂ (m.mono_right u))).trans (by linarith)
  · grw [above_le_mass, below_le_mass]; linarith [r.mass_le (m.mono_right u) l]

theorem abs_deg_le : |deg ((cond C).at (vertex (.refl _) γ R T) S) (obj C Y.toTwoTermComplex) 0 - ∑ U, chance d γ R U T * ((Y.restrict y r.pos U).rank S * Y.unit / μ ^ #S)| ≤
    9 * (reach h n s γ * (loss h n s * (δ * Y.unit))) := by
  have a := (add_le_add (above_anti _ _ (by norm_num : (1 / 4 : ℝ) ≤ 1)) (below_mono _ _ (by norm_num : -1 ≤ -(1 / 4 : ℝ)))).trans (r.tails_le m H (T := T))
  suffices |(((cond C).at (vertex (.refl _) γ R T) S).Z (obj C Y.toTwoTermComplex)).re - ∑ U, chance d γ R U T * ((Y.restrict y r.pos U).rank S * Y.unit / μ ^ #S)| ≤
    reach h n s γ * (loss h n s * (δ * Y.unit)) by grw [abs_sub_le _ (Complex.re _), this, abs_deg_sub_le]; linarith
  grw [(vertex_le (.refl _) R T (cond C) H.pos S).1, sum_Z, Complex.re_sum, sum_chance, ← sum_sub_distrib, abs_sum_le_sum_abs]
  refine sum_le_reach (T := T) (mul_pos loss_pos (mul_pos r.err_pos Y.unit_pos)).le fun U u => ?_
  simp only [rot_Z, map_refl, m.sdiff_eq_left]; split
  · grw [← Complex.re_mul_ofReal, ← Complex.sub_re, ← mul_sub, Complex.abs_re_le_norm, norm_mul, r.charge (m.mono_right u), Complex.norm_exp]
  · grw [sub_zero, Complex.abs_re_le_norm, norm_mul, norm_Z_le_mass, r.mass_le (m.mono_right u) (by omega), Complex.norm_exp]
end Reg

variable (Ω n) in
theorem Slow.exists_estimate [Complete Ω] [IsRich Ω] (S : Slow γ h s d) : ∃ M > 0, ∀ {C : CoinSiteAssignment Ω (Coin h n s)} {Y y μ δ η Z B} {ω : Oper Ω B _ _}
    (r : Reg d μ δ C Y y), CubeSample γ η Z C ω → η ≤ δ → Y.toTwoTermComplex.In (C.within (On Zᶜ)) → ∀ v,
      |(ω.act Y.toTwoTermComplex).h 0 v - ∑ R, chance d γ (unselectedIndices v.1) R v.2.toRight * ((Y.restrict y r.pos R).rank (low v) * Y.unit)| ≤ M * (δ * Y.unit) * μ ^ #v.2.toLeft := by
  have := @reach_pos h n s γ; have := @loss_pos h n s
  refine ⟨Fintype.card (Finset (Coin h n s)) * (1 + Fintype.card (Coin h n s)) ^ d + 9 * (reach h n s γ * loss h n s), by positivity, fun {C Y y μ δ η Z B ω} r H l g v => ?_⟩
  have := (abs_sub_le _ _ _).trans (add_le_add (H.abs_le g v 0) (r.abs_deg_le (S := low v) (by simp +contextual [disjoint_left]) S))
  simp only [unit_eq r.μ_eq, ← mul_div_assoc, ← sum_div, ← sub_div, card_map] at this
  rw [abs_div, abs_of_pos (pow_pos r.pos _), div_le_iff₀ (pow_pos r.pos _)] at this
  have p := r.pos
  linear_combination this + μ ^ #v.2.toLeft * mul_le_mul l r.total_le (C.size_nonneg _) r.err_pos.le

end SteinbergForms.Descent.Sample
