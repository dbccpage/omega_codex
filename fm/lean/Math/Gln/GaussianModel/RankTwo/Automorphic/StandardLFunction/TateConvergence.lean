import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.SumOverIdeals
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.Defs

noncomputable section
namespace Automorphic
open NumberField Topology Filter Set Function GaussianFoundations.Ideles mixedEmbedding
open MeasureTheory hiding integral
open scoped ENNReal Classical
variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {y : Idele F} {σ : ℝ} {A B : Set (Idele F)} {N k : ℕ}

@[fun_prop] theorem continuous_inorm_rpow (σ : ℝ) : Continuous fun y : Idele F => inorm y ^ σ := continuous_inorm.rpow_const fun y => .inl (inorm_pos y).ne'

@[fun_prop] theorem measurable_envelope_idele : Measurable fun y : Idele F => Tate.envelope N k y.1 :=
  .ite (isOpen_integral.preimage (f := fun y : Idele F => (N : Adele F) * y.1) (by fun_prop)).measurableSet (Continuous.measurable (by fun_prop)).inv measurable_const

namespace Standard

theorem integrable_of_cover (m : MeasurableSet A) (i : IntegrableOn (inorm · ^ σ) A) {H : Idele F → ℝ} (a : Measurable H) (d t : Idele F) {r : ℝ} (p : 0 ≤ r)
    (l : r * inorm t ^ (-σ) < 1) (h : ∀ y, H y ≠ 0 → ∃ j : ℕ, d * t ^ j * y ∈ A ∧ ‖H y‖ ≤ r ^ j) : Integrable fun y => H y * inorm y ^ σ := by
  have := inorm_pos t; have := inorm_pos d
  replace i := (integrable_indicator_iff m).2 (i.const_mul (inorm d ^ (-σ)))
  refine ⟨(a.mul (continuous_inorm_rpow σ).measurable).aestronglyMeasurable, lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (tsum_geometric_lt_top.2 (ENNReal.ofReal_lt_one.2 l)) i.2)⟩
  rw [← ENNReal.tsum_mul_right, tsum_congr fun j => by rw [← lintegral_mul_left_eq_self _ (d * t ^ j), ← lintegral_const_mul' _ _ (by simp)],
    ← lintegral_tsum fun j => (i.comp_mul_left _).1.enorm.const_mul _]
  refine lintegral_mono fun y => (em (H y = 0)).elim (by simp +contextual) fun n => ?_
  obtain ⟨j, m, l⟩ := h y n
  have := inorm_pos y
  grw [← ENNReal.le_tsum j, indicator_of_mem m, ← ENNReal.ofReal_pow (by positivity), ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), norm_mul, l]
  rw [map_mul, map_mul, map_pow, Real.norm_of_nonneg, Real.norm_of_nonneg, Real.mul_rpow, Real.mul_rpow, ← Real.rpow_pow_comm, Real.rpow_neg, Real.rpow_neg, mul_pow, inv_pow]
  · apply le_of_eq; congr 1; field_simp
  all_goals positivity

theorem norm_real_mul (t : ℝ) (z : Adele F) : ‖arch ((realIdele F t).1 * z)‖ = (-t / Module.finrank ℚ F).exp * ‖arch z‖ := by
  rw [map_mul, arch_realIdele, ← Algebra.smul_def, _root_.norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]

theorem measurableSet_cube : MeasurableSet {y : Idele F | y.1 ∈ cube F 1} := (isCompact_cube.isClosed.preimage Units.continuous_val).measurableSet

theorem integrable_cube (l : 1 < σ) : IntegrableOn (inorm · ^ σ) {y : Idele F | y.1 ∈ cube F 1} := by
  obtain ⟨C, count⟩ : ∃ C, ∀ y : Idele F, inorm y ≤ 1 → inorm y * {a | (diag a * y).1 ∈ cube F 1}.ncard ≤ C := by
    obtain ⟨δ, p, h⟩ := eventually_fine.1 (sites_lt (isCompact_cube (K := F) (r := 1)) (lt_add_one _))
    obtain ⟨t, u, t₀⟩ := ((Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const p).and (eventually_ge_atTop 0)).exists
    refine ⟨(volume.real (cube F 1) + 1) / (-t).exp, fun y l => ?_⟩
    have := inorm_pos y
    grw [le_div_iff₀' (Real.exp_pos _), ← (h (realIdele F t * y) (by grw [map_mul, inorm_realIdele, l]; simpa) 0).le, map_mul, inorm_realIdele, mul_assoc]
    gcongr 3
    refine ncard_le_ncard_of_injOn _ (fun a m => ?_) Units.val_injective.injOn (finite_sites isCompact_cube ..)
    rw [mem_preimage, show site (realIdele F t * y) 0 a = (realIdele F t).1 * (diag a * y).1 by simp only [site, Units.val_mul, diag_val]; ring]
    exact ⟨by grw [norm_real_mul, m.1, ← t₀]; simp, mul_mem (fun v => by simp) m.2⟩
  refine ⟨(continuous_inorm_rpow σ).aestronglyMeasurable, lt_of_le_of_lt ?_ ((((integrableOn_Ici_iff_integrableOn_Ioi).2 (exp_neg_integrableOn_Ioi 0 (sub_pos.2 l))).const_mul C).lintegral_lt_top)⟩
  rw [← lintegral_indicator measurableSet_cube, ← lintegral_classSum (.indicator (by fun_prop) measurableSet_cube), ← lintegral_indicator measurableSet_Ici,
    ← (Facts.measurePreserving_pos (K := F)).lintegral_comp (.indicator (by fun_prop) measurableSet_Ici)]
  simp only [inorm_eq_exp]
  refine lintegral_mono (QuotientGroup.mk_surjective.forall.2 fun y => (classSum_indicator y fun c => ‖(-pos c).exp ^ σ‖ₑ).trans_le ?_)
  simp only [mem_ofPred_eq]
  obtain e | ⟨b, m⟩ := {a | (diag a * y).1 ∈ cube F 1}.eq_empty_or_nonempty
  · rw [e]; simp
  have le : inorm y ≤ 1 := by simpa using inorm_le m ∅
  have f : {a | (diag a * y).1 ∈ cube F 1}.Finite := ((finite_sites (isCompact_cube (r := 1)) y 0).preimage Units.val_injective.injOn).subset fun a => by
    simp only [mem_preimage, site, zero_add, mul_comm y.1]; exact id
  rw [indicator_of_mem (by simpa [inorm_eq_exp] using le), ← f.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, Real.enorm_of_nonneg (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  grw [← count y le, inorm_eq_exp, mul_right_comm, ← Real.exp_add, ← Real.exp_mul]; ring_nf; rfl

def sizeAt : InfinitePlace F ⊕ Place F → Idele F →* ℝ
  | .inl w => ⟨⟨fun y => ‖(inf w y).1‖, by simp⟩, by simp⟩
  | .inr v => ⟨⟨fun y => ‖(fin v y).1‖, by simp⟩, by simp⟩

theorem sizeAt_pos (j) (y : Idele F) : 0 < sizeAt j y := by cases j <;> simp [sizeAt]

@[fun_prop] theorem continuous_sizeAt : ∀ j, Continuous (sizeAt (F := F) j)
  | .inl w => (Units.continuous_val.comp (continuous_inf w)).norm
  | .inr v => (Units.continuous_val.comp (continuous_fin v)).norm

theorem mem_cube_iff {r} : y.1 ∈ cube F r ↔ (∀ w, sizeAt (.inl w) y ≤ r) ∧ ∀ v, sizeAt (.inr v) y ≤ 1 :=
  and_congr_left' (norm_le_iff_normAtPlace.trans (by simp only [normAtPlace_arch]; rfl))

theorem integrable_local_cube (p : 0 < σ) : IntegrableOn (inorm · ^ σ) ({y : Idele F | y.1 ∈ cube F 1} ∩ unitsOff S) := by
  let r : InfinitePlace F ⊕ Place F → ℝ := Sum.elim 2 (pnorm ·)
  have big : ∀ j, 1 < r j := Sum.rec (fun _ => one_lt_two) one_lt_pnorm'
  have step j : ∃ t : Idele F, 1 < inorm t ∧ sizeAt j t = r j ∧ ∀ i ≠ j, sizeAt i t = 1 := by
    obtain w | v := j
    · have two : ‖(2 : w.Completion)‖ = 2 := by
        rw [← (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _), map_ofNat]; simp
      refine ⟨atInf w (.mk0 2 (norm_pos_iff.1 (two ▸ two_pos))), ?_, by simpa [sizeAt, r], by simp +contextual [sizeAt, inf_ne]⟩
      rw [inorm_apply, Fintype.prod_eq_single w (by simp +contextual [inf_ne])]
      simpa [two] using one_lt_pow₀ (one_lt_two (α := ℝ)) w.mult_ne_zero
    exact ⟨(primeIdele v)⁻¹, by simpa using one_lt_pnorm v, by simp [sizeAt, r, fin_eq_ev], by simp +contextual [sizeAt, fin_eq_ev, ev_primeIdele_ne]⟩
  let A (T : Finset _) := {y : Idele F | ∀ j, sizeAt j y ≤ 1 ∧ (j ∉ T → (r j)⁻¹ < sizeAt j y)}
  have m T : MeasurableSet (A T) := Measurable.setOf (by fun_prop)
  suffices ∀ T, IntegrableOn (inorm · ^ σ) (A T) from (this (Finset.univ.disjSum S)).mono_set fun y ⟨c, u⟩ => Sum.rec
    (fun w => ⟨(mem_cube_iff.1 c).1 w, by simp⟩) fun v => ⟨c.2 v, fun n => (inv_lt_one_of_one_lt₀ (big _)).trans_eq (u v (by simpa using n)).symm⟩
  intro T
  induction T using Finset.induction with
  | empty =>
    refine ((continuous_inorm_rpow σ).continuousOn.integrableOn_compact (Units.isClosedEmbedding_embedProduct.isCompact_preimage
      ((isCompact_cube (r := 1)).prod ((isCompact_cube (r := 2)).image MulOpposite.continuous_op)))).mono_set fun y h => ?_
    have l j : sizeAt j y⁻¹ < r j := by rw [map_inv]; exact inv_lt_of_inv_lt₀ (one_pos.trans (big j)) ((h j).2 (by simp))
    exact ⟨mem_cube_iff.2 ⟨fun _ => (h _).1, fun _ => (h _).1⟩, y⁻¹.1, mem_cube_iff.2 ⟨fun _ => (l _).le, fun v => by
      rw [map_inv]; exact inv_le_one_of_one_le₀ (not_lt.1 fun l => ((h (.inr v)).2 (by simp)).not_ge (norm_lt_one_iff.1 l))⟩, rfl⟩
  | insert j T n ih =>
    obtain ⟨t, l, e, o⟩ := step j
    refine (integrable_of_cover (m T) ih (measurable_one.indicator (m (insert j T))) 1 t zero_le_one (by
      simpa using Real.rpow_lt_one_of_one_lt_of_neg l (neg_neg_of_pos p)) fun y h => ?_).integrableOn.congr_fun (fun y h => by simp [h]) (m _)
    replace h := mem_of_indicator_ne_zero h
    have r₀ := one_pos.trans (big j)
    obtain ⟨k, a, b⟩ := exists_nat_pow_near_of_lt_one (sizeAt_pos j y) (h j).1 (inv_pos.2 r₀) (inv_lt_one_of_one_lt₀ (big j))
    refine ⟨k, fun i => ?_, by simp [h]⟩
    obtain rfl | ne := eq_or_ne i j
    · rw [one_mul, map_mul, map_pow, e, ← le_inv_mul_iff₀ (by positivity), ← inv_mul_lt_iff₀ (by positivity), ← inv_pow, mul_one]
      exact ⟨b, fun _ => a⟩
    simpa [o i ne, ne] using h i

theorem integrable_of_cube {U : Subgroup (Idele F)} (m : MeasurableSet (U : Set (Idele F))) (i : IntegrableOn (inorm · ^ σ) ({y : Idele F | y.1 ∈ cube F 1} ∩ U))
    (r : ∀ t, realIdele F t ∈ U) {d : Idele F} (u : d ∈ U) (a : arch d.1 = 1) (h : ∀ y ∈ U, N * y.1 ∈ integral F → (d * y).1 ∈ integral F)
    (l : Module.finrank ℚ F * σ < k) : IntegrableOn (fun y : Idele F => Tate.envelope N k y.1 * inorm y ^ σ) U := by
  have n : (Module.finrank ℚ F : ℝ) ≠ 0 := mod_cast Module.finrank_pos.ne'
  let t := realIdele F (Module.finrank ℚ F)
  have e (j : ℕ) (y : Idele F) : ‖arch (t ^ j * y).1‖ = ‖arch y.1‖ / Real.exp 1 ^ j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_assoc, Units.val_mul, norm_real_mul, ih, neg_div_self n, Real.exp_neg]; ring
  refine (integrable_of_cover (measurableSet_cube.inter m) i ((measurable_envelope_idele (N := N) (k := k)).indicator m) (d * t) t (Real.exp_nonneg (-k))
    (by simpa [t, ← Real.exp_mul, ← Real.exp_add]) fun y z => ?_).integrableOn.congr_fun (fun y h => by simp only [indicator_of_mem h]) m
  have mem := mem_of_indicator_ne_zero z
  rw [indicator_of_mem mem, Tate.envelope] at z ⊢
  have int := (ite_ne_right_iff.1 z).1
  obtain ⟨j, p, q⟩ := exists_nat_pow_near (le_add_of_nonneg_right (norm_nonneg (arch y.1))) (Real.one_lt_exp_iff.2 one_pos)
  refine ⟨j, ⟨⟨?_, fun v => by simpa [t] using h y mem int v⟩, mul_mem (mul_mem (mul_mem u (r _)) (pow_mem (r _) _)) mem⟩, ?_⟩
  · rw [mul_assoc d, ← pow_succ', mul_assoc, Units.val_mul, map_mul, a, one_mul, e, div_le_one (by positivity)]; linarith
  grw [ite_eq_left int, Real.norm_of_nonneg (by positivity), ← p]
  simp [← Real.exp_nat_mul, ← Real.exp_neg, mul_comm]

end Standard

theorem integrable_envelope_rpow (n : N ≠ 0) (p : 1 < σ) (l : Module.finrank ℚ F * σ < k) : Integrable fun y : Idele F => Tate.envelope N k y.1 * inorm y ^ σ := by
  obtain ⟨d, a, e⟩ := exists_idele (F := F) (fun _ => N) (by simp [n]) (eventually_norm_nat F n)
  simpa using Standard.integrable_of_cube (U := ⊤) (N := N) .univ ((Standard.integrable_cube p).mono_set inter_subset_left) (by simp) trivial a
    (fun y _ => by simp [mem_integral, e]) l

theorem integrableOn_envelope_rpow (n : N ≠ 0) (p : 0 < σ) (l : Module.finrank ℚ F * σ < k) :
    IntegrableOn (fun y : Idele F => Tate.envelope N k y.1 * inorm y ^ σ) (unitsOff S) := by
  obtain ⟨d, a, e⟩ := exists_idele (fun v => if v ∈ S then N else 1) (fun v => by split_ifs <;> simp [n]) (S.eventually_cofinite_notMem.mono (by simp +contextual))
  exact Standard.integrable_of_cube measurableSet_unitsOff (Standard.integrable_local_cube p) (by simp [mem_unitsOff]) (fun v m => by simp [e, m]) a
    (fun y u i v => if m : v ∈ S then by simpa [e, m] using i v else by simp [e, m, u v m]) l

end Automorphic
