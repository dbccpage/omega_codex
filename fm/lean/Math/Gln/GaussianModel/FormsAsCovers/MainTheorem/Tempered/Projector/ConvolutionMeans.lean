import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.FixedPeriods
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Newton Infinity.Tail Matrix Asymptotics MeasureTheory Metric
open Capelli (Weights)

variable {k N : ℕ} {ι κ : Type} {H σ δ : ℝ} {μ : Bool → Fin (k + 2) → ℂ}

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (U : ι → F ≃ₗ[ℂ] E)
  (h : ∀ z, (U · z) =O[⊤] fun _ => (1 : ℝ))
include h

theorem exists_norm : ∃ C ≥ 0, ∀ i z, ‖U i z‖ ≤ C * ‖z‖ :=
  let ⟨C, h⟩ := banach_steinhaus (g := fun i => (U i).toContinuousLinearMap) fun z => let ⟨_, h⟩ := isBigO_top.1 (h z); ⟨_, h⟩
  ⟨|C|, abs_nonneg _, fun i => ContinuousLinearMap.le_of_opNorm_le _ ((h i).trans (le_abs_self _))⟩

theorem exists_jacobian [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] (μ : Measure E) (ν : Measure F)
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] : ∃ C ≥ 0, ∀ i (f : E → ℂ), ‖∫ v, f v ∂μ‖ ≤ C * ‖∫ z, f (U i z) ∂ν‖ := by
  obtain ⟨C, pC, le⟩ := exists_norm U h
  refine ⟨μ.real (closedBall 0 C) / ν.real (closedBall 0 1), by positivity, fun i f => ?_⟩
  let e := (U i).toContinuousLinearEquiv.symm
  have eq := Measure.isAddLeftInvariant_eq_smul (μ.map e) ν
  have : ∫ z, f (U i z) ∂μ.map e = ∫ v, f v ∂μ := (e.toHomeomorph.measurableEmbedding.integral_map _).trans (by simp [e])
  rw [← this, eq, integral_smul_nnreal_measure, NNReal.smul_def, norm_smul, NNReal.norm_eq]
  gcongr
  rw [le_div_iff₀ (by exact ENNReal.toReal_pos (measure_closedBall_pos ν 0 one_pos).ne' measure_closedBall_lt_top.ne), ← measureReal_nnreal_smul_apply, ← eq,
    map_measureReal_apply e.continuous.measurable measurableSet_closedBall]
  exact measureReal_mono (fun v m => by simpa [e] using (le i (e v)).trans (mul_le_of_le_one_right pC (mem_closedBall_zero_iff.1 m))) measure_closedBall_lt_top.ne

end

variable (a : Datum k H)

theorem one_le_len : 1 ≤ H ∧ 1 ≤ H * ‖a.x.2.1‖ ∧ 1 ≤ H * len a.x.2.1 ∧ ‖yAt a.x‖ ≤ H := by
  have s := a.nat.size; have p := norm_pos_iff.2 a.nat.mem.1; have i := mul_inv_cancel₀ p.ne'; have := inv_pos.2 p
  have : 0 ≤ ‖detAt a.x‖ + ‖detAt a.x‖⁻¹ := by positivity
  have := norm_nonneg (yAt a.x); rw [size] at s
  have : ‖a.x.2.1‖ ≤ len a.x.2.1 := (pi_norm_le_iff_of_nonneg (len_pos a.nat.mem.1).le).2 (norm_le_len _)
  have : ‖a.x.2.1‖ + ‖a.x.2.1‖⁻¹ ≤ H := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

def unfold : (ℂ × (Fin (k + 1) → ℂ)) ≃ₗ[ℂ] Fin (k + 2) → ℂ := Fin.consLinearEquiv ℂ (fun _ => ℂ) ≪≫ₗ
  toLinearEquivRight'OfInv (M' := rows a) (mul_eq_one_comm.1 (Matrix.ext (rows_cols a))) (Matrix.ext (rows_cols a) : rows a * (cols a)ᵀ = 1) ≪≫ₗ
    .smulOfNeZero ℂ _ (H * len a.x.2.1 : ℝ) (Complex.ofReal_ne_zero.2 (one_pos.trans_le (one_le_len a).2.2.1).ne')

theorem unfold_apply (z) : unfold a z = ((H * len a.x.2.1 : ℝ) : ℂ) • Fin.cons z.1 z.2 ᵥ* rows a := rfl

def chart : ((ℂ × ℂ × (Fin (k + 1) → ℂ)) × (Fin (k + 1) → ℂ)) ≃ₗ[ℂ] Flat (k + 2) where
  toFun z := Sum.elim (unfold a (z.1.1, z.2)) (unfold a (z.1.2 + yAt a.x • (z.1.1, z.2)))
  invFun v := let z := (unfold a).symm (v ∘ .inl); ((z.1, (unfold a).symm (v ∘ .inr) - yAt a.x • z), z.2)
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, ← Prod.mk_add_mk, map_add, map_smul, ← Sum.elim_add_add]; congr 1; module
  map_smul' c _ := by simp only [Prod.smul_fst, Prod.smul_snd, ← Prod.smul_mk, map_add, map_smul]; ext (_ | _) <;> simp; ring
  left_inv _ := by simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, LinearEquiv.symm_apply_apply, add_sub_cancel_right]
  right_inv _ := by simp only [Prod.mk.eta, sub_add_cancel, LinearEquiv.apply_symm_apply, Sum.elim_comp_inl_inr]

theorem chart_le : (∀ z, (fun a : Datum k H => chart a z) =O[⊤] fun _ => (1 : ℝ)) ∧ ∀ v, (fun a : Datum k H => (chart a).symm v) =O[⊤] fun _ => (1 : ℝ) := by
  have y : (fun a : Datum k H => yAt a.x) =O[⊤] fun _ => (1 : ℝ) := isBigO_top.2 ⟨H, fun a => by simp [one_le_len a]⟩
  have u (z) : (fun a : Datum k H => unfold a z) =O[⊤] fun _ => (1 : ℝ) := isBigO_pi.2 fun j => (((Datum.bound sym_l).const_mul_left (H : ℂ)).mul
    (IsBigO.fun_sum (s := .univ) fun i _ => (bd_rows i j).const_mul_left (Fin.cons (α := fun _ => ℂ) z.1 z.2 i))).congr (fun _ => by simp [unfold_apply]; rfl) (by simp)
  have v (w) : (fun a : Datum k H => (unfold a).symm w) =O[⊤] fun _ => (1 : ℝ) := by
    refine ((Fin.consLinearEquiv ℂ fun _ => ℂ).symm.toContinuousLinearMap.isBigO_comp
      (fun a : Datum k H => ((H * len a.x.2.1 : ℝ) : ℂ)⁻¹ • w ᵥ* (cols a)ᵀ) ⊤).congr_left (fun a => by rw [← smul_vecMul]; rfl) |>.trans (isBigO_pi.2 fun j => ?_)
    exact ((IsBigO.of_norm_le (g := fun _ => 1) fun a => by
      rw [norm_inv, Complex.norm_real]; exact inv_le_one_of_one_le₀ ((one_le_len a).2.2.1.trans (le_abs_self _))).mul
      (IsBigO.fun_sum (s := .univ) fun i _ => (bd_cols j i).const_mul_left (w i))).congr_right (by simp)
  refine ⟨fun z => isBigO_pi.2 (·.rec (isBigO_pi.1 (u _)) (isBigO_pi.1 ?_)), fun w =>
    ((v _).prod_left_fst.prod_left ((v _).sub ((y.smul (v _)).congr_right (by simp)))).prod_left (v _).prod_left_snd⟩
  exact ((u z.1.2).add ((y.smul (u (z.1.1, z.2))).congr_right (by simp))).congr_left fun a => by rw [← map_smul, ← map_add]; rfl

theorem shift_chart (z) : shift (a.R • chart a z) a.x =
    spot a ((beta a.x ⬝ᵥ cols a ·.succ) + (H * a.R) • z.1.2.2) ((cols a)ᵀ * (unip ((H * a.R) • z.2) * pair a.l (a.l : ℂ)⁻¹) * lat a) := by
  have rc : rows a * (cols a)ᵀ = 1 := Matrix.ext (rows_cols a)
  have cons (c : ℂ) (s w : Fin (k + 1) → ℂ) (t : ℂ) : Fin.cons c (s + t • w) ᵥ* rows a = Fin.cons c s ᵥ* rows a + t • Fin.cons 0 w ᵥ* rows a := by
    rw [← smul_vecMul, ← add_vecMul]; congr 1; ext i; cases i using Fin.cases <;> simp
  have pr (z) : proj a.x.2.1 (a.R • unfold a z) = (H * a.R : ℂ) • Fin.cons 0 z.2 ᵥ* rows a := by
    have : (len a.x.2.1 : ℂ) ≠ 0 := mod_cast (len_pos a.nat.mem.1).ne'
    rw [proj_eq, unfold_apply, smul_dotProduct, smul_dotProduct, show _ ⬝ᵥ a.x.2.1 = z.1 from coord_eq a _ 0, show tauCovector _ = rows a 0 from tauCovector_eq_tau]
    ext; simp [vecMul, dotProduct, Fin.sum_univ_succ (n := k + 1)]; field_simp; ring
  have β : Fin.cons (yAt a.x) (beta a.x ⬝ᵥ cols a ·.succ) ᵥ* rows a = beta a.x := by
    conv_rhs => rw [← vecMul_one (beta a.x), ← mul_eq_one_comm.1 rc, ← vecMul_vecMul]
    exact congrArg (· ᵥ* _) (funext (·.cases beta_p.symm fun _ => rfl))
  have g (w) : (cols a)ᵀ * (unip w * pair a.l (a.l : ℂ)⁻¹) * lat a = gm a.x + vecMulVec a.x.2.1 (Fin.cons 0 w ᵥ* rows a ᵥ* gm a.x) := by
    rw [← gm_eq, vecMul_vecMul]; simp only [unip, ← Matrix.mul_assoc, rc]
    simp [mul_add, add_mul, mul_vecMulVec, vecMulVec_mul]; rfl
  have zero (w) : Fin.cons 0 w ᵥ* rows a ⬝ᵥ a.x.2.1 = 0 := coord_eq a _ 0
  have s := cons 0 0 z.2 (H * a.R : ℝ); rw [zero_add, show Fin.cons 0 0 = (0 : Fin (k + 2) → ℂ) from cons_zero_zero, zero_vecMul, zero_add] at s
  refine .trans (b := a.x + mk (vecMulVec a.x.2.1 (proj a.x.2.1 (a.R • unfold a (z.1.1, z.2))) * gm a.x) 0
    (proj a.x.2.1 (a.R • unfold a (z.1.2 + yAt a.x • (z.1.1, z.2))) ᵥ* gm a.x)) rfl ?_
  rw [pr, pr, g, spot, ← Complex.coe_smul, ← Complex.coe_smul, s, Prod.snd_add, Prod.smul_snd, cons, cons, β, vecMulVec_mul]
  apply point_ext₂ <;> simp [vecMul_add, add_vecMul, vecMul_smul, smul_vecMul, vecMul_vecMulVec, zero, beta_p, beta_gm a.nat.mem, -vecMul_vecMul]; module

theorem spot_le {U : Forms (k + 2)} {r b t g} (supp : U ∈ within _ r) (ne : U (spot a t g) ∅ ≠ 0) (cb : ∀ i j, ‖cols a i j‖ ≤ b) (j) :
    ‖t j‖ ≤ (k + 2) * (H * (|r| * (1 + H)) * b) := by
  obtain ⟨one, lp, -, ly⟩ := one_le_len a
  have m : spot a t g ∈ dom _ := by_contra fun no => ne (congrFun (U.2.2 _ no) ∅)
  have le := not_lt.1 fun lt => ne (congrFun (supp _ m lt) ∅)
  have key (x : Point (k + 2)) (i) : ‖beta x i‖ * ‖x.2.1‖ ≤ Newton.rho x := norm_smul (beta x i) x.2.1 ▸ (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c =>
    le_of_eq_of_le (by simp [beta_apply, mul_comm]) (norm_le_pi_norm _ (c, i))
  rw [y_spot _ _ (g := g) m.2] at le
  rw [← show _ = t j from coord_eq a (Fin.cons (yAt a.x) t) j.succ, ← beta_spot a t (g := g) m.2]
  refine (norm_sum_le_of_le (n := fun _ => H * (|r| * (1 + H)) * b) _ fun i _ => norm_mul_le_of_le ?_ (cb ..)).trans (by simp)
  replace le := (key _ i).trans (le.trans (show _ ≤ |r| * (1 + H) by grw [le_abs_self r, ly]))
  grw [← le, mul_left_comm]; exact le_mul_of_one_le_right (norm_nonneg _) lp

theorem _root_.FormsAsCovers.Summit.Tempered.Gains.mollify_le {D} (g : Gains σ μ δ N D) (o : 0 ≤ σ) {B : Datum k H → FormOperator (k + 2)} (tie : ∀ a t, (B a, D) ∈ tied (view a t)) {U}
    (h : U ∈ smooth (sources (κ × Datum k H) σ μ) N) (supp : ∃ r, ∀ a, B a.2 (U a) ∈ within _ r) (φ : Bump (k + 2)) :
    (fun a => mollify φ a.2.R (B a.2 (U a)) a.2.x ∅) =O[⊤] fun a => (a.2.R * a.2.l) ^ (1 - δ) / a.2.R ^ (4 * (k + 1)) := by
  have : BorelSpace (ℂ × ℂ × (Fin (k + 1) → ℂ)) := Prod.borelSpace
  have : BorelSpace ((ℂ × ℂ × (Fin (k + 1) → ℂ)) × (Fin (k + 1) → ℂ)) := Prod.borelSpace
  have : (volume : Measure (ℂ × (Fin (k + 1) → ℂ))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ..
  have : (volume : Measure (ℂ × ℂ × (Fin (k + 1) → ℂ))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ..
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure (ℂ × ℂ × (Fin (k + 1) → ℂ))) (volume : Measure (Fin (k + 1) → ℂ))
  obtain ⟨J, pJ, jac⟩ := exists_jacobian _ (chart_le (k := k) (H := H)).1 volume (.prod volume volume)
  obtain ⟨⟨A, pA, upper⟩, ⟨A', pA', lower⟩, ⟨ρ, ball⟩, ⟨r, supp⟩, b, pb, cb⟩ := And.intro (exists_norm _ (chart_le (k := k) (H := H)).1)
    (And.intro (exists_norm _ (chart_le (k := k) (H := H)).2) (And.intro φ.bounded (And.intro supp ((Filter.eventually_ge_atTop 0).and (bd_le (k := k) (H := H) bd_cols)).exists)))
  replace ball (a : Datum k H) z (ne : φ (chart a z) ≠ 0) : ‖z‖ ≤ A' * |ρ| := by simpa using (lower a _).trans (mul_le_mul_of_nonneg_left ((ball _ ne).trans (le_abs_self _)) pA')
  obtain ⟨C, mean⟩ := g (κ := (κ × Datum k H) × closedBall (0 : ℂ × ℂ × (Fin (k + 1) → ℂ)) (A' * |ρ|)) (φ := fun i w => φ (chart i.1.2 (i.2, w))) (R := (H * ·.1.2.R))
    (l := (·.1.2.l)) (isCoef_view o h (·.1) (·.1.2) fun i => (beta i.1.2.x ⬝ᵥ cols i.1.2 ·.succ) + (H * i.1.2.R) • i.2.1.2.2)
    ⟨⟨_, fun i w ne => (norm_snd_le _).trans (ball _ _ ne)⟩, by
      convert (Thom.Bdd.const (ι := (κ × Datum k H) × closedBall (0 : ℂ × ℂ × (Fin (k + 1) → ℂ)) (A' * |ρ|)) isOpen_univ fun _ _ => φ.smooth.contDiffAt).move
        (Φ := fun z : (Flat (k + 2) × ((Fin (k + 1) → ℂ) →L[ℝ] Flat (k + 2))) × _ => z.1.1 + z.1.2 z.2) isOpen_univ isOpen_univ (fun _ _ => by fun_prop) (Set.mapsTo_univ _ _)
        ((isCompact_closedBall 0 (A * (A' * |ρ|))).prod (isCompact_closedBall 0 A)) (Set.subset_univ _)
        (t := fun i => (chart i.1.2 (i.2, 0), (((chart i.1.2).1 ∘ₗ .inr ..).restrictScalars ℝ).toContinuousLinearMap)) fun i =>
          ⟨mem_closedBall_zero_iff.2 ((upper ..).trans (by gcongr; simpa using mem_closedBall_zero_iff.1 i.2.2)),
            mem_closedBall_zero_iff.2 (ContinuousLinearMap.opNorm_le_bound _ pA fun w => by simpa using upper i.1.2 (0, w))⟩ using 4
      simp [← map_add]⟩ fun i => ⟨i.1.2.one, i.1.2.near⟩
  obtain ⟨s, es⟩ : ∃ s, s = (k + 2) * (H * (|r| * (1 + H)) * b) := ⟨_, rfl⟩
  obtain ⟨v, ev⟩ : ∃ v, v = volume.real (closedBall (0 : ℂ) (A' * |ρ|)) := ⟨_, rfl⟩
  refine isBigO_top.2 ⟨J * (C * H ^ (1 - δ) * (s / H ^ 2) ^ (2 * (k + 1)) * (v ^ 2 * volume.real (Metric.ball (0 : Fin (k + 1) → ℂ) 1))), fun a => ?_⟩
  obtain ⟨one, lp, -, ly⟩ := one_le_len a.2
  have := a.2.R_pos; have := a.2.one; have ps : 0 ≤ s := by rw [es]; positivity
  have cont := (contDiff_along (B a.2 (U a)) a.2.R a.2.nat.mem).continuous
  rw [mollify_apply _ _ _ a.2.nat.mem, ← ContinuousLinearMap.proj_apply (R := ℂ) ∅ (∫ _, _), ← ContinuousLinearMap.integral_comp_comm _ (φ.integrable cont)]
  grw [jac a.2, integral_prod, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 0 (A' * |ρ|) ×ˢ closedBall 0 (A' * |ρ|) ×ˢ
    closedBall (fun j => -(beta a.2.x ⬝ᵥ cols a.2 j.succ) / (H * a.2.R : ℝ)) (s / (H * a.2.R))),
    norm_setIntegral_le_of_norm_le_const (C := C * ((H * a.2.R * a.2.l) ^ (1 - δ) / (H * a.2.R) ^ (2 * (k + 1))))]
  · rw [Measure.volume_eq_prod, measureReal_prod_prod, Measure.volume_eq_prod, measureReal_prod_prod, ← ev, Measure.addHaar_real_closedBall _ _ (by positivity),
      finrank_real_of_complex, Module.finrank_fin_fun, Real.norm_of_nonneg (by positivity), mul_assoc H, Real.mul_rpow (x := H) (by positivity) (by positivity)]
    apply le_of_eq; simp only [div_pow, mul_pow]; field_simp; ring
  · exact ((isCompact_closedBall ..).prod ((isCompact_closedBall ..).prod (isCompact_closedBall ..))).measure_lt_top
  · intro z _
    by_cases m : z ∈ closedBall 0 (A' * |ρ|)
    · refine le_of_eq_of_le ?_ (mean (a, ⟨z, m⟩))
      simp only [shift_chart, Tempered.mean, ← show ∀ t U, view a.2 t (B a.2 U) = D _ from tie a.2]; rfl
    · refine le_trans (by
        simp [fun w => not_not.1 fun ne => m (mem_closedBall_zero_iff.2 ((norm_fst_le _).trans (ball a.2 (z, w) ne)))]) (mean (a, ⟨0, mem_closedBall_self (by positivity)⟩))
  · refine fun z no => integral_eq_zero_of_ae (.of_forall fun w => by_contra fun ne => no ?_)
    have l := (norm_fst_le _).trans (ball a.2 (z, w) (left_ne_zero_of_mul ne))
    refine ⟨mem_closedBall_zero_iff.2 ((norm_fst_le _).trans l), mem_closedBall_zero_iff.2 ((norm_fst_le _).trans ((norm_snd_le _).trans l)),
      (dist_pi_le_iff (by positivity)).2 fun j => ?_⟩
    rw [le_div_iff₀ (by positivity), dist_eq_norm]
    nth_rw 2 [← Complex.norm_of_nonneg (r := H * a.2.R) (by positivity)]
    rw [← norm_mul, sub_mul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (by positivity)), sub_neg_eq_add, add_comm, mul_comm, es]
    replace ne := right_ne_zero_of_mul ne
    rw [shift_chart] at ne; exact spot_le a.2 (supp a) ne (cb · · a.2) j
  exact Continuous.integrable_of_hasCompactSupport (((continuous_apply ∅).comp (φ.smooth.continuous.smul cont)).comp (chart a.2).toContinuousLinearEquiv.continuous)
    (φ.compact.comp_homeomorph (chart a.2).toContinuousLinearEquiv.toHomeomorph).mul_right

end FormsAsCovers.Summit.Tempered.Leaf
