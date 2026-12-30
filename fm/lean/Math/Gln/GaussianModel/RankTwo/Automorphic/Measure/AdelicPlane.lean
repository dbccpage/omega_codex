import Gln.GaussianModel.RankTwo.Automorphic.Measure.Iwasawa
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Counting
import Gln.GaussianModel.MaassForms.Adelic.Measure.FundamentalDomain

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Automorphic
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped Matrix ENNReal Pointwise
variable {F : Type} [Field F] [NumberField F] {g h : GA F} {c d : Adele F}

attribute [local instance] countable

structure Unimodular (c d : Adele F) : Prop where
  arch : IsCoprime (arch c) (arch d)
  pos (v) : 0 < max ‖ev v c‖ ‖ev v d‖
  one : ∀ᶠ v in .cofinite, max ‖ev v c‖ ‖ev v d‖ = 1

theorem Unimodular.of_isCoprime (h : IsCoprime c d) : Unimodular c d := by
  refine ⟨h.map _, fun v => by simpa using (h.map (ev v)).ne_zero_or_ne_zero, ?_⟩
  obtain ⟨a, b, e⟩ := h
  filter_upwards [eventually_norm_le a, eventually_norm_le b, eventually_norm_le c, eventually_norm_le d] with v p q r s
  have := IsUltrametricDist.norm_add_le_max (ev v (a * c)) (ev v (b * d))
  grw [← map_add, e, map_mul, map_mul, norm_mul, norm_mul, p, q] at this
  exact (max_le r s).antisymm (by simpa using this)

theorem Unimodular.exists_isUnit (h : Unimodular c d) : ∃ x, IsUnit (c + d * x) := by
  have key {K : Type} [Field K] {c d : K} (h : IsCoprime c d) : ∃ x u, (c + d * x) * u = 1 :=
    h.ne_zero_or_ne_zero.elim (fun n => ⟨0, c⁻¹, by simp [n]⟩) fun n => ⟨(1 - c) / d, 1, by field⟩
  choose r r' a using fun w => key (h.arch.map ((Pi.evalRingHom _ w).comp (RingHom.fst ..)))
  choose s s' b using fun w => key (h.arch.map ((Pi.evalRingHom _ w).comp (RingHom.snd ..)))
  have (v : Place F) : ∃ x, ‖x‖ ≤ 1 ∧ ‖ev v c + ev v d * x‖ = max ‖ev v c‖ ‖ev v d‖ := (le_or_gt ‖ev v d‖ ‖ev v c‖).elim (fun l => ⟨0, by simp [l]⟩)
    fun l => ⟨1, by simp [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm l.ne]⟩
  choose x l e using this
  refine ⟨mkAdele (r, s) x (.of_forall l), .of_mul_eq_one (mkAdele (r', s') (fun v => (ev v c + ev v d * x v)⁻¹)
    (h.one.mono fun v o => by simp [e, o])) (Adele.ext ?_ fun v => ?_)⟩
  · simp only [map_mul, map_add, arch_mkAdele, map_one]; exact Prod.ext (funext a) (funext b)
  · simp [norm_pos_iff.1 (e v ▸ h.pos v)]

theorem exists_elementary (h : g.det = 1) : ∃ a b c d, g = upperRightHom a * lowerGL b * upperRightHom c * lowerGL d := by
  obtain ⟨x, u⟩ := (Unimodular.of_isCoprime (isCoprime_row g)).exists_isUnit
  obtain ⟨u, e⟩ := u.exists_right_inv
  have d := coe_det_two g
  rw [h, Units.val_one] at d
  refine ⟨(g.1 0 0 + g.1 0 1 * x - 1) * u, g.1 1 0 + g.1 1 1 * x, (g.1 1 1 - 1) * u, -x, Units.ext (Matrix.ext fun i j => ?_)⟩
  fin_cases i <;> fin_cases j <;> simp <;> grobner

theorem measurePreserving_vecMul (h : g.det = 1) : MeasurePreserving fun y : Fin 2 → Adele F => y ᵥ* g.1 := by
  have e := volume_preserving_finTwoArrow (Adele F)
  have s (t : Adele F) : MeasurePreserving fun z : Adele F × Adele F => (z.1, z.1 * t + z.2) :=
    (MeasurePreserving.id _).skew_product (g := fun x y => x * t + y) (by fun_prop) (.of_forall fun _ => map_add_left_eq_self _ _)
  have w : MeasurePreserving (Prod.swap : Adele F × Adele F → _) := Measure.measurePreserving_swap
  have u (t : Adele F) : MeasurePreserving (· ᵥ* (upperRightHom t).1) := by
    convert e.symm.comp ((s t).comp e); funext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail]
  have l (t : Adele F) : MeasurePreserving (· ᵥ* (lowerGL t).1) := by
    convert e.symm.comp (w.comp ((s t).comp (w.comp e))); funext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail]; ring
  obtain ⟨a, b, c, d, rfl⟩ := exists_elementary h
  simpa only [Function.comp_def, Matrix.vecMul_vecMul, Units.val_mul] using (l d).comp ((u c).comp ((l b).comp (u a)))

theorem preserving_idele_mul (a : Idele F) : MeasurePreserving (a.1 * ·) volume (ENNReal.ofReal (inorm a)⁻¹ • volume) :=
  ⟨by fun_prop, Measure.ext fun s m => by
    rw [Measure.map_apply (by fun_prop) m, ← map_inv]; exact (congrArg _ (Set.preimage_smul a s)).trans (volume_smul ..)⟩

theorem preserving_vecMul (g : GA F) : MeasurePreserving (fun y : Fin 2 → Adele F => y ᵥ* g.1) volume (ENNReal.ofReal (inorm g.det)⁻¹ • volume) := by
  have e := volume_preserving_finTwoArrow (Adele F)
  have p := (preserving_idele_mul g.det).prod (.id (volume : Measure (Adele F)))
  rw [Measure.prod_smul_left] at p
  have : MeasurePreserving (· ᵥ* (diagonalGL g.det 1).1) volume (ENNReal.ofReal (inorm g.det)⁻¹ • volume) := by
    convert (e.symm.smul_measure _).comp (p.comp e); funext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail, mul_comm]
  simpa only [Function.comp_def, Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel_left] using
    ((measurePreserving_vecMul (g := (diagonalGL g.det 1)⁻¹ * g) (by simp)).smul_measure _).comp this

theorem map_vecMul (g : GA F) : volume.map (fun y : Fin 2 → Adele F => y ᵥ* g.1) = ENNReal.ofReal (inorm g.det)⁻¹ • volume :=
  (preserving_vecMul g).map_eq

theorem row_upper_mul (x : Adele F) (g : GA F) : (upperRightHom x * g).1 1 = g.1 1 := by ext1; simp [Matrix.mul_apply]
theorem top_upper_mul (x : Adele F) (g : GA F) (j) : (upperRightHom x * g).1 0 j = g.1 0 j + x * g.1 1 j := by simp [Matrix.mul_apply]
theorem row_mul (g h : GA F) : (g * h).1 1 = g.1 1 ᵥ* h.1 := rfl
theorem row_diagonal_mul (a d : Idele F) (g : GA F) : (diagonalGL a d * g).1 1 = d.1 • g.1 1 := by ext1; simp [Matrix.mul_apply]

@[fun_prop] theorem continuous_row_adelicGL (i) : Continuous fun g : GA F => g.1 i := continuous_pi (Units.continuous_val.matrix_elem i)

theorem eq_upper_mul {R : Type} [CommRing R] {g h : GL (Fin 2) R} (d : g.det = h.det) (r : g.1 1 = h.1 1) :
    g = upperRightHom ((g * h⁻¹).1 0 1) * h := by
  have a : (g * h⁻¹).1 1 = (1 : GL (Fin 2) R).1 1 := by rw [← mul_inv_cancel h]; ext1; simp only [Units.val_mul, Matrix.mul_apply, r]
  have b := coe_det_two (g * h⁻¹)
  rw [map_mul, d, ← map_mul, mul_inv_cancel] at b
  rw [← mul_inv_eq_iff_eq_mul]
  generalize g * h⁻¹ = k at *
  ext i j; fin_cases i <;> fin_cases j <;> simp_all

theorem exists_upper_mul (d : g.det = h.det) (r : g.1 1 = h.1 1) : ∃ x, g = upperRightHom x * h := ⟨_, eq_upper_mul d r⟩

private def Orthogonal (a y : Fin 2 → Adele F) : Prop := arch (a 0) * star (arch (y 0)) + arch (a 1) * star (arch (y 1)) = 0 ∧
  ∀ v, (‖ev v (y 0)‖ ≤ ‖ev v (y 1)‖ → ev v (a 1) = 0) ∧ (¬‖ev v (y 0)‖ ≤ ‖ev v (y 1)‖ → ev v (a 0) = 0)

private theorem exists_orthogonal (g : GA F) : ∃ z, ∀ x, Orthogonal ((upperRightHom x * g).1 0) (g.1 1) ↔ x = z := by
  have u := Unimodular.of_isCoprime (isCoprime_row g)
  obtain ⟨r, -, e⟩ := exists_inv_length u.arch
  let j (v) : Fin 2 := if ‖ev v (g.1 1 0)‖ ≤ ‖ev v (g.1 1 1)‖ then 1 else 0
  have n (v) : ‖ev v (g.1 1 (j v))‖ = max ‖ev v (g.1 1 0)‖ ‖ev v (g.1 1 1)‖ := by simp only [j, max_def]; split <;> rfl
  refine ⟨mkAdele (-r ^ 2 * (arch (g.1 0 0) * star (arch (g.1 1 0)) + arch (g.1 0 1) * star (arch (g.1 1 1))))
    (fun v => -ev v (g.1 0 (j v)) / ev v (g.1 1 (j v))) ?_, fun x => .trans (and_congr ?_ (forall_congr' fun v => ?_))
      ⟨fun h => Adele.ext h.1 h.2, fun h => ⟨congrArg _ h, fun _ => congrArg _ h⟩⟩⟩
  · filter_upwards [u.one, Filter.eventually_all.2 fun j => eventually_norm_le (g.1 0 j)] with v a b
    simp [n, a, b]
  · simp only [top_upper_mul, map_add, map_mul, arch_mkAdele]; constructor <;> intro h <;> grobner
  · rw [ev_mkAdele, eq_div_iff (norm_pos_iff.1 (n v ▸ u.pos v)), eq_neg_iff_add_eq_zero, add_comm]
    simp only [top_upper_mul, j]; split <;> simp [*, -not_le]

private theorem exists_section : ∃ s : (Fin 2 → Adele F) → GA F, Measurable s ∧ (∀ y, (s y).det = 1) ∧ ∀ g : GA F, (s (g.1 1)).1 1 = g.1 1 := by
  let T := {g : GA F | g.det = 1 ∧ Orthogonal (g.1 0) (g.1 1)}
  have c (i j) : Continuous fun g : GA F => g.1 i j := Units.continuous_val.matrix_elem i j
  have z {X : Type} [TopologicalSpace X] [T2Space X] {f : GA F → X} (c : Continuous f) {x} : Measurable fun g => f g = x :=
    (isClosed_eq c continuous_const).measurableSet.mem
  have l (v) : Measurable fun g : GA F => ‖ev v (g.1 1 0)‖ ≤ ‖ev v (g.1 1 1)‖ := 
    (isClosed_le ((continuous_ev v).comp (c 1 0)).norm ((continuous_ev v).comp (c 1 1)).norm).measurableSet.mem
  have m : MeasurableSet T := ((z Matrix.GeneralLinearGroup.continuous_det).and ((z (by fun_prop)).and
    (.forall fun v => ((l v).imp (z (by fun_prop))).and ((l v).not.imp (z (by fun_prop)))))).setOf
  have : PolishSpace (GA F) := Maass.Adelic.AdelicHaarMeasure.polish
  have e := (continuous_row_adelicGL 1).continuousOn.measurableEmbedding m fun g p h q r => by
    obtain ⟨x, rfl⟩ := exists_upper_mul (p.1.trans q.1.symm) r
    obtain ⟨z, k⟩ := exists_orthogonal h
    rw [(k x).1 (row_upper_mul x h ▸ p.2), ← (k 0).1 (by rw [AddChar.map_zero_eq_one, one_mul]; exact q.2), AddChar.map_zero_eq_one, one_mul]
  obtain ⟨s, m, k⟩ := e.exists_measurable_extend (g := fun g : T => (⟨g, g.2.1⟩ : {g : GA F // g.det = 1})) (by fun_prop) fun _ => ⟨1, map_one _⟩
  refine ⟨fun y => s y, m.subtype_val, fun y => (s y).2, fun g => ?_⟩
  obtain ⟨z, o⟩ := exists_orthogonal (diagonalGL g.det⁻¹ 1 * g)
  have := congr(($k ⟨upperRightHom z * (diagonalGL g.det⁻¹ 1 * g), by rw [map_mul, det_upper]; simp, by rw [row_upper_mul, o]⟩).1.1 1)
  change (s ((upperRightHom z * (diagonalGL g.det⁻¹ 1 * g)).1 1)).1.1 1 = (upperRightHom z * (diagonalGL g.det⁻¹ 1 * g)).1 1 at this
  rwa [row_upper_mul, row_diagonal_mul, Units.val_one, one_smul] at this

def ofRow (y : Fin 2 → Adele F) : GA F := exists_section.choose y

@[fun_prop] theorem measurable_ofRow : Measurable (ofRow (F := F)) := exists_section.choose_spec.1
@[simp] theorem det_ofRow (y : Fin 2 → Adele F) : (ofRow y).det = 1 := exists_section.choose_spec.2.1 y
theorem row_ofRow (g : GA F) : (ofRow (g.1 1)).1 1 = g.1 1 := exists_section.choose_spec.2.2 g

theorem ae_component_ne {K : Type} [Field K] [TopologicalSpace K] [T2Space K] (f : Adele F →+* K) (c : Continuous f) : ∀ᵐ z, f z ≠ 0 := by
  have l : volume {z | f z = 0} ≤ 1 := not_lt.1 fun l => by
    obtain ⟨a, x, p : _ = _, y, q : _ = _, e⟩ := exists_algebraMap_mem (isClosed_eq c continuous_const).measurableSet l
    exact ((diag a).isUnit.map f).ne_zero (by rw [diag_val, ← e]; simp [p, q])
  have e := congrArg ENNReal.toReal (volume_smul (realIdele F 1) {z | f z = 0})
  rw [show realIdele F 1 • {z | f z = 0} = {z | f z = 0} by ext; simp [mem_smul, ((realIdele F 1)⁻¹.isUnit.map f).ne_zero, -map_units_inv],
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inorm_pos _).le] at e
  have := (eq_zero_of_mul_eq_self_left (by simp) e.symm)
  simpa [ae_iff, ENNReal.toReal_eq_zero_iff, (l.trans_lt ENNReal.one_lt_top).ne] using this

theorem ae_isUnit_arch : ∀ᵐ z : Adele F, IsUnit (arch z) := by
  simp only [Prod.isUnit_iff, Pi.isUnit_iff, isUnit_iff_ne_zero, Filter.eventually_and, ae_all_iff]
  exact ⟨fun w => ae_component_ne (((Pi.evalRingHom _ w).comp (RingHom.fst ..)).comp arch) ((continuous_apply w).comp continuous_arch.fst),
    fun w => ae_component_ne (((Pi.evalRingHom _ w).comp (RingHom.snd ..)).comp arch) ((continuous_apply w).comp continuous_arch.snd)⟩

open Classical in
theorem ae_unimodular : ∀ᵐ y : Fin 2 → Adele F, Unimodular (y 0) (y 1) := by
  have q := Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 => (volume : Measure (Adele F))) 0
  have b (a : Fˣ) (r : ℕ) := ae_finite_setOfPred_mem (μ := volume) (s := fun v : Place F => Set.pi .univ fun _ : Fin 2 => primeIdele v • (diag a)⁻¹ • cube F r) <| by
    simp only [volume_pi_pi, volume_smul (primeIdele _), Finset.prod_const, mul_pow, ENNReal.tsum_mul_right, ← ENNReal.ofReal_pow (inorm_pos _).le]
    refine ENNReal.mul_ne_top (Summable.tsum_ofReal_ne_top ?_) (ENNReal.pow_ne_top (isCompact_cube.smul _).measure_ne_top)
    simpa [Function.comp_def] using (summable_ideals F one_lt_two).comp_injective IsDedekindDomain.HeightOneSpectrum.asIdeal_injective
  have : Countable Fˣ := Units.val_injective.countable
  filter_upwards [q.ae ae_isUnit_arch, ae_all_iff.2 fun v => q.ae (ae_component_ne (ev v) (continuous_ev v)), ae_all_iff.2 fun a => ae_all_iff.2 (b a)]
    with y u n f
  obtain ⟨N, o, l⟩ := exists_nat_mul_le y top_ne_bot
  obtain ⟨r, m⟩ := exists_nat_ge ‖fun i => arch ((N : Adele F) * y i)‖
  refine ⟨⟨u.unit⁻¹.1, 0, by rw [zero_mul, add_zero]; exact u.val_inv_mul⟩, fun v => lt_max_of_lt_left (norm_pos_iff.2 (n v)), ?_⟩
  filter_upwards [(f (.mk0 N (by simpa)) r).compl_mem_cofinite, eventually_norm_le (y 0), eventually_norm_le (y 1)] with v k a b
  refine (max_le a b).eq_of_not_lt fun s => k fun i _ => ?_
  simp only [mem_smul, inv_inv, diag_val, Units.val_mk0, map_natCast]
  refine ⟨le_trans ?_ ((norm_le_pi_norm _ i).trans m), fun w => ?_⟩
  · simp [(arch_eq_one_iff (x := (primeIdele v)⁻¹)).2 (by simp)]
  · obtain rfl | e := eq_or_ne w v
    · have : ‖ev w (y i)‖ < 1 := (Fin.forall_fin_two (p := fun i => ‖ev w (y i)‖ < 1)).2 (max_lt_iff.1 s) i
      simp only [map_mul, norm_mul, ev_inv, norm_inv, norm_ev_primeIdele, map_natCast]
      grw [norm_nat_le, norm_lt_one_iff.1 this, one_mul, inv_mul_le_one]
    · simpa [ev_primeIdele_ne e] using l i w

theorem ae_row_ofRow : ∀ᵐ y : Fin 2 → Adele F, (ofRow y).1 1 = y := by
  filter_upwards [ae_unimodular] with y h
  obtain ⟨x, u⟩ := h.exists_isUnit
  obtain ⟨g, e⟩ := (Matrix.isUnit_iff_isUnit_det (.of ![![x, -1], y])).2 (by convert u using 1; simp [Matrix.det_fin_two]; ring)
  exact (show g.1 1 = y by rw [e]; rfl) ▸ row_ofRow g

end Automorphic
