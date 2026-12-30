import Gln.GaussianModel.RankTwo.Lattices.SpaceOfLattices

noncomputable section
namespace RankTwoForms.Lattices
open Matrix Function MeasureTheory Set Metric
open scoped MatrixGroups ENNReal
variable {g : G} {c y : Plane} {R : ℝ} {N : Ideal FldInt} {u v : Fin 2 → FldInt}

theorem inv_altitude_le (n : u ≠ 0) (h : ∀ v, markAt (vec g u) v ≤ R) : 1 ≤ size fricke * altitude g * R := by
  obtain ⟨b, γ, -, l, rfl⟩ := exists_even_basis g
  rw [vec_mul_ofSL] at h
  obtain ⟨i, n⟩ := ne_iff.1 (mt (eq_zero_of_mulVec_eq_zero (M := γ.1) (by simp)) n)
  refine ((one_le_norm_toAdele n).trans_eq (norm_toAdele _)).trans (ArchOf.norm_le_iff.2 fun v => ?_)
  rw [← size_inv b] at l
  simpa only [vec, inv_mulVec] using! (le_markAt _ i v).trans ((markAt_mulVec_le b⁻¹ _ v).trans (mul_le_mul l (h v) (markAt_nonneg ..) ((size_pos _).le.trans l)))

open Reduction in
theorem card_grid_le : ∃ C > 0, ∀ g c, ∀ R ≥ (1 : ℝ), (grid g c R).ncard ≤ C * (R ^ (2 * fldDeg) + (R * altitude g) ^ fldDeg) := by
  obtain ⟨C, p, h⟩ := exists_pair
  obtain ⟨D, d, count⟩ := Adele.card_ball_le
  have f := two_le_size fricke
  refine ⟨D ^ 2 * (4 * C * size fricke) ^ fldDeg * 2 ^ (fldDeg - 1), by positivity, fun g c R o => ?_⟩
  obtain ⟨b, a, n, ρ, ⟨r, l⟩, h⟩ := h g
  have near {a r T x} (h : ∀ v, markAt (vec g a) v ≤ r) (o : 1 ≤ T) (l : 2 * R * r ≤ T) (m : x ∈ grid g c R) :
      wedge x a ∈ toAdele ⁻¹' closedBall (wedge c (vec g a)) T := mem_closedBall_iff_norm.2 <| (Adele.norm_le_iff o).2 fun v => by
    have p := markAt_le_iff.1 (h v)
    have q := markAt_le_iff.1 ((markAt_le _ v).trans (mem_closedBall_iff_norm.1 m))
    rw [← wedge_vec g, show wedge (vec g x) (vec g a) - wedge c (vec g a) = wedge (vec g x - c) (vec g a) by simp [wedge]; ring]
    exact (norm_sub_le_of_le (norm_mul_le_of_le (q 0) (p 1)) (norm_mul_le_of_le (p 0) (q 1))).trans (by linarith)
  have x : 1 ≤ 2 * R * ρ + 1 := by nlinarith
  have y : 1 ≤ 2 * R * (C / ρ) := by nlinarith [(one_le_div r).2 l]
  have z : 0 < altitude g := size_pos _
  have prod : (2 * R * ρ + 1) * (2 * R * (C / ρ)) ≤ 4 * C * size fricke * (R ^ 2 + R * altitude g) := by
    have := inv_altitude_le (u := a) (fun e => n (by simp [e, wedge])) fun v => (h v).1
    field_simp; nlinarith [mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ R * ρ)]
  have := ncard_le_ncard_of_injOn (s := grid g c R) (fun x => (wedge x a, wedge x b))
    (fun _ m => mk_mem_prod (near (fun v => (h v).1) x (by simp) m) (near (fun v => (h v).2) y le_rfl m))
    (fun x _ y _ e => funext (Fin.forall_fin_two.2 (by
      simp only [wedge, Prod.mk.injEq] at e
      constructor <;> refine mul_left_cancel₀ n ?_ <;> unfold wedge
      · linear_combination b 0 * e.1 - a 0 * e.2
      · linear_combination b 1 * e.1 - a 1 * e.2))) ((Adele.finite_ball ..).prod (Adele.finite_ball ..))
  grw [this, ncard_prod, Nat.cast_mul, count _ _ x, count _ _ y, mul_mul_mul_comm, ← mul_pow, prod, mul_pow, add_pow_le (by positivity) (by positivity), pow_mul]
  exact le_of_eq (by ring)

def residue (N : Ideal FldInt) (u : Fin 2 → FldInt) : Set (Fin 2 → FldInt) := {v | ∀ i, v i - u i ∈ N}
def primitive : Set (Fin 2 → FldInt) := {v | IsCoprime (auxMu * v 0) (v 1)}

def markBall (c : Plane) (R : ℝ) : Set Plane := {y | Unimodular y ∧ ∀ v, markAt (y - c) v ≤ R}
theorem mem_markBall (o : 1 ≤ R) : y ∈ markBall c R ↔ Unimodular y ∧ y ∈ closedBall c R := and_congr_right' <| by
  simp only [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonempty, Adele.norm_le_iff o, Reduction.markAt_le_iff]; exact forall_comm
@[measurability] theorem measurableSet_markBall : MeasurableSet (markBall c R) := isOpen_unimodular.measurableSet.inter <|
  measurableSet_setOfPred.2 (.forall fun v => .le' ((continuous_markAt v).comp (continuous_sub_right c)).measurable measurable_const)
def ballVol : ℝ := volume.real (markBall 0 1)
theorem ae_markAt_pos : ∀ᵐ y : Plane, ∀ v, 0 < markAt y v := by
  have n v : ∀ᵐ y : Plane, (y 0).1 v ≠ 0 := (Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 => (volume : Measure Adele)) 0).ae <|
    Measure.quasiMeasurePreserving_fst.ae <| measure_eq_zero_iff_ae_notMem.1 <|
      Measure.addHaar_submodule volume (ArchOf.eval v).toLinearMap.ker fun e => by simpa using e.ge (Submodule.mem_top (x := 1))
  exact ae_all_iff.2 fun v => (n v).mono fun y n => (norm_pos_iff.2 n).trans_le (le_markAt ..)
theorem exists_ballVol : ∃ C ≥ 0, ∀ c, ∀ R ≥ 0, volume (markBall c R) = .ofReal (C * R ^ (2 * fldDeg)) := by
  refine (Reduction.volume_arch {x | IsCoprime (x 0) (x 1)}).imp fun C => .imp_right fun h c R r => .trans (measure_congr ?_) (h (Reduction.arch c) R r)
  filter_upwards [ae_markAt_pos] with y n
  exact propext (and_comm.trans (and_congr Reduction.arch_le.symm (unimodular_iff.trans (and_iff_right n))))
theorem ballVol_pos : 0 < ballVol := by
  obtain ⟨C, -, h⟩ := exists_ballVol
  refine ENNReal.toReal_pos ?_ (by simp [h])
  rw [h 0 1 zero_le_one, ← h (mark 1) 1 zero_le_one]
  exact (Measure.measure_pos_of_mem_nhds _ (Filter.mem_of_superset (Filter.inter_mem (isOpen_unimodular.mem_nhds (mark_ne_zero 1))
    (closedBall_mem_nhds _ one_pos)) fun _ => (mem_markBall le_rfl).2)).ne'
theorem volume_markBall (r : 0 ≤ R) : volume (markBall c R) = .ofReal (ballVol * R ^ (2 * fldDeg)) := by
  obtain ⟨C, p, h⟩ := exists_ballVol
  simp [ballVol, Measure.real, h, r, p]

def density (N : Ideal FldInt) : ℝ := ballVol * N.absNorm / (covol (Γm N)).toReal
theorem le_density (N) [NeZero N] : 0 < density N := div_pos (mul_pos ballVol_pos (by simpa [pos_iff_ne_zero, Ideal.absNorm_eq_zero_iff] using NeZero.ne N)) (covol_pos _)

end RankTwoForms.Lattices
