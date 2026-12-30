import Gln.ZilberPink.SiegelEffective.ThetaStatements

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.E
open SiegelZilberPink Matrix Complex Filter Topology SiegelEffective.P
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace UpperTriangleIndex sym upperTriangleCoords HS)
variable {g : ℕ} {v : SymmetricCoordinateSpace g} {w w' : ℝ} {f f' : SymmetricCoordinateSpace g → ℂ}

def PointwiseAnalyticBound (v : SymmetricCoordinateSpace g) (w : ℝ) (f : SymmetricCoordinateSpace g → ℂ) : Prop := AnalyticAt ℂ f v ∧ ‖f v‖ ≤ w ∧ ∀ Δ, ‖fderiv ℂ f v Δ‖ ≤ w * nw v Δ

theorem zero_le_nw (v Δ : SymmetricCoordinateSpace g) : 0 ≤ nw v Δ := Finset.sum_nonneg fun _ _ => by positivity

theorem nn_nat (g : ℕ) : 65536 ≤ nn g ∧ 4 ^ g ≤ nn g ∧ 2 * g ≤ nn g ∧ nn g ^ 16 ≤ powerTower 2 (g + 8) := by
  have a : 4 ^ g ≤ nn g := (pow_mul 2 2 g).ge.trans (Nat.pow_le_pow_right two_pos (by nlinarith))
  refine ⟨Nat.pow_le_pow_right (n := 2) (i := 4 ^ 2) two_pos (Nat.pow_le_pow_left (Nat.le_add_left 4 g) 2), a,
    (Nat.lt_two_pow_self.le.trans (pow_mul 2 2 g).le).trans a, (pow_mul 2 _ 16).ge.trans (Nat.pow_le_pow_right two_pos ?_)⟩
  show _ ≤ 2 ^ (g + 8)
  clear a
  induction g with
  | zero => norm_num
  | succ g ih => rw [show g + 1 + 8 = g + 8 + 1 by ring, pow_succ 2]; nlinarith [g.zero_le, sq_nonneg g]

theorem nn_real (g : ℕ) : (65536 : ℝ) ≤ nn g ∧ (2 * g : ℝ) ≤ nn g :=
  ⟨by exact_mod_cast (nn_nat g).1, by exact_mod_cast (nn_nat g).2.2.1⟩

theorem y_pos (hv : v ∈ SiegelReducedSet g) (i : Fin g) : 0 < yy v i i :=
  pos_of_mul_pos_left ((one_pos.trans (hv.1 i)).trans_eq (mul_comm _ _)) (Nat.cast_nonneg _)

theorem sym_eq (i j : Fin g) : ∃ p : UpperTriangleIndex g, (∀ u : SymmetricCoordinateSpace g, sym u i j = u p ∧ sym u j i = u p) ∧
    ∀ y : Fin g → ℝ, min (y p.1.1) (y p.1.2) = min (y i) (y j) := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact ⟨⟨(i, j), h.le⟩, fun u => ⟨dif_pos h.le, dif_neg h.not_ge⟩, fun _ => rfl⟩
  · exact ⟨⟨(i, i), le_rfl⟩, fun u => ⟨dif_pos le_rfl, dif_pos le_rfl⟩, fun _ => rfl⟩
  · exact ⟨⟨(j, i), h.le⟩, fun u => ⟨dif_neg h.not_ge, dif_pos h.le⟩, fun _ => min_comm _ _⟩

theorem sym_comm (u : SymmetricCoordinateSpace g) (i j : Fin g) : sym u i j = sym u j i :=
  (sym_eq i j).elim fun _ h => (h.1 u).1.trans (h.1 u).2.symm

theorem sym_le (hv : v ∈ SiegelReducedSet g) (Δ : SymmetricCoordinateSpace g) (i j : Fin g) : ‖sym Δ i j‖ ≤ min (yy v i i) (yy v j j) ^ 2 * nw v Δ := by
  obtain ⟨p, h, h'⟩ := sym_eq i j
  rw [(h Δ).1, ← h' fun i => yy v i i, ← div_le_iff₀' (pow_pos (lt_min (y_pos hv _) (y_pos hv _)) 2)]
  exact Finset.single_le_sum (f := fun p : UpperTriangleIndex g => ‖Δ p‖ / min (yy v p.1.1 p.1.1) (yy v p.1.2 p.1.2) ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ p)

namespace PointwiseAnalyticBound
theorem nonneg (h : PointwiseAnalyticBound v w f) : 0 ≤ w := (norm_nonneg _).trans h.2.1
theorem const (z : ℂ) : PointwiseAnalyticBound v ‖z‖ fun _ => z :=
  ⟨analyticAt_const, le_rfl, fun Δ => by simpa using mul_nonneg (norm_nonneg z) (zero_le_nw v Δ)⟩
theorem mono (h : PointwiseAnalyticBound v w f) (e : w ≤ w') : PointwiseAnalyticBound v w' f :=
  ⟨h.1, h.2.1.trans e, fun Δ => (h.2.2 Δ).trans (mul_le_mul_of_nonneg_right e (zero_le_nw v Δ))⟩
theorem congr (h : PointwiseAnalyticBound v w f) (e : f =ᶠ[𝓝 v] f') : PointwiseAnalyticBound v w f' :=
  ⟨h.1.congr e, e.eq_of_nhds ▸ h.2.1, e.fderiv_eq (𝕜 := ℂ) ▸ h.2.2⟩
theorem add (h : PointwiseAnalyticBound v w f) (h' : PointwiseAnalyticBound v w' f') : PointwiseAnalyticBound v (w + w') fun u => f u + f' u :=
  ⟨h.1.add h'.1, norm_add_le_of_le h.2.1 h'.2.1, fun Δ => by
    rw [fderiv_fun_add h.1.differentiableAt h'.1.differentiableAt, add_mul]
    exact norm_add_le_of_le (h.2.2 Δ) (h'.2.2 Δ)⟩
theorem mul (h : PointwiseAnalyticBound v w f) (h' : PointwiseAnalyticBound v w' f') : PointwiseAnalyticBound v (2 * (w * w')) fun u => f u * f' u :=
  ⟨h.1.mul h'.1, (norm_mul_le_of_le h.2.1 h'.2.1).trans (by linarith [mul_nonneg h.nonneg h'.nonneg]), fun Δ => by
    rw [fderiv_fun_mul h.1.differentiableAt h'.1.differentiableAt]
    exact (norm_add_le_of_le (norm_mul_le_of_le h.2.1 (h'.2.2 Δ)) (norm_mul_le_of_le h'.2.1 (h.2.2 Δ))).trans_eq (by ring)⟩
theorem comp (h : PointwiseAnalyticBound v w f) {φ : ℂ → ℂ} {d : ℂ} (a : AnalyticAt ℂ φ (f v)) (hd : HasDerivAt φ d (f v)) (b : ‖φ (f v)‖ ≤ w')
    (c : ‖d‖ * w ≤ w') : PointwiseAnalyticBound v w' fun u => φ (f u) :=
  ⟨a.comp h.1, b, fun Δ => by
    rw [HasFDerivAt.fderiv (f := fun u => φ (f u)) (hd.comp_hasFDerivAt v h.1.differentiableAt.hasFDerivAt)]
    exact (norm_mul_le_of_le le_rfl (h.2.2 Δ)).trans ((mul_assoc _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right c (zero_le_nw v Δ)))⟩
theorem const_mul₂ (h : PointwiseAnalyticBound v w f) (z : ℂ) : PointwiseAnalyticBound v (‖z‖ * w) fun u => z * f u :=
  h.comp (φ := fun t => z * t) (by fun_prop) (hasDerivAt_const_mul z) (norm_mul_le_of_le le_rfl h.2.1) le_rfl
theorem sub (h : PointwiseAnalyticBound v w f) (h' : PointwiseAnalyticBound v w' f') : PointwiseAnalyticBound v (w + w') fun u => f u - f' u := by
  simpa [sub_eq_add_neg] using h.add (h'.const_mul₂ (-1))
theorem sum {ι : Type} (s : Finset ι) {F : ι → SymmetricCoordinateSpace g → ℂ} (h : ∀ i, PointwiseAnalyticBound v w (F i)) :
    PointwiseAnalyticBound v (s.card * w) fun u => ∑ i ∈ s, F i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (v := v) 0
  | insert a s ha ih => simpa [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, add_mul, add_comm] using (h a).add ih
theorem half (h : PointwiseAnalyticBound v w f) (e : w ≤ 1 / 2) : 1 + f v ≠ 0 ∧ ‖(1 + f v)⁻¹‖ ≤ 2 := by
  have : 1 / 2 ≤ ‖1 + f v‖ := by
    have := norm_sub_le (1 + f v) (f v)
    rw [add_sub_cancel_right, norm_one] at this
    linarith [h.2.1]
  exact ⟨norm_pos_iff.1 (by linarith), by rw [norm_inv]; exact inv_le_of_inv_le₀ two_pos (by linarith)⟩
theorem inv (h : PointwiseAnalyticBound v w f) (e : w ≤ 1 / 2) : PointwiseAnalyticBound v 2 fun u => (1 + f u)⁻¹ :=
  h.comp (φ := fun t => (1 + t)⁻¹) ((analyticAt_const.add analyticAt_id).inv (h.half e).1)
    ((hasDerivAt_inv (h.half e).1).comp_const_add 1 _) (h.half e).2 (by
      rw [norm_neg, ← inv_pow, norm_pow]
      nlinarith [(h.half e).2, pow_le_pow_left₀ (norm_nonneg _) (h.half e).2 2, h.nonneg])
theorem log (h : PointwiseAnalyticBound v w f) (e : w ≤ 1 / 2) : PointwiseAnalyticBound v (2 * w) fun u => log (1 + f u) :=
  have s := mem_slitPlane_of_norm_lt_one (z := f v) (by linarith [h.2.1])
  h.comp (φ := fun t => Complex.log (1 + t)) ((analyticAt_const.add analyticAt_id).clog s)
    ((hasDerivAt_log s).comp_const_add 1 _) ((norm_log_one_add_half_le_self (h.2.1.trans e)).trans
      (by linarith [h.2.1, h.nonneg])) (mul_le_mul_of_nonneg_right (h.half e).2 h.nonneg)
end PointwiseAnalyticBound

theorem pointwiseBound_sym (hv : v ∈ SiegelReducedSet g) (i j : Fin g) : PointwiseAnalyticBound v (3 * nn g ^ 2 * yy v j j ^ 2) fun u => sym u i j := by
  obtain ⟨p, h, -⟩ := sym_eq i j
  have e : (fun u : SymmetricCoordinateSpace g => sym u i j) = ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) p := funext fun u => (h u).1
  have a := hv.1 j
  refine ⟨e ▸ ContinuousLinearMap.analyticAt _ v, (norm_le_abs_re_add_abs_im _).trans ?_, fun Δ => ?_⟩
  · have b := hv.2.1 j i
    have c := hv.2.2.2 p
    rw [yy, sym_comm] at b
    rw [← (h v).1] at c
    nlinarith
  · rw [e, ContinuousLinearMap.fderiv]
    refine ((congrArg norm (h Δ).1).ge.trans (sym_le hv Δ i j)).trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀
      (lt_min (y_pos hv _) (y_pos hv _)).le (min_le_right _ _) 2).trans ?_) (zero_le_nw v Δ))
    exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith [(nn_real g).1])

theorem row_le {D : Pt g} (hD : ∀ i j, ‖D i j‖ ≤ 1 / nn g) {x e : Fin g → ℂ} {t : ℝ} (h : ∀ j, x j = e j - ∑ k, x k * D k j)
    (he : ∀ j, ‖e j‖ ≤ t) (j : Fin g) : ‖x j‖ ≤ 2 * t := by
  have : Nonempty (Fin g) := ⟨j⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun j => ‖x j‖
  have a := (congrArg norm (h m)).le.trans (norm_sub_le_of_le (he m)
    (norm_sum_le_of_le _ fun k _ => norm_mul_le_of_le (hm k) (hD k m)))
  have b : g * (1 / nn g : ℝ) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by linarith [(nn_real g).1])]; linarith [(nn_real g).2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at a
  nlinarith [hm j, norm_nonneg (x m)]

theorem analyticAt_det_of_entries {A : SymmetricCoordinateSpace g → Pt g} (h : ∀ i j, AnalyticAt ℂ (fun u => A u i j) v) : AnalyticAt ℂ (fun u => (A u).det) v := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

theorem det_one_add_ne_zero_and_tp_inv {D : SymmetricCoordinateSpace g → Pt g} (h : ∀ i j, PointwiseAnalyticBound v (1 / nn g) fun u => D u i j) :
    (1 + D v).det ≠ 0 ∧ ∀ i j, PointwiseAnalyticBound v 2 fun u => (1 + D u)⁻¹ i j := by
  have hD := fun i j => (h i j).2.1
  have d0 : (1 + D v).det ≠ 0 := fun e => by
    obtain ⟨x, x0, hx⟩ := exists_vecMul_eq_zero_iff.2 e
    rw [vecMul_add, vecMul_one] at hx
    exact x0 (funext fun j => norm_le_zero_iff.1 ((row_le hD (e := 0) (t := 0)
      (fun j => eq_sub_of_add_eq (congrFun hx j)) (by simp) j).trans_eq (mul_zero 2)))
  have a1 : ∀ i j, AnalyticAt ℂ (fun u => (1 + D u) i j) v := fun i j => analyticAt_const.add (h i j).1
  have a2 : ∀ i j, AnalyticAt ℂ (fun u => (1 + D u)⁻¹ i j) v := fun i j => by
    have e : ∀ A : Pt g, A.det⁻¹ * (A.updateRow j (Pi.single i 1)).det = A⁻¹ i j := fun A => by
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]; rfl
    refine (((analyticAt_det_of_entries a1).inv d0).mul (analyticAt_det_of_entries (A := fun u => (1 + D u).updateRow j (Pi.single i 1)) fun a b => ?_)).congr
      (Eventually.of_forall fun u => e _)
    by_cases h : a = j
    · exact (analyticAt_const (v := (Pi.single i 1 : Fin g → ℂ) b)).congr
        (Eventually.of_forall fun u => (updateRow_apply.trans (if_pos h)).symm)
    · exact (a1 a b).congr (Eventually.of_forall fun u => (updateRow_apply.trans (if_neg h)).symm)
  have e : ∀ i j, (fun u => (1 + D u)⁻¹ i j) =ᶠ[𝓝 v] fun u => (1 : Pt g) i j - ∑ k, (1 + D u)⁻¹ i k * D u k j := fun i j =>
    ((analyticAt_det_of_entries a1).continuousAt.eventually_ne d0).mono fun u hu => by
      have := nonsing_inv_mul _ hu.isUnit
      rw [Matrix.mul_add, Matrix.mul_one] at this
      exact eq_sub_of_add_eq (congrFun (congrFun this i) j)
  have b : ∀ i j, ‖(1 + D v)⁻¹ i j‖ ≤ 2 := fun i j => (row_le hD (t := 1) (fun j => (e i j).eq_of_nhds)
    (fun j => by rw [one_apply]; split_ifs <;> simp) j).trans_eq (mul_one 2)
  refine ⟨d0, fun i j => ⟨a2 i j, b i j, fun Δ => row_le hD (x := fun j => fderiv ℂ (fun u => (1 + D u)⁻¹ i j) v Δ)
    (e := fun j => -∑ k, (1 + D v)⁻¹ i k * fderiv ℂ (fun u => D u k j) v Δ) (fun j => ?_) (fun j => ?_) j⟩⟩
  · rw [(((HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => (a2 i k).differentiableAt.hasFDerivAt.fun_mul
      (h k j).1.differentiableAt.hasFDerivAt).const_sub _).congr_of_eventuallyEq (e i j)).fderiv]
    simp [Finset.sum_add_distrib, mul_comm, sub_eq_add_neg, add_comm]
  · rw [norm_neg]
    refine (norm_sum_le_of_le _ fun k _ => norm_mul_le_of_le (b i k) ((h k j).2.2 Δ)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← mul_assoc, mul_one_div]
    exact mul_le_of_le_one_left (zero_le_nw v Δ) (div_le_one_of_le₀ (by linarith [(nn_real g).2]) (Nat.cast_nonneg _))

theorem tm_of_gaussianMomentCalculus (mom : GaussianMomentCalculus) : TM := fun g _ _ _ _ => ⟨fun z _ _ => PointwiseAnalyticBound.const z, fun i j _ hv => pointwiseBound_sym hv i j,
  fun h => ⟨fun e v hv => PointwiseAnalyticBound.mono (h v hv) (e v hv), fun e v hv => PointwiseAnalyticBound.congr (h v hv)
    (e.eventuallyEq_of_mem ((mom g).2.2.2.2.1.mem_nhds hv)), fun h' => ⟨fun v hv => PointwiseAnalyticBound.add (h v hv) (h' v hv),
      fun v hv => PointwiseAnalyticBound.mul (h v hv) (h' v hv)⟩, fun e => ⟨fun v hv => PointwiseAnalyticBound.inv (h v hv) (e v hv),
        fun v hv => PointwiseAnalyticBound.log (h v hv) (e v hv)⟩⟩,
  fun _ h => ⟨fun v hv => (det_one_add_ne_zero_and_tp_inv fun i j => h i j v hv).1, fun i j v hv => (det_one_add_ne_zero_and_tp_inv fun i j => h i j v hv).2 i j⟩⟩

end SiegelEffective.E
