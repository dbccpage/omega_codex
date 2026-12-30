import Gln.GaussianModel.RankTwo.Automorphic.Ideals.WienerIkehara

noncomputable section
namespace Automorphic.Primes
open Filter Topology Finset ComplexConjugate
open Complex (I)
variable {F : Type} [Field F] [NumberField F] {g g' b t : Place F → ℂ} {h : Place F → ℝ} {τ u m ℓ : ℝ} {r q : ℂ} {v : Place F}

def osc (τ : ℝ) (v : Place F) : ℂ := (pnorm v : ℂ) ^ (τ * I)

theorem osc_eq_exp_log_pnorm_mul_I : osc τ v = Complex.exp ((τ * Real.log (pnorm v) : ℝ) * I) := by
  rw [osc, Complex.cpow_def_of_ne_zero (mod_cast (one_lt_pnorm v).ne_bot)]; push_cast; ring_nf

@[simp] theorem norm_osc_eq_one : ‖osc τ v‖ = 1 := by rw [osc_eq_exp_log_pnorm_mul_I, Complex.norm_exp_ofReal_mul_I]

@[simp] theorem oscillation_zero : osc 0 v = 1 := by simp [osc]

theorem oscillation_neg₂ : osc (-τ) v = conj (osc τ v) := by simp [osc_eq_exp_log_pnorm_mul_I, ← Complex.exp_conj, -Complex.natCast_log]

theorem residue_shift (u : ℝ) : Residue g (τ - u) r → Residue (fun v => osc u v * g v) τ r
  | ⟨_, _, a, b⟩ => ⟨_, _, a.comp (((continuous_sub_right (u * I)).tendsto' (τ * I) _ (by simp [sub_mul])).inf (by simp)), fun s l => by
    convert b (s - u * I) (by simpa) using 2
    · dsimp only; rw [osc_eq_exp_log_pnorm_mul_I, ← mul_assoc, mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add]; congr 3; push_cast; ring
    all_goals simp [sub_mul]⟩

theorem residue_finite (e : ∀ᶠ v in degOne F, g v = 0) : Residue g τ 0 := by
  obtain ⟨S, o⟩ := (eventually_outside (eventually_degOne.1 e)).exists
  refine ⟨fun s => ∑ v ∈ S, primeWeight v * Complex.exp (-s * Real.log (pnorm v)) * g v, _, Continuous.continuousWithinAt (by fun_prop), fun s _ => ?_⟩
  rw [zero_div, zero_add]
  exact hasSum_sum_of_ne_finset_zero fun v n => by by_cases P : (pnorm v).Prime <;> simp [primeWeight, P, o v n]

theorem residue_congr (k : Residue g τ r) (e : ∀ᶠ v in degOne F, g v = g' v) (d : r = q := by simp) : Residue g' τ q := by
  simpa [d] using k.add (residue_finite (e.mono fun _ e => sub_eq_zero.2 e.symm))

theorem residue_sum {ι} {g : ι → Place F → ℂ} {r : ι → ℂ} (S : Finset ι) (k : ∀ i, Residue (g i) τ (r i)) :
    Residue (fun v => ∑ i ∈ S, g i v) τ (∑ i ∈ S, r i) := by
  induction S using cons_induction with
  | empty => exact residue_finite (by simp)
  | cons i S _ e => simpa only [sum_cons] using (k i).add e

theorem residue_le (k : Residue g 0 r) (le : ∀ v, (g v).re ≤ h v) (p : ∀ v, 0 ≤ h v) (w : ∀ᶠ P in atTop, primeSum 1 P h ≤ m) : r.re ≤ m := by
  classical
  let N (v : Place F) := ⌊Real.log (pnorm v)⌋₊
  have z : 0 ≤ m := w.exists.elim fun _ => (primeSum_nonneg p).trans
  obtain ⟨B, l, a, b⟩ : Residue (fun v => if primeSum 1 (N v) h ≤ m then g v else 0) 0 r := residue_congr k <| (degOne_le <|
    (tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp (Real.tendsto_log_atTop.comp tendsto_pnorm))).eventually w |>.mono fun _ e => (ite_eq_left e).symm)
  have i := tendsto_id.mono_left (nhdsWithin_le_nhds (s := .Ioi 0) (a := (0 : ℝ)))
  have T := (i.mul (((Complex.continuous_re.tendsto _).comp (a.comp (x := 𝓝[>] 0)
    ((Complex.continuous_ofReal.tendsto' 0 ((0 : ℝ) * I) (by simp)).inf (by simp)))).sub_const m)).const_add r.re
  rw [zero_mul, add_zero] at T
  refine le_of_tendsto T (eventually_nhdsWithin_of_forall fun x (o : 0 < x) => ?_)
  have y : Real.exp (-x) < 1 := by simpa
  have c : (1 - Real.exp (-x))⁻¹ ≤ (x + 1) / x := by
    rw [inv_le_comm₀ (by linarith) (by positivity), Real.exp_neg]; grw [← Real.add_one_le_exp]; field_simp; simp
  suffices e : (r / (x - (0 : ℝ) * I) + B x).re ≤ (1 - Real.exp (-x))⁻¹ * m by
    grw [c] at e; simp at e ⊢; field_simp at e; linarith
  refine hasSum_le_of_sum_le (Complex.hasSum_re (b x o)) fun S => ?_
  rw [← sum_fiberwise_of_maps_to (t := S.image N) fun _ => mem_image_of_mem N]
  refine (sum_le_sum fun n _ => ?_).trans (sum_le_hasSum _ (fun _ _ => by positivity) ((hasSum_geometric_of_lt_one (Real.exp_nonneg _) y).mul_right m))
  by_cases e : primeSum 1 n h ≤ m; swap
  · rw [sum_eq_zero fun v j => by simp [(mem_filter.1 j).2, e]]; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (by positivity))
  have sub : {v ∈ {v ∈ S | N v = n} | (pnorm v).Prime} ⊆ primeWindow F 1 n := fun v j => by
    simp only [mem_filter] at j
    exact mem_primeWindow.2 ⟨j.2, (Nat.floor_eq_iff (by positivity)).1 j.1.2⟩
  rw [primeSum_eq_weight, mul_sum, ← sum_filter_of_ne (p := fun v => (pnorm v).Prime) fun v _ => not_imp_comm.1 fun P => by simp [primeWeight, P]]
  refine (sum_le_sum fun v j => ?_).trans (sum_le_sum_of_subset_of_nonneg sub fun v _ _ => mul_nonneg (by positivity) (mul_nonneg (primeWeight_nonneg v) (p v)))
  have := primeWeight_nonneg v
  have := p v
  simp only [(mem_filter.1 (mem_filter.1 j).1).2, ite_eq_left e]
  norm_cast
  grw [Complex.re_ofReal_mul, le, mul_left_comm, mul_assoc, ← Real.exp_nat_mul]
  gcongr _ * (Real.exp ?_ * _); nlinarith [(mem_primeWindow.1 (sub j)).2.1]

theorem tendsto_dominated (k : Mean g r) (d : Mean (h ·) m) (le : ∀ᶠ v in degOne F, ‖g v‖ ≤ h v) (l : 0 < ℓ) :
    Tendsto (primeSum ℓ · g) atTop (𝓝 (r * ℓ)) := by
  have pos {h : Place F → ℝ} {m : ℝ} (d : Mean (h ·) m) (p : ∀ᶠ v in degOne F, 0 ≤ h v) : Tendsto (primeSum ℓ · h) atTop (𝓝 (m * ℓ)) :=
    (Mean.tendsto (g := (|h ·|)) (fun τ => residue_congr (d τ) (p.mono fun _ p => by simp only [abs_of_nonneg p]) rfl) (fun _ => abs_nonneg _) l).congr'
      (primeSum_eventuallyEq (p.mono fun _ => abs_of_nonneg) ℓ)
  have t (w : ℂ) (o : ‖w‖ = 1) : Tendsto (fun P => (w * primeSum ℓ P g).re) atTop (𝓝 ((w * r).re * ℓ)) := by
    simpa only [primeSum_add, primeSum_re, primeSum_const_mul, add_mul, add_sub_cancel_left] using
      (pos (h := fun v => h v + (w * g v).re) (m := m + (w * r).re) (by simpa only [Complex.ofReal_add] using d.add (k.mul w).re)
        (le.mono fun v e => by have := (abs_le.1 (w * g v).abs_re_le_norm).1; rw [norm_mul, o] at this; linarith)).sub (pos d (le.mono fun _ => (norm_nonneg _).trans))
  refine Complex.equivRealProdCLM.toHomeomorph.isInducing.tendsto_nhds_iff.2 (.prodMk_nhds ?_ ?_)
  exacts [by simpa using t 1, by simpa using t (-I)]

theorem bessel (o : Mean (fun v => (‖b v‖ ^ 2 : ℝ)) 1) (w : MeanSquare t 1) {m : ℝ → ℝ} (k : ∀ τ, Residue (fun v => t v * conj (b v)) τ (m τ))
    (S : Finset ℝ) : ∑ τ ∈ S, m τ ^ 2 ≤ 1 := le_of_forall_gt_imp_ge_of_dense fun c l => by
  let y v := ∑ u ∈ S, m u * (osc u v * b v)
  have a := residue_sum S fun τ => (residue_shift (τ := 0) (-τ) ((((k _).mul 2).add
    ((residue_sum S fun u => (residue_shift u (o _)).mul (m u)).mul (-1))))).mul (m τ)
  refine le_of_eq_of_le ?_ (residue_le (a.congr (h := fun v => (2 * t v - y v) * conj (y v)) fun v _ => ?_) (h := (‖t ·‖ ^ 2)) (fun v => ?_) (fun _ => sq_nonneg _)
    ((w 1 one_pos).eventually_le_const (by simpa)))
  · rw [Complex.re_sum]; exact sum_congr rfl fun τ i => by simp [sub_eq_zero, i]; ring
  · rw [show ∑ u ∈ S, m u * (osc u v * (‖b v‖ ^ 2 : ℝ)) = y v * conj (b v) by simp [y, sum_mul, mul_assoc, Complex.mul_conj'], map_sum _ _ S, mul_sum]
    exact sum_congr rfl fun τ _ => by simp [oscillation_neg₂]; ring
  · simp [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg ((t v).re - (y v).re), sq_nonneg ((t v).im - (y v).im)]

end Automorphic.Primes
