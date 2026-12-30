import Gln.Motives.AbelianVarieties.BaseExistence.MatrixSizes

noncomputable section
namespace AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Motives.Fields NumberField MeasureTheory Filter Topology
open GaussianFoundations.Integers (Cover Realisation placesOver)
open Maass RankTwoForms.Planes
open GaussianFoundations.Large (Same)
variable {τ : Scale} {L : Lin} [World L] {K : Type} [Field K] [NumberField K] (W : AllFields τ L) (e : K →+* Qbar)
variable {W e} {V : InfinitePlace K → L.Div}

theorem divisorDegree_nonneg_of_injective_hom {f : L.Map Unit Unit} {D : L.Div} (m : f.Mor 0 fun _ => D) (i : Function.Injective f) : 0 ≤ ddeg D := by
  have h := m.ht_ker_add_image (X := ⊤) Bdl.top
  have a := Degrees.ht_nonneg (Bdl.inf Bdl.top (m.bundle_preimage₂ (Class.bot _)))
  have b := Degrees.ht_nonneg (m.bundle_image Bdl.top)
  rw [f.rk_image_eq _ i, Degrees.ht_top] at h
  have r : rk (⊤ : L.Sub Unit) = 1 := by simp
  rw [r] at h
  linarith

theorem sum_logs_erase {x : K} (n : x ≠ 0) : (((Logs.logs x).erase none).sum fun _ c => c) = -∑ w : InfinitePlace K, w.mult * Real.log (w x) := by
  have p (w : InfinitePlace K) : 0 < w x := InfinitePlace.pos_iff.2 n
  have h := prod_abs_eq_one n
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm] at h
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding] at h
  have k := congrArg Real.log (eq_inv_of_mul_eq_one_right h)
  rw [Real.log_inv, Real.log_prod fun w _ => (pow_pos (p w) _).ne', Real.log_finprod fun v => AbsoluteValue.pos _ n] at k
  simp only [Real.log_pow] at k
  rw [← k, Finsupp.sum, ← finsum_eq_sum_of_support_subset _ (Finsupp.fun_support_eq _).subset,
    finsum_option ((Finsupp.hasFiniteSupport _).preimage (Option.some_injective _).injOn)]
  simp [Spot.abs]

theorem pow_le_exp {a s : ℝ} (p : 0 < a) (l : Real.log a < s) (n : ℕ) : a ^ n ≤ Real.exp (s * n) := by
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ p.le (Real.le_exp_of_log_le l.le) n

theorem Parts.sum_log_nonneg (h : Parts W e V) {x : K} (n : x ≠ 0) :
    0 ≤ ∑ w, (ddeg (V w) - w.mult / Module.finrank ℚ K) * Real.log (w x) := by
  have map : (fun i : τ => (x ^ τ.N i • (1 : Matrix (Fin (Width.N τ i)) (Fin (Width.N τ i)) K)).map e) = fun i => e x ^ τ.N i • 1 := by
    ext i u v; simp [Matrix.one_apply, apply_ite e]
  have a : Adm fun i : τ => e x ^ τ.N i := Adm.pow _ (.of_ratio (Width.ratio_self _))
  have m := h.mor_act (GaussianVarieties.Pascal.anyFrame W (.N τ)) (b := fun i => x ^ τ.N i • 1) (map ▸ Entries.scalar a) (D := (Logs.logs x).erase none) (by simp)
    (c := fun w => Real.log (w x)) (fun 𝔭 s l => .of_forall fun i u v => ?_) fun w s l => .of_forall fun i u v => ?_
  · rw [map] at m
    have := divisorDegree_nonneg_of_injective_hom m (Frame.injective_scalar _ a (.of_forall fun i => pow_ne_zero _ ((map_ne_zero e).2 n)))
    rw [map_add, map_sum, Wide.divisorDegree_divisor_eq_sum_mul_unit, W.unit_wide, sum_logs_erase n, neg_mul, Finset.sum_mul, neg_add_eq_sub, ← Finset.sum_sub_distrib] at this
    refine this.trans_eq (Finset.sum_congr rfl fun w _ => ?_)
    rw [map_smul, smul_eq_mul]; ring
  · obtain rfl | d := eq_or_ne u v
    · simpa [Spot.abs] using pow_le_exp (Logs.abs_pos (some 𝔭) n) (by simpa using l) (τ.N i)
    · simp [d, Real.exp_nonneg]
  · obtain rfl | d := eq_or_ne u v
    · simpa using pow_le_exp (InfinitePlace.pos_iff.2 n) l (τ.N i)
    · simp [d, Real.exp_nonneg]

theorem Parts.sum_log (h : Parts W e V) (x : K) : ∑ w, (ddeg (V w) - w.mult / Module.finrank ℚ K) * Real.log (w x) = 0 := by
  obtain rfl | n := eq_or_ne x 0
  · simp
  refine le_antisymm ?_ (h.sum_log_nonneg n)
  simpa using h.sum_log_nonneg (inv_ne_zero n)

theorem eq_zero_of_sum_log {a : InfinitePlace K → ℝ} (h : ∀ x : K, ∑ w, a w * Real.log (w x) = 0) (w) : a w = 0 := by
  classical
  choose x hx using fun n : ℕ => exists_close (fun w' => if w = w' then (2 : K) else 1) (Nat.one_div_pos_of_nat (n := n))
  have t (w' : InfinitePlace K) : Tendsto (fun n => w' (x n)) atTop (𝓝 (w' (if w = w' then (2 : K) else 1))) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => (w'.1.abs_abv_sub_le_abv_sub _ _).trans (hx n w'))
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have s := tendsto_finsetSum Finset.univ fun w' _ => ((t w').log (by split <;> simp)).const_mul (a w')
  simp only [h] at s
  have := tendsto_nhds_unique s tendsto_const_nhds
  rw [Finset.sum_eq_single w (fun w' _ d => by simp [d.symm]) (by simp), if_pos rfl, place_two] at this
  exact (mul_eq_zero.1 this).resolve_right (Real.log_pos one_lt_two).ne'

theorem Parts.degree_eq₂ (h : Parts W e V) (w) : ddeg (V w) = w.mult / Module.finrank ℚ K := sub_eq_zero.1 (eq_zero_of_sum_log h.sum_log w)

end AbelianMotives.BaseExistence₄
