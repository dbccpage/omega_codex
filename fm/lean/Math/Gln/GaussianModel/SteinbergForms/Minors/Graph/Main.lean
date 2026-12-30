import Gln.GaussianModel.SteinbergForms.Minors.Graph.HalfSpaceChernPolynomial
import Gln.GaussianModel.SteinbergForms.Minors.AutomorphicKernelCocycle

noncomputable section
namespace SteinbergForms.Minors
open SteinbergRankThree.Half SteinbergRankThree.Picard Finset Polynomial Filter
open ExteriorAlgebra (algebraMapInv)
open scoped NNReal

variable [Datum] {ι : Type} {M : Mesh (ι × Fin 2) (Fin (m + 1))}

def theta (a b : ι) (K : LeafGroup → LeafGroup → ℝ) (g : ι → LeafGroup) (v : ι × Fin 2 → Fin (m + 1)) (p : Spot ι) : ℝ := algebraMapInv (series a b K g p [v])

def horizon : ℝ≥0 := ((ℓ ^ reach m * ℓ ^ reach m) ^ 2 + 1) ⊔ ℓ ^ 5

theorem lt_ratio {y z : Hs m} (h : horizon ≤ spread y z) : ℓ ^ 16 < ratio y z := not_le.1 fun l => by
  obtain ⟨c, g⟩ := flags_nonempty l
  have ⟨a, b⟩ := (mem_flags.1 g).mem true
  grw [← SteinbergForms.Lam.spread_sl_smul (c.rep true), SteinbergForms.Lam.spread_le_height, mem_region_iff_height.1 a, mem_region_iff_height.1 b] at h
  simp [horizon] at h

variable [Fintype ι] {e : Edge ι} {o : Germ ι} {δ : Γ} {μ ν : Lines ι}

theorem theta_eq {g} (far : ∀ z ∈ o.star, ∀ γ ∈ e.parts g, γ ≠ δ → horizon ≤ both spread (γ • z e.a) (z e.b)) (σ : o.stab) (p) :
    theta e.a e.b (kernel (e.U.indicator 1)) (σ.1 • g) o.corner p = e.U.indicator 1 (shift (g e.a) (g e.b) δ) *
      ∏ i, algebraMapInv (diagonal (halves e.a e.b i) (moved (halves e.a e.b i) (chambers δ i) σ) p [o.corner]) := by
  obtain ⟨s, eq, le⟩ := ((series_kernel e.a e.b (ψ := e.U.indicator 1) (.intro e.bounded fun _ n => Set.indicator_of_notMem (mt (subset_closure ·) n) _)
    (σ.1 • g)).and (eventually_ge_atTop {σ.1 e.b * δ * (σ.1 e.a)⁻¹})).exists
  rw [theta, eq, sum_eq_single_of_mem _ (le (mem_singleton_self _)) fun γ _ n => ?_]
  · simp [shift_smul, graphClass, cup, diagonal_conj]
  obtain ⟨γ, rfl⟩ : ∃ β, σ.1 e.b * β * (σ.1 e.a)⁻¹ = γ := ⟨(σ.1 e.b)⁻¹ * γ * σ.1 e.a, by simp [mul_assoc]⟩
  by_cases u : shift (g e.a) (g e.b) γ ∈ e.U
  swap; · simp [shift_smul, u]
  obtain ⟨i, l⟩ := le_both_iff.1 (far (fun a i => SteinbergForms.Hs.corner (o.v a i)) (fun _ _ => (SteinbergForms.Lam.spread_self _).trans_lt one_lt_ell) γ u (by simpa using n))
  rw [graphClass_eq_zero (i := i) (p := .corner o.corner), smul_zero]
  refine (lt_ratio l).trans_eq (.trans (by rw [toSL_smul]; exact congrArg _ (one_smul ..).symm) ((o.sameAt_moved (e := halves e.a e.b i) (h := chambers γ i) σ).ratio.symm.trans ?_))
  rw [ratioAt, ← ratio_smul (Γ.toSL (σ.1 e.b) i)]; simp [ratioAt, ends, moved, chambers, halves, mats_apply, mul_smul, -ratio_smul]

theorem Germ.Meets.chern (h : o.Meets e δ) (l : IsLog e μ ν) {Q : Fin 2 → _} (t : ∀ i, IsTangent (e.b, i) (Q i)) :
    o.res ((∏ i, Q i).eval 0 - (∏ i, Q i).eval (.X ν - .X μ)) = ∏ i, (o.chern (halves e.a e.b i) (chambers δ i)).eval 0 := by
  let ε (z : ι → Hs₂) := both logGap (δ • z e.a) (z e.b)
  have gap (i z) : logGap (couple (halves e.a e.b i) (chambers δ i) true z) (couple (halves e.a e.b i) (chambers δ i) false z) =
    logGap ((δ • z e.a) i) (z e.b i) := by simp [couple, halves, chambers, toSL_smul]
  have le (i z) := (gap i z).trans_le (le_both logGap _ _ i)
  obtain ⟨C, -, c⟩ := exists_both_comparable
  have has {ρ} (k : Alike ε ρ) : o.Has ⟨_, graph_mem e⟩ ρ (o.cl ρ) := (h.exists_has (k.1 · |>.1) (fun R => (k.1 R).2.trans ⟨C, fun _ _ => (c ..).1⟩)
    fun R => .trans ⟨C, fun _ _ => (c ..).2⟩ (k.2 R)).elim fun _ k => k.cl ▸ k
  have root (i) := o.chern_vanishing (le i) has ⟨fun R => ⟨ratio_both_logGap (SteinbergForms.Lam.isFn_gamma_smul (isFn_apply _) δ) (isFn_apply _) R,
    .of_le fun _ => le_rfl⟩, fun _ => .of_le fun _ => le_rfl⟩
  replace root := eq_zero_of_vanishing (mul_vanishing (root 0) (root 1) fun z _ => by simpa [gap, both_eq] using le_total _ _)
  have triv : o.Trivial {z | ε z = 1} _ := ⟨_, _, _, _, _, _, _, .one, h.has_log l, SteinbergRankThree.Bundles.IsUnitFn.one.1, .inr .one, rfl, by simp [both_le_iff, ε]⟩
  obtain ⟨q, eq⟩ : ∃ q, q = ∏ i, o.chern (halves e.a e.b i) (chambers δ i) - (∏ i, Q i).map (o.res : _ →+* o.R) := ⟨_, rfl⟩
  have zero : q.map (Ideal.Quotient.mk (o.vanishing {z | ε z < 1})) = 0 := by
    simp only [eq, Polynomial.map_sub, Polynomial.map_prod, sub_eq_zero]
    exact prod_congr rfl fun i _ => IsTangent.map_eq (e := halves e.a e.b i) (t i) o fun z => (le i z).trans_lt
  have k := eq_zero_of_vanishing (mul_vanishing triv.mem (d := q.divX.eval (-o.cl ε)) (B := {z | ε z < 1}) (by
    rw [eval_eq_sum]; exact sum_mem fun i _ => Ideal.mul_mem_right _ _ (by simpa [Ideal.Quotient.eq_zero_iff_mem] using congr(coeff $zero (i + 1))))
    fun z _ => (show ε z ≤ 1 by simp [ε, both_le_iff]).eq_or_lt)
  have f (x) : o.res ((∏ i, Q i).eval x) = ∏ i, (o.chern (halves e.a e.b i) (chambers δ i)).eval (o.res x) - q.eval (o.res x) := by
    rw [eq, eval_sub, ← eval_prod, sub_sub_cancel]; exact (eval_map_apply (o.res : _ →+* o.R) x).symm
  have d := congr(eval (-o.cl ε) $q.X_mul_divX_add)
  rw [map_sub, f, f]
  simp only [Fin.prod_univ_two, map_sub, map_zero, res_X, eval_add, eval_mul, eval_X, eval_C, coeff_zero_eq_eval_zero, ε, (h.has_log l).cl, neg_sub] at d k root ⊢
  linear_combination k - root - d

theorem exists_family (fits : ∀ e, M.Fits e) (e : Edge ι) (sparse : Sparse (ℓ * horizon * ℓ * (ℓ * horizon * ℓ)) e.U) :
    ∃ (t : _) (q : ℕ → canonicalLineAlgebra ι), (theta e.a e.b (kernel (e.U.indicator 1)), t) ∈ families M (2 * m) ∧ q (2 * m) = 1 ∧
      Ideal.Quotient.mk (verticalIdeal ι) t = Ideal.Quotient.mk _ (-∑ j ∈ Icc 1 (2 * m), q j * divisor e ^ j) := by
  obtain ⟨μ, ν, l⟩ := exists_isLog e
  choose Q t eq using fun i => exists_isTangent (e.b, i) (fits _)
  let P (i) : (canonicalLineAlgebra ι)[X] := (X + C (hyperplane (e.b, i))) ^ (m + 1) /ₘ X
  have deg (i) : (P i).natDegree = m := by simp [P, natDegree_divByMonic _ monic_X]
  have monic (i) : (P i).Monic := (leadingCoeff_divByMonic_of_monic monic_X (by simp; norm_cast; simp)).trans ((monic_X_add_C _).pow _)
  replace deg : (∏ i, P i).natDegree = 2 * m := by simp [natDegree_prod_of_monic _ _ fun i _ => monic i, deg, -Fin.prod_univ_two]
  refine ⟨(∏ i, Q i).eval 0 - (∏ i, Q i).eval (.X ν - .X μ), (∏ i, P i).coeff, fun o => ?_, deg ▸ monic_prod_of_monic _ _ fun i _ => monic i, ?_⟩
  · obtain ⟨δ, far⟩ := o.exists_near_star sparse
    obtain u | u := o.𝒰.em fun g => shift (g e.a) (g e.b) δ ∈ e.U
    · have h : o.Meets e δ := u.and (far.mono fun _ h z s γ p n => le_sup_right.trans (h z s γ p n))
      filter_upwards [u, far] with g u far
      simp only [h.chern l t, funext (theta_eq far _), Set.indicator_of_mem u]
      simpa [two_mul] using! o.mul_mem_deg (o.chern_mem (h := chambers δ 0) (fits (halves e.a e.b 0))) (o.chern_mem (h := chambers δ 1) (fits (halves e.a e.b 1)))
    have h : o.Has μ (fun _ => 1) _ := ⟨μ, ν, l.positive, (· ▸ .zero), .rfl, .rfl, rfl, by
      filter_upwards [u, far] with g u far z s
      rw [l.ω, e.prod_eq isKernel_logGap fun γ p n => le_sup_right.trans (far z s γ p n)]; simp [Edge.parts, u]⟩
    have k := eval_map_apply (p := ∏ i, Q i) (o.res : _ →+* o.R)
    filter_upwards [u, far] with g u far
    simp only [RingHom.coe_coe] at k
    simp only [map_sub, ← k, funext (theta_eq far _), Set.indicator_of_notMem u, zero_mul, Germ.res_X, sub_eq_zero.1 (h.unique .one), sub_self, map_zero]
    exact zero_mem _
  have add (a b : Lines ι) : Ideal.Quotient.mk (verticalIdeal ι) (.X (a + b)) = Ideal.Quotient.mk _ (.X a + .X b) :=
    Ideal.Quotient.eq.2 (Ideal.subset_span (.inr (by simp)))
  have like := (Ideal.Quotient.eq (I := verticalIdeal ι)).2 (Ideal.subset_span (.inl ⟨μ + ⟨_, twist_mem e⟩, ⟨_, graph_mem e⟩ + ν, l.like, rfl⟩))
  generalize Ideal.Quotient.mk (verticalIdeal ι) = φ at *
  replace like : φ (.X ν - .X μ) = φ (divisor e) := by simp only [add, map_add, map_sub, divisor] at like ⊢; linear_combination -like
  replace eq : (∏ i, Q i).map φ = (∏ i, P i).map (φ.comp (canonicalLineAlgebra ι).val) := by
    simp only [Polynomial.map_prod, eq, P, map_divByMonic _ monic_X]; simp
  rw [map_sub, ← eval_map_apply, ← eval_map_apply, like, eq, eval_map, eval_map, map_zero, eval₂_at_zero, eval₂_eq_sum_range, deg,
    Nat.range_succ_eq_Icc_zero, ← insert_Icc_add_one_left_eq_Icc (Nat.zero_le _)]
  simp

end SteinbergForms.Minors
