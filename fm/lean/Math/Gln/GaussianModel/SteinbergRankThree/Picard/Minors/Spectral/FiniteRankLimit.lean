import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Spectral.SpectralProjector
import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Spectral.CompactConvolution
import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Spectral.LocalFunctions

noncomputable section

namespace SteinbergRankThree.Picard.Minors.Spectral

open Function Filter Topology MeasureTheory Wild
open scoped Pointwise

variable [Datum] {ψ f f' k : G → ℝ} {φ : Γ → ℝ} {t : ℝ}

structure IsBump (f : G → ℝ) : Prop where
  continuous : Continuous f
  compact : HasCompactSupport f

def approx (ψ : G → ℝ) (t : ℝ) (n : ℕ) : (G → ℝ) → G → ℝ := (oneSubSmulSqShift (conv ψ) t (rate (∫ v, ‖ψ v‖) t))^[n]

theorem exists_rank {N : Type} [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N] (P : G → N) (v : G → N →ₗ[ℂ] ℂ) :
    ∃ (n : ℕ) (a b : Fin n → G → ℝ), ∀ g g', ∑ j, a j g * b j g' = (v g (P g')).re := by
  have B := Module.finBasis ℂ N
  refine ⟨_, Fin.append (fun j g => (v g (B j)).re) fun j g => -(v g (B j)).im,
    Fin.append (fun j g => (B.repr (P g) j).re) fun j g => (B.repr (P g) j).im, fun g g' => ?_⟩
  conv_rhs => rw [← B.sum_repr (P g')]
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  simp [-Module.Basis.sum_repr, mul_comm, sub_eq_add_neg, Finset.sum_add_distrib]

namespace IsBump

variable (b : IsBump f)
include b

theorem bounded : ∃ C, ∀ u, ‖f u‖ ≤ C := b.1.bounded_above_of_compact_support b.2

theorem smul (a : ℝ) : IsBump (a • f) := ⟨b.1.const_smul a, b.2.smul_left (f := fun _ => a)⟩

theorem sub (b' : IsBump f') : IsBump (f - f') := ⟨b.1.sub b'.1, b.2.sub b'.2⟩

theorem integrable (c : Continuous k) : Integrable fun u => f u * k u := (b.1.mul c).integrable_of_hasCompactSupport b.2.mul_right

theorem exists_forms (l : IsLocal φ) {L : OpenSubgroup _} (inv : ∀ γ δ, Γ.toSL δ ∈ L → φ (γ * δ) = φ γ) :
    ∃ R, ∀ g', ∃ F : forms L, ‖F‖ ≤ R ∧ ∀ g, F.1 g = series f φ ![g, g'] := by
  obtain ⟨R, r⟩ := l.exists_abs_le b.2 b.bounded.choose_spec
  have := l.continuous_series b.1 b.2
  refine ⟨R, fun g' => ⟨⟨.ofNormedAddCommGroup (fun g => series f φ ![g, g']) (by fun_prop) R (by simp [r]), ?_⟩,
    BoundedContinuousFunction.norm_le_of_nonempty.2 (by simp [r]), fun _ => rfl⟩⟩
  rintro ⟨_, δ, m, rfl⟩ g
  simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, Complex.ofReal_inj, series_eq]
  exact .trans (by simp [inv _ δ m, mul_assoc]) (finsum_comp_equiv (.mulRight δ))

variable (h : IsEven ψ)
include h

protected theorem conv : IsBump (conv ψ f) := ⟨continuous_conv h b.1 b.bounded.choose_spec, .intro (b.2.isCompact.mul h.compact.isCompact.inv) fun _ n =>
  integral_eq_zero_of_ae (.of_forall fun _ => by_contra fun z =>
    n ⟨_, subset_tsupport f (right_ne_zero_of_mul z), _, Set.inv_mem_inv.2 (subset_tsupport ψ (left_ne_zero_of_mul z)), mul_inv_cancel_right ..⟩)⟩

theorem approx_rel {K B : Type} [SMul K B] [Sub B] (σ : ℝ → K) (T : B → B) (R : (G → ℝ) → B → Prop)
    (sub : ∀ f f' x x' a, IsBump f → IsBump f' → R f x → R f' x' → R (f - a • f') (x - σ a • x'))
    (step : ∀ f x, IsBump f → R f x → R (conv ψ f) (T x)) {x} (r : R f x) (t n) :
    IsBump (approx ψ t n f) ∧ R (approx ψ t n f) ((oneSubSmulSqShift T (σ t) (σ (rate (∫ v, ‖ψ v‖) t)))^[n] x) := by
  have s {f f' x x'} (a) (p : IsBump f ∧ R f x) (q : IsBump f' ∧ R f' x') := And.intro (p.1.sub (q.1.smul a)) (sub _ _ _ _ a p.1 q.1 p.2 q.2)
  have l {f x} (p : IsBump f ∧ R f x) := s t ⟨p.1.conv h, step _ _ p.1 p.2⟩ p
  induction n with
  | zero => exact ⟨b, r⟩
  | succ n ih => simp only [approx, iterate_succ_apply']; exact s _ ih (l (l ih))

theorem integral_approx (c : Continuous k) {C} (l : ∀ u, |k u| ≤ C) (e : ∀ u, conv ψ k u = t * k u) (n) :
    IsBump (approx ψ t n f) ∧ ∫ u, approx ψ t n f u * k u = ∫ u, f u * k u := by
  refine (b.approx_rel h id (t * ·) (fun f x => ∫ u, f u * k u = x) ?_ ?_ rfl t n).imp_right (·.trans (iterate_fixed (by simp [oneSubSmulSqShift]) n))
  · rintro f f' _ _ a p q rfl rfl
    simpa [sub_mul, mul_assoc, integral_const_mul] using integral_sub (p.integrable c) ((q.smul a).integrable c)
  rintro f _ p rfl
  have i : Integrable f := p.1.integrable_of_hasCompactSupport p.2
  calc _ = ∫ v, ψ v • ∫ u, k (u * v⁻¹) * f u := ?_
    _ = ∫ u, conv ψ k u * f u := by rw [integral_conv h c p.1 l i, ← integral_inv_eq_self]; simp only [h.symm, inv_inv]
    _ = _ := by simp only [e, mul_assoc, integral_const_mul, mul_comm (k _)]
  simp only [conv, ← integral_mul_const]
  rw [integral_integral_swap]
  · congr! 2 with v
    rw [← integral_mul_right_eq_self _ v⁻¹]; simp [mul_assoc, integral_const_mul, mul_comm (k _)]
  · exact ((measurePreserving_mul_prod volume volume).integrable_comp_of_integrable (i.mul_prod h.integrable)).mul_bdd
      c.fst'.aestronglyMeasurable (.of_forall fun _ => l _) |>.congr (.of_forall fun _ => by simp [uncurry, mul_comm])

protected theorem approx (t n) : IsBump (approx ψ t n f) := (b.integral_approx h continuous_zero (C := 0) (by simp) (by simp [conv]) n).1

theorem series_conv (l : IsLocal φ) (g g') : series (conv ψ f) φ ![g, g'] = conv ψ (fun g => series f φ ![g, g']) g := by
  obtain ⟨s, m⟩ := l.exists_finset b.2 (h.compact.isCompact.image (f := fun v => ![g * v, g']) (by fun_prop))
  have k (v) : (support fun γ => ψ v * (f (g'⁻¹ * (Γ.toG γ * (g * v))) * φ γ)) ⊆ s := fun γ n =>
    m _ ⟨v, subset_tsupport ψ (left_ne_zero_of_mul n), rfl⟩ (right_ne_zero_of_mul n)
  simp only [series_eq, conv, smul_eq_mul, mul_finsum, ← integral_mul_const, mul_assoc, Matrix.cons_val_zero, Matrix.cons_val_one,
    finsum_eq_sum_of_support_subset _ (k _)]
  rw [integral_finsetSum _ fun γ _ => ?_]
  · exact finsum_eq_sum_of_support_subset _ (support_subset_iff'.2 fun γ n => by simp only [support_subset_iff'.1 (k _) γ n, integral_zero])
  · obtain ⟨C, c⟩ := b.bounded
    have := b.1
    exact h.integrable.mul_bdd (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => norm_mul_le_of_le (c _) le_rfl)

theorem exists_limit (n : t ≠ 0) (l : IsLocal φ) : ∃ (N : ℕ) (a b : Fin N → G → ℝ),
    TendstoUniformly (fun n => series (approx ψ t n f) φ) (fun g => ∑ j, a j (g 0) * b j (g 1)) atTop := by
  obtain ⟨L, c, inv⟩ := l.exists_level
  obtain ⟨T, compact, le, e⟩ := exists_operator L h
  obtain ⟨μ, j, i, s⟩ := exists_inner c h
  obtain ⟨N, _, P, lim⟩ := exists_projector compact i (s T e) n (by positivity) le
  choose R F r val using b.exists_forms l inv
  obtain ⟨m, x, y, rank⟩ := exists_rank (fun g => P (F g)) fun g => (BoundedContinuousFunction.evalCLM ℂ g).toLinearMap ∘ₗ (forms L).subtype ∘ₗ N.subtype
  refine ⟨m, x, y, Metric.tendstoUniformly_iff.2 fun δ p => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (lim R) δ p] with n near g
  refine lt_of_le_of_lt ?_ (near (F (g 1)) (r _))
  have q := (b.approx_rel h Complex.ofReal T (fun f F => ∀ u, F.1 u = series f φ ![u, g 1])
    (fun f f' x x' a p q u v g => by simp [l.series_sub p.2 q.2, u, v])
    (fun f x p u g => by rw [p.series_conv h l]; simp [e, conv, u, ← integral_complex_ofReal]) (val (g 1)) t n).2 (g 0)
  rw [Subtype.dist_eq]
  refine (BoundedContinuousFunction.dist_coe_le_dist (g 0)).trans' ?_
  rw [q, dist_eq_norm, dist_eq_norm, show ![g 0, g 1] = g from FinVec.etaExpand_eq g, rank]
  exact (Complex.abs_re_le_norm _).trans_eq' (by simp)

end IsBump

end SteinbergRankThree.Picard.Minors.Spectral
