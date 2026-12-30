import Gln.GaussianModel.Ramanujan.BaseChange.SpectralTheory.GenericSubspace
import Gln.GaussianModel.Ramanujan.BaseChange.SpectralTheory.Tempered
import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.Main
import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.Main

noncomputable section
namespace RamanujanBound.Change
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Cusp.Bounded Automorphic.Tate Filter Topology Spectral
open _root_.MeasureTheory.Measure (haar)
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace BoundedContinuousFunction Pointwise
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E}

theorem Spectral.exists_eigenvector {φ : GA n E → ℂ} {α} (c : IsCuspForm φ) (s : HasSatake v φ α) {m : ℕ} {h : Hecke n} (d : HasDegree (n * m) h) (T) :
    ∃ (w : L2 n E) (z : ℂ), Rep w (fun g => tentFunction₈ T (detPos g) * φ g) ∧ flatOp v h m w = z • w ∧ ‖z‖ = ‖value α h‖ := by
  obtain ⟨C, b⟩ := c.bounded
  have := c.continuous
  obtain ⟨w, r⟩ := exists_rep (φ := fun g => tentFunction₈ T (detPos g) * φ g) (memLp_two_of_support_subset_slab (T := T) (C := ‖tentFunction₈ T‖ * C) (Continuous.aestronglyMeasurable (by fun_prop))
    (fun g => by grw [norm_mul, Complex.norm_real, (tentFunction₈ T).norm_coe_le_norm, b]) fun g z => (tent_ne_zero_iff.1 fun e : tentFunction₈ T (detPos g) = 0 => z (by simp [e])).le)
    fun γ g => by rw [c.left, detPos_mul, detPos_global, zero_add]
  have one := norm_prod_eq_one c s
  have e (g) : hecke v h m φ g = value α h / (∏ i, α i) ^ m * φ g := by
    have := congrFun (hecke_mul (h := h) (h' := gen n n ^ m) (m := m) (m' := 0) s.1) g
    rw [hecke_satake s, add_comm, hecke, atOne_shift, ← hecke, hecke_satake s, map_pow, value_gen, esym_last] at this
    rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (norm_ne_zero_iff.1 (one.trans_ne one_ne_zero))), mul_comm]
    exact (this.trans (map_smul (atOne _ h m) ((∏ i, α i) ^ m) fun x => φ (g * matrixAt v x))).symm
  refine ⟨w, value α h / (∏ i, α i) ^ m, r, ?_, by rw [norm_div, norm_pow, one, one_pow, div_one]⟩
  rw [flatOp_eq d]
  refine ((r.trueOp fun k o g => ?_).congr fun g => ?_).ext (r.smul _)
  · simp only [s.1 k o, detPos_mul, detPos_matrixAt (k := k) (by rw [mem_compact.1 o, Lat.level_std]), add_zero]
  obtain ⟨s, z, sum, level⟩ := exists_sum h m (v.adicCompletionIntegers E) (Loc v)
  rw [mul_left_comm, ← e, hecke, hecke, sum, sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x o => by rw [detPos_mul, detPos_matrixAt (by simp [level _ d x o]), add_zero, mul_left_comm]

variable [NeZero n]

theorem SlowConstant.tempered (c : SlowConstant n v) (r : RamanujanAt n v) : Tempered n v := by
  intro a F ne s u d h m small
  obtain ⟨w, p⟩ := exists_rep (s.series_memLp 2) s.series_global
  rw [p.enorm, (p.trueOp (unramified_series u)).enorm, enorm_le_iff_norm_le]
  refine (isClosed_le (trueOp v h m).continuous.norm continuous_norm).closure_subset (EMetric.mem_closure_iff.2 fun ε pos => ?_)
  obtain ⟨F', s, u, l⟩ := s.dense u pos
  obtain ⟨y, q⟩ := exists_rep (s.isSeed.series_memLp 2) s.isSeed.series_global
  refine ⟨y, norm_le_of_excess ?_, ?_⟩
  · rw [star_mul_trueOp small, ← inner_self_eq_zero (𝕜 := ℂ), ← inner_star, isSelfAdjoint_excess, excess_cusp r small
      ⟨excess_mem_cusp c ne s u q (small_star_mul small) (flatOp_nonneg small.1),
        spherical_map (fun k o => commute_excess (by simpa)) (q.spherical (unramified_series u))⟩, inner_zero_left]
  · rwa [edist_eq_enorm_sub, ← Rep.enorm (φ := series F - series F') (by simpa [sub_eq_add_neg] using! p.add (q.smul (-1)))]

theorem SlowConstant.ramanujanAt (c : SlowConstant n v) (k : SlowKuznetsov n v) : RamanujanAt n v := by
  intro φ α form s i
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ((norm_pow ..).symm.trans (tempered_of_small (α := fun i => α i ^ 2)
    (by rw [Finset.prod_pow, norm_pow, norm_prod_eq_one form s, one_pow]) (fun m h small => ?_) i))
  obtain ⟨φ, form, s, -, un⟩ := Cusp.exists_central form s
  obtain ⟨a, ne, dual⟩ := exists_selfDual v
  obtain ⟨x, one, z⟩ := exists_whittaker_ne form s ne dual
  obtain ⟨S, all⟩ : ∃ S : Finset (Place E), ∀ p, p ∉ S ↔ SelfDual (localAdditiveCharacter₂ a p) ∧ IsUnramified p φ ∧ comp p x ∈ maximalCompact n p :=
    ⟨(eventually_cofinite.1 ((eventually_selfDual ne).and ((un.mono fun _ ⟨_, s⟩ => s.1).and (eventually_compact x)))).toFinset, by simp⟩
  obtain ⟨b, ker, pos, start, int, inv⟩ := exists_cutoff n E
  have cont := continuous_whittaker (a := a) form.continuous
  obtain ⟨ρ, e⟩ : ∃ ρ : C(GA n E, ℝ), ∀ g, ρ g = (conj (whittaker a φ x) * whittaker a φ g).re := ⟨⟨_, Complex.continuous_re.comp (cont.const_mul _)⟩, fun _ => rfl⟩
  replace ker := kernel_mul (ker.translate x⁻¹) ρ.continuous
  have sq : square (adjoint h * h) = adjoint (square h) * square h := by rw [map_mul, adjoint_square]
  have zero := excess_vec c k ne ((all v).2 ⟨dual, s.1, one ▸ one_mem _⟩) (fun p o => ((all p).1 o).1) (small_star_mul small)
    (sq ▸ flatOp_nonneg small.square.1) ker fun p o => have ⟨_, un, m⟩ := (all p).1 o
      ⟨fun k o g => by simp only [e, whittaker, ← mul_assoc, un k o, inv p k o], fun g z =>
        (mul_mem_cancel_left (inv_mem m)).1 (by simpa using int _ (right_ne_zero_of_mul (Complex.ofReal_ne_zero.1 z)) p)⟩
  obtain ⟨T, lt⟩ := exists_gt |detPos x|
  obtain ⟨w, μ, r, eigen, size⟩ := exists_eigenvector form s (mul_left_comm 2 n m ▸ small.square.1) T
  replace zero := congr(⟪$zero, w⟫_ℂ)
  rw [← isSelfAdjoint_excess.star_eq, inner_star, sq, excess_flatOp small.square.1 eigen, inner_zero_left, inner_smul_right_eq_smul, size, value_square] at zero
  refine (smul_eq_zero.1 zero).elim (fun l => le_of_sq_le_sq (by simpa using l) zero_le_one) fun zero => False.elim ?_
  have := form.continuous
  replace zero := congr((conj (whittaker a φ x) * $zero).re)
  rw [(nice ker).inner_whittaker r (by fun_prop)] at zero
  simp only [whittaker_mul (tentFunction₈ T ·), ← integral_const_mul, Complex.conj_ofReal, mul_zero] at zero
  have k := kernel_mul ker (χ := fun g => tentFunction₈ T (detPos g) * ρ g) (by fun_prop)
  have ne : ρ x ≠ 0 := by rw [e, Complex.conj_mul']; exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 z)
  refine (k.1.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := haar) (x := x) k.2 (fun g => ?_) (by simp [tent_ne_zero_iff.2 lt, ne, start])).ne' (.trans ?_ zero)
  · rw [mul_assoc, ← mul_assoc (ρ g)]; exact mul_nonneg (le_max_right ..) (mul_nonneg (mul_self_nonneg _) (pos _))
  have := ker.1
  refine .trans (integral_congr_ae (.of_forall fun g => ?_))
    (integral_re (Continuous.integrable_of_hasCompactSupport (by fun_prop) (nice ker).2.mul_right.mul_left))
  simp [e]; ring

end RamanujanBound.Change
