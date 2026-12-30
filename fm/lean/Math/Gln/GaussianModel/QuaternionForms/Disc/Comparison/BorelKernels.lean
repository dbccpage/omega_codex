import Gln.GaussianModel.QuaternionForms.Disc.Comparison.SaturatedLimits
import Gln.GaussianModel.QuaternionForms.Disc.Comparison.BorelProfiles
import Gln.GaussianModel.QuaternionForms.Disc.Comparison.GreenMeasure

noncomputable section
namespace QuaternionForms.DiscComparison
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open PowerSeries (X)
open scoped ENNReal PowerSeries Pointwise

variable {F E D : Type} [VField F] [VField E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling F D}
  {A B C P P' : D → ℝ} {N : Submodule (𝒪 F)ᵐᵒᵖ (ℕ → 𝒪 F)} {K K' : RIdeal (𝒪 F)⟦X⟧}

theorem le_of_approx (h : IsProfile P) {a b : ℝ≥0∞} (l : ∀ Q : Profile D, a ≤ b + (excess Q P + excess P Q) * 2) : a ≤ b := by
  obtain ⟨Q, t, -⟩ := h.exists_approx
  simpa using ge_of_tendsto' ((ENNReal.Tendsto.mul_const (t.above.add t.below) (by simp)).const_add b) fun n => l (Q n)

theorem seriesRank_push {φ : 𝒪 F →+* 𝒪 F} (o : Bijective φ) (h : ∀ a, ‖(φ a : F)‖ = ‖(a : F)‖) :
    SRk (K.push (PowerSeries.map φ)) (K'.push (PowerSeries.map φ)) = SRk K K' := by
  refine (along_push' o (fun I => ?_) K K').trans (one_mul _)
  simp only [← img_one, img, Rk_span, op_smul_eq_mul, one_mul (_ : 𝒪 F)]
  exact iInf_pull o.2 (by simp [h]) one_ne_zero ENNReal.one_ne_top I

theorem isKernel_of_isLat {T : SeriesSpace F} [IsLat (𝒪 F) ((ℕ → 𝒪 F) ⧸ vecs K)] (l : Lies (range T.frame) K)
    (h : ∀ a, a ⫫ T.frame → T.actOver (𝒪.ofConst F) a ∈ RIdeal.stab K) : T.IsKernel K :=
  T.isKernel_of_surjective l h ((vecs K).mkQ.toAddMonoidHom.comp ser.symm.toAddMonoidHom) (fun f a => congrArg (vecs K).mkQ
    (ser.injective (a₂ := MulOpposite.op a • ser.symm f) (by simp))) ((vecs K).mkQ_surjective.comp ser.symm.surjective) (by simp)

variable [VComplete F] (Δ : QuaternionForms.Disc S)

theorem measure_le {T : SeriesSpace F} (h : T.IsKernel K) (k : T.IsKernel K') {s} (m : MeasurableSet s) : T.measure K' s ≤ T.measure K s + SRk K K' := by
  obtain ⟨_, _, _, _, -, -, r, -⟩ := h.exists_division
  refine (Measure.le_iff'.1 ((h.inf k).measure_anti k inf_le_right) s).trans (ENNReal.le_of_add_le_add_right (a := T.measure K sᶜ)
    (measure_ne_top_of_subset (subset_univ _) (by simp [h.measure_univ, r])) ?_)
  rw [add_right_comm, measure_add_measure_compl m, h.measure_univ, ← SRk.self_inf K, SRk.add_of_le le_top inf_le_left, ← (h.inf k).measure_univ,
    ← measure_add_measure_compl m]
  exact add_le_add le_rfl ((h.inf k).measure_anti h inf_le_left _)

theorem rk_K (P Q : Profile D) : SRk (Δ.K P) (Δ.K Q) = excess Q P := by
  simpa [excess_coe] using Δ.rk_ker (P := P) (Q := Q) (x := .id F) (by simp [Point.depth])

theorem saturated_K (Q) : Saturated (vecs (Δ.K Q)) := let ⟨_, _, _, B⟩ := (Δ.isKernel Q).lattice; have := isLat_vecs B; saturated_of_isLat

theorem exists_ideal (s : Saturated N) {M} (l : vecs (Δ.K M) ≤ N) (x : ∀ φ ∈ N, toeplitzHom X φ ∈ N) : IsLat (𝒪 F) ((ℕ → 𝒪 F) ⧸ N) ∧ ∃ K, vecs K = N := by
  let U : Split (𝒪 F) 1 := ⟨1, 1, 1, by simp, by simp⟩
  have e : U.pull (Δ.K M) = vecs (Δ.K M) := by ext; simp [Split.mem_pull, U]
  have i : PowerSeries.C U.e ∈ RIdeal.stab (Δ.K M) := by simp [U]
  obtain ⟨_, _, _, B⟩ := (Δ.isKernel M).lattice
  rw [← e] at l
  have := U.isLat B i
  have := Module.Finite.of_surjective _ (Submodule.factor_surjective l)
  have := s.isLat
  refine ⟨this, .mk' {f | ser.symm f ∈ N} (by simp) (by simp +contextual [add_mem]) fun f m g => ?_, by ext; simp⟩
  have p n : toeplitzHom f (unit n) ∈ N := by
    induction n with
    | zero => convert m.out; exact ser.injective (by simp)
    | succ n i => convert x _ i using 1; exact ser.injective (by simp [pow_succ', (PowerSeries.commute_X f).left_comm])
  refine (iInf_level (Y := N)).le ((Submodule.mem_iInf _).2 fun s => ?_)
  obtain ⟨n, o⟩ := U.open_pull i (Δ.exists_X_pow_mem M) s
  obtain ⟨k, t⟩ := ((toeplitzHom f).eventually n).exists
  have := (o.trans (sup_le_sup_right l _)) (t _ (sub_mem_tail (ser.symm g) k))
  rw [map_sub, map_sum, Submodule.sub_mem_iff_left _ (Submodule.mem_sup_left (sum_mem fun n _ => by simpa using N.smul_mem _ (p n))), sup_comm] at this
  convert this; exact ser.injective (by simp)

structure IsLimit (P : D → ℝ) (K : RIdeal (𝒪 F)⟦X⟧) : Prop where
  lat : IsLat (𝒪 F) ((ℕ → 𝒪 F) ⧸ vecs K)
  into (Q : Profile D) : SRk (Δ.K Q) K ≤ excess P Q
  out (Q : Profile D) : SRk K (Δ.K Q) ≤ excess Q P

theorem exists_isLimit (h : IsProfile P) : ∃ K, IsLimit Δ P K := by
  obtain ⟨R, t, -⟩ := h.exists_approx
  have (n : ℕ) : ∃ Q : Profile D, excess P Q ≤ 2⁻¹ ^ n ∧ excess Q P ≤ 2⁻¹ ^ n := have p := ENNReal.pow_pos (a := 2⁻¹) (by simp) n
    ((t.below.eventually_le_const p).and (t.above.eventually_le_const p)).exists.imp' R fun _ => id
  choose Q a b using this
  have z := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by simp)
  have r (P Q) := (along_eq ..).symm.trans (rk_K Δ P Q)
  have tri (Q R : Profile D) := (r R Q).trans_le (excess_triangle (isProfile Q) h R)
  obtain ⟨N, s, t, l⟩ := exists_limit (fun n => saturated_K Δ (Q n)) <| ne_top_of_le_ne_top (by simp [ENNReal.tsum_add, ENNReal.tsum_geometric_add_one, ENNReal.mul_eq_top])
    (ENNReal.tsum_le_tsum fun n => (tri ..).trans (add_le_add (b _) (a n)))
  have into (R : Profile D) : Rk (vecs (Δ.K R)) N ≤ excess P R := by
    simpa using ge_of_tendsto' ((z.add_const (excess P R)).add t) fun n => (Rk.triangle (vecs (Δ.K R)) (vecs (Δ.K (Q n))) N).trans (by grw [tri, b])
  have out (R : Profile D) : Rk N (vecs (Δ.K R)) ≤ excess R P := by simpa using l (vecs (Δ.K R)) _ _ (z.const_add (excess R P)) fun n => by grw [tri, a]
  obtain ⟨M, m⟩ := h.exists_le
  obtain ⟨i, K, rfl⟩ := exists_ideal Δ s (s (le_zero_iff.1 ((into M).trans (excess_eq_zero m).le))) fun φ m =>
    s (X := N.map (toeplitzHom X).lin) (le_zero_iff.1 <| le_of_approx h fun R => by
      have : (vecs (Δ.K R)).map (toeplitzHom X).lin ≤ vecs (Δ.K R) :=
        Submodule.map_le_iff_le_comap.2 fun φ m => by simpa [(PowerSeries.commute_X _).eq] using RIdeal.mul_mem (mem_vecs.1 m) X
      grw [Rk.triangle _ (vecs (Δ.K R)), into, Rk.anti_right this, Rk.map_le, out]; simp [mul_two]) ⟨φ, m, rfl⟩
  exact ⟨K, i, fun R => (along_eq ..).trans_le (into R), fun R => (along_eq ..).trans_le (out R)⟩

def borel (P : D → ℝ) : RIdeal (𝒪 F)⟦X⟧ := Classical.epsilon (IsLimit Δ P)

theorem isLimit (h : IsProfile P) : IsLimit Δ P (borel Δ P) := Classical.epsilon_spec (exists_isLimit Δ h)

theorem le_borel (h : IsProfile P) (l : SRk K (borel Δ P) ≤ 0) : K ≤ borel Δ P := have := (isLimit Δ h).lat
  ser.surjective.forall.2 (saturated_of_isLat (Y := vecs (borel Δ P)) (X := vecs K) (le_zero_iff.1 ((along_eq ..).ge.trans l)))

theorem rk_borel (h : IsProfile P) (k : IsProfile P') : SRk (borel Δ P) (borel Δ P') ≤ excess P' P := le_of_approx h fun Q => by
  grw [SRk.triangle _ (Δ.K Q), (isLimit Δ h).out, (isLimit Δ k).into, excess_triangle k h Q, add_left_comm]
  exact add_le_add le_rfl (by simp [mul_two])

theorem borel_anti (h : IsProfile P) (k : IsProfile P') (l : P' ≤ P) : borel Δ P ≤ borel Δ P' := le_borel Δ k ((rk_borel Δ h k).trans (excess_eq_zero l).le)

theorem borel_coe (Q : Profile D) : borel Δ Q = Δ.K Q := by
  have h := isLimit Δ (isProfile Q)
  exact le_antisymm (ser.surjective.forall.2 (saturated_K Δ Q (X := vecs (borel Δ Q))
    (le_zero_iff.1 ((along_eq ..).ge.trans ((h.out Q).trans (excess_eq_zero le_rfl).le))))) (le_borel Δ (isProfile Q) ((h.into Q).trans (excess_eq_zero le_rfl).le))

theorem map_borel (h : IsProfile P) (τ : D) (f : RIdeal (𝒪 F)⟦X⟧ → RIdeal (𝒪 F)⟦X⟧) (c : ∀ I J, SRk (f I) (f J) ≤ SRk I J)
    (l : ∀ Q, f (Δ.K Q) ≤ Δ.K (Q.shift τ)) : f (borel Δ P) ≤ borel Δ (shift P τ) := le_borel Δ (h.shift τ) <| le_of_approx h fun Q => by
  have := ((isLimit Δ (h.shift τ)).into (Q.shift τ)).trans (excess_shift (Q := Q) τ).le
  grw [SRk.triangle _ (f (Δ.K Q)), c, (isLimit Δ h).out, l, this]; simp [mul_two]

theorem isKernel_borel (h : IsProfile P) : Δ.IsKernel (borel Δ P) := by
  have m := map_borel Δ h 1
  simp only [show shift P 1 = P by ext; simp [shift], Profile.shift_one] at m
  have k {g : 𝔖} (e : g • Δ.frame = Δ.frame) : g • borel Δ P ≤ borel Δ P := m (g • ·)
    (fun I J => by simp only [RIdeal.copy_eq_push]; exact (seriesRank_push (φ := MulSemiringAction.toRingHom 𝔖 (𝒪 F) g) (MulAction.bijective g) (by simp)).le)
    fun Q => ((Δ.isKernel Q).lies.fixed (forall_mem_range.2 (Frame.smul_eq_iff.1 e))).le
  have := (isLimit Δ h).lat
  exact isKernel_of_isLat (Δ.frame.lies.of fun g e => (k e).antisymm fun _ => RIdeal.copy_le.1 (k (inv_smul_eq_iff.2 e.symm)) _) fun a p =>
    RIdeal.smul_le.1 (m (Δ.actOver (𝒪.ofConst F) a • ·) (SRk.smul_le _) fun Q => RIdeal.smul_le.2 ((Δ.isKernel Q).stable p))

omit [VComplete F] in
theorem bijective_int (τ : D) : Bijective (S.int τ) := bijective_iff_has_inverse.2 ⟨S.int τ⁻¹, fun _ => by ext; simp, fun _ => by ext; simp⟩

theorem borel_shift (h : IsProfile P) (τ : D) : (borel Δ P).push (S.int τ).series ≤ borel Δ (shift P τ) :=
  map_borel Δ h τ _ (fun _ _ => (seriesRank_push (φ := (S.int τ).toRingHom) (bijective_int τ) (by simp)).le) (Δ.shift_le τ)

theorem borel_sup (h : IsProfile P) (k : IsProfile P') : borel Δ (P ⊔ P') = borel Δ P ⊓ borel Δ P' :=
  (le_inf (borel_anti Δ (h.sup k) h le_sup_left) (borel_anti Δ (h.sup k) k le_sup_right)).antisymm <| le_borel Δ (h.sup k) <|
    le_of_approx h fun Q => le_of_approx k fun Q' => by
      have e : Δ.K (Q ⊔ Q') = Δ.K Q ⊓ Δ.K Q' := by simpa using Δ.ker_sup (P := Q) (Q := Q') (x := .id F) (by simp [Point.depth])
      have l : excess (P ⊔ P') ⇑(Q ⊔ Q') ≤ excess P Q + excess P' Q' := excess_le h (isProfile Q) fun σ => by
        rw [Pi.sup_apply, Profile.sup_apply]; grind
      grw [SRk.triangle _ (Δ.K (Q ⊔ Q')), (isLimit Δ (h.sup k)).into, e, SRk.inf_inf, (isLimit Δ h).out, (isLimit Δ k).out, l]
      exact (le_mul_of_one_le_right' one_le_two).trans_eq (by ring)

theorem len_borel (h : IsProfile P) {a : Pair F} (k : a ⫫ Δ.frames) :
    SLen ⊤ (borel Δ P ⊔ img (Δ.pair a)) = ∫⁻ σ, .ofReal (P σ) * len ((S.move σ (.id F)).pair (.id F) a : F) ∂haar D := by
  have c : Continuous fun σ => ((S.move σ (.id F)).pair (.id F)).pt := by
    let Q : Subring (Pair F) := ⟨⟨⟨⟨{b | Continuous fun σ => (S.move σ (.id F)).pair (.id F) b}, fun h k => by simpa using h.out.fun_mul k⟩,
      by simp [continuous_const]⟩, fun h k => by simpa using h.out.fun_add k, by simp [continuous_const]⟩, fun h => by simpa using h.out.fun_neg⟩
    refine Pt.continuous_iff.2 fun s b => (𝒪.continuous_lenTo s).comp (RTensor.mem (Q := Q) (fun a => ?_) (fun i a => ?_) b)
    · exact continuous_const.congr fun _ => (ConfigurationRing.lift_base _ a).symm
    · refine Continuous.congr ?_ fun _ => (ConfigurationRing.lift_var _ i a).symm
      fin_cases i; exacts [continuous_iff_continuousAt.2 fun σ => 𝒪.tendsto_iff.2 (S.continuous a σ), continuous_const]
  have i := isKernel_borel Δ h
  have le {P Q : D → ℝ} (h : IsProfile Q) s : ∫⁻ σ in s, .ofReal (P σ) ∂haar D ≤ ∫⁻ σ in s, .ofReal (Q σ) ∂haar D + excess P Q := by
    grw [excess, ← setLIntegral_le_lintegral s fun σ => .ofReal (P σ - Q σ), ← lintegral_add_left h.1.ennreal_ofReal]
    exact lintegral_mono fun σ => le_trans (by simp) ENNReal.ofReal_add_le
  have : Δ.measure (borel Δ P) = ((haar D).withDensity fun σ => .ofReal (P σ)).map fun σ => ((S.move σ (.id F)).pair (.id F)).pt := by
    ext s m
    have e (Q : Profile D) := congr($(Δ.measure_K (P := Q)) s)
    simp only [Profile.measure, Measure.map_apply c.measurable m, withDensity_apply _ (c.measurable m)] at e ⊢
    refine le_antisymm (le_of_approx h fun Q => ?_) (le_of_approx h fun Q => ?_)
    · grw [measure_le (Δ.isKernel Q) i m, e, (isLimit Δ h).into, le h (P := Q), add_assoc]; exact add_le_add le_rfl (by simp [mul_two])
    · grw [le (isProfile Q), ← e, measure_le i (Δ.isKernel Q) m, (isLimit Δ h).out, add_assoc]; exact add_le_add le_rfl (by simp [mul_two])
  rw [i.len_eq k, this, lintegral_map (Pt.measurable_len a) c.measurable,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ h.1.ennreal_ofReal (by simp)]
  simp

end QuaternionForms.DiscComparison
