import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Complex.Main
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

noncomputable section
namespace SteinbergForms.Theta.Many
open Abelian MvPowerSeries Matrix Module MeasureTheory Metric Filter Topology Finset
open scoped ComplexOrder Real Nat
open Real (exp)

theorem exists_balls {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E} (c : IsCompact K) {B : ℝ} (l : μ.real K < B) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ (γ : Type) (_ : Fintype γ) (x : γ → E) (r : γ → ℝ), (∀ i, 0 < r i) ∧ (∀ z ∈ K, ∃ i, ‖z - x i‖ ≤ θ * r i) ∧
      ∑ i, r i ^ finrank ℝ E * μ.real (ball 0 1) < B := by
  obtain ⟨b, l, l'⟩ := exists_between l
  have lim : Tendsto (fun θ : ℝ => b / (θ ^ 2) ^ finrank ℝ E) (𝓝[<] 1) (𝓝 b) := by
    simpa using ((((tendsto_id (x := 𝓝 (1 : ℝ))).pow 2).pow (finrank ℝ E)).inv₀ (by simp) |>.const_mul b).mono_left nhdsWithin_le_nhds |>.congr
      fun _ => (div_eq_mul_inv ..).symm
  obtain ⟨θ, small, p, o⟩ := ((lim.eventually_lt_const l').and (Ioo_mem_nhdsLT one_pos)).exists
  obtain ⟨t, r, -, -, pos, cov, sum⟩ := Besicovitch.exists_closedBall_covering_tsum_measure_le μ (ε := .ofReal (b - μ.real K)) (by simpa) (fun _ => Set.Ioi 0) K
    fun _ _ δ p => ⟨δ / 2, half_pos p, half_pos p, half_lt_self p⟩
  obtain ⟨s, h⟩ := c.elim_finite_subcover (fun x : t => ball x.1 (r x / θ)) (fun _ => isOpen_ball) fun z m => by
    obtain ⟨x, m, h⟩ := Set.mem_iUnion₂.1 (cov m)
    exact Set.mem_iUnion.2 ⟨⟨x, m⟩, closedBall_subset_ball ((lt_div_iff₀ p).2 (mul_lt_of_lt_one_right (pos x m) o)) h⟩
  refine ⟨θ, ⟨p, o⟩, s, inferInstance, fun x => x.1.1, fun x => r x.1.1 / θ ^ 2, fun x => div_pos (pos _ x.1.2) (by positivity), fun z m => ?_, lt_of_le_of_lt ?_ small⟩
  · obtain ⟨x, m, h⟩ := Set.mem_iUnion₂.1 (h m)
    exact ⟨⟨x, m⟩, (mem_ball_iff_norm.1 h).le.trans_eq (by field)⟩
  have fin := c.measure_ne_top (μ := μ)
  have := ENNReal.toReal_mono (by finiteness) ((ENNReal.sum_le_tsum s).trans sum)
  rw [ENNReal.toReal_sum fun _ _ => measure_closedBall_lt_top.ne, ENNReal.toReal_add fin (by simp), ENNReal.toReal_ofReal (by linarith), ← sum_coe_sort] at this
  simp only [← measureReal_def, fun x : t => μ.addHaar_real_closedBall x.1 (le_of_lt (pos _ x.2)), add_sub_cancel] at this
  simp only [div_pow, div_mul_eq_mul_div, ← sum_div]; gcongr

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {H : Matrix ι ι ℂ} {f : (ι → ℂ) → ℂ}

open scoped MatrixOrder in
theorem exists_euclidean [DecidableEq ι] (p : H.PosDef) : ∃ Q : (ι → ℂ) ≃L[ℂ] EuclideanSpace ℂ ι, (∀ z, (herm H z z).re = ‖Q z‖ ^ 2) ∧
    H.det.re * volume.real (Q ⁻¹' ball 0 1) = π ^ Fintype.card ι / (Fintype.card ι)! := by
  obtain ⟨Q, rfl⟩ : ∃ Q : Matrix ι ι ℂ, H = star Q * Q := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.posSemidef.nonneg
  have n : Q.det ≠ 0 := right_ne_zero_of_mul ((det_mul (star Q) Q).symm.trans_ne p.det_pos.ne')
  refine ⟨((Q.toLinearEquiv' (Q.invertibleOfIsUnitDet n.isUnit)).trans (WithLp.linearEquiv 2 ℂ _).symm).toContinuousLinearEquiv, fun z => ?_, ?_⟩
  · change _ = ‖WithLp.toLp 2 (Q *ᵥ z)‖ ^ 2
    rw [herm, ← mulVec_mulVec, dotProduct_mulVec, star_eq_conjTranspose, ← star_mulVec, ← inner_self_eq_norm_sq (𝕜 := ℂ), dotProduct_comm]; rfl
  have e := Complex.volume_sum_rpow_lt_one ι one_le_two
  have d : LinearMap.det (Q.toLin'.restrictScalars ℝ) = Q.det.normSq := by simp [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  have pos := Complex.normSq_pos.2 n
  trans Q.det.normSq * volume.real (Q.toLin'.restrictScalars ℝ ⁻¹' {x | ∑ i, ‖x i‖ ^ (2 : ℝ) < 1})
  · congr 2
    · simp [star_eq_conjTranspose, Complex.normSq_apply]
    · ext z; change WithLp.toLp 2 (Q *ᵥ z) ∈ ball 0 1 ↔ _; simp [EuclideanSpace.norm_eq, Real.sqrt_lt']
  rw [Measure.real, Measure.addHaar_preimage_linearMap _ (d ▸ pos.ne'), e, d, ← ENNReal.ofReal_mul (abs_nonneg _), ENNReal.toReal_ofReal (by positivity),
    abs_of_pos (inv_pos.2 pos), mul_inv_cancel_left₀ pos.ne']
  simp [Real.Gamma_nat_eq_factorial, one_add_one_eq_two]

theorem exists_monomials (x : ℝ) (p : 0 ≤ x) : ∃ s : Finset (ι →₀ ℕ), (∀ d, d.degree ≤ x → d ∈ s) ∧ #s ≤ (x + Fintype.card ι) ^ Fintype.card ι / (Fintype.card ι)! := by
  classical
  refine ⟨(range (⌊x⌋₊ + 1)).biUnion univ.finsuppAntidiag, fun d h => mem_biUnion.2 ⟨_, mem_range_succ_iff.2 (Nat.le_floor h), by simp [Finsupp.degree_eq_sum]⟩, ?_⟩
  grw [card_biUnion_le]
  simp only [card_finsuppAntidiag_nat_eq_multichoose, Nat.sum_range_multichoose, card_univ]
  grw [Nat.choose_le_pow_div, Nat.cast_add, Nat.floor_le p]

theorem differentiable_shift (d : Differentiable ℂ f) (H a) : Differentiable ℂ (shift H a f) := by
  change Differentiable ℂ fun z => Complex.exp (-π * (∑ i, _ * ∑ j, _ * z j + _)) * f (z + a); fun_prop

theorem schwarz (Q : (ι → ℂ) ≃L[ℂ] EuclideanSpace ℂ ι) (d : Differentiable ℂ f) {B n ρ θ : ℝ} (pn : 0 ≤ n) (p : 0 < ρ) (o : θ < 1)
    (b : ∀ z, ‖f z‖ ≤ B * exp (n * ‖Q z‖ ^ 2 / 2)) (v : ∀ d : ι →₀ ℕ, d.degree ≤ n * ρ ^ 2 → coeff d (taylor f) = 0) {z} (l : ‖Q z‖ ≤ θ * ρ) :
    ‖f z‖ ≤ B * exp (n * ‖Q z‖ ^ 2 / 2 - n * ρ ^ 2 * (1 - θ) ^ 2 / 2) := by
  have t := hasTaylor_taylor d
  have zero : f 0 = 0 := (constantCoeff_taylor d).symm.trans (v 0 (by simp; positivity))
  have pB : 0 ≤ B := by simpa [zero] using b 0
  have big : f =O[𝓝 0] fun w => ‖w‖ ^ (⌊n * ρ ^ 2⌋₊ + 1) := by
    refine .of_bound (∑' d, ‖coeff d (taylor f)‖) (eventually_of_mem (closedBall_mem_nhds 0 one_pos) fun w m => ?_)
    refine (t w).norm_le_of_bounded ((Summable.hasSum (by simpa using (t 1).summable.norm)).mul_right _) fun d => ?_
    obtain h | h := le_or_gt (d.degree : ℝ) (n * ρ ^ 2)
    · simp [v d h]
    simp only [norm_mul, norm_prod, norm_pow, norm_norm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (pow_le_pow_of_le_one (norm_nonneg w) (by simpa using m) ((Nat.floor_lt (by positivity)).2 h))) (norm_nonneg _)
    rw [Finsupp.degree_eq_sum, ← prod_pow_eq_pow_sum]; gcongr; exact norm_le_pi_norm ..
  have main := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := f ∘ Q.symm) (c := 0) (z := Q z) (R₁ := ρ) (R₂ := B * exp (n * ρ ^ 2 / 2)) (n := ⌊n * ρ ^ 2⌋₊)
    (d.comp Q.symm.differentiable).differentiableOn (fun w m => by simp [zero] at m ⊢; grw [b, Q.apply_symm_apply, m]) (by
      simpa [zero, Function.comp_def] using ((big.comp_tendsto (Q.symm.continuous.tendsto' 0 0 (by simp))).trans
        ((Q.symm.isBigO_comp id _).norm_norm.pow _)).trans_isLittleO (Asymptotics.isLittleO_norm_pow_norm_pow (Nat.lt_succ_self ⌊n * ρ ^ 2⌋₊)))
    (mem_ball_zero_iff.2 (by nlinarith))
  obtain ⟨u, e⟩ : ∃ u, ‖Q z‖ = u * ρ := ⟨‖Q z‖ / ρ, by field⟩
  have u₀ : 0 ≤ u := by nlinarith [norm_nonneg (Q z)]
  have u₁ : u ≤ θ := by nlinarith
  simp [zero, e, p.ne'] at main
  grw [main, pow_le_pow_left₀ u₀ (show u ≤ exp (u - 1) by linarith [Real.add_one_le_exp (u - 1)]), mul_assoc B, ← Real.exp_nat_mul, ← Real.exp_add, e]
  gcongr B * exp ?_
  have a := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (n * ρ ^ 2)).le (show 0 ≤ 1 - u by linarith)
  have : n * ρ ^ 2 * (1 - θ) ^ 2 ≤ n * ρ ^ 2 * (1 - u) ^ 2 := by gcongr
  push_cast; linarith

variable (A : Torus V ι) (Λ : Submodule ℤ V) [Λ.IsLattice ℚ]

omit [Λ.IsLattice ℚ] in
variable (H) in
def HasCells (ε C : ℝ) : Prop := ∀ m q : ℕ, 0 < m → C * m ≤ q → ∃ (γ : Type) (_ : Fintype γ) (cl : V ⧸ Λ → γ) (g : Fin (2 * Fintype.card ι) → V ⧸ Λ), (∀ i, q • g i = 0) ∧
  (∀ a b, q • (a - b) = 0 → cl a = cl b → ∃ k : _ → ℤ, (∀ i, |(k i : ℝ)| ≤ C * q / m) ∧ a = b + ∑ i, k i • g i) ∧
  ∀ᶠ n : ℕ in atTop, ∃ (s : γ → Finset (ι →₀ ℕ)) (x : γ → ι → ℂ), ∑ i, (#(s i) : ℝ) ≤ (1 + ε) * A.vol Λ (n • H) ∧
    ∀ f ∈ A.theta Λ (n • H), ∀ B, (∀ z, ‖f z‖ * weight (n • H) z ≤ B) → ∀ a, (∀ d ∈ s (cl (Λ.mkQ a)), coeff d (taylor (shift (n • H) (x (cl (Λ.mkQ a))) f)) = 0) →
      ∀ z, ‖z‖ ≤ (q : ℝ)⁻¹ → ‖shift (n • H) (A.emb a) f z‖ ≤ B * exp (C * n / q ^ 2 - n / (C * m ^ 2))

theorem eventually_hasCells (p : H.PosDef) {ε : ℝ} (pε : 0 < ε) : ∀ᶠ C in atTop, HasCells H A Λ ε C := by
  classical
  obtain ⟨Q, sq, ball⟩ := exists_euclidean p
  have det : 0 < H.det.re := (Complex.pos_iff.1 p.det_pos).1
  let b₀ : Basis (Fin (2 * Fintype.card ι)) ℤ (A.lattice Λ) := finBasisOfFinrankEq _ _ (by rw [ZLattice.rank ℝ, finrank_real_of_complex]; simp)
  let b := b₀.ofZLatticeBasis ℝ
  have : (volume.map Q).IsAddHaarMeasure := Q.isAddHaarMeasure_map _
  have covol : volume.real (parallelepiped b) = A.covol Λ :=
    ((ZLattice.covolume_eq_measure_fundamentalDomain _ _ (ZLattice.isAddFundamentalDomain b₀ _)).trans (measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped b _))).symm
  have real (S) : (volume.map Q).real S = volume.real (Q ⁻¹' S) := congrArg _ (Q.toHomeomorph.measurableEmbedding.map_apply _ _)
  obtain ⟨θ, ⟨pθ, o⟩, γ, _, x, r, pr, cover, sum⟩ := exists_balls (volume.map Q) (b.parallelepiped.isCompact.image Q.continuous) (B := (1 + ε) * A.covol Λ) <| by
    rw [real, Q.injective.preimage_image]; exact covol.trans_lt (lt_mul_left (ZLattice.covolume_pos (A.lattice Λ) volume) (by linarith))
  have gap := sub_pos.2 o
  obtain ⟨c, pc, up⟩ := Q.toContinuousLinearMap.bound
  obtain ⟨c', pc', down⟩ := (b.equivFunL.toContinuousLinearMap.comp (Q.symm.toContinuousLinearMap.restrictScalars ℝ)).bound
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (π * c ^ 2 / 2), eventually_all.2 fun i => eventually_ge_atTop (c' * (2 * θ * r i)),
    eventually_all.2 fun i => eventually_ge_atTop (2 * c / ((1 - θ) * r i)), eventually_all.2 fun i => eventually_ge_atTop (8 / (π * r i ^ 2 * (1 - θ) ^ 2))]
    with C C₀ C₁ C₂ C₃ C₄ m q pm le
  have pm : (0 : ℝ) < m := mod_cast pm
  have pq : (0 : ℝ) < q := le.trans_lt' (by positivity)
  have : NeZero m := ⟨mod_cast pm.ne'⟩
  let y (i : γ × (Fin (2 * Fintype.card ι) → ZMod m)) : ι → ℂ := (m : ℝ)⁻¹ • (Q.symm (x i.1) + ∑ j, ((i.2 j).val : ℝ) • b j)
  choose ω mem hω using fun j => show ∃ v ∈ Λ, A.emb v = b j by rw [b₀.ofZLatticeBasis_apply ℝ]; exact (b₀ j).2
  have near (a : V ⧸ Λ) : ∃ i v, Λ.mkQ v = a ∧ ‖Q (A.emb v - y i)‖ ≤ θ * r i.1 / m := by
    obtain ⟨v, rfl⟩ := Λ.mkQ_surjective a
    let z := (m : ℝ) • A.emb v
    obtain ⟨i, h⟩ := cover _ ⟨_, ZSpan.fundamentalDomain_subset_parallelepiped b (ZSpan.fract_mem_fundamentalDomain b z), rfl⟩
    refine ⟨(i, fun j => ⌊b.repr z j⌋), v - ∑ j, (⌊b.repr z j⌋ / m) • ω j, by simpa using Λ.sum_mem fun j _ => Λ.smul_mem _ (mem j), ?_⟩
    grw [← h, le_div_iff₀' pm, ← norm_smul_of_nonneg pm.le, ← LinearMapClass.map_smul_of_tower Q]
    conv_rhs => rw [← Q.apply_symm_apply (x i), ← map_sub]
    have e (k : ℤ) : ((k : ZMod m).val : ℝ) = k - m * (k / m : ℤ) := by rw [← Int.cast_natCast, ZMod.val_intCast, Int.emod_def]; simp
    refine (congrArg (‖Q ·‖) ?_).le
    simp only [y, e, ZSpan.fract, ZSpan.floor, Submodule.coe_sum, Submodule.coe_smul, Basis.restrictScalars_apply, map_sub, map_sum, map_zsmul, hω, smul_sub, smul_inv_smul₀ pm.ne']
    simp only [← Int.cast_smul_eq_zsmul ℝ, sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, z]; abel
  choose cl v hv near using near
  refine ⟨_, inferInstance, cl, fun j => Λ.mkQ ((q : ℚ)⁻¹ • ω j), fun j => ?_, fun a a' tor same => ?_, ?_⟩
  · rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (mod_cast pq.ne')]; simpa using mem j
  · rw [← hv a, ← hv a', ← map_sub, ← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at tor
    let u : A.lattice Λ := ⟨A.emb _, _, tor, rfl⟩
    refine ⟨b₀.repr u, fun j => ?_, ?_⟩
    · rw [← b₀.ofZLatticeBasis_repr_apply ℝ]
      refine (norm_le_pi_norm (b.equivFunL u.1) j).trans (le_trans (by simpa using down (Q u.1)) (?_ : c' * ‖Q u.1‖ ≤ _))
      grw [show Q u.1 = q • (Q (A.emb (v a) - y (cl a)) - Q (A.emb (v a') - y (cl a'))) by simp [u, same, -nsmul_eq_mul], norm_nsmul_le, norm_sub_le, near, near, same, ← C₂ (cl a').1]
      exact le_of_eq (by ring)
    have e : ∑ j, b₀.repr u j • ω j = q • (v a - v a') := A.emb_injective (by simpa [hω, b, u, -Basis.sum_repr] using congrArg Subtype.val (b₀.sum_repr u))
    simp only [← map_zsmul, ← map_sum, smul_comm _ (q : ℚ)⁻¹, ← smul_sum, e]
    rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (mod_cast pq.ne'), map_sub, hv, hv]; abel
  have lim : Tendsto (fun n : ℕ => ∑ i, (π * r i ^ 2 + Fintype.card ι * m ^ 2 / n) ^ Fintype.card ι / (Fintype.card ι)!) atTop (𝓝 (H.det.re *
      ∑ i, r i ^ finrank ℝ (EuclideanSpace ℂ ι) * (volume.map Q).real (Metric.ball 0 1))) := by
    rw [mul_sum]
    refine tendsto_finsetSum _ fun i _ => ((((tendsto_const_div_atTop_nhds_zero_nat _).const_add _).pow _).div_const _).trans_eq (congrArg _ ?_)
    rw [real, mul_left_comm, ball, finrank_real_of_complex, finrank_euclideanSpace]; ring
  filter_upwards [lim.eventually_le_const (mul_lt_mul_of_pos_left sum det), eventually_gt_atTop 0] with n few pn
  choose s all card using fun i => exists_monomials (ι := ι) (π * n * (r i / m) ^ 2) (by positivity)
  refine ⟨fun i => s i.1, y, ?_, fun f th B bound a zero z l => ?_⟩
  · calc _ ≤ ∑ i : γ × (Fin (2 * Fintype.card ι) → ZMod m), _ := sum_le_sum fun i _ => card i.1
      _ = n ^ Fintype.card ι * ∑ i, (π * r i ^ 2 + Fintype.card ι * m ^ 2 / n) ^ Fintype.card ι / (Fintype.card ι)! := by
        simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_pi_const, ZMod.card, nsmul_eq_mul, Nat.cast_pow, pow_mul, mul_sum, ← mul_div_assoc, ← mul_pow]
        congr! 3; field
      _ ≤ _ := by grw [few, Torus.vol_nsmul, Torus.vol]; exact le_of_eq (by ring)
  have wt (z) : weight (n • H) z = (exp (π * n * ‖Q z‖ ^ 2 / 2))⁻¹ := by
    rw [weight, ← Real.exp_neg, ← sq, herm, smul_mulVec, dotProduct_smul, ← herm]; simp; ring
  have her : (n • H).IsHermitian := p.isHermitian.smul (by simp [IsSelfAdjoint])
  have := pr (cl (Λ.mkQ a)).1
  replace l : ‖Q z‖ ≤ c / q := (up z).trans (mul_le_mul_of_nonneg_left l pc.le)
  have per := norm_shift (f := f) her (A.emb (v (Λ.mkQ a) - a)) (z + A.emb a)
  rw [th.2 (v (Λ.mkQ a) - a) ((Submodule.Quotient.eq Λ).1 (hv _)), ← norm_shift her,
    show z + A.emb a + A.emb (v (Λ.mkQ a) - a) = z + (A.emb (v (Λ.mkQ a)) - y (cl (Λ.mkQ a))) + y (cl (Λ.mkQ a)) by rw [map_sub]; abel, ← norm_shift her] at per
  generalize Λ.mkQ a = a' at *
  have small := schwarz Q (differentiable_shift th.1 (n • H) (y (cl a'))) (B := B) (n := π * n) (ρ := r (cl a').1 / m) (θ := (1 + θ) / 2) (by positivity) (by positivity)
    (by linarith) (fun w => by rw [← mul_inv_le_iff₀ (by positivity), ← wt, norm_shift her]; exact bound _) (fun d h => zero d (all _ d h))
    (z := z + (A.emb (v a') - y (cl a'))) (by grw [map_add, norm_add_le, l, near, ← le, ← C₃ (cl a').1]; exact le_of_eq (by field))
  have pB : 0 ≤ B := (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans (bound 0)
  rw [Real.exp_sub, mul_div_left_comm, ← inv_mul_le_iff₀ (by positivity), ← wt, mul_comm, ← per, wt, mul_inv_le_iff₀ (by positivity), div_mul_eq_mul_div, mul_div_assoc,
    ← Real.exp_sub] at small
  grw [small, l]; gcongr B * exp (?_ - ?_)
  · grw [← C₁]; exact le_of_eq (by ring)
  · grw [← C₄ (cl a').1]; exact le_of_eq (by field)

end SteinbergForms.Theta.Many
