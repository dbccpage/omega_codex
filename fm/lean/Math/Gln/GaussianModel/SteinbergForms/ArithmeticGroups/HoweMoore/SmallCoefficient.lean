import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HoweMoore.Sectors
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HoweMooreMixing

noncomputable section

namespace SteinbergForms.Howe

open Filter Topology MeasureTheory IsLattice Submodule
open Matrix.SpecialLinearGroup (transvection)
open SteinbergRankThree.Howe (Bdd)
open scoped MatrixGroups RealInnerProductSpace

set_option linter.unusedSectionVars false

section
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group H]

theorem rep_mul (π : H →* E →ₗᵢ[ℝ] E) (a b x) : π (a * b) x = π a (π b x) := by rw [map_mul]; rfl

theorem inner_rep_inv (π : H →* E →ₗᵢ[ℝ] E) (a x y) : ⟪π a⁻¹ x, y⟫ = ⟪x, π a y⟫ := by rw [← (π a).inner_map_map, ← rep_mul]; simp

def displacement (π : H →* E →ₗᵢ[ℝ] E) (x : E) : GroupSeminorm H where
  toFun g := dist (π g x) x
  map_one' := by simp
  mul_le' a b := by rw [rep_mul, add_comm, ← (π a).dist_map (π b x)]; exact dist_triangle ..
  inv' a := by rw [← (π a).dist_map, ← rep_mul, dist_comm]; simp

variable [Base] [CompleteSpace E] {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {i j : Fin n} {r : K}
  (π : SL(n, K) →* E →ₗᵢ[ℝ] E) (cont : ∀ x, Tendsto (π · x) (𝓝 1) (𝓝 x)) (h : i ≠ j) (l : 1 < ‖r‖)
include cont l

theorem exists_sector : ∃ (W : Submodule ℝ E) (_ : W.HasOrthogonalProjection), (∀ t, 1 ≤ ‖t‖ → ∀ x ∈ W, ∀ y ∈ W, ⟪π (transvection h.symm t) x, y⟫ = 0) ∧
    ∀ x y, (∀ z, (∀ g, π g z = z) → ⟪z, x⟫ = 0) → ⟪π (transvection h r) (Wᗮ.starProjection x), Wᗮ.starProjection y⟫ = 0 := by
  obtain ⟨k, ki, kj⟩ := exists_third_index i j
  replace ki := ki.symm
  let ρ : AddChar (Fin n → K) (E →ₗᵢ[ℝ] E) := AddChar.toMonoidHomEquiv.symm (π.comp (.mk' (fun r => shear k r.toAdd) fun _ _ => shear_add ..))
  have ap v : ρ v = π (shear k v) := rfl
  have s {i j} (h : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) (t : K) : Shears ρ (π (transvection h t)) (Pi.single i 1) (Pi.single j 1) (-t) := by
    refine ⟨fun y => ⟨π (transvection h t)⁻¹ y, by simp [← rep_mul]⟩, fun c x => ?_, fun c x => ?_⟩ <;>
    · simp only [ap, ← rep_mul]
      congr 2; ext a b
      simp only [SLn.transvection_mul_apply, SLn.mul_transvection_apply, shear_apply, Pi.smul_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul]
      grind
  refine ⟨sector K ρ (Pi.single j 1) (Pi.single i 1), inferInstance, fun t e x p y q => (s h.symm kj ki t).inner_sector (by rwa [norm_neg]) p q, fun x y o => ?_⟩
  have e (t : K) : ρ (t • Pi.single j 1) = π (transvection kj t) := by
    rw [ap]; congr 1; ext a b
    simp only [SLn.transvection_apply, shear_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    grind
  refine (s h ki kj r).inner_outside (by rwa [norm_neg]) (by simp only [e]; exact (cont _).comp (tendsto_transvection kj)) (fun z f => ?_)
    (starProjection_apply_mem ..) (starProjection_apply_mem ..)
  have all g : π g z = z := dist_eq_zero.1 <|
    seminorm_eq_zero (ν := displacement π z) (tendsto_iff_dist_tendsto_zero.1 (cont z)) kj (fun t => dist_eq_zero.2 (e t ▸ f t)) g
  rw [inner_proj, o z all]
  rw [orthogonal_closure, ← iInf_orthogonal]
  exact (Submodule.mem_iInf _).2 fun c u m => inner_left_of_mem_orthogonal (K := fixed K ρ _) (fun _ _ => all _) m.2

theorem exists_inner_le {N : ℕ} {C ε : ℝ} (pos : 0 ≤ ε) (big : 4 * C ^ 4 < N * ε ^ 2) (unit : ∀ a < N, ∀ b < N, a ≠ b → ‖(a - b : K)‖ = 1)
    {x y : E} (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ C) (o : ∀ z, (∀ g, π g z = z) → ⟪z, x⟫ = 0) :
    ∃ t < N, |⟪π ((transvection h.symm (t : K))⁻¹ * transvection h r * transvection h.symm (t : K)) x, y⟫| ≤ ε := by
  obtain ⟨W, _, p, q⟩ := exists_sector π cont h l
  let u (t : ℕ) := transvection h.symm (t : K)
  have bessel {x} (hx : ‖x‖ ≤ C) : ∑ t ∈ .range N, ‖W.starProjection (π (u t) x)‖ ^ 2 ≤ C ^ 2 := by
    let z t := π (u t)⁻¹ (W.starProjection (π (u t) x))
    have a t : ⟪z t, x⟫ = ‖W.starProjection (π (u t) x)‖ ^ 2 := by
      rw [inner_rep_inv, ← real_inner_self_eq_norm_sq, inner_proj (starProjection_apply_mem ..)]
    have b t (m : t ∈ Finset.range N) : ⟪z t, ∑ s ∈ .range N, z s⟫ = ‖W.starProjection (π (u t) x)‖ ^ 2 := by
      rw [inner_sum, Finset.sum_eq_single_of_mem t m fun s k ne => ?_, real_inner_self_eq_norm_sq, LinearIsometry.norm_map]
      have : u t * (u s)⁻¹ = transvection h.symm (t - s : K) := mul_inv_eq_of_eq_mul (by simp [u, ← Matrix.SpecialLinearGroup.transvection_add])
      rw [inner_rep_inv, ← rep_mul, real_inner_comm, this]
      exact p _ (unit t (by simpa using m) s (by simpa using k) ne.symm).ge _ (starProjection_apply_mem ..) _ (starProjection_apply_mem ..)
    have := sq_nonneg ‖∑ t ∈ .range N, z t - x‖
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, sum_inner, sum_inner, Finset.sum_congr rfl b] at this
    simp only [a] at this
    nlinarith [norm_nonneg x]
  obtain ⟨t, m, lt⟩ := Finset.exists_lt_of_sum_lt (s := .range N) (g := fun _ => ε ^ 2)
    (f := fun t => 2 * C ^ 2 * (‖W.starProjection (π (u t) x)‖ ^ 2 + ‖W.starProjection (π (u t) y)‖ ^ 2)) <| by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      nlinarith [bessel hx, bessel hy, sq_nonneg C]
  refine ⟨t, by simpa using m, show |⟪π ((u t)⁻¹ * _ * u t) x, y⟫| ≤ ε from ?_⟩
  rw [rep_mul, rep_mul, inner_rep_inv]
  specialize q (π (u t) x) (π (u t) y) fun z f => by rw [← inner_rep_inv, f, o z f]
  rw [← (π (u t)).norm_map] at hx hy
  generalize π (u t) x = x', π (u t) y = y', π (transvection h r) = g at hx hy q lt
  have a := (abs_real_inner_le_norm (g (W.starProjection x')) (Wᗮ.starProjection y')).trans
    (mul_le_mul_of_nonneg_left ((Wᗮ.norm_starProjection_apply_le _).trans hy) (norm_nonneg _))
  have b := (abs_real_inner_le_norm (g x') (W.starProjection y')).trans (mul_le_mul_of_nonneg_right ((g.norm_map _).trans_le hx) (norm_nonneg _))
  have e : ⟪g x', y'⟫ = ⟪g (W.starProjection x'), Wᗮ.starProjection y'⟫ + ⟪g x', W.starProjection y'⟫ := by
    simp only [starProjection_orthogonal_val, map_sub, inner_sub_left, inner_sub_right] at q ⊢
    linarith
  rw [g.norm_map] at a
  refine (e ▸ abs_add_le ..).trans ((add_le_add a b).trans (le_of_sq_le_sq ?_ pos))
  nlinarith only [lt, sq_nonneg (C * (‖W.starProjection x'‖ - ‖W.starProjection y'‖))]

end

variable {Λ : Type*} {X : Type} [Group Λ] [Countable Λ] [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [MeasureSpace X] [BorelSpace X] [T2Space X]
  [SecondCountableTopology X] [LocallyCompactSpace X] [(volume : Measure X).IsHaarMeasure] [(volume : Measure X).IsMulRightInvariant]
  (d : Λ →* X) [IsLattice d]

theorem exists_retract : ∃ r : X → X, Measurable r ∧ Periodic d r ∧ (∀ x, ∃ γ, r x = d γ * x) ∧ ∀ᵐ x ∂prob d, r x = x := by
  obtain ⟨m, -, h⟩ := domain_spec d
  choose c mem u using h
  refine ⟨fun x => d (c x) * x, fun s k => ?_, fun γ x => ?_, fun x => ⟨_, rfl⟩, Measure.ae_smul_measure ((ae_restrict_mem m).mono fun x h => ?_) _⟩
  · convert MeasurableSet.iUnion fun γ => measurable_const_mul (d γ) (k.inter m)
    exact Set.ext fun x => ⟨fun h => Set.mem_iUnion.2 ⟨_, h, mem x⟩, fun h => (Set.mem_iUnion.1 h).elim fun γ h => by obtain rfl := u x γ h.2; exact h.1⟩
  · simp only [← u x (c (d γ * x) * γ) (by simpa [mul_assoc] using mem _), map_mul, mul_assoc]
  · simp [← u x 1 (by simpa)]

theorem exists_regular : ∃ π : X →* Lp ℝ 2 (prob d) →ₗᵢ[ℝ] Lp ℝ 2 (prob d), (∀ v, Tendsto (π · v) (𝓝 1) (𝓝 v)) ∧
    ∀ (v w : Lp ℝ 2 (prob d)) (f g : X → ℝ), Periodic d f → v =ᵐ[prob d] f → w =ᵐ[prob d] g → ∀ a, ⟪π a v, w⟫ = ∫ x, f (x * a) * g x ∂prob d := by
  obtain ⟨r, m, p, c, e⟩ := exists_retract d
  have per (f : X → ℝ) : Periodic d fun x => f (r x) := fun γ x => congrArg f (p γ x)
  have same (f : X → ℝ) : f =ᵐ[prob d] fun x => f (r x) := e.mono fun x h => congrArg f h.symm
  have mp a : MeasurePreserving (fun x => r (x * a)) (prob d) (prob d) := by
    have k : Measurable fun x => r (x * a) := by fun_prop
    refine ⟨k, Measure.ext fun s h => (measureReal_eq_measureReal_iff).1 ?_⟩
    rw [← integral_indicator_one h, ← integral_indicator_one h, integral_map k.aemeasurable (measurable_one.indicator h).aestronglyMeasurable]
    exact ((per _).integral_mul_right a).trans (integral_congr_ae (same _).symm)
  let T a := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ _ (mp a)
  have ap {v : Lp ℝ 2 (prob d)} {f} (q : Periodic d f) (h : v =ᵐ[prob d] f) a : T a v =ᵐ[prob d] fun x => f (x * a) :=
    (Lp.coeFn_compMeasurePreserving v (mp a)).trans <| ((mp a).quasiMeasurePreserving.ae h).mono fun x h =>
      (c (x * a)).elim fun γ k => h.trans (by rw [k, q])
  let π : X →* Lp ℝ 2 (prob d) →ₗᵢ[ℝ] Lp ℝ 2 (prob d) :=
    { toFun := T
      map_one' := LinearIsometry.ext fun v => Lp.ext ((ap (per v) (same v) 1).trans (by simpa using (same v).symm))
      map_mul' a b := LinearIsometry.ext fun v => Lp.ext <| (ap (per v) (same v) _).trans <| by
        simpa [mul_assoc] using (ap (periodic_mul (per v) b) (ap (per v) (same v) b) a).symm }
  have int (v w : Lp ℝ 2 (prob d)) (f g : X → ℝ) (q : Periodic d f) (h : v =ᵐ[prob d] f) (k : w =ᵐ[prob d] g) a : ⟪π a v, w⟫ = ∫ x, f (x * a) * g x ∂prob d :=
    (real_inner_comm ..).trans (integral_congr_ae ((ap q h a).mul k))
  clear_value π
  refine ⟨π, Lp.induction (by simp) _ (fun c s h _ => ?_) (fun f g _ _ _ a b => by simpa only [map_add] using a.add b)
    ((LipschitzWith.uniformEquicontinuous _ _ fun a => (π a).lipschitz).equicontinuous.isClosed_setOfPred_tendsto continuous_id), int⟩
  have b : Bdd |c| fun x => s.indicator (fun _ => c) (r x) := ⟨(measurable_const.indicator h).comp m, fun _ => norm_indicator_le_norm_self (fun _ => c) _⟩
  have k := (indicatorConstLp_coeFn (p := 2) (hs := h) (hμs := measure_ne_top (prob d) s) (c := c)).trans (same _)
  have t := (tendsto_shift (per _) b).const_mul (|c| * 2) |>.sqrt
  rw [mul_zero, Real.sqrt_zero] at t
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun a => Real.le_sqrt_of_sq_le ?_) t)
  have := b.dist_le (μ := prob d) (b.comp (measurable_mul_const a)).integrable b.integrable
  have u := int _ _ _ _ (per _) k k a
  have o := int _ _ _ _ (per _) k k 1
  simp only [mul_one, map_one, LinearIsometry.coe_one, id, real_inner_self_eq_norm_sq] at o
  simp only [fun x => mul_comm (s.indicator (fun _ => c) (r (x * a)))] at u
  rw [← u, ← o, Real.dist_eq] at this
  rw [norm_sub_sq_real, LinearIsometry.norm_map, shift_apply, Lp.simpleFunc.coe_indicatorConst]
  linarith [(abs_le.1 this).1]

end SteinbergForms.Howe

namespace SteinbergForms

open MeasureTheory IsLattice Howe Filter
open Matrix.SpecialLinearGroup (transvection)
open SteinbergRankThree.Howe (Bdd)
open scoped MatrixGroups RealInnerProductSpace

variable [Base] {B X K : Type} [DivisionRing B] [Algebra F B] [Cyclic B] [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [MeasureSpace X] [BorelSpace X]
  [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [(volume : Measure X).IsHaarMeasure] [(volume : Measure X).IsMulRightInvariant]
  [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K]

theorem DirectFactor.exists_independent (P : DirectFactor X SL(n, K)) (d : Gamma B →* X) [IsArith d] {i j : Fin n} (h : i ≠ j) {r : K} (l : 1 < ‖r‖)
    {N : ℕ} {ε : ℝ} (pos : 0 ≤ ε) (big : 64 < N * ε ^ 2) (unit : ∀ a < N, ∀ b < N, a ≠ b → ‖(a - b : K)‖ = 1)
    {f g : X → ℝ} (p : Periodic d f) (a : Bdd 1 f) (b : Bdd 1 g) : ∃ t < N,
    |∫ x, f (x * P.incl ((transvection h.symm (t : K))⁻¹ * transvection h r * transvection h.symm (t : K))) * g x ∂prob d -
      (∫ x, f x ∂prob d) * ∫ x, g x ∂prob d| ≤ ε := by
  obtain ⟨π, cont, int⟩ := exists_regular d
  have c : Bdd (1 + 1) fun x => f x - ∫ x, f x ∂prob d := ⟨a.meas.sub_const _, fun x =>
    norm_sub_le_of_le (E := ℝ) (a.le x) (by simpa using norm_integral_le_of_norm_le_const (f := f) (ae_of_all (prob d) a.le))⟩
  have q : Periodic d fun x => f x - ∫ x, f x ∂prob d := fun γ x => by simp only [p γ]
  have le {f C} (b : Bdd C f) (h : 0 ≤ C) : ‖(b.memLp (μ := prob d) 2).toLp‖ ≤ C := by
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound h ((b.memLp (μ := prob d) 2).coeFn_toLp.mono fun x e => (congrArg norm e).trans_le (b.le x))
  replace int w g := int _ w _ g q (c.memLp 2).coeFn_toLp
  refine (exists_inner_le (π.comp P.incl) (fun v => (cont v).comp (P.continuous_incl.tendsto' _ _ (map_one _))) h l pos (by linarith) unit
    (le c (by norm_num)) ((le b zero_le_one).trans (by norm_num)) fun z e => ?_).imp fun t k => ⟨k.1, le_of_eq_of_le ?_ k.2⟩
  · have := ((P.mixing d).tendsto q c.meas ⟨_, c.le⟩ ((Lp.memLp z).integrable one_le_two)).comp
      (tendsto_comap_iff.2 (tendsto_id.congr fun m => (P.proj_incl m).symm))
    rw [integral_sub a.integrable (integrable_const _), integral_const, probReal_univ, one_smul, sub_self, zero_mul] at this
    refine tendsto_const_nhds_iff.1 (this.congr fun m => (int z z .rfl _).symm.trans ?_)
    rw [real_inner_comm, ← inner_rep_inv, ← map_inv]
    exact congrArg (⟪·, _⟫) (e _)
  · simp only [MonoidHom.comp_apply, int _ g (b.memLp 2).coeFn_toLp, sub_mul]
    rw [integral_sub ((a.comp (measurable_mul_const _)).mul b.integrable) (b.integrable.const_mul _), integral_const_mul]

theorem eventually_norm_sub_nat (N : ℕ) : ∀ᶠ v : GaussianFoundations.Ideles.Place F in cofinite, ∀ a < N, ∀ b < N, a ≠ b → ‖(a - b : v.adicCompletion F)‖ = 1 :=
  (Set.finite_lt_nat N).eventually_all.2 fun a _ => (Set.finite_lt_nat N).eventually_all.2 fun b _ => eventually_imp_distrib_left.2 fun h => by
    simpa only [map_sub, map_natCast] using GaussianFoundations.Ideles.eventually_norm_eq_one (a := (a - b : F)) (by simpa [sub_eq_zero])

end SteinbergForms
