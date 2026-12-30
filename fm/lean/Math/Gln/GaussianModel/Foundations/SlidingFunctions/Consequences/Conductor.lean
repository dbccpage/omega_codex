import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.Riemann

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Set hiding unit
open Systems hiding frobAt
open Filter Topology Matrix MeasureTheory Module
open Complex (I)
open scoped ContDiff Kronecker
variable {G : Type} [Group G] [TopologicalSpace G] {H : Subgroup G} {φ φ' : G → ℂ} {η : ℝ → ℝ} {z z' : ℝ → ℕ} {d d' r r' : ℕ} {F F' : ℂ → ℂ}

theorem zerosAt_eq (h : DifferentiableOn ℂ F {s | 0 < s.re}) (h' : DifferentiableOn ℂ F' {s | 0 < s.re})
    (e : ∀ s : ℂ, 1 < s.re → F s / (s - 1) ^ r = F' s / (s - 1) ^ r') : zerosAt F = zerosAt F' := funext fun t => by
  have o := Zeros.LFun.isOpen_re
  have p : 0 < (1 / 2 + t * I : ℂ).re := by simp
  have a (r : ℕ) (s : ℂ) : AnalyticAt ℂ (fun s : ℂ => (s - 1) ^ r) s := by fun_prop
  have eq := ((h.analyticOnNhd (o 0)).mul fun s _ => a r' s).eqOn_of_preconnected_of_eventuallyEq ((h'.analyticOnNhd (o 0)).mul fun s _ => a r s)
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by simp) (eventually_of_mem ((o 1).mem_nhds (by simp)) fun s l =>
      have n : s - 1 ≠ 0 := Complex.slitPlane_ne_zero (Zeros.LFun.slit l).2; (div_eq_div_iff (pow_ne_zero _ n) (pow_ne_zero _ n)).1 (e s l))
  have order {F : ℂ → ℂ} (h : DifferentiableOn ℂ F {s | 0 < s.re}) (r : ℕ) :
      analyticOrderAt (fun s => F s * (s - 1) ^ r) (1 / 2 + t * I) = analyticOrderAt F (1 / 2 + t * I) :=
    (analyticOrderAt_mul (h.analyticOnNhd (o 0) _ p) (a r _)).trans (by
      rw [(a r _).analyticOrderAt_eq_zero.2 (pow_ne_zero _ (by norm_num [Complex.ext_iff])), add_zero])
  exact congrArg ENat.toNat (order h r' ▸ order h' r ▸ analyticOrderAt_congr (eq.eventuallyEq_of_mem ((o 0).mem_nhds p)))

theorem IsLFunction.zerosAt_eq {k : Type} [Field k] [NumberField k] {good α} (h : IsLFunction (k := k) good α d r F) (h' : IsLFunction good α d' r' F') :
    zerosAt F = zerosAt F' := Consequences.zerosAt_eq h.holomorphic h'.holomorphic fun s l => (h.hasProd s l).unique (h'.hasProd s l)

def modulatedFunction (η : ℝ → ℝ) (c t ξ : ℝ) : ℂ := (η ξ * Real.exp (-ξ / 2) * c : ℝ) * Complex.exp ((-t * ξ : ℝ) * I)

theorem contDiff_and_hasCompactSupport_wave (h : IsWindow η) (c t) : ContDiff ℝ ∞ (modulatedFunction η c t) ∧ HasCompactSupport (modulatedFunction η c t) :=
  have := h.smooth
  ⟨(Complex.ofRealCLM.contDiff.comp (f := fun ξ => η ξ * Real.exp (-ξ / 2) * c) (by fun_prop)).mul
    ((Complex.ofRealCLM.contDiff.comp (f := fun ξ => -t * ξ) (by fun_prop)).mul contDiff_const).cexp,
    (h.compact.mul_right.mul_right.comp_left Complex.ofReal_zero).mul_right⟩

theorem transform_truncatedCharacter (h : IsWindow η) (c t γ) : (transform (modulatedFunction η c t) γ).re = cosine η (γ - t) * c := by
  rw [transform, ← RCLike.re_to_complex, ← integral_re, cosine, ← integral_mul_const]
  · congr 1; ext ξ; simp only [modulatedFunction, mul_assoc, ← Complex.exp_add, RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.exp_re]
    simp [neg_div, Real.exp_neg, inv_mul_eq_div, neg_add_eq_sub, sub_mul]; left; field_simp
  · exact ((contDiff_and_hasCompactSupport_wave h c t).1.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport (contDiff_and_hasCompactSupport_wave h c t).2.mul_right

def near (η : ℝ → ℝ) (z : ℝ → ℕ) (t : ℝ) : ℝ := ∑' γ, z γ * cosine η (γ - t)

theorem near_nonneg (h : IsWindow η) (z t) : 0 ≤ near η z t := tsum_nonneg fun _ => mul_nonneg (Nat.cast_nonneg _) (h.cosine_nonneg _)

theorem near_le (h : IsWindow η) {a d r} (o : Zeros.Zeta.Obeys a d r z) :
    ∃ C, ∀ t, (Summable fun γ => z γ * cosine η (γ - t)) ∧ near η z t ≤ C * Real.log (2 + |t|) := by
  obtain ⟨C, count⟩ := exists_count o
  obtain ⟨D, decay⟩ := transform_decay (contDiff_and_hasCompactSupport_wave h 1 0).1 (contDiff_and_hasCompactSupport_wave h 1 0).2
  have : 0 ≤ D := le_trans (by positivity) (decay 0)
  refine ⟨D * C, fun t => ?_⟩
  have n (γ) := mul_nonneg (z γ).cast_nonneg (h.cosine_nonneg (γ - t))
  suffices le : ∀ s, ∑ γ ∈ s, z γ * cosine η (γ - t) ≤ D * C * Real.log (2 + |t|) from ⟨summable_of_sum_le n le, Real.tsum_le_of_sum_le n le⟩
  intro s
  grw [mul_assoc, ← count t s, Finset.mul_sum]
  refine Finset.sum_le_sum fun γ _ => ?_
  grw [← decay (γ - t), ← Complex.re_le_norm, transform_truncatedCharacter h]; exact le_of_eq (by rw [sub_zero]; field_simp)

theorem triangle {x y : ℂ} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) : 3 - 2 * x.re - 2 * y.re + (x * y).re ∈ Icc 0 8 := by
  have re {x : ℂ} (a : ‖x‖ ≤ 1) := abs_le.1 (x.abs_re_le_norm.trans a)
  have sq {x : ℂ} (a : ‖x‖ ≤ 1) : x.re * x.re + x.im * x.im ≤ 1 := x.normSq_eq_norm_sq.trans_le (pow_le_one₀ (norm_nonneg x) a)
  exact ⟨by rw [Complex.mul_re]; nlinarith [sq a, sq b, sq_nonneg (x.im - y.im), sq_nonneg (x.re + y.re - 2)],
    by linarith [(re a).1, (re b).1, (re ((norm_mul_le_of_le a b).trans_eq (one_mul 1))).2]⟩

structure IsUnitary (H : Subgroup G) (φ : G → ℂ) (d : ℕ) : Prop where
  isChar : IsChar H φ
  continuous : Continuous φ
  one : φ 1 = d
  pos : 0 < d
  le (g) : ‖φ g‖ ≤ d

theorem IsUnitary.mul (h : IsUnitary H φ d) (k : IsUnitary H φ' d') : IsUnitary H (φ * φ') (d * d') :=
  ⟨h.1.mul k.1, h.2.mul k.2, by simp [h.one, k.one], mul_pos h.pos k.pos, fun g => Nat.cast_mul (α := ℝ) d d' ▸ norm_mul_le_of_le (h.le g) (k.le g)⟩

variable [IsTopologicalGroup G]

theorem isUnitary_unit (o : IsOpen (H : Set G)) : IsUnitary H (unit H) 1 :=
  ⟨isChar_unit, continuous_extend o (fun _ => unit_of_notMem) (by simpa using continuous_const), by simp, one_pos, fun g => by by_cases m : g ∈ H <;> simp [m]⟩

protected theorem IsUnitary.induce [i : H.FiniteIndex] (h : IsUnitary H φ d) : IsUnitary ⊤ (induce H ⊤ φ) (H.index * d) :=
  have c := card_reps (relIndex_ne_zero H ⊤)
  ⟨h.1.induce le_top, (continuous_finsetSum _ fun g _ => h.2.comp (by fun_prop)).congr fun _ => induce_apply.symm, by simp [induce_apply, c, h.one],
    mul_pos (Nat.pos_of_ne_zero i.1) h.pos, fun g => by rw [induce_apply]; exact (norm_sum_le_of_le _ fun _ _ => h.le _).trans (by simp [c])⟩

namespace Lift
variable (𝒢 : Lift G)

def zeros (φ : G → ℂ) : ℝ → ℕ := Classical.epsilon (𝒢.HasFormula φ)

omit [IsTopologicalGroup G] in
variable {𝒢} in
theorem HasFormula.zeros_eq (h : 𝒢.HasFormula φ z) : 𝒢.zeros φ = z := by
  obtain ⟨a, o, e⟩ : 𝒢.HasFormula φ (𝒢.zeros φ) := Classical.epsilon_spec ⟨z, h⟩
  obtain ⟨a', o', e'⟩ := h
  obtain ⟨N, e⟩ := eventually_atTop.1 (e.and e')
  obtain ⟨F, prod, holo, -, order, -⟩ := exists_completed o.formula N
  obtain ⟨F', prod', holo', -, order', -⟩ := exists_completed o'.formula N
  simpa only [funext_iff, zerosAt, analyticOrderNatAt, order, order', ENat.toNat_natCast] using zerosAt_eq holo holo' fun s l =>
    (prod s l).unique ((prod' s l).congr_fun fun p => congrArg _ (tsum_congr fun j => by rw [(e p p.2.2).1 p.2.1 j j.2, (e p p.2.2).2 p.2.1 j j.2]))

def conductor (η : ℝ → ℝ) (H : Subgroup G) (φ : G → ℂ) (d : ℕ) (t : ℝ) : ℝ := near η (𝒢.zeros (induce H ⊤ φ)) t / (H.index * d : ℕ)

theorem conductor_mul [𝒢.Analytic] (w : IsWindow η) : ∃ C, ∀ {H : Subgroup G} [H.FiniteIndex] {φ φ' d d'}, IsOpen (H : Set G) → IsUnitary H φ d →
    IsUnitary H φ' d' → ∀ t t', 𝒢.conductor η H (φ * φ') (d * d') (t + t') ≤ 2 * 𝒢.conductor η H φ d t + 2 * 𝒢.conductor η H φ' d' t' + C := by
  let B (ξ) := η ξ * Real.exp (-ξ / 2) * 8
  refine ⟨(∫ ξ, B ξ) + ∫ ξ, Real.exp ξ * B ξ, fun {H i φ φ' d d'} o h h' t t' => ?_⟩
  have card := (card_reps (relIndex_ne_zero H ⊤)).trans H.relIndex_top_right
  have := Nat.pos_of_ne_zero i.1; have := h.pos; have := h'.pos
  let ψ := ![unit H, φ, φ', φ * φ']
  have u : ∀ i, IsUnitary H (ψ i) (![1, d, d', d * d'] i) := Fin.forall_fin_succ.2 ⟨isUnitary_unit o, Fin.forall_fin_succ.2 ⟨h, Fin.forall_fin_two.2 ⟨h', h.mul h'⟩⟩⟩
  obtain ⟨z, formula, max⟩ := Analytic.out (𝒢 := 𝒢) (fun i => induce H ⊤ (ψ i)) fun i => ⟨(u i).induce.1, (u i).induce.2⟩
  let f (i) := modulatedFunction η (![(3 : ℝ), -2 / d, -2 / d', 1 / (d * d')] i / H.index) (![0, t, t', t + t'] i)
  have := max f B (fun _ => contDiff_and_hasCompactSupport_wave w _ _) (by have := w.smooth.continuous; fun_prop) w.compact.mul_right.mul_right (fun ξ g => ?_) ?_
  · simp only [f, transform_truncatedCharacter w, ← mul_assoc, tsum_mul_right, ← (formula _).zeros_eq, ← near.eq_1, Fin.sum_univ_four, ψ, Matrix.cons_val] at this
    have p := mul_nonneg (near_nonneg w (𝒢.zeros (induce H ⊤ (unit H))) 0) (show (0 : ℝ) ≤ 3 / H.index by positivity)
    simp only [conductor, Nat.cast_mul]; linear_combination this + p
  · have p : 0 ≤ η ξ * Real.exp (-ξ / 2) / H.index := by have := w.nonneg ξ; positivity
    have each (g) : ∑ i, (f i ξ * ψ i g).re ∈ Icc 0 (η ξ * Real.exp (-ξ / 2) / H.index * 8) := by
      by_cases m : g ∈ H
      swap; simpa [(u _).1.eq_zero m]
      have le {φ d} (h : IsUnitary H φ d) (t : ℝ) : ‖(d : ℝ)⁻¹ • (Complex.exp ((-t * ξ : ℝ) * I) * φ g)‖ ≤ 1 := by
        grw [norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, h.le]; simp [h.pos.ne']
      have T := triangle (le h t) (le h' t')
      convert mem_Icc.2 ⟨mul_nonneg p T.1, mul_le_mul_of_nonneg_left T.2 p⟩ using 1
      simp only [f, ψ, modulatedFunction, Fin.sum_univ_four, Matrix.cons_val, unit_of_mem m, neg_add, add_mul, Complex.ofReal_add, Complex.exp_add, neg_zero, zero_mul,
        Complex.ofReal_zero, Complex.exp_zero, Pi.mul_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.smul_re,
        Complex.smul_im, smul_eq_mul, Complex.one_re, Complex.one_im]
      ring
    simp only [induce_apply, Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    exact ⟨Finset.sum_nonneg fun _ _ => (each _).1, (Finset.sum_le_sum fun _ _ => (each _).2).trans_eq (by simp [card, B]; field_simp)⟩
  · simp only [(u _).induce.one]; simp [f, modulatedFunction, Fin.sum_univ_four, -Complex.ofReal_div]; field_simp; ring

variable [Calculus] [Weights] [𝒢.IsDense] {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ} {S : System k ℓ}

variable {𝒢} in
theorem Gives.isUnitary [𝒢.Carries ι] {U : Motive S ι} {w} (h : 𝒢.Gives k.fixingSubgroup U.char w φ) : IsUnitary (𝒢.pre k.fixingSubgroup) φ U.d := by
  refine ⟨h.1, h.2, by simp [h.one, char_one], U.irreducible.1, fun g => ?_⟩
  obtain ⟨π, m, -⟩ := Carries.out (𝒢 := 𝒢) U
  obtain ⟨_, -, pure⟩ := PureMotives.exists_weight U.isMotive
  rw [(h.unique (m.gives pure)).1, char]; split
  exacts [(norm_sum_le_of_le _ fun i _ => entry_norm_bound_of_unitary (π _).2 i i).trans (by simp), by simp]

end Lift

theorem conductorOfProduct [Calculus] [Weights] (𝒢 : Lift G) [𝒢.IsDense] [𝒢.Analytic] [∀ ℓ [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ), 𝒢.Carries ι] :
    ConductorOfProduct := fun η win => by
  obtain ⟨C, mul⟩ := 𝒢.conductor_mul win
  have formula {φ : G → ℂ} {d} (h : IsUnitary ⊤ φ d) : 𝒢.HasFormula φ (𝒢.zeros φ) := Classical.epsilon_spec (𝒢.exists_formula ⟨h.1, h.2⟩)
  have le {φ : G → ℂ} {d} (h : IsUnitary ⊤ φ d) := near_le win (formula h).choose_spec.1
  have one := isUnitary_unit (H := (⊤ : Subgroup G)) isOpen_univ
  obtain ⟨D, zeta⟩ := le one.induce
  refine ⟨6 * |C| + 4 * |D|, fun k _ ℓ ℓ' _ _ S S' ι ι' U U' r r' F F' L L' => ?_⟩
  obtain ⟨w, φ, g, pure, h⟩ := 𝒢.exists_has U
  obtain ⟨w', φ', g', pure', h'⟩ := 𝒢.exists_has U'
  have u := g.isUnitary; have u' := g'.isUnitary
  have e := (h.exists_isLFunction (formula u.induce) S.eventually_goodAt).elim fun _ e => (L.zerosAt_eq e.1).trans e.2
  have e' := (h'.exists_isLFunction (formula u'.induce) S'.eventually_goodAt).elim fun _ e => (L'.zerosAt_eq e.1).trans e.2
  let ρ : k.fixingSubgroup →* Matrix _ _ ℂ := ⟨⟨fun σ => U.ρ σ ⊗ₖ U'.ρ σ, by simp⟩, by simp [mul_kronecker_mul]⟩
  have prod : char ρ = U.char * U'.char := char_eq (by simp +contextual [char_of_notMem]) fun σ => (trace_kronecker ..).trans (by simp)
  have good := S.eventually_goodAt.and S'.eventually_goodAt
  obtain ⟨F'', L'', e''⟩ := (Lift.Gives.has (ℓ := ℓ) (ρ := ρ) (prod ▸ g.mul g')
    ((U.isMotive.eventually_good.and U'.isMotive.eventually_good).mono fun p h prime => prod ▸ (h.1 prime).mul ⟨prime, (h.1 prime).ne, (h.2 prime).le⟩)
    (good.mono fun 𝔭 h z m => by
      rw [← eigen_char, prod, (isChar_char U.ρ).eigen_mul (frobAt 𝔭).2 (isChar_char U'.ρ)] at m
      simp only [Multiset.mem_bind, Multiset.mem_map, eigen_char] at m
      obtain ⟨a, i, b, j, rfl⟩ := m
      rw [norm_mul, pure 𝔭 _ h.1 (Ideals.isFrobAt_frobAt 𝔭) a i, pure' 𝔭 _ h.2 (Ideals.isFrobAt_frobAt 𝔭) b j, Int.cast_add, add_div,
        Real.rpow_add (mod_cast two_pos.trans_le (two_le_normOf 𝔭))])).exists_isLFunction (formula (u.mul u').induce) good
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at L''
  have sum {φ : G → ℂ} {d} (h : IsUnitary ⊤ φ d) (t) := ((le h).choose_spec t).1
  refine ⟨_, F'', L'', by simpa [e, e', e''] using ⟨sum u.induce, sum u'.induce, sum (u.mul u').induce⟩, ?_⟩
  simp only [lowZeros, ZeroCountNearHeightLE, e, e', e'', IntermediateField.finrank_eq_fixingSubgroup_index, ← 𝒢.index_pre, ← near.eq_1, ← Lift.conductor.eq_1]
  have main := mul (𝒢.isOpen_pre k.fixingSubgroup_isOpen) u u'
  refine ⟨fun t t' => by linarith [main t t', le_abs_self C, abs_nonneg C, abs_nonneg D], fun t s close => ?_⟩
  refine (Finset.sum_le_sum fun γ m => le_mul_of_one_le_right (Nat.cast_nonneg _) (win.one_le (close γ m))).trans
    (((sum (u.mul u').induce t).sum_le_tsum s fun _ _ => mul_nonneg (Nat.cast_nonneg _) (win.cosine_nonneg _)).trans ?_)
  rw [← Nat.cast_mul, ← Nat.cast_mul, ← div_le_iff₀' (mod_cast (u.mul u').induce.pos), ← near, ← Lift.conductor]
  have twist := mul isOpen_univ u.induce one 0 t
  have same (t) : 𝒢.conductor η ⊤ (induce (𝒢.pre k.fixingSubgroup) ⊤ φ) ((𝒢.pre k.fixingSubgroup).index * U.d) t = 𝒢.conductor η (𝒢.pre k.fixingSubgroup) φ U.d t := by
    have := induce_mul (H := ⊤) (f := unit ⊤) u.induce.1.mem_classes
    rw [induce_unit, unit_top, one_mul, Subgroup.relIndex_self, one_smul, one_mul] at this
    rw [Lift.conductor, this, Subgroup.index_top, one_mul]; rfl
  rw [show induce _ ⊤ φ * unit ⊤ = _ by rw [unit_top, mul_one], mul_one, same, same, zero_add] at twist
  have z : 𝒢.conductor η ⊤ (unit ⊤) 1 t ≤ D * Real.log (2 + |t|) := by simpa [Lift.conductor] using (zeta t).2
  have l : 1 / 2 ≤ Real.log (2 + |t|) := by grw [← abs_nonneg t, add_zero]; linarith [Real.log_two_gt_d9]
  have p : 0 ≤ 𝒢.conductor η (𝒢.pre k.fixingSubgroup) φ' U'.d 0 := div_nonneg (near_nonneg win ..) (Nat.cast_nonneg _)
  nlinarith [add_zero t ▸ main t 0, le_abs_self C, le_abs_self D, abs_nonneg C]

end GaussianFoundations.SlidingFunctions.Consequences
