import Gln.GaussianModel.SteinbergForms.Minors.Currents.LeafTiling

noncomputable section
namespace SteinbergForms.Minors
open SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Picard SteinbergForms.Lam Set Filter
open SteinbergRankThree.Bundles (IsTrop IsVertical IsUnitFn lg rpow_logNorm ell_rpow_strictMono)
open SteinbergForms.Hs (barycentricCoordinate)
open scoped NNReal MatrixGroups

variable [Datum] {ι P : Type} [Leaf P] {γ : ι → Γ} {z : ι → Hs₂} {p : Spot ι}

theorem isUnitFn_form {y : P → Hs m} (h : IsFn ⊥ y) {a : Row m} (n : a ≠ 0) : IsUnitFn fun z => (y z).form a :=
  ⟨SteinbergForms.Hs.isFn_form h a, SteinbergForms.Hs.isFn_form_inv h a, by simp [n]⟩

theorem isTropical_tentFunction (k : Fin (m + 1)) : IsTrop (barycentricCoordinate k) := by
  let y := SteinbergForms.Hs.corner k
  have t {a : Row m} (n : a ≠ 0) : IsTrop fun z : Hs m => lg (y.form a) - lg (z.form a) := by
    obtain ⟨c, e⟩ := (SteinbergForms.Hs.isVertex_corner k).exists_nnnorm a
    obtain ⟨i, f⟩ := exists_int_logb c
    rw [show lg (y.form a) = i from (congrArg lb e).trans f]; exact (IsTrop.intCast i).sub (.lg (isUnitFn_form isFn_id n))
  refine IsTrop.one.sub (.of_greatest (f := fun (a : Row m × Row m) z => lg (y.form a.1) - lg (z.form a.1) - (lg (y.form a.2) - lg (z.form a.2))) fun R => ?_)
  obtain ⟨S, n, h⟩ := exists_ratio_eq m (R + 1)
  replace n {a} (s : a ∈ S) := ne_of_mem_of_not_mem s n
  refine ⟨_, S.finite_toSet.prod S.finite_toSet, fun a s => (t (n s.1)).sub (t (n s.2)), fun z r => ?_⟩
  have pos {a} (s : a ∈ S) (y z : Hs m) : 0 < ‖y.form a / z.form a‖₊ := nnnorm_pos.2 (by simpa using n s)
  have e {a b} (s : a ∈ S) (t : b ∈ S) : lg (y.form a) - lg (z.form a) - (lg (y.form b) - lg (z.form b)) = lb (‖y.form a / z.form a‖₊ * ‖z.form b / y.form b‖₊) := by
    rw [lb_mul (pos s ..) (pos t ..)]; simp [lb, lg, Real.logb_div, n s, n t]; ring
  have u : y ∈ region _ (R + 1) := region_mono (by omega) (SteinbergForms.Hs.over_corner k).mem_region
  obtain ⟨⟨a, s, p⟩, b, t, q⟩ := And.intro (h y u z (region_mono R.le_succ r)) (h z (region_mono R.le_succ r) y u)
  refine ⟨fun a s => (e s.1 s.2).trans_le ((SteinbergRankThree.Bundles.logb_le_iff (mul_pos (pos s.1 ..) (pos s.2 ..)) (spread_pos y z)).2 (SteinbergForms.Lam.le_spread ..)), (a, b), ⟨s, t⟩,
    le_of_le_of_eq ((SteinbergRankThree.Bundles.logb_le_iff (spread_pos y z) (mul_pos (pos s ..) (pos t ..))).2 ?_) (e s t).symm⟩
  have l {y z : Hs m} {a} (h : ratio y z ≤ size y a / size z a) (b) : ‖y.form b / z.form b‖₊ ≤ ‖y.form a / z.form a‖₊ := by
    replace h := (NNReal.div_le_of_le_mul (size_le_ratio y z b)).trans h
    simp only [size, mul_div_mul_comm, ← nnnorm_div] at h
    exact le_of_mul_le_mul_right h (div_pos (NNReal.rpow_pos (canon_pos y)) (NNReal.rpow_pos (canon_pos z)))
  exact mul_le_mul' (ciSup_le (l p)) (ciSup_le (l q))

def spot (z : ι → Hs₂) : Spot ι := (exists_above_smul z).choose_spec.choose

theorem Above.spot (h : Above (γ • z) p) : spot z = p := (h.unique (exists_above_smul z).choose_spec.choose_spec).1

theorem Above.mem_stab (h : Above (γ • z) p) {δ : ι → Γ} {j : ι × Fin 2} {k} (t : 0 < barycentricCoordinate k ((δ • z) j.1 j.2)) : mats (δ * γ⁻¹) j ∈ SteinbergForms.Hs.stab k :=
  (h j).mem_stab_of_pos (by rwa [← mats_smul, mul_smul, inv_smul_smul])

theorem IsPiecewiseLinear₃.exists_isTrop {f : P → ℝ} (h : IsPiecewiseLinear₃ {f | IsTrop f} f) : ∃ k : ℕ, k ≠ 0 ∧ IsTrop fun z => k * f z := by
  induction h with
  | one => exact ⟨1, one_ne_zero, by simpa using IsTrop.one⟩
  | of_mem h => exact ⟨1, one_ne_zero, by simpa⟩
  | smul c _ h =>
    obtain ⟨k, n, h⟩ := h
    exact ⟨c.den * k, by simpa, by convert h.int_mul c.num using 2; rw [Rat.cast_def]; push_cast; field_simp⟩
  | add _ _ h k =>
    obtain ⟨⟨i, a, h⟩, j, b, k⟩ := And.intro h k
    exact ⟨i * j, by simp [a, b], by convert (h.nat_mul j).add (k.nat_mul i) using 2; push_cast; ring⟩
  | sup _ _ h k =>
    obtain ⟨⟨i, a, h⟩, j, b, k⟩ := And.intro h k
    exact ⟨i * j, by simp [a, b], by convert (h.nat_mul j).sup (k.nat_mul i) using 2; rw [mul_max_of_nonneg _ _ (by positivity)]; push_cast; ring_nf⟩

variable [Fintype ι]

theorem isFn_half (j : ι × Fin 2) : IsFn ⊥ fun z : ι → Hs₂ => z j.1 j.2 := (isFn_apply j.2).comp (isFn_apply j.1)

theorem isTrop_spot (j k) : IsTrop fun z : ι → Hs₂ => spot z j k :=
  .of_greatest (f := fun (γ : ι → Γ) z => barycentricCoordinate k ((γ • z) j.1 j.2)) fun R => by
    obtain ⟨s, h⟩ := exists_above_finset (ι := ι) R
    refine ⟨s, s.finite_toSet, fun γ _ => ((isTropical_tentFunction k).comp (isFn_half j)).comp (SteinbergRankThree.LeafAction.isFn γ), fun z r => ?_⟩
    obtain ⟨γ, s, p, a⟩ := h z r
    rw [a.spot]
    refine ⟨fun δ _ => (le_or_gt _ 0).elim (·.trans (by simp)) fun t => ?_, γ, s, ((a j).barycentricCoordinate_eq k).ge⟩
    rw [← (a j).barycentricCoordinate_eq, ← SteinbergForms.Hs.tentFunction_smul_of_mem_stabilizer (a.mem_stab t) ((γ • z) _ _), ← mats_smul, mul_smul, inv_smul_smul]

variable {M : Mesh (ι × Fin 2) (Fin (m + 1))} (x : M.V)

theorem exists_bump : ∃ b : (ι → Hs₂) → ℝ, IsPiecewiseLinear₃ {f | IsTrop f} b ∧ ∀ z, b z ≤ M.hat (spot z) x ∧ (∀ p, Above z p → b z = M.hat p x) ∧
    (0 < b z → ∀ s ∈ (M.pt x).face, 0 < barycentricCoordinate s.2 (z s.1.1 s.1.2)) := by
  refine Set.Finite.induction_on_subset (M.pt x).face (toFinite _) ⟨_, (M.isPiecewiseLinear₂ x).comp spot (forall_mem_range.2 fun _ => .of_mem (isTrop_spot _ _)),
    fun z => ⟨le_rfl, fun p a => by rw [Above.spot (γ := 1) (p := p) (by simpa)], nofun⟩⟩ fun {s} _ f _ _ ⟨b, l, h⟩ => ?_
  have pos : (0 : ℝ) < M.pt x s.1 s.2 := mod_cast (Simplex.nonneg ..).lt_of_ne' f
  refine ⟨_, l.inf (.smul (M.pt x s.1 s.2)⁻¹ (.of_mem ((isTropical_tentFunction s.2).comp (isFn_half s.1)))), fun z => ⟨inf_le_of_left_le (h z).1, fun p a => ?_,
    fun t => forall_mem_insert.2 ⟨pos_of_mul_pos_right (lt_min_iff.1 t).2 (by simp), (h z).2.2 (lt_min_iff.1 t).1⟩⟩⟩
  rw [(h z).2.1 p a, (a _).barycentricCoordinate_eq, min_eq_left_iff, Rat.cast_inv, le_inv_mul_iff₀' pos]; exact_mod_cast M.hat_mul_le p x s.1 s.2

theorem Germ.eventually_eq (o : Germ ι) {α : Type} {f : (ι → LeafGroup) → α} (h : IsStep f) : ∀ᶠ g in o.𝒰, ∀ᶠ g' in o.𝒰, f g = f g' := by
  obtain ⟨C, u, c⟩ := o.bounded
  obtain ⟨S, -, e⟩ := h C c
  have k : ∀ᶠ g in o.𝒰, g ∈ C ∧ ∀ Z ∈ S, g ∈ Z ↔ Z ∈ o.𝒰 := Eventually.and u <| (eventually_all_finset S).2 fun Z _ => by
    by_cases h : Z ∈ o.𝒰
    · simpa [h] using! h
    · simpa [h] using! o.𝒰.compl_mem_iff_notMem.2 h
  exact k.mono fun g a => k.mono fun g' b => e g a.1 g' b.1 fun Z s => (a.2 Z s).trans (b.2 Z s).symm

variable {x} {A : Set (ι → LeafGroup)} (meas : MeasurableSet A) (inv : ∀ γ ∈ fixes (M.pt x).face, ∀ g : ι → LeafGroup, γ • g ∈ A ↔ g ∈ A)
  {δ : (ι → LeafGroup) → (ι → Hs₂) → ℝ} (eq : ∀ (g : ι → LeafGroup) {γ : ι → Γ} {z : ι → Hs₂} {p}, Above (γ • z) p → δ g z = A.indicator 1 (γ • g) * M.hat p x)

include meas eq in
theorem isStep_hat (R) : IsStep fun g (z : region (ι → Hs₂) R) => δ g z := fun C c => by
  classical
  obtain ⟨s, h⟩ := exists_above_finset (ι := ι) R
  obtain ⟨S, m, e⟩ := IsStep.pi (fun γ : s => isStep_mem (meas.preimage (continuous_const_smul γ.1).measurable)) C c
  refine ⟨S, m, fun g u g' v w => funext fun z => ?_⟩
  obtain ⟨γ, s, p, a⟩ := h z z.2
  simp only [eq _ a, indicator_apply, show (γ • g ∈ A) = (γ • g' ∈ A) from congrFun (e g u g' v w) ⟨γ, s⟩, Pi.one_apply]

include inv eq in
theorem isTrop_hat : ∃ k : ℕ, k ≠ 0 ∧ ∀ g, IsTrop fun z => k * δ g z := by
  classical
  obtain ⟨b, l, bump⟩ := exists_bump x
  obtain ⟨k, n, trop⟩ := l.exists_isTrop
  refine ⟨k, n, fun g => .of_greatest (f := fun (γ : ι → Γ) z => k * if γ • g ∈ A then b (γ • z) else 0) fun R => ?_⟩
  obtain ⟨s, h⟩ := exists_above_finset (ι := ι) R
  refine ⟨s, s.finite_toSet, fun γ _ => ?_, fun z r => ?_⟩
  · by_cases u : γ • g ∈ A <;> simp only [u, ite_true, ite_false, mul_zero]
    exacts [trop.comp (SteinbergRankThree.LeafAction.isFn γ), .zero]
  obtain ⟨γ, s, p, a⟩ := h z r
  rw [eq g a]
  refine ⟨fun σ _ => mul_le_mul_of_nonneg_left ((le_or_gt _ 0).elim (·.trans (mul_nonneg (indicator_nonneg (by simp) _) (by simp))) fun t => ?_)
    k.cast_nonneg, γ, s, by simp [indicator_apply, (bump _).2.1 p a]⟩
  have u : σ • g ∈ A := by contrapose t; simp [t]
  simp only [u, ite_true] at t ⊢
  have v := (inv (σ * γ⁻¹) (mem_faceStabiliser.2 fun j i f => a.mem_stab ((bump _).2.2 t (j, i) f)) (γ • g)).1 (by simpa [mul_smul])
  simpa [v, Above.spot (γ := γ * σ⁻¹) (z := σ • z) (p := p) (by simpa [mul_smul])] using (bump (σ • z)).1

include meas inv in
theorem exists_hat_lines : ∃ μ ν : Lines ι, Line.Like μ.1 ν.1 ∧ ∀ o : Germ ι, ∀ᶠ g : ι → LeafGroup in o.𝒰, ∃ f : _ → ℝ,
    o.Has 0 (ℓ ^ f ·) (o.line μ - o.line ν) ∧ ∀ (γ : ι → Γ) z p, Above (γ • z) p → f z = A.indicator 1 (γ • g) * M.hat p x := by
  classical
  obtain ⟨δ, eq⟩ : ∃ δ : _ → _ → ℝ, ∀ g {γ : ι → Γ} {z p}, Above (γ • z) p → δ g z = A.indicator 1 (γ • g) * M.hat p x := by
    choose σ q h using exists_above_smul (ι := ι)
    refine ⟨fun g z => A.indicator 1 (σ z • g) * M.hat (q z) x, fun g γ z p a => ?_⟩
    obtain ⟨rfl, f⟩ := a.unique (h z)
    exact mul_eq_mul_right_iff.2 <| or_iff_not_imp_right.2 fun n => by
      simp only [indicator_apply, ← inv _ (fixes_anti (M.face_pt (by simpa using n)) f) (γ • g), mul_smul, inv_smul_smul, Pi.one_apply]
  obtain ⟨k, n, trop⟩ := isTrop_hat inv eq
  have step := isStep_hat meas eq
  obtain ⟨μ, ν, like, pos, e⟩ := exists_lines (δ := δ) n ⟨fun σ g z => by
    obtain ⟨γ, p, a⟩ := exists_above_smul (σ • z)
    rw [eq _ a, eq g (γ := γ * σ) (p := p) (by rwa [mul_smul]), mul_smul], fun R => (step R).map fun f z => k * f z, trop⟩
  have q : Positive μ := fun g z => pos_of_below like.2 (pos g z)
  exact ⟨μ, ν, like, fun o => (o.eventually_eq (step 2)).mono fun g h => ⟨δ g, ⟨μ, ν, pos, fun _ => q, .of_positive q .zero, .of_positive .zero q, rfl,
    h.mono fun g' h z s => by rw [e, ← congrFun h ⟨z, o.star_subset s⟩]⟩, fun _ _ _ => eq g⟩⟩

end SteinbergForms.Minors
