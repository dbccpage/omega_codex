import Mathlib

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory
open scoped RealInnerProductSpace

variable {X Y : Type*}

theorem exists_small {f : X → ℝ} {M ε : ℝ} (b : ∀ x, |f x| ≤ M) (u : Ultrafilter X) (p : 0 < ε) : ∀ᶠ z in (u ×ˢ u : Filter (X × X)), |f z.1 - f z.2| < ε := by
  obtain ⟨a, -, t⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map f) (univ_mem' (f := u.1) fun x => abs_le.1 (b x))
  have t : Tendsto f u (𝓝 a) := t
  exact ((t.comp tendsto_fst).sub (t.comp tendsto_snd)).abs.eventually_lt_const (by simpa)

def Tame (k : X → Y → ℝ) : Prop := ∀ u : Ultrafilter Y, ∀ ε > 0, ∀ᶠ z in (u ×ˢ u : Filter (Y × Y)), ∀ x, |k x z.1 - k x z.2| < ε

def Crowded (k : X → Y → ℝ) : Prop := ∀ ε > 0, ∀ y : ℕ → Y, ∃ i j, i ≠ j ∧ ∀ x, |k x (y i) - k x (y j)| < ε

theorem exists_pair {ι : Type*} [Infinite ι] {y : ι → Y} {p : Y × Y → Prop}
    (h : ∀ᶠ z in ((hyperfilter ι).map y ×ˢ (hyperfilter ι).map y : Filter (Y × Y)), p z) : ∃ i j, i ≠ j ∧ p (y i, y j) := by
  obtain ⟨s, m, h⟩ := eventually_prod_self_iff'.1 h
  obtain ⟨i, a, j, b, n⟩ := Set.Infinite.nontrivial (s := y ⁻¹' s) fun f => f.notMem_hyperfilter m
  exact ⟨i, j, n, h _ a _ b⟩

theorem Tame.crowded {k : X → Y → ℝ} (h : Tame k) : Crowded k := fun ε p _ => exists_pair (h _ ε p)

theorem Crowded.swap {k : X → Y → ℝ} (h : Crowded k) {M} (b : ∀ x y, |k x y| ≤ M) : Tame (swap k) := by
  intro u ε p
  have p : 0 < ε / 3 := by positivity
  obtain ⟨s, f, n⟩ : ∃ s : Set Y, s.Finite ∧ ∀ y, ∃ z ∈ s, ∀ x, |k x y - k x z| < ε / 3 := by
    by_contra! n
    obtain ⟨y, n⟩ := seq_of_forall_finite_exists n
    obtain ⟨i, j, e, l⟩ := h _ p y
    rcases e.lt_or_gt with e | e <;> obtain ⟨x, n⟩ := n _ _ ⟨_, e, rfl⟩
    exacts [(abs_sub_comm (k x _) _ ▸ l x).not_ge n, (l x).not_ge n]
  filter_upwards [f.eventually_all.2 fun y _ => exists_small (b · y) u p] with x l y
  obtain ⟨z, m, n⟩ := n y
  have := l z m; have := n x.1; have := n x.2
  simp only [Function.swap]; grind

theorem Crowded.tame {k : X → Y → ℝ} (h : Crowded k) {M} (b : ∀ x y, |k x y| ≤ M) : Tame k := (h.swap b).crowded.swap (Function.swap b)

theorem montel {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddCommGroup W] [Module ℝ W] [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] (U : W →ₗ[ℝ] E) (V : W →ₗ[ℝ] Y → ℝ) (w : ℕ → W) {L M ε : ℝ} (b : ∀ i, ‖U (w i)‖ ≤ L) (int : ∀ i, Integrable (V (w i)) ν)
    (m : 0 ≤ M) (h : ∀ z, ∀ᵐ y ∂ν, V z y ≤ M * ‖U z‖) (p : 0 < ε) : ∃ i j, i ≠ j ∧ ∫ y, |V (w i) y - V (w j) y| ∂ν < ε := by
  by_contra! big
  have key (n : ℕ) : ∃ (s : Set W) (g : Y → ℝ), s.Finite ∧ Integrable g ν ∧ n * ε ≤ ∫ y, g y ∂ν ∧
      ∀ y, ∃ z ∈ s, g y ≤ V z y ∧ ‖U z‖ ^ 2 ≤ n * ((L + L) ^ 2 + 2) := by
    induction n with
    | zero => exact ⟨{0}, 0, by simp⟩
    | succ n k =>
      obtain ⟨s, g, f, k, l, a⟩ := k
      obtain ⟨i, j, ne, o⟩ := exists_pair (ι := ℕ) (y := id) <| f.eventually_all.2 fun z _ =>
        exists_small (f := fun i => ⟪U z, U (w i)⟫) (fun i => (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (b i) (norm_nonneg _))) _ one_pos
      have d : ‖U (w i) - U (w j)‖ ^ 2 ≤ (L + L) ^ 2 := by gcongr; exact norm_sub_le_of_le (b i) (b j)
      have e : Integrable (fun y => |V (w i) y - V (w j) y|) ν := ((int i).sub (int j)).abs
      refine ⟨_, _, (f.image (· + (w i - w j))).union (f.image (· - (w i - w j))), k.fun_add e, ?_, fun y => ?_⟩
      · rw [integral_add k e]; push_cast; linarith [big i j ne]
      obtain ⟨z, m, u, v⟩ := a y
      have o := abs_lt.1 (o z m)
      rcases abs_choice (V (w i) y - V (w j) y) with e | e
      · refine ⟨_, .inl ⟨z, m, rfl⟩, by simpa [e], ?_⟩
        simp only [map_add, map_sub, norm_add_sq_real, inner_sub_right, id] at o ⊢; push_cast; linarith
      · refine ⟨_, .inr ⟨z, m, rfl⟩, by simp [e]; linarith, ?_⟩
        simp only [map_sub, norm_sub_sq_real (U z), inner_sub_right, id] at o ⊢; push_cast; linarith
  obtain ⟨n, lt⟩ := exists_nat_gt (M ^ 2 * ((L + L) ^ 2 + 2) / ε ^ 2)
  have pos : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) lt
  obtain ⟨s, g, f, k, l, a⟩ := key n
  have := l.trans <| integral_mono_ae k (integrable_const (M * √(n * ((L + L) ^ 2 + 2)))) <| (f.eventually_all.2 fun z _ => h z).mono fun y h =>
    let ⟨z, n, u, v⟩ := a y; u.trans ((h z n).trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le v) m))
  have := pow_le_pow_left₀ (by positivity) this 2
  rw [integral_const, probReal_univ, one_smul, mul_pow M, Real.sq_sqrt (by positivity)] at this
  rw [div_lt_iff₀ (by positivity)] at lt
  nlinarith

theorem montel' [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {u : ℕ → X → ℝ} {v : ℕ → Y → ℝ} {L M ε : ℝ} (mu : ∀ i, Measurable (u i)) (b : ∀ i, ∀ᵐ x ∂μ, ‖u i x‖ ≤ L) (int : ∀ i, Integrable (v i) ν) (m : 0 ≤ M)
    (h : ∀ (s : Finset ℕ) (a : ℕ → ℝ), ∀ᵐ y ∂ν, |∑ i ∈ s, a i * v i y| ≤ M * ∫ x, |∑ i ∈ s, a i * u i x| ∂μ) (p : 0 < ε) :
    ∃ i j, i ≠ j ∧ ∫ y, |v i y - v j y| ∂ν < ε := by
  have l (i) : MemLp (u i) 2 μ := .of_bound (mu i).aestronglyMeasurable L (b i)
  have := montel (ν := ν) (L := L) (Finsupp.linearCombination ℝ fun i => (l i).toLp) (Finsupp.linearCombination ℝ v) (.single · 1) (fun i => ?_) (by simpa) m (fun a => ?_) p
  · simpa using this
  · simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (f := (l i).toLp) (C := L) (let ⟨_, h⟩ := (b i).exists; (norm_nonneg _).trans h)
      (by filter_upwards [b i, (l i).coeFn_toLp] with x b e using e ▸ b)
  refine (h a.support a).mono fun y h => le_trans (by simpa [Finsupp.linearCombination_apply, Finsupp.sum] using le_abs_self _) (h.trans ?_)
  set f := Finsupp.linearCombination ℝ (fun i => (l i).toLp) a
  have e : ⇑f =ᵐ[μ] Finsupp.linearCombination ℝ u a := by
    clear h; subst f
    induction a using Finsupp.induction_linear with
    | zero => simpa only [map_zero] using Lp.coeFn_zero ℝ 2 μ
    | add a b u v => simpa only [map_add] using (Lp.coeFn_add _ _).trans (u.add v)
    | single i c => simpa only [Finsupp.linearCombination_single] using (Lp.coeFn_smul c _).trans ((l i).coeFn_toLp.const_smul c)
  gcongr
  calc _ = ∫ x, ‖f x‖ ∂μ := integral_congr_ae (e.mono fun x e => by simp [e, Finsupp.linearCombination_apply, Finsupp.sum])
    _ ≤ _ := by
      rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f), ← eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable f)]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

end QuaternionForms.Position
