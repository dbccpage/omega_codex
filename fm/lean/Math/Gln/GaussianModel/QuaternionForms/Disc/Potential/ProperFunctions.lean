import Gln.GaussianModel.QuaternionForms.Disc.Potential.Mass

set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

variable {F D B B' R R' ι : Type} [VField F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing B] [NRing B'] [NRing R] [NRing R']
  [HasConst B] [HasConst B'] {c : Const F →ᵣ B} {c' : Const F →ᵣ B'} {d : Const F →ᵣ R} {d' : Const F →ᵣ R'} {y : Pt B} {K : Set (Pt B)}
  {s m n : ℝ} {u w : Pt R → ℝ≥0∞}

namespace DiscPotential

variable {T : SeriesSpace F} {V : Vars c d Unit} {ψ χ : Pt R → ℝ≥0∞} {N N' ε : ℝ≥0} {U : Set (Pt R)} {f : ℕ → Pt R → ℝ≥0∞} {μ : Measure (Pt R)}

structure Rises (U : Set (Pt R)) (f : ℕ → Pt R → ℝ≥0∞) (u : Pt R → ℝ≥0∞) : Prop where
  isPot (k) : IsPot U (f k)
  mono : ∀ p ∈ U, Monotone (f · p)
  sup : ∀ p ∈ U, ⨆ k, f k p = u p

theorem Rises.lintegral (h : Rises U f u) (a : ∀ᵐ p ∂μ, p ∈ U) : ∫⁻ p, u p ∂μ = ⨆ k, ∫⁻ p, f k p ∂μ := by
  rw [← lintegral_iSup' (fun k => (h.isPot k).aemeasurable a) (a.mono h.mono)]
  exact (lintegral_congr_ae (a.mono h.sup)).symm

theorem iSup_succ : ⨆ k : ℕ, (k + 1 : ℝ≥0∞) = ∞ := by rw [← ENNReal.iSup_add]; simp [ENNReal.iSup_natCast]

theorem rises_min (h : IsPot U u) : Rises U (fun k p => min (u p) (k + 1)) u :=
  ⟨fun _ => h.min (.const _), fun _ _ _ _ l => by dsimp only; gcongr, fun _ _ => by rw [← inf_iSup_eq, iSup_succ]; simp⟩

variable (V) in
def cut (ε : ℝ≥0) (u : Pt R → ℝ≥0∞) (k : ℕ) (p : Pt R) : ℝ≥0∞ := min ((k + 1 : ℝ≥0) * V.t p) (ε + u p)

theorem proper_cut (p : 0 < ε) (h : IsPot U u) (k : ℕ) : IsProper U V.t (k + 1) (cut V ε u k) := isProper_min_add (by positivity) p h

theorem proper_isPot (h : IsProper U V.t N ψ) : IsPot U ψ :=
  let ⟨_, _, _, k, e⟩ := h.out; ((isPot_t.const_mul (by simp)).min ((IsPot.const _).add k)).congr fun x m => (e x m).symm

variable (V) in
theorem rises_cut (p : 0 < ε) (h : IsPot (V.spaces K) u) : Rises (V.spaces K) (cut V ε u) fun p => ε + u p :=
  ⟨fun k => proper_isPot (proper_cut p h k), fun _ _ _ _ l => by dsimp only [cut]; gcongr, fun x m => by
    simp only [cut]; push_cast; rw [← iSup_inf_eq, ← ENNReal.iSup_mul, iSup_succ, ENNReal.top_mul (t_pos m).ne']; simp⟩

variable (T V) in
abbrev pz (y : Pt B) (ψ : Pt R → ℝ≥0∞) : Measure (Pt R) := (T.variety V).zeros y fun _ => ψ

variable (T) in
theorem onVariety (h : IsProper (V.space y) V.t N ψ) (i : Unit) : (T.variety V).Proper y i N ψ := by simpa [Variety.Proper] using h

theorem gauss_eq : T.gauss V y s = pz T V y fun p => min (V.t p) (.ofReal s) := by
  simp only [SeriesSpace.gauss, Variety.gauss, SeriesSpace.variety_depth]; rfl

theorem test_real (h : 0 < s) : Test y V 1 fun p => min (V.t p) (.ofReal s) := test_min (Real.toNNReal_pos.2 h)

variable [y.IsAnchored]

theorem ae_rieszMeasure_mem_space : ∀ᵐ p ∂pz T V y ψ, p ∈ V.space y := by simpa using (T.variety V).ae_mem_space (y := y) (ψ := fun _ => ψ)
theorem ae_gauss : ∀ᵐ p ∂T.gauss V y s, p ∈ V.space y := gauss_eq (T := T) (V := V) ▸ ae_rieszMeasure_mem_space
theorem pz_univ_of_isProper (h : IsProper (V.space y) V.t N ψ) : pz T V y ψ univ = N := by simpa using Variety.zeros_univ (n := fun _ => N) (onVariety T h)

theorem lintegral_pz_comm (h : IsProper (V.space y) V.t N ψ) (k : IsProper (V.space y) V.t N' χ) : ∫⁻ p, ψ p ∂pz T V y χ = ∫⁻ p, χ p ∂pz T V y ψ := by
  simpa only [update_eq_const_of_subsingleton] using!
    Variety.reciprocity (n := fun _ => N) (ψ := fun _ => ψ) (fun j _ => onVariety T h j) (onVariety T h ()) (onVariety T k ())

theorem exists_pos_ae_pz_le_t (h : IsProper (V.space y) V.t N ψ) : ∃ δ > (0 : ℝ≥0), ∀ᵐ p ∂pz T V y ψ, δ ≤ V.t p := by
  obtain ⟨δ, p, l⟩ := h.exists_le
  exact ⟨δ, p, by simpa using Variety.ae_le_depth (n := fun _ => N) (i := ()) (c := δ) (onVariety T h) (by simpa using l)⟩

theorem lintegral_const_add (a : ℝ≥0∞) : ∫⁻ p, a + u p ∂μ = a * μ univ + ∫⁻ p, u p ∂μ := by simp [lintegral_add_left]

theorem Rises.pz (r : Rises (V.space y) f ψ) (h : ∀ k, IsProper (V.space y) V.t N (f k)) (k : IsProper (V.space y) V.t N ψ) (p : IsPot (V.space y) u) :
    ∫⁻ p, u p ∂pz T V y ψ = ⨆ k, ∫⁻ p, u p ∂pz T V y (f k) := by
  have e {χ} (h : IsProper (V.space y) V.t N χ) : N + ∫⁻ p, u p ∂DiscPotential.pz T V y χ = ⨆ j, ∫⁻ p, χ p ∂DiscPotential.pz T V y (cut V 1 u j) := by
    simpa [lintegral_const_add, pz_univ_of_isProper h, lintegral_pz_comm (proper_cut one_pos p _) h] using (rises_cut V one_pos p).lintegral (ae_rieszMeasure_mem_space (T := T) (ψ := χ))
  rw [← ENNReal.add_right_inj (a := N) (by simp), ENNReal.add_iSup]
  simp only [e k, e (h _), r.lintegral ae_rieszMeasure_mem_space]
  exact iSup_comm

theorem Test.le (h : Test y V N ψ) : ∃ C > (0 : ℝ≥0), ∀ p ∈ V.space y, ψ p ≤ C * min (V.t p) 1 := by
  obtain ⟨M, l⟩ := h.2
  refine ⟨N + M, add_pos_of_pos_of_nonneg h.1.pos (by simp), fun p m => ?_⟩
  rw [mul_min]
  exact le_min ((h.1.le m).trans (by gcongr; simp)) ((l p m).trans (by simp))

theorem Test.lt_top (h : Test y V N ψ) (i : T.Integrable V y u) : ∫⁻ p, u p ∂pz T V y ψ < ∞ := by
  obtain ⟨C, p, l⟩ := h.le
  refine (Variety.lintegral_zeros_mono (n := fun _ => N) (n' := fun _ => C * 1) (onVariety T h.1) (onVariety T (test_one.1.const_mul p))
    (fun _ => by simpa using l) (by simpa using i.1)).trans_lt ?_
  rw [Variety.zeros_mul (n := fun _ => 1) (s := fun _ => C) (onVariety T test_one.1) fun _ => p, lintegral_smul_measure]
  exact ENNReal.mul_lt_top (by simp) (by simpa [gauss_eq] using i.2)

variable (V) in
def smooth (N ε : ℝ≥0) (g : Pt R → ℝ) (p : Pt R) : ℝ≥0∞ := min (N * V.t p) (ε + .ofReal (g p))

omit [y.IsAnchored] in
theorem test_smooth {g} (p : 0 < N) (q : 0 < ε) (h : IsContinuousPotential (V.space y) g) : Test y V N (smooth V N ε g) :=
  let ⟨M, l⟩ := h.bounded; test_min_add p q h.isPot (M := M.toNNReal) fun x m => ENNReal.ofReal_le_ofReal (l x m)

theorem continuous_smooth {g} (h : Continuous g) : Continuous (smooth V N ε g) :=
  ((ENNReal.continuous_const_mul (by simp)).comp (V.var ()).continuous_depthAt).min (continuous_const.add (ENNReal.continuous_ofReal.comp h))

theorem formula_of_smooth {b : ℝ≥0} (p : IsPot (V.space y) u) (a : ∀ᵐ p ∂μ, p ∈ V.space y)
    (h : ∀ (N ε : ℝ≥0) g, 0 < N → 0 < ε → Continuous g → IsContinuousPotential (V.space y) g →
      ∫⁻ p, u p ∂pz T V y (smooth V N ε g) = b * N + ∫⁻ p, smooth V N ε g p ∂μ)
    (k : IsProper (V.space y) V.t N ψ) : ∫⁻ p, u p ∂pz T V y ψ = b * N + ∫⁻ p, ψ p ∂μ := by
  obtain ⟨ε, e, w, q, l⟩ := k.out
  obtain ⟨f, c, r⟩ := q (ε / 2 : ℝ≥0) (half_pos e)
  choose g g₁ _ g₂ g₃ using fun j => (c j).exists_continuous
  replace g₂ j := (g₂ j).mono subset_closure
  have t j := (test_smooth (V := V) k.pos (half_pos e) (g₂ j)).1
  have : Rises (V.space y) (fun j => smooth V N (ε / 2) (g j)) ψ := by
    refine ⟨fun j => proper_isPot (t j), fun x m i j o => ?_, fun x m => ?_⟩ <;> simp only [smooth, ← g₃ _ m]
    · gcongr; exact (r x m).1 o
    · rw [← inf_iSup_eq, ← ENNReal.add_iSup, (r x m).2, l x m, ENNReal.ofReal_coe_nnreal, add_comm (w x), ← add_assoc, ← ENNReal.coe_add, add_halves]
  rw [this.pz t k p, this.lintegral a, ENNReal.add_iSup]
  exact iSup_congr fun j => h _ _ _ k.pos (half_pos e) (g₁ j) (g₂ j)

omit [y.IsAnchored] in
theorem exists_isProper_urysohn {C : Set (Pt R)} (k : IsCompact C) (o : IsOpen U) (l : C ⊆ U) (d : C ⊆ V.space y) : ∃ N ψ χ, Test y V N ψ ∧ Test y V N χ ∧
    ∀ p, C.indicator 1 p + χ p ≤ ψ p ∧ ψ p ≤ U.indicator 1 p + χ p := by
  obtain ⟨δ', p', q'⟩ : ∃ δ > 0, ∀ x ∈ C, δ ≤ V.t x := C.eq_empty_or_nonempty.elim (fun e => ⟨1, by simp [e]⟩) fun n =>
    let ⟨x, m, h⟩ := k.exists_isMinOn n (V.var ()).continuous_depthAt.continuousOn; ⟨_, t_pos (d m), h⟩
  obtain ⟨δ, p, q⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 p'
  replace p : 0 < δ := by simpa using p
  have s : C ⊆ U ∩ {x | δ < V.t x} := fun x m => ⟨l m, q.trans_le (q' x m)⟩
  obtain ⟨g, g₀, g₁, -⟩ := exists_continuous_zero_one_of_isClosed (o.inter (isOpen_lt continuous_const (V.var ()).continuous_depthAt)).isClosed_compl
    k.isClosed (disjoint_compl_left_iff_subset.2 s)
  obtain ⟨a, b, ha, hb, e⟩ := Pt.exists_sub_near (u := fun x => 3 * g x) (by fun_prop) one_pos
  obtain ⟨M, hM⟩ := (ha.isContinuousPotential₂ (K := univ)).bounded
  obtain ⟨N, n, hN⟩ : ∃ N : ℝ≥0, 0 < N ∧ (N : ℝ≥0∞) * δ = 1 + M.toNNReal := ⟨(1 + M.toNNReal) / δ, by positivity, mod_cast div_mul_cancel₀ _ p.ne'⟩
  have t (r : ℝ) (h : 0 ≤ r) := test_smooth (V := V) (y := y) n one_pos (ha.isContinuousPotential₂.min (hb.isContinuousPotential₂.add (.const h)))
  refine ⟨N, _, _, t 2 (by simp), t 1 (by simp), fun x => ?_⟩
  obtain ⟨e₁, e₂⟩ := abs_le.1 (e x)
  by_cases m : x ∈ U ∩ {x | δ < V.t x}
  · have f (r : ℝ) : smooth V N 1 (fun x => min (a x) (b x + r)) x = 1 + .ofReal (min (a x) (b x + r)) := min_eq_right <| by
      grw [← m.2.out, hN]; exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (min_le_of_left_le (hM x trivial)))
    have z : 1 + ENNReal.ofReal (min (a x) (b x + 1)) = .ofReal (1 + min (a x) (b x + 1)) := by
      rw [ENNReal.ofReal_add zero_le_one (le_min (ha.nonneg x) (by linarith [hb.nonneg x])), ENNReal.ofReal_one]
    rw [f, f, indicator_of_mem m.1, Pi.one_apply]
    refine ⟨?_, by rw [z]; gcongr 2; grind⟩
    by_cases i : x ∈ C
    · rw [indicator_of_mem i, Pi.one_apply, z]; have : g x = 1 := g₁ i; gcongr 2; grind
    · rw [indicator_of_notMem i, zero_add]; gcongr; simp
  · have : g x = 0 := g₀ m
    simp only [smooth, indicator_of_notMem (mt (@s x) m), min_eq_left (show a x ≤ b x + 1 by linarith), min_eq_left (show a x ≤ b x + 2 by linarith)]
    exact ⟨(zero_add _).le, le_add_self⟩

end DiscPotential
end QuaternionForms
