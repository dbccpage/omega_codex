import Gln.Reciprocity.FontaineMazur.DeRham.FiniteGeneration.Barycentres
import Gln.Reciprocity.FontaineMazur.DeRham.FiniteGeneration.Defs
import Gln.Reciprocity.FontaineMazur.DeRham.Sections.RiemannRoch
import Gln.Reciprocity.FontaineMazur.Registers.Main

noncomputable section

open Real Set Filter Topology MetricLattice RealFiltration EuclideanCone
open scoped NNReal RealInnerProductSpace CatZeroCone BigOperators

namespace FontaineMazurTheory.DeRham.Generation

open Cover Fibres Traces Registers

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {A a a' d u u' r r' : ℝ}

abbrev reaching (u r A : ℝ) : Finset ℕ := window r (A / exp (u + r))

theorem mem_reaching (hA : 0 < A) {p : ℕ} : p ∈ reaching u r A ↔ p.Prime ∧ log A - log p ∈ Ioc u (u + r) := by
  refine mem_window.trans (and_congr_right fun hp => ?_)
  have pos : (0 : ℝ) < p := mod_cast hp.pos
  conv_lhs => rw [← exp_log hA, ← exp_log pos, ← exp_sub, ← exp_add, exp_le_exp, exp_lt_exp]
  grind

theorem disjoint_reaching (hA : 0 < A) (le : u + r ≤ u') : Disjoint (reaching u r A) (reaching u' r' A) := by
  simp only [Finset.disjoint_left, mem_reaching hA]
  grind

section Roch

variable {E W B : Bundle Λ} [IsSpace W] {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
  {V : PlaceDepths P (Primes.ramified F) (Primes.law F)} {S : (Pt Gal(F/ℚ) → ℝ) → E.Sub} {L : Pt Gal(F/ℚ) → ℝ}
  {y y' : Gal(F/ℚ) → RealFiltration W.Sub}

theorem eta_eq_centre (hA : 0 < A) {z : Marking Gal(F/ℚ) W} {s : Finset ℕ} (h : Carries s z (log A)) :
    eta V 1 z (log A) 1 = centre V s A fun p g => z (log A - log p) g⁻¹ := by
  simp only [eta_eq V zero_le_one h.mem h.prime, exp_log hA, one_mul, mul_one, centre]

variable (h : IsWeakCurve V.toPlaces d S) (t : Tensor E W B) (hL : IsDivisor L) (below : ∀ x, u ≤ x.u → L x = 0)
  (hr : 0 < r) (ha : 0 ≤ a) (mem : ∀ κ, y κ ∈ Icc (const (-a)) (const 0))
include h hL below hr ha mem

theorem tendsto_meanAbove_centre (room : a * r ≤ d) :
    Tendsto (fun A => meanAbove (centre V (reaching u r A) A fun _ g => y g⁻¹) (deg L - d)) atTop
      (𝓝 (d * val (t.left (S L) ⊓ sections t S (Ico u (u + r)) y))) := by
  have step : IsStep 1 (fun v => if v ∈ Ioc u (u + r) then y else 0) {()} (fun _ => u) (fun _ => r) fun _ => y :=
    ⟨one_pos, fun _ _ => hr, by simp, fun _ _ v hv => if_pos (by grind [log_one]),
      fun v hv => if_neg (by have := hv () (by simp); grind [log_one])⟩
  have := (step.tendsto_meanAbove h t (a := fun _ => a) (fun _ _ => ⟨ha, mem⟩) hL (fun _ _ x hx => below x hx.1)
    (by simpa) 1).comp tendsto_log_atTop
  rw [Finset.inf_singleton] at this
  refine this.congr' ((eventually_gt_atTop 0).mono fun A hA => congrArg (meanAbove · _) ?_)
  refine (eta_eq_centre hA ⟨fun p hp => (mem_window.1 hp).1, fun p hp ne => ?_⟩).trans (centre_congr V fun p hp => ?_)
  · exact (mem_reaching hA).2 ⟨hp, by_contra fun out => ne (if_neg out)⟩
  · rw [if_pos ((mem_reaching hA).1 hp).2]

theorem tendsto_meanAbove_centre₂ (hr' : 0 < r') (ha' : 0 ≤ a') (mem' : ∀ κ, y' κ ∈ Icc (const (-a')) (const 0))
    (le : u + r ≤ u') (room : a * r + a' * r' ≤ d) :
    Tendsto (fun A => meanAbove (centre₂ V (reaching u r A) (reaching u' r' A) A (y ·⁻¹) (y' ·⁻¹)) (deg L - d)) atTop
      (𝓝 (d * val (t.left (S L) ⊓ (sections t S (Ico u (u + r)) y ⊓ sections t S (Ico u' (u' + r')) y')))) := by
  have step : IsStep 1 (fun v => if v ∈ Ioc u (u + r) then y else if v ∈ Ioc u' (u' + r') then y' else 0)
      {true, false} (cond · u u') (cond · r r') (cond · y y') := by
    refine ⟨one_pos, by simp [hr, hr'], ?_, ?_, fun v hv => ?_⟩
    · rintro (_ | _) - (_ | _) - ne <;> simp only [Function.onFun, Set.disjoint_left] <;> grind
    · rintro (_ | _) - v hv <;> simp only [log_one, zero_add, cond_true, cond_false] at hv ⊢
      · rw [if_neg (by grind), if_pos (by grind)]
      · rw [if_pos (by grind)]
    · have h₁ := hv true (by simp)
      have h₂ := hv false (by simp)
      rw [if_neg (by grind [log_one]), if_neg (by grind [log_one])]
  have := (step.tendsto_meanAbove h t (a := (cond · a a')) (by rintro (_ | _) -; exacts [⟨ha', mem'⟩, ⟨ha, mem⟩]) hL
    (by rintro (_ | _) - x hx <;> exact below x (by grind)) (by simpa) 1).comp tendsto_log_atTop
  rw [Finset.inf_insert, Finset.inf_singleton] at this
  refine this.congr' ((eventually_gt_atTop 0).mono fun A hA => congrArg (meanAbove · _) ?_)
  refine (eta_eq_centre hA ⟨fun p hp => ?_, fun p hp ne => ?_⟩).trans (centre_congr V fun p hp => ?_) <;>
    simp only [Finset.mem_union, mem_reaching hA, ← and_or_left] at hp ⊢
  · exact hp.1
  · exact ⟨hp, by_contra fun out => ne ((if_neg fun k => out (.inl k)).trans (if_neg fun k => out (.inr k)))⟩
  · by_cases low : log A - log p ∈ Ioc u (u + r)
    · rw [if_pos low, if_pos ⟨hp.1, low⟩]
    · rw [if_neg low, if_pos (hp.2.resolve_left low), if_neg fun k => low k.2]

end Roch

section Points

variable {K : Type} [Fintype K] [Group K] {bad : Finset ℕ} {law : ℕ → K → ℝ} [UniformLaw bad law]
  (V : PlaceDepths P bad law) {G : Ground Λ} [Registers G] {Ω : Type} [Finite Ω] [Nonempty Ω]
  (act : K →* Equiv.Perm Ω) (x : Point G Ω)

theorem eventually_filt_eta (w : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ X in atTop,
    Point.filt ((V.model G).eta (fun _ v => act v.1) x w b X) =
      centre V (window w X) (b * X) fun _ g => onRegister act g • x.filt := by
  filter_upwards [bad.eventually_all.2 fun p _ => eventually_gt_atTop (p : ℝ), eventually_gt_atTop 0] with X lt hX
  exact filt_eta V act x w hb hX lt

theorem markTerms_eq {s : Finset ℕ} (good : ∀ p ∈ s, p.Prime ∧ p ∉ bad) (hA : 0 < A) (y : Point G Ω) :
    (V.model G).markTerms (fun _ v => act v.1) x s A y = terms V s A (fun _ g => onRegister act g • x.filt) y.filt := by
  rw [terms, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p mem => ?_
  obtain ⟨hp, out⟩ := good p mem
  have pos : (0 : ℝ) < p := mod_cast hp.pos
  rw [← V.sum_frobenii hp out _ fun g zero => by simp [zero, pairing_zero_depth]]
  refine Eq.trans ?_ (congrArg _ (V.equalPlaces.mul_expect_div hp _))
  simp only [Finset.mul_expect]
  refine Finset.expect_congr rfl fun v _ => ?_
  refine (congrArg _ (Ground.model_atDepth_pair V.equalPlaces hp v (div_pos hA pos) y (Point.relabel (act v.1) x))).trans ?_
  simp only [if_neg out, Point.filt_relabel_perm, size_smul, MonoidHom.comp_apply]
  field_simp

end Points

theorem eventually_dist_truncate_le (k : ℕ) : ∀ᶠ R : ℝ in atTop, ∀ {Λ : DepthSpace} {G : Ground Λ} [Registers G]
    {Ω : Type} [Finite Ω] [Nonempty Ω] {x : Point G Ω} {T : ℝ}, G.points.IsMark x → 0 < T → ‖x‖ ≤ T →
      dist (x.filt.truncate (R * T).toNNReal) x.filt ≤ T / R ^ k := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, 2 ^ 17 * 1 ^ 2 + 2 = c := ⟨_, rfl⟩
  filter_upwards [eventually_gt_atTop 0, (tendsto_exp_div_pow_atTop (k * 2)).eventually_ge_atTop (4 * exp c)]
    with R pos large Λ G _ Ω _ _ x T mark hT norm
  obtain ⟨z, hz⟩ := exists_eq_point_of_isMark mark
  lift T to ℝ≥0 using hT.le
  have eq : x.filt = T • point (T⁻¹ • z) := by rw [point_smul, smul_inv_smul₀ (NNReal.coe_pos.1 hT).ne', hz]
  generalize T⁻¹ • z = w at eq
  have one : ‖point (G := G) w‖ ≤ 1 := by
    change ‖x.filt‖ ≤ _ at norm
    rwa [eq, EuclideanCone.norm_smul, mul_le_iff_le_one_right hT] at norm
  have nonneg := EuclideanCone.norm_nonneg (point (G := G) w)
  have tail := (point (G := G) w).dist_truncate_sq_le (tail_le w) R.toNNReal
  grw [one, hc, dist_comm, Real.coe_toNNReal _ pos.le, exp_sub] at tail
  rw [eq, mul_comm, Real.toNNReal_mul T.coe_nonneg, Real.toNNReal_coe, ← smul_truncate, EuclideanCone.dist_smul_smul,
    div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left (le_of_sq_le_sq (tail.trans ?_) (by positivity)) hT.le
  grw [← mul_div_assoc, large, pow_mul]
  exact le_of_eq (by field_simp)

end FontaineMazurTheory.DeRham.Generation
