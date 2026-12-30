import Gln.Motives.AbelianVarieties.Shtukas.Theta.ProofSteps
import Gln.Motives.AbelianVarieties.Shtukas.Chart.Product
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Theta.LowerProof
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter MeasureTheory ProbabilityTheory Finset

def HasConditionalMeanRatio (μ ν : Measure ℝ) (n : ℝ) : Prop := ∀ θ : ℝ, ∫ p, (if θ ≤ p.1 + p.2 then p.2 - n * p.1 else 0) ∂μ.prod ν = 0

theorem integrable_ite {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : α → Prop} [DecidablePred p] {f : α → ℝ}
    (m : Measurable p) (h : Integrable f μ) : Integrable (fun x => if p x then f x else 0) μ :=
  (h.indicator m.setOf).congr (.of_forall fun x => by simp [Set.indicator_apply])

theorem integral_ite_one {α : Type*} [MeasurableSpace α] (μ : Measure α) {p : α → Prop} [DecidablePred p]
    (m : Measurable p) : ∫ x, (if p x then 1 else 0) ∂μ = μ.real {x | p x} := by
  rw [← integral_indicator_one m.setOf]; simp [Set.indicator_apply]

theorem HasConditionalMeanRatio.succ {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {n : ℝ} (h : HasConditionalMeanRatio μ ν n)
    (hμ : Integrable id μ) (hν : Integrable id ν) : HasConditionalMeanRatio μ (μ ∗ ν) (n + 1) := by
  intro θ
  let π := μ.prod (μ.prod ν)
  have tr {β : Type} [MeasurableSpace β] {ρ : Measure β} {g} (k : MeasurePreserving g π ρ) (f : β → ℝ) (m : Measurable f) :
      ∫ x, f x ∂ρ = ∫ x, f (g x) ∂π := by rw [← k.map_eq, integral_map k.aemeasurable m.aestronglyMeasurable]
  have sw : MeasurePreserving (fun p : ℝ × ℝ × ℝ => (p.2.1, p.1, p.2.2)) π π :=
    (measurePreserving_prodAssoc μ μ ν).comp
      ((Measure.measurePreserving_swap.prod (.id ν)).comp (measurePreserving_prodAssoc μ μ ν).symm)
  have i1 : Integrable (fun p : ℝ × ℝ × ℝ => p.1) π := hμ.comp_fst _
  have i2 : Integrable (fun p : ℝ × ℝ × ℝ => p.2.1) π := (hμ.comp_fst ν).comp_snd μ
  have i3 : Integrable (fun p : ℝ × ℝ × ℝ => p.2.2) π := (hν.comp_snd μ).comp_snd μ
  let A (p : ℝ × ℝ × ℝ) := if θ ≤ p.1 + (p.2.1 + p.2.2) then p.1 - p.2.1 else 0
  let B (p : ℝ × ℝ × ℝ) := if θ ≤ p.1 + (p.2.1 + p.2.2) then p.2.2 - n * p.2.1 else 0
  have iA : Integrable A π := integrable_ite (by fun_prop) (i1.sub i2)
  have iB : Integrable B π := integrable_ite (by fun_prop) (i3.sub (i2.const_mul n))
  have a : ∫ p, A p ∂π = -∫ p, A p ∂π := by
    rw [← integral_neg, tr sw A (.ite (Measurable.setOf (by fun_prop)) (by fun_prop) (by fun_prop))]
    congr 1; ext p; simp only [A, add_left_comm p.2.1]; split_ifs <;> simp
  have b : ∫ p, B p ∂π = 0 := by
    rw [integral_prod _ iB]
    simp only [B, ← sub_le_iff_le_add' (a := θ) (c := _ + _), h _, integral_zero]
  have k := ((MeasurePreserving.id μ).prod (⟨measurable_add, rfl⟩ :
    MeasurePreserving (fun p : ℝ × ℝ => p.1 + p.2) (μ.prod ν) (μ ∗ ν))).comp sw
  rw [tr k _ (.ite (Measurable.setOf (by fun_prop)) (by fun_prop) (by fun_prop))]
  refine Eq.trans ?_ ((integral_add iA iB).trans (by linarith))
  congr 1; ext p
  simp only [A, B, Function.comp, Prod.map, id, add_left_comm p.2.1]
  split_ifs <;> ring

theorem sum_lt_le (x : ℝ) (M : ℕ) : ∑ j ∈ range M, (if (j : ℝ) < x then (1 : ℝ) else 0) ≤ max x 0 + 1 := by
  induction M with
  | zero => simp; positivity
  | succ M ih =>
    have : ∑ j ∈ range M, (if (j : ℝ) < x then (1 : ℝ) else 0) ≤ ∑ _j ∈ range M, 1 := sum_le_sum fun _ _ => by split_ifs <;> simp
    rw [sum_const, card_range, nsmul_one] at this
    rw [sum_range_succ]; split_ifs <;> linarith [le_max_left x 0]

theorem sum_le_bounds (x : ℝ) (M : ℕ) : let s := ∑ j ∈ range M, (if (j + 1 : ℝ) ≤ x then (1 : ℝ) else 0)
    0 ≤ s ∧ s ≤ max x 0 ∧ s ≤ M ∧ (x ≤ s + 1 ∨ s = M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    obtain ⟨o, a, b, c⟩ := ih
    simp only [sum_range_succ]; push_cast
    split_ifs with h
    · exact ⟨by linarith, by linarith [le_max_left x 0], by linarith, c.imp (fun _ => by linarith) fun _ => by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith, .inl (by rcases c with c | c <;> linarith)⟩

theorem step_iff {q θ g : ℝ} (hq : 0 < q) (j : ℝ) : θ + j / q ≤ g ↔ j ≤ q * (g - θ) := by
  rw [← le_sub_iff_add_le', div_le_iff₀' hq]

theorem r₀_le (σ θ : ℝ) : ∃ K : ℝ, ∀ q : ℕ, 0 < q → q * r₀ σ θ ≤ ∑ j ∈ range (q ^ 2), tail σ (θ + (j + 1) / q) + K := by
  let μ := gaussianReal 0 σ.toNNReal
  have lp : MemLp (fun g => g - θ) 2 μ := (memLp_id_gaussianReal' 2 (by simp)).sub (memLp_const θ)
  have i2 : Integrable (fun g => 1 + (g - θ) ^ 2) μ := (integrable_const _).add lp.integrable_sq
  refine ⟨∫ g, 1 + (g - θ) ^ 2 ∂μ, fun q hq => ?_⟩
  have hq : (0 : ℝ) < q := by positivity
  have i (t : ℝ) : Integrable (fun g => if t ≤ g then (1 : ℝ) else 0) μ := integrable_ite (by fun_prop) (integrable_const _)
  have e (t : ℝ) : tail σ t = ∫ g, (if t ≤ g then 1 else 0) ∂μ := (integral_ite_one μ (by fun_prop)).symm
  simp only [e]
  rw [← integral_finsetSum _ fun _ _ => i _, ← integral_add (integrable_finsetSum _ fun _ _ => i _) i2, r₀, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => by positivity) ((integrable_finsetSum _ fun _ _ => i _).add i2)
    (.of_forall fun g => ?_)
  simp only [step_iff hq]
  obtain ⟨o, -, -, c⟩ := sum_le_bounds (q * (g - θ)) (q ^ 2)
  rw [mul_max_of_nonneg _ _ hq.le, mul_zero]
  refine max_le ?_ (by positivity)
  rcases c with c | c
  · linarith [sq_nonneg (g - θ)]
  · rw [c]; push_cast; nlinarith [sq_nonneg (g - θ - q), sq_nonneg (g - θ)]

variable (W : HeightedPlaceSystem) {Ω Γ : Type} [Finite Ω] [Nonempty Ω] [Finite Γ] [Nonempty Γ]

structure Joint (y : W.Flag Ω) (z : W.Flag Γ) : Prop where
  prob : IsProbabilityMeasure y.law
  lp : MemLp id 2 y.law
  sq : ∫ u, u ^ 2 ∂y.law = ‖y‖ ^ 2
  conv : (W.oplus y z).law = y.law ∗ z.law
  len_cut (θ) : GaussianFoundations.rk ((W.oplus y z) θ) = (y.law.prod z.law).real {p | θ ≤ p.1 + p.2}
  len_inf (θ t) : GaussianFoundations.rk ((W.oplus y z) θ ⊓ (W.oplus y (0 : W.Flag Γ)) t) =
    (y.law.prod z.law).real {p | θ ≤ p.1 + p.2 ∧ t ≤ p.1}

theorem joint (y : W.Flag Ω) (z : W.Flag Γ) : Joint W y z := by
  let a : W.Flag (Ω × Γ) := W.oplus y 0
  let b : W.Flag (Ω × Γ) := W.oplus 0 z
  have la : a.law = y.law := by
    simpa only [a, W.oplus_zero] using
      (W.embed_inl Ω Γ).toIsSpec.law y
  have lb : b.law = z.law := by
    simpa only [b, W.zero_oplus] using
      (W.embed_inr Ω Γ).toIsSpec.law z
  have ind (s t : ℝ) : GaussianFoundations.rk (a s ⊓ b t) = GaussianFoundations.rk (a s) * GaussianFoundations.rk (b t) := by
    simp only [a, b, W.cut_oplus_zero, W.cut_zero_oplus]
    exact (W.exact _ _).trans (congrArg₂ (· * ·) (((W.embed_inl Ω Γ).scales.rk_eq (y s)).trans (one_mul _))
      (((W.embed_inr Ω Γ).scales.rk_eq (z t)).trans (one_mul _))).symm
  have pr : GaussianFoundations.Flag.joint a b = y.law.prod z.law := by
    rw [← la, ← lb]
    exact GaussianFoundations.Flag.joint_eq_prod fun s t =>
      ind s t
  have e : W.oplus y z = (a + b) := W.oplus_eq_add₂ y z
  refine ⟨⟨?_⟩, y.memLp, ?_, ?_, fun θ => ?_, fun θ t => ?_⟩
  · exact (ENNReal.toReal_eq_one_iff _).1 (y.law_univ.trans (W.rate_eq Ω))
  · exact y.norm_sq.symm
  · rw [e, GaussianFoundations.Flag.law_add, pr, Measure.conv]
  · rw [e, ← pr]
    exact GaussianFoundations.Flag.rk_add a b θ
  · rw [e, ← pr]
    refine (GaussianFoundations.Flag.joint_and (a + b) a θ t).symm.trans ?_
    rw [joint_add_left₂, map_measureReal_apply (by fun_prop) (Measurable.setOf (by fun_prop))]
    rfl

theorem law_move {Ω' : Type} (e : Ω ≃ Ω') (y : W.Flag Ω) : (W.move e y).law = y.law :=
  (congrArg GaussianFoundations.Flag.law (W.move_eq e y)).trans ((W.embed_map e).toIsSpec.law y)

theorem fair_law_powFin (y : W.Flag Ω) (n : ℕ) : HasConditionalMeanRatio y.law (powFin W.toSpaces y n).law n := by
  have j := joint W y y
  have := j.prob
  induction n with
  | zero =>
    have k := joint W (0 : W.Flag (Fin 0 → Ω)) y
    have := k.prob
    have z := (integral_eq_zero_iff_of_nonneg (fun u => sq_nonneg u) k.lp.integrable_sq).1 (k.sq.trans (by simp [FiniteCoverTheory.Flags.norm_eq_dist]))
    refine fun θ => integral_eq_zero_of_ae ((Measure.quasiMeasurePreserving_snd.ae z).mono fun p hp => ?_)
    simp [show p.2 = 0 by simpa using hp]
  | succ n ih =>
    have k := joint W (powFin W.toSpaces y n) y
    have := k.prob
    rw [powFin, law_move, (joint W y _).conv, Nat.cast_succ]
    exact ih.succ (j.lp.integrable one_le_two) (k.lp.integrable one_le_two)

theorem pointwise {q : ℕ} (hq : 0 < q) {n : ℝ} (hn : 0 ≤ n) (θ u v : ℝ) (M K : ℕ) :
    (n + 1) * ∑ j ∈ range M, ((if θ ≤ u + v then 1 else 0) - if θ ≤ u + v ∧ q - (j : ℝ) / q ≤ u then (1 : ℝ) else 0) +
      ∑ j ∈ range K, (if θ + (j + 1 : ℝ) / q ≤ u + v then (1 : ℝ) else 0) ≤
    q * ((n + 1) * q - θ) * (if θ ≤ u + v then 1 else 0) + (n + 1) * (1 + u ^ 2) + q * if θ ≤ u + v then v - n * u else 0 := by
  have hq : (0 : ℝ) < q := by positivity
  have b := (sum_le_bounds (q * (u + v - θ)) K).2.1
  simp only [step_iff hq]
  by_cases h : θ ≤ u + v
  · rw [max_eq_left (mul_nonneg hq.le (by linarith))] at b
    have e (j : ℕ) : (1 - if q - (j : ℝ) / q ≤ u then (1 : ℝ) else 0) = if (j : ℝ) < q * (q - u) then 1 else 0 := by
      simp only [← div_lt_iff₀' hq]; split_ifs <;> linarith
    simp only [h, true_and, ite_true, e]
    have a : _ ≤ q * (q - u) + u ^ 2 + 1 := (sum_lt_le (q * (q - u)) M).trans (add_le_add_left
      (max_le (by nlinarith) (by nlinarith [sq_nonneg (q - u)])) 1)
    nlinarith [mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ n + 1)]
  · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hq.le (by linarith))] at b
    simp only [h, false_and, ite_false, sub_self, sum_const_zero, mul_zero, zero_add, add_zero]
    exact b.trans (by positivity)

theorem count_le {y : W.Flag Ω} {z : W.Flag Γ} {n w : ℝ} (fair : HasConditionalMeanRatio y.law z.law n) (hn : 0 ≤ n) (hw : 0 < w)
    {q : ℕ} (hq : 0 < q) (θ : ℝ) (M K : ℕ) :
    (n + 1) * ∑ j ∈ range M, GaussianFoundations.exc ((W.oplus y z) (θ * w)) ((W.oplus y (0 : W.Flag Γ)) ((q - j / q) * w)) +
      ∑ j ∈ range K, GaussianFoundations.rk ((W.oplus y z) ((θ + (j + 1) / q) * w)) ≤
    q * ((n + 1) * q - θ) * GaussianFoundations.rk ((W.oplus y z) (θ * w)) + (n + 1) * (1 + ‖y‖ ^ 2 / w ^ 2) := by
  have j := joint W y z
  have k := joint W z y
  have := j.prob
  have := k.prob
  simp only [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, j.len_cut, j.len_inf]
  set π := y.law.prod z.law
  have main (p : ℝ × ℝ) := pointwise hq hn θ (p.1 / w) (p.2 / w) M K
  have e (p : ℝ × ℝ) : (if θ * w ≤ p.1 + p.2 then p.2 / w - n * (p.1 / w) else 0) =
      (if θ * w ≤ p.1 + p.2 then p.2 - n * p.1 else 0) / w := by split_ifs <;> ring
  simp only [← add_div _ _ w, le_div_iff₀ hw, e, div_pow] at main
  let Has (f : ℝ × ℝ → ℝ) (c : ℝ) := Integrable f π ∧ ∫ p, f p ∂π = c
  have add {f g c d} (a : Has f c) (b : Has g d) : Has (fun p => f p + g p) (c + d) :=
    ⟨a.1.add b.1, by rw [integral_add a.1 b.1, a.2, b.2]⟩
  have sub {f g c d} (a : Has f c) (b : Has g d) : Has (fun p => f p - g p) (c - d) :=
    ⟨a.1.sub b.1, by rw [integral_sub a.1 b.1, a.2, b.2]⟩
  have mul {f c} (t : ℝ) (a : Has f c) : Has (fun p => t * f p) (t * c) := ⟨a.1.const_mul t, by rw [integral_const_mul, a.2]⟩
  have div {f c} (t : ℝ) (a : Has f c) : Has (fun p => f p / t) (c / t) := ⟨a.1.div_const t, by rw [integral_div, a.2]⟩
  have sum {f : ℕ → ℝ × ℝ → ℝ} {c : ℕ → ℝ} (M) (a : ∀ j, Has (f j) (c j)) : Has (fun p => ∑ j ∈ range M, f j p) (∑ j ∈ range M, c j) :=
    ⟨integrable_finsetSum _ fun j _ => (a j).1, (integral_finsetSum _ fun j _ => (a j).1).trans (sum_congr rfl fun j _ => (a j).2)⟩
  have ite (P : ℝ × ℝ → Prop) [DecidablePred P] (m : Measurable P) : Has (fun p => if P p then 1 else 0) (π.real {p | P p}) :=
    ⟨integrable_ite m (integrable_const _), integral_ite_one π m⟩
  have one : Has (fun _ => 1) 1 := ⟨integrable_const _, by simp⟩
  have sq : Has (fun p => p.1 ^ 2) (‖y‖ ^ 2) := ⟨j.lp.integrable_sq.comp_fst _, by
    rw [integral_fun_fst (fun u : ℝ => u ^ 2), j.sq]; simp⟩
  have zero : Has (fun p => if θ * w ≤ p.1 + p.2 then p.2 - n * p.1 else 0) 0 := ⟨integrable_ite (by fun_prop)
    (((k.lp.integrable one_le_two).comp_snd _).sub (((j.lp.integrable one_le_two).comp_fst _).const_mul n)), fair _⟩
  have P (t : ℝ) := ite (fun p => t * w ≤ p.1 + p.2) (by fun_prop)
  have L := add (mul (n + 1) (sum M fun j => sub (P θ) (ite (fun p => θ * w ≤ p.1 + p.2 ∧ (q - j / q) * w ≤ p.1) (by fun_prop))))
    (sum K fun j => P (θ + (j + 1) / q))
  have R := add (add (mul (q * ((n + 1) * q - θ)) (P θ)) (mul (n + 1) (add one (div (w ^ 2) sq)))) (mul q (div w zero))
  have := integral_mono L.1 R.1 main
  rw [L.2, R.2] at this
  simpa only [zero_div, mul_zero, add_zero] using this

end ShtukaTheory.Theta.LowerProof
