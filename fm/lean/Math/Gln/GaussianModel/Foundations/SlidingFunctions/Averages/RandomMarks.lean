import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Main

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Averages
open GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory ProbabilityTheory Set Real
open Integers (PrimePlace)
variable {L : Lin} [World L] {Z : Flow} {Ω Ω' X X' ι : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X] [MeasurableSpace X']
  {κ : Z → ℝ} {m : X → Z → L.SubspaceFlag}

structure RandomMarks (κ : Z → ℝ) (m : X → Z → L.SubspaceFlag) : Prop where
  confined : Confined κ
  measurable : SqMeasurable fun x : X × Z => m x.1 x.2
  le (x ζ) : ‖m x ζ‖ ≤ κ ζ

namespace RandomMarks
variable (h : RandomMarks κ m)
include h

theorem comp {g : Ω → X} (k : Measurable g) : RandomMarks κ fun x => m (g x) := ⟨h.1, h.2.comp (k.prodMap measurable_id), fun _ => h.3 _⟩
theorem bddFlags : BddFlags fun x : X × Z => m x.1 x.2 := .of_le h.2 (fun _ => h.3 ..) (h.1.1.comp measurable_snd)

theorem marked (x) : Marked (m x) := ⟨(h.bddFlags.comp (measurable_prodMk_left (x := x)) :),
  h.1.2.imp fun _ l ζ n => l ζ fun e => n (Flag.norm_eq_zero.1 (le_antisymm (e ▸ h.le x ζ) (by simp)))⟩

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : Frobenius D Z) (t : ℝ) (z : Z) {y : X → L.SubspaceFlag}

theorem avg : BddFlags fun x => T.avg (m x) t z := ⟨T.sqMeasurable_avg h.2 h.marked measurable_const measurable_const, _,
  fun x => (T.norm_avg_le (h.marked x) t z).trans (T.total_mono (h.marked x).norm h.1 (h.le x) z)⟩

theorem abs_resp_sub (x y y') : |T.resp (m x) t z y - T.resp (m x) t z y'| ≤ T.total κ z * d2 y y' := by
  rw [Frobenius.resp, Frobenius.resp, ← integral_sub (T.integrable_resp (h.marked x) z y) (T.integrable_resp (h.marked x) z y'), ← T.total_mul_const]
  exact norm_integral_le_of_norm_le (G := ℝ) ((T.integrable_total h.1 z).mul_const _)
    (.of_forall fun _ => (abs_rampPairing_sub_right ..).trans (mul_le_mul_of_nonneg_right (h.le ..) (by simp)))

theorem measurable_rampPairing (k : SqMeasurable y) :
    Measurable fun x : X × PrimePlace L => response x.2.2 (D.thick 1 (Z.pos z - t - log x.2.1) x.2) (m x.1 (T.θ x.2 * z⁻¹)) (y x.1) :=
  (h.2.comp (g := fun x : X × PrimePlace L => (x.1, T.θ x.2 * z⁻¹)) (by fun_prop)).response (by fun_prop) (by fun_prop) (by fun_prop)

theorem resp (k : BddFlags y) : BddReal fun x => T.resp (m x) t z (y x) :=
  ((BddReal.const (T.total κ z)).mul k.norm).of_le (h.measurable_rampPairing T t z k.1).stronglyMeasurable.integral_prod_right'.measurable
    fun x => by simpa [Frobenius.resp] using h.abs_resp_sub T t z x (y x) 0

theorem integral_resp (μ : Measure X) [IsFiniteMeasure μ] (y) :
    ∫ x, T.resp (m x) t z y ∂μ = ∫ ω, ∫ x, response ω.2 (D.thick 1 (Z.pos z - t - log ω.1) ω) (m x (T.θ ω * z⁻¹)) y ∂μ ∂weights D :=
  integral_integral_swap ((((T.integrable_total h.1 z).mul_const ‖y‖).comp_snd μ).mono' (h.measurable_rampPairing T t z (.const y)).aestronglyMeasurable
    (.of_forall fun _ => (abs_rampPairing_le ..).trans (mul_le_mul_of_nonneg_right (h.le ..) (by simp))))

end RandomMarks

variable [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {part : Z → ι}

theorem RandomMarks.glue {m : ι → X → Z → L.SubspaceFlag} (h : ∀ i, RandomMarks κ (m i)) (p : Measurable part) : RandomMarks κ fun x ζ => m (part ζ) x ζ :=
  ⟨(h (part 1)).1, .choice (fun i => (h i).2) (p.comp measurable_snd), fun _ _ => (h _).3 ..⟩

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : Frobenius D Z) (t : ℝ) (z : Z) {μ : Measure Ω} {μ' : Measure Ω'}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {τ : ι → Ω → X} {ε : ℝ} (h : RandomMarks κ m) (p : Measurable part) (k : ∀ i, Measurable (τ i))
  (ind : iIndepFun τ μ) (small : ∀ i, T.total ((part ⁻¹' {i}).indicator κ) z ≤ ε)
include h p k ind small

private theorem auxiliary_le {M : Ω → Z → L.SubspaceFlag} (e : ∀ x ζ, M x ζ = m (τ (part ζ) x) ζ) (H : RandomMarks κ M) :
    ∫ x, T.resp (M x) t z (T.avg (M x) t z) ∂μ ≤ ∫ x, T.resp (M x.1) t z (T.avg (M x.2) t z) ∂μ.prod μ + 2 * ε * T.total κ z := by
  classical
  let N (S : Finset ι) (s : S → X) ζ := if h : part ζ ∈ S then m (s ⟨_, h⟩) ζ else 0
  have nn (x ζ) : 0 ≤ κ ζ := (Flag.norm_nonneg _).trans (H.le x ζ)
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  have R (S) : RandomMarks κ (N S) := .glue (m := fun i (s : S → X) ζ => if h : i ∈ S then m (s ⟨_, h⟩) ζ else 0)
    (fun i => by split_ifs; exacts [h.comp (by fun_prop), ⟨h.1, .const 0, by simp [nn x₀]⟩]) p
  have c (i) := h.1.indicator (p (measurableSet_singleton i))
  have R₁ (i) : RandomMarks ((part ⁻¹' {i}).indicator κ) (N {i}) :=
    ⟨c i, (R _).2, fun s ζ => le_indicator_apply (fun _ => (R _).3 ..) (by simp +contextual [N])⟩
  let σ (S : Finset ι) x (i : S) := τ i x
  have s (S) : Measurable (σ S) := by fun_prop
  have sum (x y) : T.resp (M x) t z y = ∑ i, T.resp (N {i} (σ _ x)) t z y := Eq.trans
    (integral_congr_ae (.of_forall fun ω => by dsimp only; rw [Fintype.sum_eq_single (part (T.θ ω * z⁻¹)) fun i n => by simp [N, n.symm]]; simp [N, σ, e]))
    (integral_finsetSum _ fun i _ => T.integrable_resp ((R₁ i).marked _) z y)
  have total : T.total κ z = ∑ i, T.total ((part ⁻¹' {i}).indicator κ) z :=
    Eq.trans (by simp [Frobenius.total, indicator]) (integral_finsetSum _ fun i _ => T.integrable_total (c i) z)
  have I (i) {y} (b : BddFlags y) := (((R₁ i).comp (s _)).resp T t z b).integrable (μ := μ)
  have J (i) {y : Ω → L.SubspaceFlag} (b : BddFlags y) := ((((R₁ i).comp (s _)).comp measurable_fst).resp T t z (b.comp measurable_snd)).integrable (μ := μ.prod μ)
  simp only [sum]
  rw [total, integral_finsetSum _ fun i _ => I i (H.avg T t z), integral_finsetSum _ fun i _ => J i (H.avg T t z), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have B := ((R {i}ᶜ).comp (s _)).avg T t z
  have near (x u) := ((R₁ i).abs_resp_sub T t z u _ _).trans <| mul_le_mul_of_nonneg_left (((T.d2_avg_le (H.marked x) ((R {i}ᶜ).marked (σ _ x)) t z).trans
    (T.total_mono ((H.marked x).d2 ((R _).marked _)) (c i) (fun ζ => by by_cases o : part ζ = i <;> simp [N, σ, e, o, h.le]) z)).trans (small i))
      (T.total_nonneg (indicator_nonneg fun ζ _ => nn x₀ ζ) z)
  have a := norm_integral_le_of_norm_le_const (G := ℝ) (μ := μ) (.of_forall fun x => near x (σ _ x))
  have b := norm_integral_le_of_norm_le_const (G := ℝ) (μ := μ.prod μ) (.of_forall fun x => near x.2 (σ _ x.1))
  rw [integral_sub (I i (H.avg T t z)) (I i B)] at a
  rw [integral_sub (J i (H.avg T t z)) (J i B)] at b
  have F := (((R₁ i).comp measurable_fst).resp T t z (((R {i}ᶜ).avg T t z).comp measurable_snd)).1
  have same := integral_map (μ := μ) ((s {i}).prodMk (s {i}ᶜ)).aemeasurable F.aestronglyMeasurable
  rw [(indepFun_iff_map_prod_eq_prod_map_map (s _).aemeasurable (s _).aemeasurable).1 (ind.indepFun_finset _ _ disjoint_compl_right k),
    Measure.map_prod_map _ _ (s _) (s _), integral_map (by fun_prop) F.aestronglyMeasurable] at same
  simp only [Real.norm_eq_abs, abs_le, probReal_univ, Prod.map] at a b same
  linarith

theorem random_le {M' : Ω' → Z → L.SubspaceFlag} (H' : RandomMarks κ M')
    (law : ∀ (ζ) (F : Sq (L.Sub Unit) → ℝ), Continuous F → ∫ x, F ⟨m (τ (part ζ) x) ζ⟩ ∂μ = ∫ x, F ⟨M' x ζ⟩ ∂μ') :
    ∫ x, ‖T.avg (fun ζ => m (τ (part ζ) x) ζ) t z‖ ^ 2 ∂μ - ∫ x, ‖T.avg (M' x) t z‖ ^ 2 ∂μ' ≤ 4 * ε * T.total κ z := by
  let M x ζ := m (τ (part ζ) x) ζ
  have H : RandomMarks κ M := .glue (fun i => h.comp (k i)) p
  have a := auxiliary_le T t z h p k ind small (fun _ _ => rfl) H
  have B := H.avg T t z
  have I := (H.resp T t z B).integrable (μ := μ)
  have J := ((H.comp measurable_fst).resp T t z (B.comp measurable_snd)).integrable (μ := μ.prod μ)
  have K := (B.norm.pow 2).integrable (μ := μ)
  have b := integral_mono (K.add ((J.integral_prod_right.sub I).const_mul 2)) (integrable_const (∫ x, ‖T.avg (M' x) t z‖ ^ 2 ∂μ')) fun x => by
    have e (y) : ∫ x, T.resp (M x) t z y ∂μ = ∫ x, T.resp (M' x) t z y ∂μ' := by
      rw [H.integral_resp, H'.integral_resp]
      exact integral_congr_ae (.of_forall fun ω => law _ _ (continuous_of_le (F := (response _ _ · y)) ‖y‖ fun _ _ => (le_of_abs_le (abs_rampPairing_sub_left ..)).trans
        ((mul_le_mul_of_nonneg_right (rampDist_le_l2Dist ..) (by simp)).trans_eq (mul_comm ..))))
    have i := ((H'.resp T t z (.const (T.avg (M x) t z))).integrable (μ := μ')).const_mul 2
    have l := integral_mono (i.fun_add (integrable_const (‖T.avg (M x) t z‖ ^ 2 - 2 * T.resp (M x) t z (T.avg (M x) t z)))) ((H'.avg T t z).norm.pow 2).integrable
      fun x' => by
        dsimp only
        linarith [T.two_mul_resp_le (H'.marked x') t z (T.height_avg_ne_top (H.marked x) t z), T.resp_avg (H.marked x) t z,
          sq_nonneg (d2 (T.avg (M' x') t z) (T.avg (M x) t z))]
    rw [integral_add i (integrable_const _), integral_const_mul, ← e, integral_const, probReal_univ, one_smul] at l
    dsimp only [Pi.add_apply, Pi.sub_apply]; linarith
  rw [integral_add' K ((J.integral_prod_right.sub I).const_mul 2), integral_const_mul, integral_sub' J.integral_prod_right I, ← integral_prod_symm _ J,
    integral_const, probReal_univ, one_smul] at b
  linarith

theorem random_marks {m' : X' → Z → L.SubspaceFlag} {τ' : ι → Ω' → X'} (h' : RandomMarks κ m') (k' : ∀ i, Measurable (τ' i)) (ind' : iIndepFun τ' μ')
    (law : ∀ (ζ) (F : Sq (L.Sub Unit) → ℝ), Continuous F → ∫ x, F ⟨m (τ (part ζ) x) ζ⟩ ∂μ = ∫ x, F ⟨m' (τ' (part ζ) x) ζ⟩ ∂μ') :
    |∫ x, ‖T.avg (fun ζ => m (τ (part ζ) x) ζ) t z‖ ^ 2 ∂μ - ∫ x, ‖T.avg (fun ζ => m' (τ' (part ζ) x) ζ) t z‖ ^ 2 ∂μ'| ≤ 4 * ε * T.total κ z :=
  abs_sub_le_iff.2 ⟨random_le T t z h p k ind small (.glue (fun i => h'.comp (k' i)) p) law,
    random_le T t z h' p k' ind' small (.glue (fun i => h.comp (k i)) p) fun ζ F c => (law ζ F c).symm⟩

end GaussianFoundations.SlidingFunctions.Averages
