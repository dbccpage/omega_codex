import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Height
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.NonpositiveCurvature

noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology ENNReal Motives.Curved
variable {α β Ω Ω' : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {y z : Ω → Flag α} {b : Flag α} {P : α → Prop} {f : Map α β} {C : ℝ}

theorem bary_congr (e : ∀ᵐ ω ∂μ, y ω = z ω) : bary μ y = bary μ z := by
  have h b : ∫ ω, d2 (y ω) b ^ 2 ∂μ = ∫ ω, d2 (z ω) b ^ 2 ∂μ := integral_congr_ae (e.mono fun _ e => by simp [e])
  simp only [bary, h]

theorem continuous_sq {T : Type*} [TopologicalSpace T] {y : T → Flag α} (h : ∀ t, Converges y (𝓝 t) (y t)) : Continuous fun t => Sq.mk (y t) :=
  continuous_iff_continuousAt.2 fun t => (h t).sq

namespace Random

theorem of_le {g : Ω → ℝ} (m : AEStronglyMeasurable (fun ω => Sq.mk (y ω)) μ) (i : MemLp g 2 μ) (l : ∀ᵐ ω ∂μ, ‖y ω‖ ≤ g ω) : Random μ y :=
  ⟨m, i.mono' (Sq.continuous_norm.comp_aestronglyMeasurable m) (by simpa [abs_of_nonneg] using l)⟩

theorem const [IsFiniteMeasure μ] (b : Flag α) : Random μ fun _ => b := ⟨aestronglyMeasurable_const, memLp_const _⟩

theorem of_continuous [IsFiniteMeasure μ] [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [SecondCountableTopology Ω]
    (c : ∀ ω, Converges y (𝓝 ω) (y ω)) (l : ∀ᵐ ω ∂μ, ‖y ω‖ ≤ C) : Random μ y := of_le (continuous_sq c).aestronglyMeasurable (memLp_const C) l

theorem of_finite [IsFiniteMeasure μ] [Finite Ω] [MeasurableSingletonClass Ω] : Random μ y := ⟨.of_discrete, .of_discrete⟩

variable (h : Random μ y) (k : Random μ z)
include h

theorem comp {g : Ω' → Ω} (m : MeasurePreserving g ν μ) : Random ν fun ω => y (g ω) := ⟨h.1.comp_measurePreserving m, h.2.comp_measurePreserving m⟩

protected theorem map (s : f.IsSpec) : Random μ fun ω => (y ω).map f :=
  ⟨(continuous_flagMap f s).comp_aestronglyMeasurable h.1, by simpa only [s.norm] using h.2⟩

protected theorem smul (p : 0 ≤ C) : Random μ fun ω => C • y ω :=
  ⟨(Sq.continuous_smul.comp (.prodMk_right C)).comp_aestronglyMeasurable h.1, by simpa only [Flag.norm_smul _ p] using h.2.const_mul C⟩

include k

theorem memLp_d2 : MemLp (fun ω => d2 (y ω) (z ω)) 2 μ :=
  (h.2.add k.2).mono' (h.1.dist k.1) (.of_forall fun _ => by simpa [abs_of_nonneg] using d2_le_norm_add ..)

theorem integrable_pair : Integrable (fun ω => pair (y ω) (z ω)) μ :=
  (h.2.integrable_mul k.2).mono' (Sq.continuous_pair.comp_aestronglyMeasurable (h.1.prodMk k.1)) (.of_forall fun _ => abs_pair_le ..)

protected theorem add [CompleteSpace α] : Random μ fun ω => y ω + z ω :=
  have := Sq.continuous_add.comp_aestronglyMeasurable (h.1.prodMk k.1)
  of_le this (h.2.add k.2) (.of_forall fun _ => Flag.norm_add_le ..)

omit k in
theorem tendsto_pair [IsFiniteMeasure μ] {ι : Type*} {l : Filter ι} {w : ι → Flag α} (t : Converges w l b) :
    Tendsto (fun i => ∫ ω, pair (y ω) (w i) ∂μ) l (𝓝 (∫ ω, pair (y ω) b ∂μ)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (by simp) (fun i => ?_) (by simpa using t.mul_const (∫ ω, ‖y ω‖ ∂μ)))
  rw [← integral_sub (h.integrable_pair (const _)) (h.integrable_pair (const _)), ← integral_const_mul]
  exact norm_integral_le_of_norm_le ((h.2.integrable one_le_two).const_mul _) (.of_forall fun ω => by simpa [pair_comm (y ω)] using abs_pair_sub_le ..)

end Random

variable [CompleteSpace α] [CompleteSpace β] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

instance : Nonpos (Sq α) := ⟨fun y z => ⟨mid y.1 z.1⟩, fun _ _ _ => d2_mid_sq_le ..⟩

namespace Random
variable (h : Random μ y)
include h

theorem isBary : IsBary μ (fun ω => Sq.mk (y ω)) ⟨bary μ y⟩ := by
  obtain ⟨⟨b⟩, k⟩ := exists_isBary (y := fun ω => Sq.mk (y ω)) fun z => h.memLp_d2 (const z.1)
  have l : ∫ ω, d2 (y ω) (bary μ y) ^ 2 ∂μ ≤ _ := Classical.epsilon_spec (p := fun b => ∀ z, ∫ ω, d2 (y ω) b ^ 2 ∂μ ≤ ∫ ω, d2 (y ω) z ^ 2 ∂μ)
    ⟨b, fun z => le_of_add_le_of_nonneg_left (k.le ⟨z⟩) (sq_nonneg _)⟩ b
  have := k.le ⟨bary μ y⟩
  rwa [← show b = bary μ y from d2_eq_zero.1 (by simp only [Sq.dist_eq] at this; nlinarith)]

theorem variance (z : Flag α) : ∫ ω, d2 (y ω) (bary μ y) ^ 2 ∂μ + d2 (bary μ y) z ^ 2 ≤ ∫ ω, d2 (y ω) z ^ 2 ∂μ := h.isBary.le ⟨z⟩

private theorem key (z : Flag α) : ‖bary μ y‖ ^ 2 - ∫ ω, pair (y ω) (bary μ y) ∂μ ≤ pair (bary μ y) z - ∫ ω, pair (y ω) z ∂μ := by
  have e z : ∫ ω, d2 (y ω) z ^ 2 ∂μ = ∫ ω, ‖y ω‖ ^ 2 ∂μ - 2 * ∫ ω, pair (y ω) z ∂μ + ‖z‖ ^ 2 := by
    have i := (h.integrable_pair (const z)).const_mul 2
    simp only [d2_sq]; rw [integral_add (h.2.integrable_sq.sub' i) (integrable_const _), integral_sub h.2.integrable_sq i]; simp [integral_const_mul]
  linarith [e z, e (bary μ y), h.variance z, d2_sq (bary μ y) z]

theorem norm_bary_sq : ‖bary μ y‖ ^ 2 = ∫ ω, pair (y ω) (bary μ y) ∂μ := by
  have a := key h 0; have b := key h ((2 : ℝ) • bary μ y)
  simp [pair_smul_right, integral_const_mul] at a b; linarith

theorem le_pair_bary (z : Flag α) : ∫ ω, pair (y ω) z ∂μ ≤ pair (bary μ y) z := by linarith [key h z, h.norm_bary_sq]

theorem le_pair_bary_of_le (l : ∀ᵐ ω ∂μ, C ≤ pair (y ω) b) : C ≤ pair (bary μ y) b := by
  simpa using (integral_mono_ae (integrable_const C) (h.integrable_pair (const b)) l).trans (h.le_pair_bary b)

theorem bary_eq (l : ∫ ω, pair (y ω) (bary μ y) ∂μ ≤ pair b (bary μ y)) (n : ‖b‖ ^ 2 ≤ ∫ ω, pair (y ω) b ∂μ) : bary μ y = b :=
  eq_of_le_pair (by linarith [h.norm_bary_sq, h.le_pair_bary b, pair_comm b (bary μ y)])

theorem mean_bary : (bary μ y).mean = ∫ ω, (y ω).mean ∂μ :=
  le_antisymm (by simpa [integral_neg] using h.le_pair_bary (.const (-1))) (by simpa using h.le_pair_bary (.const 1))

theorem bary_smul (p : 0 ≤ C) : bary μ (fun ω => C • y ω) = C • bary μ y := by
  apply (h.smul p).bary_eq <;> simp only [pair_smul_left _ _ p, pair_smul_right _ _ p, integral_const_mul, Flag.norm_smul _ p, ← h.norm_bary_sq]
  exacts [mul_le_mul_of_nonneg_left (h.le_pair_bary _) p, le_of_eq (by ring)]

omit [CompleteSpace α] [IsProbabilityMeasure ν] in
theorem bary_comp {g : Ω' → Ω} (m : MeasurePreserving g ν μ) : bary ν (fun ω => y (g ω)) = bary μ y := by
  have e b : ∫ ω, d2 (y ω) b ^ 2 ∂μ = ∫ ω, d2 (y (g ω)) b ^ 2 ∂ν := by
    have := (h.memLp_d2 (const b)).integrable_sq.1
    rw [← m.map_eq] at this ⊢; exact integral_map m.aemeasurable this
  simp only [bary, e]

theorem d2_bary_le_of_lipschitz {z : Ω' → Flag α} (k : Random ν z)
    (l : ∀ g : Flag α → ℝ, g 0 = 0 → (∀ a b, |g a - g b| ≤ d2 a b) → ∫ ω, g (y ω) ∂μ - ∫ ω, g (z ω) ∂ν ≤ C) : d2 (bary μ y) (bary ν z) ≤ C := by
  refine le_trans ?_ (l (fun a => (pair a (bary μ y) - pair a (bary ν z)) / d2 (bary μ y) (bary ν z)) (by simp) fun a b => ?_)
  · obtain e | p := (d2_nonneg (bary μ y) (bary ν z)).eq_or_lt
    · simp [← e]
    rw [integral_div, integral_div, ← sub_div, le_div_iff₀ p, ← sq, d2_sq, integral_sub (h.integrable_pair (const _)) (h.integrable_pair (const _)),
      integral_sub (k.integrable_pair (const _)) (k.integrable_pair (const _))]
    linarith [h.norm_bary_sq, k.norm_bary_sq, h.le_pair_bary (bary ν z), k.le_pair_bary (bary μ y), pair_comm (bary μ y) (bary ν z)]
  · rw [← sub_div, abs_div, abs_of_nonneg (d2_nonneg ..)]
    exact div_le_of_le_mul₀ (by simp) (by simp) (le_of_eq_of_le (by ring_nf) (abs_pair_cross_le ..))

theorem d2_bary_le (k : Random μ z) : d2 (bary μ y) (bary μ z) ≤ ∫ ω, d2 (y ω) (z ω) ∂μ := h.d2_bary_le_of_lipschitz k fun g e l => by
  have i {y} (h : Random μ y) : Integrable (fun ω => g (y ω)) μ := (h.2.integrable one_le_two).mono'
    ((LipschitzWith.mk_one (f := fun a : Sq α => g a.1) fun _ _ => l ..).continuous.comp_aestronglyMeasurable h.1)
    (.of_forall fun ω => by simpa [e] using l (y ω) 0)
  rw [← integral_sub (i h) (i k)]; exact integral_mono ((i h).sub (i k)) ((h.memLp_d2 k).integrable one_le_two) fun _ => le_of_abs_le (l ..)

theorem induction {p : Flag α → Prop} (sample : ∀ᵐ ω ∂μ, p (y ω)) (mid : ∀ a b, p a → p b → p (mid a b))
    (closed : IsClosed {a : Sq α | p a.1}) : p (bary μ y) := h.isBary.mem (C := {a : Sq α | p a.1}) (fun _ a _ b => mid _ _ a b) closed sample

theorem exists_converges {p : Flag α → Prop} (sample : ∀ᵐ ω ∂μ, p (y ω)) (mid : ∀ a b, p a → p b → p (mid a b)) :
    ∃ z : ℕ → Flag α, (∀ n, p (z n)) ∧ Converges z atTop (bary μ y) := by
  have := h.induction (p := fun b => Sq.mk b ∈ closure {a : Sq α | p a.1}) (sample.mono fun _ m => subset_closure m)
    (fun a b ha hb => by
      obtain ⟨u, m, s⟩ := mem_closure_iff_seq_limit.1 ha; obtain ⟨v, n, t⟩ := mem_closure_iff_seq_limit.1 hb
      exact mem_closure_of_tendsto (Converges.mid (y := fun n => (u n).1) (z := fun n => (v n).1) (converges_iff.2 s) (converges_iff.2 t)).sq
        (.of_forall fun i => mid _ _ (m i) (n i))) isClosed_closure
  obtain ⟨z, m, t⟩ := mem_closure_iff_seq_limit.1 this
  exact ⟨fun n => (z n).1, m, converges_iff.2 t⟩

theorem bary_in (hP : IsLat P) (c : IsClosed {a | P a}) (m : ∀ᵐ ω ∂μ, (y ω).In P) : (bary μ y).In P :=
  h.induction (p := (·.In P)) m (fun _ _ a b => a.mid b hP c) ((isClosed_in c).preimage Sq.continuous_val)

theorem bary_map (e : f.IsEmb) : bary μ (fun ω => (y ω).map f) = (bary μ y).map f := by
  have k := h.map e.toIsSpec
  obtain ⟨b, q⟩ := k.induction (p := fun a => Sq.mk a ∈ range fun b : Sq α => Sq.mk (b.1.map f)) (.of_forall fun ω => ⟨⟨y ω⟩, rfl⟩)
    (by rintro _ _ ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩; exact ⟨⟨mid a.1 b.1⟩, by simp [e.map_mid]⟩)
    (Isometry.of_dist_eq (f := fun b : Sq α => Sq.mk (b.1.map f)) fun _ _ => e.d2 ..).isClosedEmbedding.isClosed_range
  refine k.bary_eq ?_ (by simp [e.pair, e.norm, h.norm_bary_sq])
  rw [← Sq.mk.inj q]; simpa only [e.pair] using h.le_pair_bary b.1

theorem jensen {φ : Flag α → ℝ≥0∞} (lsc : LowerSemicontinuous fun a : Sq α => φ a.1) (c : ∀ a b, 2 * φ (mid a b) ≤ φ a + φ b) :
    φ (bary μ y) ≤ ∫⁻ ω, φ (y ω) ∂μ := h.isBary.jensen h.1 lsc fun _ _ => c ..

theorem jensen₂ {z : Ω → Flag β} (k : Random μ z) {φ : Flag α → Flag β → ℝ≥0∞} (lsc : LowerSemicontinuous fun p : Sq α × Sq β => φ p.1.1 p.2.1)
    (c : ∀ a a' b b', 2 * φ (mid a a') (mid b b') ≤ φ a b + φ a' b') : φ (bary μ y) (bary μ z) ≤ ∫⁻ ω, φ (y ω) (z ω) ∂μ :=
  (h.isBary.prod k.isBary).jensen (φ := fun p => φ p.fst.1 p.snd.1) ((WithLp.prod_continuous_toLp ..).comp_aestronglyMeasurable (h.1.prodMk k.1))
    (lsc.comp (WithLp.prod_continuous_ofLp ..)) fun _ _ => c ..

theorem cost_diffMean_barycentre_le (k : Random μ z) {φ} (c : IsYoung φ) : cost φ (bary μ y) (bary μ z) ≤ ∫⁻ ω, cost φ (y ω) (z ω) ∂μ :=
  h.jensen₂ k (c.lowerSemicontinuous.comp (Sq.continuous_val.prodMap Sq.continuous_val)) c.cost_diffMean_mid_le

theorem lintegral_bary_le {φ} (c : IsYoung φ) : ∫⁻ x, .ofReal (φ x) ∂(bary μ y).law ≤ ∫⁻ ω, ∫⁻ x, .ofReal (φ x) ∂(y ω).law ∂μ := by
  have e : bary μ (fun _ => (0 : Flag α)) = 0 := (const 0).bary_eq (by simp) (by simp)
  simpa only [e, cost_differenceMean_zero _ c.continuous.measurable] using h.cost_diffMean_barycentre_le (const 0) c

end Random

@[simp] theorem bary_const (b : Flag α) : bary μ (fun _ => b) = b := (Random.const b).bary_eq (by simp) (by simp)

theorem Random.d2_bary_le_of_le (h : Random μ y) (k : Random μ z) (l : ∀ᵐ ω ∂μ, d2 (y ω) (z ω) ≤ C) : d2 (bary μ y) (bary μ z) ≤ C := by
  simpa using (h.d2_bary_le k).trans (integral_mono_ae ((h.memLp_d2 k).integrable one_le_two) (integrable_const C) l)

theorem Random.d2_bary_le_const (h : Random μ y) (l : ∀ᵐ ω ∂μ, d2 (y ω) b ≤ C) : d2 (bary μ y) b ≤ C := by
  simpa using h.d2_bary_le_of_le (.const b) l

theorem Random.height_bary_le {L : Lin} [Ranked L] [Degrees L] [Complete L] {ι : Type} [Finite ι] {y : Ω → Flag (L.Sub ι)} (h : Random μ y) :
    (bary μ y).height ≤ ∫⁻ ω, (y ω).height ∂μ := h.jensen (lowerSemicontinuous_height.comp Sq.continuous_val) fun _ _ => height_mid_le ..

open ProbabilityTheory in
theorem d2_bary_interval {y : ℝ → Flag α} (c : ∀ t, Converges y (𝓝 t) (y t)) (b : ∀ t, ‖y t‖ ≤ C) {a : ℝ} (p : 0 < a) (δ : ℝ) :
    d2 (bary volume[|Icc 0 a] fun t => y (t + δ)) (bary volume[|Icc 0 a] y) ≤ 2 * C * |δ| / a := by
  have := cond_isProbabilityMeasure_of_finite (μ := volume) (s := Icc 0 a) (by simpa) (by simp)
  refine (Random.of_le (y := fun t => y (t + δ)) ((continuous_sq c).comp (continuous_add_const δ)).aestronglyMeasurable (memLp_const C)
    (.of_forall fun _ => b _)).d2_bary_le_of_lipschitz (.of_continuous c (.of_forall b)) fun g z l => ?_
  have e (F : ℝ → ℝ) : ∫ t, F t ∂volume[|Icc 0 a] = (∫ t in 0..a, F t) / a := by
    simp [ProbabilityTheory.cond, p.le, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le, inv_mul_eq_div]
  have i s t : IntervalIntegrable (fun t => g (y t)) volume s t :=
    ((LipschitzWith.mk_one (f := fun a : Sq α => g a.1) fun _ _ => l ..).continuous.comp (continuous_sq c)).intervalIntegrable s t
  have k s : |∫ t in s..s + δ, g (y t)| ≤ C * |δ| := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s + δ) (f := fun t => g (y t))
      fun t _ => le_trans (by simpa [z] using l (y t) 0) (b t)
  rw [e, e, ← sub_div, intervalIntegral.integral_comp_add_right fun t => g (y t)]; gcongr
  linarith [intervalIntegral.integral_interval_sub_interval_comm (i 0 a) (i (0 + δ) (a + δ)) (i _ _), abs_le.1 (k 0), abs_le.1 (k a)]

end GaussianFoundations.Flag
