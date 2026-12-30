import Gln.GaussianModel.Foundations.SlidingFunctions.ConditionalMeans.GenericPoints
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.Dense

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Means
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set
variable {L : Lin} [World L] {Z : Flow} {m m' : Z → L.SubspaceFlag} {B C ε : ℝ}

theorem exists_simple (h : BddFlags m) (B) (e : 0 < ε) : ∃ (t : ℕ) (y : Fin t → Z) (k : Z → Fin t), Measurable k ∧ (∀ᵐ ζ, ContinuousAt k ζ) ∧
    ∫ ζ, d2 (m ζ) (m (y (k ζ))) ∂vol Z B < ε := by
  obtain ⟨C, b⟩ := h.2
  have lim {f : ℕ → Z → Z} {g : Z → Z} (k : ∀ i, Measurable (f i)) (t : ∀ᵐ ζ, Tendsto (fun i => Sq.mk (m (f i ζ))) atTop (𝓝 ⟨m (g ζ)⟩))
      (l : ∫ ζ, d2 (m ζ) (m (g ζ)) ∂vol Z B < ε) : ∃ i, ∫ ζ, d2 (m ζ) (m (f i ζ)) ∂vol Z B < ε :=
    ((tendsto_integral_of_dominated_convergence (μ := vol Z B) _ (fun i => (h.d2 (h.comp (k i))).1.aestronglyMeasurable) (integrable_const (C + C))
      (fun i => .of_forall fun ζ => by grw [Real.norm_of_nonneg (d2_nonneg ..), d2_le_norm_add, b, b])
      (ae_restrict_of_ae (t.mono fun ζ t => (tendsto_const_nhds (x := Sq.mk (m ζ))).dist t))).eventually_lt_const l).exists
  obtain ⟨S, sub, c, d⟩ := (StronglyMeasurable.isSeparable_range h.1).exists_countable_dense_subset
  obtain ⟨q, rfl⟩ := c.exists_eq_range (closure_nonempty_iff.1 ((range_nonempty _).mono d))
  choose y hy using fun n => sub (mem_range_self n)
  borelize (Sq (L.Sub Unit))
  let k (n ζ) := Fin.ofNat (n + 1) (SimpleFunc.nearestPtInd q n ⟨m ζ⟩)
  have mk (n) : Measurable (k n) := (measurable_from_top (f := Fin.ofNat (n + 1))).comp ((SimpleFunc.measurable _).comp (StronglyMeasurable.measurable h.1))
  obtain ⟨n, l⟩ := lim (f := fun n ζ => y (k n ζ)) (g := id) (fun n => (measurable_from_top (f := fun i : Fin _ => y i)).comp (mk n))
    (.of_forall fun ζ => (SimpleFunc.tendsto_nearestPt (d (mem_range_self ζ))).congr fun n => by
      simp [k, SimpleFunc.nearestPt, hy, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (SimpleFunc.nearestPtInd_le ..))]) (by simpa)
  obtain ⟨k', c, t⟩ := exists_steps (mk n)
  obtain ⟨i, l⟩ := lim (f := fun i ζ => y (k' i ζ)) (fun i => (measurable_from_top (f := fun i : Fin _ => y i)).comp (c i).1)
    (t.mono fun ζ t => tendsto_const_nhds.congr' (t.mono fun i e => by simp only [e])) l
  exact ⟨n + 1, (y ·), k' i, (c i).1, (c i).2, l⟩

theorem exists_continuous (h : IsMarking C B m) (e : 0 < ε) :
    ∃ m', IsMarking C B m' ∧ (∀ᵐ ζ, ContinuousAt (fun ζ => Sq.mk (m' ζ)) ζ) ∧ ∫ ζ, d2 (m ζ) (m' ζ) < ε := by
  obtain ⟨t, y, k, mk, c, l⟩ := exists_simple h.marked.1 B e
  have zero {ζ} (n : ¬|Z.pos ζ| ≤ B) : m ζ = 0 := by_contra fun e => n (h.support e)
  have far : m (Z.real (B + 1)) = 0 := zero (by rw [Z.pos_real]; grind)
  refine ⟨fun ζ => m (if |Z.pos ζ| ≤ B then y (k ζ) else Z.real (B + 1)),
    ⟨h.1.comp_measurable (.ite (isCompact_within Z B).measurableSet (measurable_from_top.comp mk) measurable_const), fun _ => h.2 _,
      fun _ => h.3 _, fun _ => h.4 _, by grind⟩, ?_, lt_of_eq_of_lt ?_ l⟩
  · filter_upwards [c, ae_pos_ne Z B, ae_pos_ne Z (-B)] with ζ c a b
    have t := Z.continuous_pos.abs.tendsto ζ
    obtain l | l : |Z.pos ζ| < B ∨ B < |Z.pos ζ| := by grind
    · refine EventuallyEq.continuousAt (y := ⟨m (y (k ζ))⟩) ?_
      filter_upwards [t.eventually_le_const l, c ((isOpen_discrete {k ζ}).mem_nhds rfl)] with x l (e : k x = k ζ)
      simp [l, e]
    · exact EventuallyEq.continuousAt (y := ⟨0⟩) ((t.eventually_const_lt l).mono fun x l => by simp [l.not_ge, far])
  · rw [integral_vol]
    congr with ζ
    by_cases n : |Z.pos ζ| ≤ B
    exacts [by simp [cut, n], by simp [cut, n, far, zero n]]

variable [Sheaves L] [Places L] [Averaging L] {D : PrimeDivisors L Nat.Primes} (T : Tower D Z) [Values T] {X : Type*} {l : Filter X} {z : X → Z}

theorem settles (t : Tendsto z l (generic Z)) (h : IsMarking C B m) (h' : IsMarking C B m') :
    DependsAsymptoticallyOnParameter l (fun x => near D B (Z.pos (z x))) (fun x ω => T.θ ω * (z x)⁻¹) fun x ω =>
      response ω.2 (D.thick 1 (Z.pos (z x) - Real.log ω.1) ω) (m' (T.θ ω * (z x)⁻¹)) (T.avg m 0 (z x)) := fun δ d => by
  have b := h'.marked.1
  obtain ⟨K, hK⟩ := (T.bddFlags_avg h.marked (measurable_const (a := 0)) measurable_id).2
  obtain ⟨K', hK'⟩ := b.2
  have K₀ := (Flag.norm_nonneg _).trans (hK 1)
  obtain ⟨ε, e, hε⟩ := exists_pos_mul_lt d (K + (vol Z B).real univ * K')
  obtain ⟨m₁, h₁, c, l₁⟩ := exists_continuous h e
  obtain ⟨n, y, k, mk, -, l₂⟩ := exists_simple b B e
  choose r lim using fun j => Values.responses (T := T) h₁ c (h'.neutral (y j)) one_pos
  have br (j) := (within_cut (r j).continuous.measurable (locallyBounded (r j).continuous) B).confined.1
  choose R hR using fun j => (br j).2
  refine ⟨fun ζ => cut B (r (k ζ)) ζ, ⟨(measurable_from_prod_countable_right (f := fun x : Fin n × Z => cut B (r x.1) x.2) fun j => (br j).1).comp
    (mk.prodMk measurable_id), (Finite.exists_le R).imp fun _ l ζ => (hR _ ζ).trans (l _)⟩, ?_⟩
  have bd := (b.d2 (b.comp ((measurable_from_top (f := y)).comp mk))).mul (.const K)
  have t₂ := ((spreads T t B).tendsto _ (bd.add (.const (K' * ε)))).add (tendsto_finsetSum .univ fun j _ => (lim j B).comp (t.mono_right generic_le))
  rw [integral_add bd.integrable (integrable_const _), integral_mul_const, integral_const, Finset.sum_const_zero, smul_eq_mul] at t₂
  filter_upwards [t₂.eventually_le_const (u := δ) (by linarith! [mul_le_mul_of_nonneg_right l₂.le K₀]),
    t.eventually ((tendsto_total T (h.marked.d2 h₁.marked)).eventually_le_const l₁)] with x le close
  let err (j) (ω : Integers.PrimePlace L) :=
    |response ω.2 (D.thick 1 (Z.pos (z x) - Real.log ω.1) ω) (m' (y j)) (T.avg m₁ 0 (z x)) - r j (T.θ ω * (z x)⁻¹)|
  have ie (j) : Integrable (err j) (near D B (Z.pos (z x))) := (Integrable.sub (BddReal.integrable (by fun_prop))
    (((br j).comp (T.measurable_θ.mul_const (z x)⁻¹)).integrable.congr ((ae_cut T B _).mono fun _ e => e _))).abs
  have is := integrable_finsetSum .univ fun j _ => ie j
  have i := ((bd.add (.const (K' * ε))).comp (T.measurable_θ.mul_const (z x)⁻¹)).integrable (μ := near D B (Z.pos (z x)))
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (i.add is) ((ae_cut T B (z x)).mono fun ω e => ?_)).trans
    (by rw [integral_add' i is, integral_finsetSum _ fun j _ => ie j]; exact le)
  simp only [e, Pi.add_apply]
  refine (abs_sub_le ..).trans (add_le_add ((abs_sub_le ..).trans (add_le_add ((abs_rampPairing_sub_left _ _ _ (m' (y (k (T.θ ω * (z x)⁻¹)))) _).trans ?_)
    ((abs_rampPairing_sub_right ..).trans ?_))) (Finset.single_le_sum (f := (err · ω)) (fun _ _ => abs_nonneg _) (Finset.mem_univ (k (T.θ ω * (z x)⁻¹)))))
  · exact mul_le_mul (rampDist_le_l2Dist ..) (hK _) (Flag.norm_nonneg _) (d2_nonneg ..)
  · exact mul_le_mul (hK' _) ((T.d2_avg_le h.marked h₁.marked ..).trans close) (d2_nonneg ..) ((Flag.norm_nonneg _).trans (hK' 1))

end GaussianFoundations.SlidingFunctions.Means
