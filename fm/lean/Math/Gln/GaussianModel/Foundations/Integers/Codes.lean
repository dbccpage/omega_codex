import Gln.GaussianModel.Foundations.Integers.Defs
import Gln.GaussianModel.Foundations.Integers.LocalDistance
import Gln.GaussianModel.Foundations.Integers.PrimeIntervals

noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology Galois Places MeasureTheory Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {ι κ : Type} [Finite ι] [Finite κ] {Z Z' : Flow}

theorem most_of_length {ℓ : ℝ} (p : 0 < ℓ) {Q : PrimePlace L → Prop} (h : Tendsto (fun P => window D ℓ P {x | ¬Q x}) atTop (𝓝 0)) :
    ∀ᶠ x in most D, Q x := most_iff.1 fun m => by
  obtain ⟨n, l⟩ := Archimedean.arch m p
  induction n generalizing m with
  | zero =>
    have e P : primesIn m P = ∅ := by ext; simp at l ⊢; intro; linarith
    simp [window_apply, e]
  | succ n ih =>
    have := h.add ((ih _ le_rfl).comp (tendsto_atTop_add_const_right _ ℓ tendsto_id))
    refine tendsto_nhds_bot_mono' (add_zero (0 : ENNReal) ▸ this) fun P => ?_
    simp only [Function.comp, id, window_apply]
    classical
    rw [← Finset.sum_union_inter]
    refine le_add_right (Finset.sum_le_sum_of_subset fun p => ?_)
    simp only [Finset.mem_union, mem_primesIn, mem_Ico, succ_nsmul] at l ⊢; grind

theorem monotone_thickDist (x) (X Y : L.Sub ι) : Monotone (thickDist D x · X Y) :=
  (monotone_locDist x.2 X Y).comp (monotone_id.mul_const (mul_nonneg (weight_pos _).le (order_nonneg ..)))

omit [Sheaves L] [Places L] in
theorem FiniteHeight.auxCondition_of_finiteHeight {A : Z → L.Sub ι} (h : FiniteHeight A) : SubspaceFamilyCondition A := fun _ e => h.imp fun _ h z => ⟨_, (h z).1, by simp [e.le], (h z).2⟩

omit [Sheaves L] [Places L] in
theorem SubspaceFamilyCondition.neutral {A : Z → L.Sub ι} (h : SubspaceFamilyCondition A) {X : L.Sub ι} (k : ∀ ε > 0, ∀ t, ∃ z, Z.pos z ≤ t ∧ dist (A z) X ≤ ε) : Neutral X := by
  have key {c} (p : 0 < c) : Bdl X ∧ ht X ≤ c := (Metric.mem_of_closed' (Degrees.closed c)).2 fun ε e => by
    obtain ⟨C, h⟩ := h (ε / 3) (by positivity)
    obtain ⟨t, l⟩ := eventually_atBot.1 ((mul_zero C ▸ Real.tendsto_exp_atBot.const_mul C).eventually_le_const p)
    obtain ⟨z, low, near⟩ := k (ε / 3) (by positivity) t
    obtain ⟨Y, b, d, u⟩ := h z
    exact ⟨Y, ⟨b, u.trans (l _ low)⟩, by linarith [dist_triangle Y (A z) X, dist_comm X Y]⟩
  exact neutral_iff_le.2 ⟨(key one_pos).1, le_of_forall_gt_imp_ge_of_dense fun _ p => (key p).2⟩

namespace Classes
variable (θ : Classes D Z)

theorem zero_lt_length : 0 < θ.length := by
  by_contra! l
  obtain ⟨c, p, h⟩ := θ.heavy
  have e P : primesIn θ.length P = ∅ := by ext; simp; intro; linarith
  simpa [window_apply, e, p.ne'] using h.exists

def toLine : Classes D .line := { θ with cls := Z.toLine ∘ θ.cls, measurable := (map_continuous Z.toLine).measurable.comp θ.measurable }

theorem isCode_of_lipschitz {f : Nat.Primes → Z} {A : Z → L.Sub Unit} {C : ℝ} (pos : ∀ p, Z.pos (f p) = Real.log p)
    (cls : ∀ z x, A (z * (θ.cls x)⁻¹) = A (z * (f x.1)⁻¹)) (u : UniformContinuous A) (fin : FiniteHeight A)
    (k : ∀ h > 0, ∀ᶠ p : Nat.Primes in cofinite, ∀ z, distAt ((h * Z.exp z * Real.log p) • D.div p) (A (z * f p)) (A z) ≤ C * h) : θ.IsCode A := by
  refine ⟨u, fin.auxCondition_of_finiteHeight, fun ε e => ?_⟩
  obtain ⟨h, h0, l⟩ := exists_pos_mul_lt e (Real.log 4 * Real.exp θ.length * C / ε)
  refine ⟨h, h0, fun z => (eventually_primesIn (k h h0) θ.length).mono fun P k => (window_le (c := .ofReal (C * h / ε)) fun p m => ?_).trans ?_⟩
  · have t := mul_pos (mul_pos h0 (Z.exp_pos z)) (weight_pos p)
    let F (v : L.Place) := locDist v (h * Z.exp z * (Real.log p / p) * order (D.div p) v) (A z) (A (z * (f p)⁻¹))
    have i : Integrable F (placesOver D p) := .of_bound (measurable_locDist _ _ measurable_id ((measurable_order _).const_mul _)).aestronglyMeasurable _
      (.of_forall fun v => (Real.norm_of_nonneg (locDist_nonneg ..)).trans_le (locDist_le ..))
    refine (measure_mono fun v m => ?_).trans ((placesOver_lt_le i (fun _ => locDist_nonneg ..) e).trans ?_)
    · simpa [F, thickDist, cls, mul_assoc] using m.2.le
    rw [integral_placesOver, integral_locDist_mul _ _ (D.div_nonneg p) t, D.divisorDegree_div, one_mul]
    gcongr
    convert k p m (z * (f p)⁻¹) using 3
    · rw [Z.exp_mul, Z.exp_inv, show Z.exp (f p) = p by rw [Flow.exp, pos, Real.exp_log (prime_pos p)]]; ring
    · simp
  · rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (le_of_eq_of_le (by ring) l.le)

theorem isCode_theta {Θ : Theta L} (θ : Classes Θ.primes Z) : θ.IsCode fun z => Θ.A (Z.pos z) :=
  Θ.congruent.elim fun C k => θ.isCode_of_lipschitz (f := fun p => Z.real (Real.log p)) (C := C) (by simp) (by simp [θ.pos_cls])
    (Θ.uniformContinuous.comp Z.lipschitz_pos.uniformContinuous) (Θ.ht_le.imp fun _ h _ => h _)
    fun h p => (k h p).mono fun _ k z => by simpa [Flow.exp] using k (Z.pos z) 1 le_rfl

variable {θ} {A : Z → L.Sub ι}

theorem IsCode.sum {B : Z → L.Sub κ} (a : θ.IsCode A) (b : θ.IsCode B) : θ.IsCode fun z => (A z).prod (B z) := by
  refine ⟨?_, fun ε e => ?_, fun ε e => ?_⟩
  · have h := a.uniformContinuous; have k := b.uniformContinuous
    rw [UniformContinuous, tendsto_uniformity_iff_dist_tendsto_zero] at *
    simpa [dist_prod] using h.add k
  · obtain ⟨C, h⟩ := a.cheap _ (half_pos e)
    obtain ⟨C', k⟩ := b.cheap _ (half_pos e)
    refine ⟨C + C', fun z => ?_⟩
    obtain ⟨X, x, _, _⟩ := h z
    obtain ⟨Y, y, _, _⟩ := k z
    exact ⟨X.prod Y, Bdl.prod x y, by rw [dist_prod]; linarith, by rw [Degrees.ht_prod x y]; linarith⟩
  obtain ⟨s, p, h⟩ := a.crosses _ (half_pos e)
  obtain ⟨t, q, k⟩ := b.crosses _ (half_pos e)
  refine ⟨min s t, lt_min p q, fun z => ?_⟩
  filter_upwards [h z, k z] with P h k
  refine (measure_mono fun x m => ?_).trans ((measure_union_le _ _).trans ((add_le_add h k).trans_eq ?_))
  · by_contra! n
    simp only [mem_union, mem_ofPred_eq, m.1, true_and, not_or, not_lt] at n
    have u := (monotone_thickDist x _ _ (mul_le_mul_of_nonneg_right (min_le_left s t) (Z.exp_pos z).le)).trans n.1
    have w := (monotone_thickDist x _ _ (mul_le_mul_of_nonneg_right (min_le_right s t) (Z.exp_pos z).le)).trans n.2
    exact m.2.not_ge ((locDist_prod ..).trans_le ((add_le_add u w).trans_eq (add_halves ε)))
  · rw [← ENNReal.ofReal_add (half_pos e).le (half_pos e).le, add_halves]

theorem IsCode.of_pos {θ' : Classes D Z'} (g : θ.given = θ'.given) (l : θ.length = θ'.length) (h : θ.IsCode A) {A' : Z' → L.Sub ι}
    (e : ∀ z z', Z.pos z = Z'.pos z' → A z = A' z') : θ'.IsCode A' := by
  have k z := e (Z.real (Z'.pos z)) z (by simp)
  refine ⟨funext k ▸ h.uniformContinuous.comp (Z.isometry_real.uniformContinuous.comp Z'.lipschitz_pos.uniformContinuous),
    fun ε p => (h.cheap ε p).imp fun C h z => by simpa [k, Flow.exp] using h (Z.real (Z'.pos z)),
    fun ε p => (h.crosses ε p).imp fun _ => .imp_right fun h z => ?_⟩
  have j x := e (Z.real (Z'.pos z) * (θ.cls x)⁻¹) (z * (θ'.cls x)⁻¹) (by simp [pos_cls])
  simpa only [k, j, g, l, Flow.exp, Z.pos_real] using h (Z.real (Z'.pos z))

theorem isCode_of_theta [CodeSymmetries] {Θ : Theta L} (θ : Classes Θ.primes Z) (N : Above Θ Z) {C : L.Sub ι} (m : Θ.field C) :
    θ.IsCode (N.act · C) := by
  obtain ⟨Z', i, ρ, θ', -, pos, -, act, g, l, -, code⟩ := CodeSymmetries.out θ θ.isCode_theta
  have le : Θ.field ≤ fieldOf fun z => Θ.A (Z.pos z) :=
    fieldOf_le.2 ⟨constants_le_fieldOf _, fun t => by simpa only [Z.pos_real] using fieldOf_self (fun z => Θ.A (Z.pos z)) (Z.real t)⟩
  exact (code _ C (le m)).of_pos g l fun u z e => fieldOf_ext _ _ le N.le (fun n => by simp [n])
    (fun t => by simpa [N.act_theta, pos, e] using act u (Z.real t)) m

theorem IsCode.tendsto_val (h : θ.IsCode A) (z) :
    Tendsto (fun x : PrimePlace L => dist (val x.2 (A z)) (val x.2 (A (z * (θ.cls x)⁻¹)))) (most D ⊓ 𝓟 θ.given) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ n => .of_forall fun _ => n.trans_le dist_nonneg, fun δ d => eventually_inf_principal.2 ?_⟩
  refine most_of_length θ.zero_lt_length (ENNReal.tendsto_nhds_zero.2 fun η p => ?_)
  obtain ⟨ε, ⟨l, l'⟩, e⟩ := ((((eventually_lt_nhds d).and ((ENNReal.continuous_ofReal.tendsto' 0 0 (by simp)).eventually_le_const p)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  obtain ⟨t, -, k⟩ := h.crosses ε e
  refine (k z).mono fun P k => (measure_mono fun x m => ?_).trans (k.trans l')
  rw [mem_ofPred_eq, Classical.not_imp, not_lt] at m
  exact ⟨m.1, l.trans_le (m.2.trans (le_locDist ..))⟩

end Classes
end GaussianFoundations.Integers
