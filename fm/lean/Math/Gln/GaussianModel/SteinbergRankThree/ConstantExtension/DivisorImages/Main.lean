import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Statement
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.DivisorImages.ConditionalExpectation
import Gln.GaussianModel.RankTwo.BaseField.RayClass.Existence

noncomputable section
namespace SteinbergRankThree.Constants.Images
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Sheaf Filter Topology MeasureTheory Set
open GaussianFoundations.Ideles (Place pnorm primeClass Onto)
open Maass.Legs hiding Splits

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Y Z : Flow} {N : Cover Θ Z} {A : Y → L.Sub Unit} {F : Type} [Field F]
  [NumberField F] {div : Place F → L.Div} {q : Onto F Y}

def periods (A : Y → L.Sub Unit) (v : L.Place) : Subgroup Y where
  carrier := {u | ∀ y, val v (A (y * u)) = val v (A y)}
  one_mem' := by simp
  mul_mem' a b y := by rw [← mul_assoc, b, a]
  inv_mem' {u} a y := by simpa using (a (y * u⁻¹)).symm

theorem eventually_half (f : Factors Θ.primes div) {T : Place F → Set L.Place} (m : ∀ 𝔭, MeasurableSet (T 𝔭))
    (h : ∀ᶠ x in likely Θ.primes, ∀ 𝔭, Selects Θ.primes div x.1 x.2 𝔭 → x.2 ∈ T 𝔭) :
    ∀ᶠ 𝔭 in cofinite, 1 / 2 ≤ ∫ v in T 𝔭, order ((Module.finrank ℚ F : ℝ) • div 𝔭) v := by
  have n : (0 : ℝ) < Module.finrank ℚ F := mod_cast Module.finrank_pos
  refine eventually_primesAbove.1 ?_
  filter_upwards [f.placesOver_selects, (likely_iff.1 h).eventually_le_const (ENNReal.ofReal_pos.2 (div_pos one_half_pos n))] with p all bad 𝔭 mem
  have one := (logb_pnorm_mem mem).1
  have s := (measurableSet_selects (D := Θ.primes) (div := div) (p := p) (𝔭 := 𝔭)).inter (m 𝔭)
  have good : placesOver Θ.primes p ({v | Selects Θ.primes div p v 𝔭} ∩ T 𝔭) ≤ .ofReal (Real.logb p (pnorm 𝔭) * ∫ v in T 𝔭, order (div 𝔭) v) := by
    rw [placesOver, withDensity_apply _ s, ← integral_const_mul, setLIntegral_congr_fun s fun v k => congrArg _ k.1.order_eq,
      ofReal_integral_eq_lintegral_ofReal ((integrable_order _).const_mul _).restrict (.of_forall fun _ => mul_nonneg (by linarith) (order_nonneg ..))]
    exact lintegral_mono_set inter_subset_right
  have rest : {v | Selects Θ.primes div p v 𝔭} \ T 𝔭 ⊆ {v | ¬∀ 𝔭, Selects Θ.primes div p v 𝔭 → v ∈ T 𝔭} := fun v k l => k.2 (l 𝔭 k.1)
  have := (all 𝔭 mem).ge.trans ((measure_le_inter_add_sdiff ..).trans (add_le_add good ((measure_mono rest).trans bad)))
  have i : 0 ≤ ∫ v in T 𝔭, order (div 𝔭) v := integral_nonneg (order_nonneg _)
  generalize Real.logb p (pnorm 𝔭) = d at one this
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity), div_le_iff₀ n, add_mul, div_mul_cancel₀ _ n.ne'] at this
  rw [integral_congr_ae (ae_restrict_of_ae (order_smul (f.nonneg 𝔭) n.le)), integral_const_mul]; nlinarith

variable (m : ∀ y, N.field (A y))
include m

theorem sets_periods (c : Continuous A) (b : ∀ y, Bdl (A y)) (u) : MeasurableSet[sets N.field] {v | u ∈ periods A v} := by
  obtain ⟨y, d⟩ := TopologicalSpace.exists_dense_seq Y
  convert MeasurableSet.iInter fun n => sets_val_eq (m (y n * u)) (m (y n)) (b _) (b _) using 1
  ext v
  have k : Continuous fun y => val v (A y) := (LipschitzWith.mk_one fun _ _ => (val v).dist_le ..).continuous.comp c
  exact ⟨fun h => mem_iInter.2 fun _ => h _, fun h z => d.induction_on z (isClosed_eq (k.comp (continuous_mul_const u)) k) (mem_iInter.1 h)⟩

theorem divisible_periods {C u} (b : ∀ y, Bdl (A y)) (low : ∀ y, ht (A y) ≤ C * Y.exp y) (act : ∀ w, ∃ z, ∀ y, N.act z (A y) = A (y * w)) (ne : A u ≠ A 1) :
    Divisible N.field {v | u ∈ periods A v} := fun ε e => by
  have d := dist_pos.2 ne
  obtain ⟨r, p, small⟩ := exists_pos_mul_lt (mul_pos e (div_pos d four_pos)) (C * Y.exp u + C)
  let y := Y.real r.log
  let I := sheaf (A (y * u)) ⊔ sheaf (A y)
  have far : dist (A (y * u)) (A y) = dist (A u) (A 1) := (act y).elim fun z h => by rw [← (N.act z).dist_eq (m u) (m 1), h, h, one_mul, Y.real_comm]
  have l : sheafCorank I < sheafCorank I + dist (A u) (A 1) / 4 := by linarith
  refine ⟨_, signed_quantile (Class.sup _ (images_sheaf (m _)) (images_sheaf (m _))) l, measurable_quantile _ _, by simp, (integral_quantile_le l).trans_lt ?_, ?_⟩
  · have h : height I ≤ _ := height_sup_le ..
    have k := add_le_add (low (y * u)) (low y)
    simp only [height_sheaf (b _)] at h
    rw [Y.exp_mul, Y.exp_real, Real.exp_log p] at k
    rw [add_sub_cancel_left, div_lt_iff₀ (by positivity)]; linarith [hiddenDegree_nonneg I]
  · filter_upwards [ae_lt_quantile_iff I, ae_val_eq (b (y * u)) (b y)] with v h k per
    refine (h _ l 0 le_rfl).2 ((k.2 (per y)).ge.trans_lt' ?_)
    have : sheafCorank I = 1 - rk (A (y * u) ⊔ A y) := by simp [sheafCorank_unit, I, b]
    linarith [dist_eq_rk (A (y * u)) (A y), rk_sup_add_inf (A (y * u)) (A y)]

variable [HasCopies L]

theorem likely_period (C : RayClassTheory.LieCode div q A) (f : Factors Θ.primes div) :
    ∀ᶠ x in likely Θ.primes, ∀ 𝔭, Selects Θ.primes div x.1 x.2 𝔭 → q.map (primeClass 𝔭) ∈ periods A x.2 := by
  filter_upwards [C.frobenius f N m, N.exists_period] with x frob ⟨u, per, pos⟩ 𝔭 s y
  obtain ⟨k, -, -, e⟩ := exists_pnorm_eq_pow (mem_primesAbove.1 s.mem)
  have per := (Square.periodGroup N _).pow_mem per k
  rw [← frob 𝔭 s _ per (by simp [e, pos]), per _ _ (m y)]

theorem likely_discrete (lie : Y.Lie) (c : Continuous A) (inj : ∀ u, A u = A 1 → u = 1) :
    ∀ᶠ x in likely Θ.primes, ∀ u ∈ periods A x.2, |Y.pos u| ≤ 1 → u = 1 := by
  obtain ⟨V, near, lie⟩ := lie
  obtain ⟨O, sub, o, one⟩ := mem_nhds_iff.1 (inter_mem near ((Y.continuous_pos.abs.tendsto 1).eventually_le_const (u := 1 / 2) (by simp)))
  have : ∀ᶠ x in likely Θ.primes, ∀ u ∈ Y.pos ⁻¹' Icc (-1) 1 \ O, val x.2 (A u) ≠ val x.2 (A 1) := by
    refine ((Y.isCompact_preimage_pos isCompact_Icc).diff o).induction_on (by simp) (fun _ _ l h => h.mono fun _ h u k => h u (l k))
      (fun _ _ a b => (a.and b).mono fun _ h u k => k.elim (h.1 u) (h.2 u)) fun u k => ?_
    have d := dist_pos.2 (mt (inj u) fun e => k.2 (e ▸ one))
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.tendsto_nhds.1 (c.tendsto u) _ (half_pos d)), ?_⟩
    filter_upwards [(N.unramified (m u) (m 1)).eventually_const_lt (half_lt_self d)] with x h w l e
    rw [← e, dist_comm (val _ _)] at h; exact (((val _).dist_le ..).trans_lt l).not_gt h
  refine this.mono fun x h => ?_
  have k {u} (k : u ∈ periods A x.2 ∧ |Y.pos u| ≤ 1) : u ∈ V ∧ |Y.pos u| ≤ 1 / 2 := sub (by_contra fun n => h u ⟨abs_le.1 k.2, n⟩ (by simpa using k.1 1))
  let S : Subgroup Y := {
    carrier := {u | u ∈ periods A x.2 ∧ |Y.pos u| ≤ 1}
    one_mem' := by simp
    mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [Y.pos_mul]; exact (abs_add_le ..).trans (by linarith [(k a).2, (k b).2])⟩
    inv_mem' := by simp }
  exact fun u a b => (lie S fun _ h => (k h).1).le ⟨a, b⟩

theorem likely_unique (C : RayClassTheory.LieCode div q A) (inj : ∀ u, A u = A 1 → u = 1) :
    ∀ᶠ x in likely Θ.primes, ∀ 𝔭 𝔮, q.map (primeClass 𝔭) ∈ periods A x.2 → q.map (primeClass 𝔮) ∈ periods A x.2 → 𝔭 = 𝔮 := by
  filter_upwards [likely_discrete m C.lie C.uniformContinuous.continuous inj] with x h 𝔭 𝔮 a b
  have p := GaussianFoundations.Theta.log_pnorm_pos 𝔮
  obtain ⟨j, k, pos, -, l⟩ := Real.exists_int_int_abs_mul_sub_le (Real.log (pnorm 𝔭) / Real.log (pnorm 𝔮)) (Nat.ceil_pos.2 p)
  refine by_contra fun ne => pos.ne' (q.independent C.ker ne (div_eq_one.1 (h _ (div_mem (zpow_mem a k) (zpow_mem b j)) ?_))).1
  replace l := l.trans (one_div_le_one_div_of_le p ((Nat.le_ceil _).trans (by simp)))
  rw [← mul_div_assoc, div_sub' p.ne', abs_div, abs_of_pos p, div_le_div_iff_of_pos_right p] at l
  simpa [mul_comm] using l

omit m in
instance : HasImages where
  out {L _ _ _ _ Θ Z N F _ _ _ div} 𝒜 := by
    obtain ⟨C, mem⟩ := 𝒜.codes one_ne_zero
    obtain ⟨Y, q, A, code, e⟩ := C.exists_lieCode
    have m : ∀ y, N.field (A y) := q.surjective.forall.2 fun c => e c ▸ (mem c).1
    have b : ∀ y, Bdl (A y) := q.surjective.forall.2 fun c => e c ▸ C.isTheta.bdl c
    have act w := (code.surjective 𝒜.factors N m w).imp fun _ => And.right
    have inj u (h : A u = A 1) : u = 1 := by
      obtain ⟨c, rfl⟩ := q.surjective u
      have := q.isMulCommutative
      have all y : A (y * q.map c) = A y := (act y).elim fun z k => by rw [mul_comm', ← k, h, k, one_mul]
      exact code.faithful _ (by simpa using Ideles.pos_of_U (C.faithful c fun d => by simp [← e, all])) all
    obtain ⟨B, low⟩ := C.isTheta.ht_le
    let P (𝔭 : Place F) := {v | q.map (primeClass 𝔭) ∈ periods A v}
    let T 𝔭 := P 𝔭 \ ⋃ 𝔮 : {𝔮 // 𝔭 ≠ 𝔮}, P 𝔮
    have := countable_place (F := F)
    have s 𝔭 : MeasurableSet[sets N.field] (T 𝔭) := have h := sets_periods m code.uniformContinuous.continuous b; (h _).diff (.iUnion fun _ => h _)
    have divisible 𝔭 : Divisible N.field (T 𝔭) := fun ε p =>
      let ⟨K, a, b, c, d, h⟩ := divisible_periods (C := B) (u := q.map (primeClass 𝔭)) m b (q.surjective.forall.2 (by simpa [e, Flow.exp])) act
        (fun h => (GaussianFoundations.Theta.log_pnorm_pos 𝔭).ne' (by simpa [-Real.log_eq_zero] using congrArg Y.pos (inj _ h))) ε p
      ⟨K, a, b, c, d, h.mono fun _ h k => h k.1⟩
    have half := eventually_half 𝒜.factors (fun 𝔭 => (s 𝔭).1) <| by
      filter_upwards [likely_period m code 𝒜.factors, likely_unique m code inj] with x a b 𝔭 k
      exact ⟨a 𝔭 k, fun h => let ⟨𝔮, h⟩ := mem_iUnion.1 h; 𝔮.2 (b _ _ (a 𝔭 k) h)⟩
    have zero 𝔭 : Nonempty {J : L.Place → ℝ // ∀ v ∉ T 𝔭, J v = 0} := ⟨0, by simp⟩
    obtain ⟨J, image⟩ := (Filter.skolem (α := fun 𝔭 => {J : L.Place → ℝ // ∀ v ∉ T 𝔭, J v = 0})
      (P := fun 𝔭 J => IsImage N.field ((Module.finrank ℚ F : ℝ) • div 𝔭) J.1)).1 <| half.mono fun 𝔭 h =>
        let ⟨J, z, i⟩ := (divisible 𝔭).exists_image (s 𝔭) (smul_div_nonneg (by positivity) (𝒜.factors.nonneg 𝔭)) h; ⟨⟨J, z⟩, i⟩
    refine ⟨fun 𝔭 => J 𝔭, fun 𝔭 𝔮 ne => .of_forall fun v => ?_, image⟩
    exact (not_and_or.1 fun h : v ∈ T 𝔭 ∧ v ∈ T 𝔮 => h.1.2 (mem_iUnion.2 ⟨⟨𝔮, ne⟩, h.2.1⟩)).imp ((J 𝔭).2 v) ((J 𝔮).2 v)

end SteinbergRankThree.Constants.Images
