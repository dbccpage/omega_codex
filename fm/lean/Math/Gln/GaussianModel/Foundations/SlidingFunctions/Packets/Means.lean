import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Frobenius
import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.CompactGroup
import Gln.GaussianModel.Foundations.SlidingFunctions.ConditionalMeans.Basic

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open GaussianFoundations.Motives Systems Filter Topology MeasureTheory Set ComplexConjugate
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {l l' : Filter ℝ}
  {t t' φ ψ ψ' g : Z → ℂ}

variable (Z) in
abbrev positionSlab (a len : ℝ) : Set Z := Z.pos ⁻¹' Ico a (a + len)

instance (a len) : IsFiniteMeasure (volume.restrict (positionSlab Z a len)) := ⟨by simp [Z.volume_preimage_pos]⟩

theorem integrable_slab_of_continuous {E : Type*} [NormedAddCommGroup E] {f : Z → E} {a len} (c : Continuous f := by fun_prop) : IntegrableOn f (positionSlab Z a len) :=
  (c.continuousOn.integrableOn_compact (Z.isCompact_setOf_pos_mem_Icc a (a + len))).mono_set fun _ m => ⟨m.1, m.2.le⟩

theorem integral_positionSlab_mul_right (f : Z → ℝ) (a len) (z : Z) : ∫ ζ in positionSlab Z a len, f (ζ * z) = ∫ ζ in positionSlab Z (a + Z.pos z) len, f ζ := by
  refine .trans ?_ ((measurePreserving_mul_right volume z).setIntegral_preimage_emb (measurableEmbedding_mulRight _) _ _)
  congr 2; ext; simp [add_right_comm a (Z.pos z)]

theorem positionSlab_pos {f : Z → ℝ} {a len} (z) (pos : ∀ z, 0 ≤ f z) (ne : f z ≠ 0) (c : Continuous f := by fun_prop)
    (m : a < Z.pos z ∧ Z.pos z < a + len := by grind) : 0 < ∫ z in positionSlab Z a len, f z :=
  (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall pos) integrable_slab_of_continuous).2 <| Measure.measure_pos_of_mem_nhds _ <|
    inter_mem (c.isOpen_support.mem_nhds ne) (Z.continuous_pos.continuousAt (Ico_mem_nhds m.1 m.2))

theorem tendsto_of_norm {X E : Type*} [NormedAddCommGroup E] {l : Filter X} {u : X → E} (K : ℝ) (h : ∀ ε > 0, ∀ᶠ x in l, ‖u x‖ ≤ K * ε) :
    Tendsto u l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 (Means.tendsto_of_abs K (by simpa using h))

def Bdd (t : Z → ℂ) : Prop := Measurable t ∧ ∃ C, ∀ᶠ z in cofiniteFrobeniusFilter T, ‖t z‖ ≤ C

structure Mean (l : Filter ℝ) (t ψ : Z → ℂ) : Prop where
  le : l ≤ atTop
  bdd : Bdd T t
  continuous : Continuous ψ
  tendsto (a len) {g : Z → ℂ} : Continuous g →
    Tendsto (fun ξ => ∫ ω, t (T.θ ω) * g (T.θ ω * (Z.real ξ)⁻¹) ∂window D len (ξ + a)) l (𝓝 (∫ ζ in positionSlab Z a len, ψ ζ * g ζ))

def Lim (l : Filter ℝ) (φ ψ : Z → ℂ) : Prop := TendstoUniformly (fun ξ ζ => φ (ζ * Z.real ξ)) ψ l

theorem lim_iff : Lim l φ ψ ↔ ∀ ε > 0, ∀ᶠ ξ in l, ∀ ζ, ‖φ (ζ * Z.real ξ) - ψ ζ‖ < ε := by simp [Lim, Metric.tendstoUniformly_iff, dist_eq_norm']

variable {T}

theorem Bdd.of_bounded (h : φ ∈ bounded Z) : Bdd T φ := ⟨h.1.measurable, h.2.imp fun _ => .of_forall⟩

theorem Bdd.op (h : Bdd T t) (k : Bdd T t') (f : ℂ → ℂ → ℂ) (c : Continuous fun x : ℂ × ℂ => f x.1 x.2 := by fun_prop) :
    Bdd T fun z => f (t z) (t' z) := by
  obtain ⟨⟨m, A, a⟩, n, B, b⟩ := And.intro h k
  exact ⟨c.measurable.comp (m.prodMk n), (((isCompact_closedBall 0 A).prod (isCompact_closedBall 0 B)).exists_bound_of_continuousOn c.continuousOn).imp
    fun C le => (a.and b).mono fun z h => le (t z, t' z) (by simpa)⟩

theorem Bdd.bound (h : Bdd T t) (c : Continuous g) (a len) :
    ∃ C ≥ 0, ∀ᶠ ξ in atTop, ∀ᵐ ω ∂window D len (ξ + a), ‖t (T.θ ω) * g (T.θ ω * (Z.real ξ)⁻¹)‖ ≤ C := by
  obtain ⟨-, A, h⟩ := h
  obtain ⟨B, le⟩ := (Z.isCompact_setOf_pos_mem_Icc a (a + len)).exists_bound_of_continuousOn c.continuousOn
  exact ⟨_, abs_nonneg (A * B), (ae_window h a len).mono fun _ h => h.mono fun _ h => (norm_mul_le_of_le h.1 (le _ h.2)).trans (le_abs_self _)⟩

theorem Bdd.integrable (h : Bdd T t) (c : Continuous g) (a len) :
    ∀ᶠ ξ in atTop, Integrable (fun ω => t (T.θ ω) * g (T.θ ω * (Z.real ξ)⁻¹)) (window D len (ξ + a)) :=
  have ⟨C, _, le⟩ := h.bound c a len
  le.mono fun _ => .of_bound ((h.1.comp T.measurable_θ).mul (c.measurable.comp (T.measurable_θ.mul_const _))).aestronglyMeasurable C

namespace Mean

theorem of_real {ξ} {t φ : Z → ℝ} (h : T.HasMean ξ (fun _ => t) φ) (b : Bdd T (t ·)) (c : Continuous φ) : Mean T (map ξ atTop) (t ·) (φ ·) := by
  refine ⟨h.recedes, b, by fun_prop, fun a len g d => tendsto_map' ?_⟩
  have part (r : ℂ →L[ℝ] ℝ) : Tendsto (fun i => r (∫ ω, t (T.θ ω) * g (T.θ ω * (Z.real (ξ i))⁻¹) ∂window D len (ξ i + a))) atTop
      (𝓝 (r (∫ ζ in positionSlab Z a len, φ ζ * g ζ))) := by
    have e (x : ℝ) (z : ℂ) : r (x * z) = x * r z := r.map_smul x z
    rw [← r.integral_comp_comm integrable_slab_of_continuous]; simp only [e]
    refine ((h.mul_continuous (r.continuous.comp d)).tendsto_window a len).congr' ((h.recedes.eventually (b.integrable d a len)).mono fun i k => ?_)
    simp [← r.integral_comp_comm k, e]
  simpa using! (part Complex.reCLM).ofReal.add ((part Complex.imCLM).ofReal.mul_const Complex.I)

theorem one (le : l ≤ atTop) : Mean T l 1 1 :=
  have b : Bdd T 1 := ⟨measurable_const, 1, by simp⟩
  ⟨le, b, continuous_const, fun a len _ c => .mono_left (tendsto_of_seq_tendsto fun _ r =>
    (of_real (T.hasMean_const r 1) b continuous_const).tendsto a len c) le⟩

variable (h : Mean T l t ψ)
include h

theorem mono (le : l' ≤ l) : Mean T l' t ψ := ⟨le.trans h.le, h.bdd, h.continuous, fun a len _ c => (h.tendsto a len c).mono_left le⟩

theorem congr (b : Bdd T t') (e : t =ᶠ[cofiniteFrobeniusFilter T] t') : Mean T l t' ψ := ⟨h.le, b, h.continuous, fun a len _ c => (h.tendsto a len c).congr' <|
  h.le ((ae_window e a len).mono fun _ e => integral_congr_ae (e.mono fun _ e => by simp only [e.1]))⟩

theorem smul (c : ℂ) : Mean T l (c • t) (c • ψ) := ⟨h.le, h.bdd.op h.bdd fun x _ => c * x, h.continuous.const_smul c,
  fun a len _ d => by simpa [mul_assoc, integral_const_mul] using (h.tendsto a len d).const_mul c⟩

theorem add (k : Mean T l t' ψ') : Mean T l (t + t') (ψ + ψ') := by
  refine ⟨h.le, h.bdd.op k.bdd (· + ·), h.continuous.add k.continuous, fun a len g c => ?_⟩
  simp only [Pi.add_apply, add_mul]
  rw [integral_add (integrable_slab_of_continuous (h.continuous.fun_mul c)) (integrable_slab_of_continuous (k.continuous.fun_mul c))]
  refine ((h.tendsto a len c).add (k.tendsto a len c)).congr' (h.le ?_)
  filter_upwards [h.bdd.integrable c a len, k.bdd.integrable c a len] with ξ i j using (integral_add i j).symm

theorem sub (k : Mean T l t' ψ') : Mean T l (t - t') (ψ - ψ') := by simpa [sub_eq_add_neg] using h.add (k.smul (-1))

protected theorem star : Mean T l (star t) (star ψ) := ⟨h.le, h.bdd.op h.bdd fun x _ => star x, h.continuous.star,
  fun a len _ d => by simpa [← _root_.integral_conj] using (h.tendsto a len d.star).star⟩

theorem mul (b : φ ∈ bounded Z) (lim : Lim l φ ψ') (d : Continuous ψ') : Mean T l (t * φ) (ψ * ψ') := by
  have bdd := h.bdd.op (.of_bounded b) (· * ·)
  refine ⟨h.le, bdd, h.continuous.mul d, fun a len g c => ?_⟩
  obtain ⟨C, pos, le⟩ := h.bdd.bound c a len
  obtain ⟨K, mass⟩ := ((one (T := T) h.le).tendsto a len continuous_one).norm.isBoundedUnder_le
  simp only [Pi.mul_apply, mul_assoc (ψ _)]
  refine (h.tendsto a len (d.fun_mul c)).congr_dist (tendsto_of_norm (C * K) fun ε e => ?_)
  filter_upwards [h.le le, eventually_map.1 mass, lim_iff.1 lim ε e, h.le (bdd.integrable c a len), h.le (h.bdd.integrable (d.fun_mul c) a len)]
    with ξ le mass near i j
  rw [dist_eq_norm', norm_norm, ← integral_sub i j, mul_right_comm]
  refine (norm_integral_le_of_norm_le_const (C := C * ε) (Eventually.mono le fun ω le => ?_)).trans
    (mul_le_mul_of_nonneg_left (by simpa [abs_of_nonneg] using mass) (by positivity))
  refine le_of_eq_of_le (congrArg _ ?_) (norm_mul_le_of_le le (near (T.θ ω * (Z.real ξ)⁻¹)).le)
  rw [inv_mul_cancel_right]; ring

theorem defect (b : φ ∈ bounded Z) (lim : Lim l φ ψ) {a len c}
    (sq : Tendsto (fun ξ => ∫ ω, ‖t (T.θ ω)‖ ^ 2 ∂window D len (ξ + a)) l (𝓝 c)) :
    Tendsto (fun ξ => ∫ ω, ‖(t - φ) (T.θ ω)‖ ^ 2 ∂window D len (ξ + a)) l (𝓝 (c - ∫ ζ in positionSlab Z a len, ‖ψ ζ‖ ^ 2)) := by
  have d := h.continuous
  have k := ((h.sub ((one h.le).mul b lim d)).star.mul b lim d).add (h.star.mul b lim d).star
  rw [show star (ψ - 1 * ψ) * ψ + star (star ψ * ψ) = fun z => ((‖ψ z‖ ^ 2 : ℝ) : ℂ) by ext; simp [Complex.mul_conj'],
    show star (t - 1 * φ) * φ + star (star t * φ) = fun z => ((‖t z‖ ^ 2 - ‖t z - φ z‖ ^ 2 : ℝ) : ℂ) by ext; simp [← Complex.mul_conj']; ring] at k
  have := k.tendsto a len continuous_one
  simp only [Pi.one_apply, mul_one, integral_complex_ofReal, tendsto_ofReal_iff] at this
  refine (sq.sub this).congr' (h.le ?_)
  filter_upwards [k.bdd.integrable continuous_one a len, (h.bdd.op h.bdd fun x _ => (‖x‖ ^ 2 : ℝ)).integrable continuous_one a len] with ξ i j
  simp only [Pi.one_apply, mul_one] at i j
  exact (integral_sub j.re i.re).symm.trans (integral_congr_ae (.of_forall fun _ => sub_sub_cancel ..))

variable [l.NeBot]

theorem le_re {ζ V S} {c : ℝ} (near : V ∈ 𝓝 ζ) (m : S ∈ cofiniteFrobeniusFilter T) (le : ∀ᶠ ξ in l, ∀ z ∈ S, z * (Z.real ξ)⁻¹ ∈ V → c ≤ (t z).re) : c ≤ (ψ ζ).re := by
  by_contra! no
  have d := h.continuous
  have k := ((one h.le).smul c).sub h
  obtain ⟨δ, pos, sub⟩ := Metric.mem_nhds_iff.1 (inter_mem near ((Complex.continuous_re.comp d).continuousAt.eventually_lt_const no))
  let g (z : Z) := max (δ - dist z ζ) 0
  have cg : Continuous fun z => (g z : ℂ) := by fun_prop
  have alt (z) : g z = 0 ∨ 0 ≤ g z ∧ z ∈ V ∧ (ψ z).re < c := (le_or_gt δ (dist z ζ)).imp (by simp [g]) fun l => ⟨le_max_right .., sub l⟩
  refine (le_of_tendsto (b := 0) ((RCLike.continuous_re.tendsto _).comp (k.tendsto (Z.pos ζ - 1) 2 cg)) ?_).not_gt ?_
  · filter_upwards [le, h.le (ae_window m (Z.pos ζ - 1) 2), h.le (k.bdd.integrable cg (Z.pos ζ - 1) 2)] with ξ le m i
    refine (integral_re i).ge.trans (integral_nonpos_of_ae (Eventually.mono m fun ω m => ?_))
    obtain e | ⟨a, b, -⟩ := alt (T.θ ω * (Z.real ξ)⁻¹)
    · simp [e]
    · simpa using mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (le _ m.1 b)) a
  rw [← integral_re (integrable_slab_of_continuous (k.continuous.fun_mul cg))]
  suffices 0 < ∫ z in positionSlab Z (Z.pos ζ - 1) 2, (c - (ψ z).re) * g z by simpa
  exact positionSlab_pos ζ (fun z => (alt z).elim (by simp +contextual) fun h => mul_nonneg (sub_pos.2 h.2.2).le h.1) (mul_pos (sub_pos.2 no) (by simpa [g])).ne'

theorem norm_le {ζ V} {C : ℝ} (pos : 0 ≤ C) (near : V ∈ 𝓝 (T.galois ζ)) (le : ∀ᶠ z in cofiniteFrobeniusFilter T, T.galois z ∈ V → ‖t z‖ ≤ C) : ‖ψ ζ‖ ≤ C := by
  have := (h.smul (-conj (ψ ζ))).le_re (c := -(‖ψ ζ‖ * C)) (T.galois.continuous.continuousAt near) le <| .of_forall fun ξ z le m =>
    neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans (norm_mul_le_of_le (by simp) (le (by simpa using m))))
  rw [Pi.smul_apply, smul_eq_mul, neg_mul, Complex.conj_mul'] at this
  norm_cast at this
  nlinarith [norm_nonneg (ψ ζ)]

theorem mem_bounded : ψ ∈ bounded Z :=
  have ⟨C, le⟩ := h.bdd.2
  ⟨h.continuous, _, fun _ => h.norm_le (abs_nonneg C) univ_mem (le.mono fun _ h _ => h.trans (le_abs_self C))⟩

theorem unique (k : Mean T l t' ψ') (e : t =ᶠ[cofiniteFrobeniusFilter T] t') : ψ = ψ' := funext fun _ =>
  sub_eq_zero.1 (norm_le_zero_iff.1 ((h.sub k).norm_le le_rfl univ_mem (e.mono fun _ e _ => by simp [e])))

theorem mem_classes {H : Subgroup GalQ} (o : IsOpen (H : Set GalQ)) (cls : t ∈ classes ℂ (pre T H))
    (u : ∀ᶠ p in cofinite, T.inertia p ≤ kernel t ∧ T.inertia p ≤ kernel ψ) : ψ ∈ classes ℂ (pre T H) := by
  have d := h.continuous
  refine ⟨fun ζ n => norm_le_zero_iff.1 (h.norm_le le_rfl ((H.isClosed_of_isOpen o).compl_mem_nhds n) (.of_forall fun z n => by simp [cls.1 z n])),
    fun a m ζ => ?_⟩
  let F (z) := conj (ψ z - ψ (a⁻¹ * z * a))
  have c : Continuous F := by fun_prop
  have c' : Continuous fun z => F (a * z * a⁻¹) := by fun_prop
  have eq := tendsto_nhds_unique (h.tendsto (Z.pos (a * ζ) - 1) 2 c) <| (h.tendsto _ 2 c').congr' <| h.le <| by
    obtain ⟨B, le⟩ := ((eventually_cofinite.1 u).image fun p : Nat.Primes => Real.log p).bddAbove
    filter_upwards [eventually_gt_atTop (B - (Z.pos (a * ζ) - 1)), h.bdd.integrable c (Z.pos (a * ζ) - 1) 2,
      h.bdd.integrable c' (Z.pos (a * ζ) - 1) 2] with ξ late i j
    refine (integral_sum_measure j).trans (.trans (tsum_congr fun p => ?_) (integral_sum_measure i).symm)
    have u : T.inertia p ≤ kernel t ∧ T.inertia p ≤ kernel ψ := by_contra fun n => by linarith [le ⟨p, n, rfl⟩, p.2.1]
    simp only [integral_smul_measure, (measurableEmbedding_prodMk_left p.1).integral_map]
    rw [← integral_conj T (f := fun z => t z * F (z * (Z.real ξ)⁻¹)) (h.bdd.1.mul (by fun_prop)) _ a]
    · congr! 4
      · simp [mul_assoc, cls.2 a m]
      · simp only [mul_assoc, ← Z.real_neg, Z.real_comm]
    intro g i z
    have e := (QuotientGroup.eq_one_iff g).2 i
    exact congr($(u.1 i z) * conj ($(eq_of_mk_eq u.2 (by simp [e])) - $(eq_of_mk_eq u.2 (by simp [e]))))
  have zero : ∫ z in positionSlab Z (Z.pos (a * ζ) - 1) 2, ‖ψ z - ψ (a⁻¹ * z * a)‖ ^ 2 = 0 := by
    refine Complex.ofReal_injective (integral_complex_ofReal.symm.trans ?_)
    simp only [Complex.ofReal_pow, ← Complex.mul_conj', sub_mul]
    rw [integral_sub integrable_slab_of_continuous integrable_slab_of_continuous]
    refine sub_eq_zero.2 (eq.trans (.trans ?_ (((measurePreserving_mul_right volume a⁻¹).comp (measurePreserving_mul_left volume a)).setIntegral_preimage_emb
      ((measurableEmbedding_mulRight _).comp (measurableEmbedding_mulLeft _)) _ _)))
    simp [positionSlab, preimage_preimage, mul_assoc, F]
  exact by_contra fun no => zero.not_gt (positionSlab_pos (a * ζ) (fun _ => sq_nonneg _) (by simpa [sub_eq_zero]))

end Mean

theorem Mean.sum {I : Type*} (s : Finset I) {t ψ : I → Z → ℂ} (le : l ≤ atTop) (h : ∀ i, Mean T l (t i) (ψ i)) :
    Mean T l (∑ i ∈ s, t i) (∑ i ∈ s, ψ i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using (one le).smul 0
  | cons i s _ k => simpa only [Finset.sum_cons] using (h i).add k

end GaussianFoundations.SlidingFunctions.Packets
