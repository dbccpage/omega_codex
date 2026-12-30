import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Columns.LatticeBasisIndependence
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Columns.TranslateLaws
import Gln.GaussianModel.RankTwo.Points.RandomPoints.MirrorSymmetry.Members
import Gln.GaussianModel.RankTwo.Points.RandomPoints.MirrorSymmetry.SequencesInLargeSets
import Gln.GaussianModel.RankTwo.Points.Levels.AdmissibleReciprocity
import Gln.GaussianModel.RankTwo.Square.FarImages.TaylorTests
import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.Basic

noncomputable section
namespace RankTwoForms.Integers.Dense.Columns
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Points.Mirror Lin.Sub Filter MeasureTheory Real Set
open ValuedField hiding move
open scoped MatrixGroups Topology

theorem blurred {I : Type} {l : Filter I} {R H : I → ℝ} (t : Tendsto R l atTop) (h : ∀ᶠ i in l, log (6 * angleSize * R i) ≤ H i) (γ) :
    Blurred l H (fun i => boxLaw 0 (R i) 1) γ := fun ε e => by
  obtain ⟨C, c, k⟩ := volume_ball_le
  obtain ⟨D, d, dil⟩ := dil_le_exp
  have := size_pos γ; have := angleSize_pos; have := ballVol_pos
  refine ⟨C * (6 * angleSize * (size γ * (2 * exp D) * size γ)) ^ (2 * fldDeg) / ballVol, by positivity, ?_⟩
  filter_upwards [h, t.eventually_gt_atTop 0, t.eventually (eventually_large e)] with i h p s
  refine ⟨_, {g | size g ≤ 6 * angleSize * R i * (size γ * (2 * exp D) * size γ)}, boxLaw_le p, ?_, (measure_mono (compl_subset_comm.1 fun g l => ?_)).trans s⟩
  · grw [k _ (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by simp only [mul_pow]; field_simp))
  replace l : size g ≤ 6 * angleSize * R i := not_lt.1 l
  refine ⟨(log_le_log (size_pos g) l).trans h, fun σ o => (size_mul_le ..).trans (mul_le_mul l ?_ (size_pos _).le (by positivity))⟩
  grw [size_mul_le, size_inv, size_mul_le, (dil σ).1, o, mul_one]

theorem abs_integral_sub_le {μ : Measure G} [IsProbabilityMeasure μ] {f g : G → ℝ} {C ε : ℝ} (a : Continuous f) (b : Continuous g) (x : ∀ z, f z ∈ Icc 0 C)
    (y : ∀ z, g z ∈ Icc 0 C) (e : 0 ≤ ε) (h : μ {z | ε < |f z - g z|} ≤ .ofReal ε) : |∫ z, f z ∂μ - ∫ z, g z ∂μ| ≤ (1 + C) * ε := by
  have i := (Bdd.of_mem x).integrable (μ := μ) a.aestronglyMeasurable
  have j := (Bdd.of_mem y).integrable (μ := μ) b.aestronglyMeasurable
  have c := (x 1).1.trans (x 1).2
  grw [← integral_sub i j, abs_integral_le_integral_abs, integral_le_add_mul (f := fun z => |f z - g z|) (t := ε) (s := {z | ε < |f z - g z|}) (i.sub j).abs c
    (fun _ h => le_of_not_gt h) fun z => by grind [x z, y z], Measure.real, ENNReal.toReal_le_of_le_ofReal e h, one_add_mul]

def radii (k : ℤ) : Set ℝ := Icc (exp (k ^ 2)) (exp (4 * k ^ 2))

instance (k) : Nonempty (radii k) := ⟨_, le_rfl, exp_le_exp.2 (by linarith [sq_nonneg (k : ℝ)])⟩
instance {k} (R : radii k) : IsProbabilityMeasure (boxLaw 0 R 1) := isProbability_box ((exp_pos _).trans_le R.2.1) one_pos

theorem tendsto_radii (R : ∀ k, radii k) : Tendsto (fun k => (R k).1) atTop atTop :=
  tendsto_atTop_mono (fun k => (R k).2.1) (tendsto_exp_atTop.comp ((tendsto_pow_atTop two_ne_zero).comp tendsto_intCast_atTop_atTop))

theorem eventually_of_radii {P : ℝ → Prop} (h : ∀ R : ∀ k, radii k, ∀ᶠ k in atTop, P (R k)) : ∀ᶠ R in atTop, P R := by
  filter_upwards [(tendsto_floor_atTop.comp (tendsto_sqrt_atTop.comp tendsto_log_atTop)).eventually
    ((Weight.eventually_forall (p := fun k (R : radii k) => P R) h).and (tendsto_intCast_atTop_atTop.eventually_ge_atTop (1 : ℝ))), eventually_ge_atTop 1] with R ⟨h, o⟩ l
  have := sq_sqrt (log_nonneg l); have := Int.floor_le √(log R); have := Int.lt_floor_add_one √(log R)
  simp only [Function.comp] at h o
  exact h ⟨R, (le_log_iff_exp_le (by positivity)).1 (by nlinarith), (log_le_iff_le_exp (by positivity)).1 (by nlinarith)⟩

theorem randomLaw_radii (R : ∀ k, radii k) : RandomLaw fun p => boxLaw 0 (R ⌊log p⌋) 1 := fun J ε e => by
  obtain ⟨c, pos, h⟩ := random_short
  have t := tendsto_floor_atTop.comp (tendsto_log_atTop.comp tendsto_prime)
  have u := (tendsto_intCast_atTop_atTop (R := ℝ)).comp t
  filter_upwards [((tendsto_radii R).comp t).eventually (h ε e), u.eventually_ge_atTop 1, (u.const_mul_atTop pos).eventually_ge_atTop (2 * J : ℝ)] with p h a b
  refine h _ (NeZero.ne _) (le_trans ?_ (rpow_le_rpow (exp_pos _).le (R _).2.1 pos.le))
  simp only [Function.comp] at *
  rw [← exp_mul, map_pow, p.absNorm_ideal, Nat.cast_pow, ← log_le_iff_le_exp (pow_pos (prime_pos p) _), log_pow]
  nlinarith [Int.lt_floor_add_one (log p), J.cast_nonneg (α := ℝ)]

theorem beyond : Beyond atTop (fun k : ℤ => (10 * (k : ℝ) ^ 2) ^ 2) (↑) :=
  have t := tendsto_pow_atTop (α := ℝ) two_ne_zero
  ⟨t.comp ((t.comp tendsto_intCast_atTop_atTop).const_mul_atTop (by simp)), fun N => (tendsto_intCast_atTop_atTop.eventually
    ((isLittleO_pow_exp_atTop (n := 2 * 2 * N)).const_mul_left ((10 ^ 2) ^ N)).eventuallyLE).mono fun k h => by simpa [mul_pow, pow_mul, -Nat.reduceMul] using h⟩

abbrev Index (α β : Type) := (Σ _ : β, (Σ _ : α, Unit) ⊕ Unit) ⊕ Unit

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (Y : Coordinate W) {α β κ : Type} [Finite α] [Finite β] [Finite κ] {θ ε : ℝ}
  (c : α → Equiv.Perm Site) (m : α → Member) (Z : Option β → L.Sub Unit) (f : Mat (Index α β) κ) (γ : β → IntMat)

def series (g : G) (t : Posn) : L.Sub (Index α β) :=
  (sigma fun j => (sigma fun a => perm (c a) (Y.fn (g * (ofInt (γ j) * fricke⁻¹)) (m a).mirror t)).prod (Z (some j))).prod (Z none)

theorem series_mul (g δ) : series Y c m Z γ (g * ofInt δ) = series Y c m Z (δ * γ ·) g := by unfold series; simp [mul_assoc]

variable [Sheaves L] [Places L]

theorem eventually_tendsto {u : ∀ F : Far W, F.I → ℝ} {a} (h : ∀ s ∈ 𝓝 a, ∀ᶠ F in typicalFar W, ∀ᶠ i in F.𝒰, u F i ∈ s) :
    ∀ᶠ F in typicalFar W, Tendsto (u F) F.𝒰 (𝓝 a) :=
  let ⟨_, b⟩ := (𝓝 a).exists_antitone_basis
  (eventually_countable_forall.2 fun n => h _ (b.mem n)).mono fun _ h => b.1.tendsto_right_iff.2 fun n _ => h n

def block (F : Far W) (g : F.I → G) : F.K.Sub (Index α β) := (sigma fun j => (sigma fun a => perm (c a) (F.value Y.toRules (fun i => (g i * ofInt (γ j), 0)) (m a))).prod
  (F.limit.lim fun _ => Z (some j))).prod (F.limit.lim fun _ => Z none)

instance {I : Type} (g : I → G) (t : I → Posn) : HasLim fun i => series Y c m Z γ (g i) (t i) := by unfold series Rules.fn; infer_instance

theorem lim_series (F : Far W) (g) : (F.limit.lim fun i => series Y c m Z γ (g i) (F.p i).frob) = block Y c m Z γ F g := by
  simp only [series, Rules.fn, RayPrime.lift_frob, Leg.exp_log, ← Levels.member_mirror]
  simp [block, Far.value, Far.member, Points.far, Problem.ofPoint, mul_assoc]

theorem continuous_block (F : Far W) : Continuous fun g => block Y c m Z γ F fun _ => g := by
  have (j : β) (a : α) : Continuous fun g => F.value Y.toRules (fun _ => (g * ofInt (γ j), 0)) (m a) :=
    ((F.continuous_value _ _).comp (f := (m a * .translate ·)) (continuous_induced_rng.2 (show Continuous fun g : G => ((m a).g * g, fun i => (m a).leg i * 1) by fun_prop))).congr
      fun g => (F.value_translate _ g (fun _ => (ofInt (γ j), 0)) _).symm
  unfold block; fun_prop

variable {Θ : Theta L} (Q : Square Θ) [Q.Crossings]

def taylorTest (θ : ℝ) (g : G) : ℝ := Q.taylor θ 0 (series Y c m Z γ g) fun _ => ker f

variable [Q.Pointwise] [Q.Taylor] [Q.HasMembers Y]

theorem admissible (R : ∀ k, radii k) : Mirror.Admissible Q atTop (fun k : ℤ => (10 * (k : ℝ) ^ 2) ^ 2) (↑) (fun k => boxLaw 0 (R k) 1) (series Y c m Z γ) := by
  refine .prod beyond (.sigma beyond fun j => .prod beyond
    (.sigma beyond fun a => .copy (Blurred.admissible Y _ Q (blurred (tendsto_radii R) ?_ _) beyond) _) (.const beyond _)) (.const beyond _)
  have := one_le_angleSize
  filter_upwards [tendsto_intCast_atTop_atTop.eventually_ge_atTop (6 * angleSize), (tendsto_radii R).eventually_gt_atTop 0] with k o p
  rw [log_mul (by positivity) p.ne']
  nlinarith [log_le_self (x := 6 * angleSize) (by positivity), (log_le_iff_le_exp p).2 (R k).2.2]

variable (same : ∀ p, Θ.primes.div p = W.primes.div p)
include same

theorem typical_of_most {P : _ → Prop} (h : ∀ᶠ x in most Θ.primes, P x) : ∀ᶠ F in typicalFar W, ∀ᶠ i in F.𝒰, P (F.p i, F.v i) :=
  typicalFar_of_most (by simpa only [← most_iff, Most, window, placesOver, same] using h)

theorem typical_test_eq : ∀ᶠ F in typicalFar W, ∀ u, F.HasUnit Q u → ∀ g r, test (u * exp r) f (block Y c m Z γ F fun _ => g) = taylorTest Y c m Z f γ Q (exp r) g := by
  have a := admissible Y c m Z γ Q (Classical.arbitrary _)
  obtain ⟨g, d⟩ := TopologicalSpace.exists_dense_seq G
  filter_upwards [eventually_countable_forall.2 fun x : ℕ × ℚ => eventually_tendsto
    (u := fun F i => Q.reductionRankModulo (F.p i, F.v i) (exp x.2) (series Y c m Z γ (g x.1) (0 + (F.p i).frob)) (ker f)) fun _ s =>
    (typical_of_most same <| most_iff.1 <| Square.Taylor.most
      (((a.isFn (g x.1)).tendsto_huge (Square.Moderate.isFn_const (ker f)) (exp_pos x.2) 0).eventually_mem s) :)] with F h u k x r
  have := k.pos
  refine congrFun (d.equalizer (continuous_test f (by positivity) (continuous_block ..)) (a.continuous_taylor (exp_pos r) _) (funext fun n => ?_)) x
  refine congrFun (Rat.denseRange_cast.equalizer (g := fun r => test (u * exp r) f _) (h := fun r => taylorTest Y c m Z f γ Q (exp r) (g n))
    (continuous_iff_continuousAt.2 fun r => ?_) (continuous_iff_continuousAt.2 fun r => ?_) (funext fun q => ?_)) r
  · exact (continuousAt_test f _).comp (f := fun r => u * exp r) (by fun_prop)
  · exact ((a.isFn _).continuousAt_taylor (Square.Moderate.isFn_const _) (exp_pos r) 0).comp (f := fun r => (exp r, 0)) (by fun_prop)
  exact tendsto_nhds_unique (lim_series Y c m Z γ F _ ▸ k.tendsto_test _ f (exp_pos q)) (by simpa using! h (n, q))

theorem typical_mean (R : ∀ k, radii k) (p : 0 < θ) : ∀ᶠ F in typicalFar W, Tendsto (fun i => letI μ := boxLaw 0 (R ⌊log (F.p i)⌋) 1
    ∫ g, Q.reductionRankModulo (F.p i, F.v i) θ (series Y c m Z γ g (F.p i).frob) (ker f) ∂μ - ∫ g, taylorTest Y c m Z f γ Q θ g ∂μ) F.𝒰 (𝓝 0) := by
  have a := admissible Y c m Z γ Q R
  refine eventually_tendsto fun s n => ?_
  obtain ⟨ε, e, n⟩ := Metric.mem_nhds_iff.1 n
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e (1 + Nat.card (Index α β))
  have b := Square.Moderate.isFn_const (Q := Q) (ker f)
  refine (typical_of_most same (most_of_levels (P := fun k x => boxLaw 0 (R k) 1 {g | δ < |Q.reductionRankModulo x θ (series Y c m Z γ g x.1.frob) (ker f) -
    taylorTest Y c m Z f γ Q θ g|} ≤ .ofReal δ) fun η o => (a.agree beyond f p d o).mono fun k h => by simpa using! h k le_rfl)).mono fun F h => h.mono fun i h =>
    n (mem_ball_zero_iff.2 (lt_of_le_of_lt ?_ l))
  exact abs_integral_sub_le (Q.continuous_reductionRankModulo _ _ (a.continuous.continuous _) continuous_const) (a.continuous_taylor p _)
    (fun _ => ⟨Q.reductionRankModulo_nonneg .., Q.reductionRankModulo_le_card ..⟩) (fun g => ⟨(a.isFn g).taylor_nonneg b p, (a.isFn g).taylor_le_card b p⟩) d.le h

variable [ValuedLimits] [HasCopies L]

omit same in
theorem eventually_of_typical {P : ℤ → Prop} (h : ∀ᶠ F in typicalFar W, ∀ᶠ i in F.𝒰, P ⌊log (F.p i)⌋) : ∀ᶠ k in atTop, P k := by
  refine mem_iff_ultrafilter.2 fun 𝒰 l => ?_
  have t := (tendsto_intCast_atTop_atTop (R := ℝ)).mono_left l
  have k := typical_of_ae (μ := fun k : ℤ => primeLaw W k) (p := fun k x => ⌊log x.1⌋ = k) <| (t.eventually_ge_atTop firstWindow).mono fun k p => by
    rw [primeLaw_eq p]
    refine Measure.ae_smul_measure (ae_iff.2 ((window_apply ..).trans (Finset.sum_eq_zero fun p m => ?_))) _
    simp [Int.floor_eq_iff.2 (mem_primesIn.1 m)]
  obtain ⟨ω, k, h, _, a, b, -⟩ := (k.and ((typical_of_typicalFar h t).and (typical_exists_far W t))).exists
  filter_upwards [k, h a b] with i k h using k ▸ h

theorem tendsto_taylorTest (p : 0 < θ) (δ) :
    Tendsto (fun R => ∫ g, taylorTest Y c m Z f γ Q θ (g * ofInt δ) ∂boxLaw 0 R 1 - ∫ g, taylorTest Y c m Z f γ Q θ g ∂boxLaw 0 R 1) atTop (𝓝 0) := by
  refine fun s n => eventually_of_radii fun R => eventually_of_typical (W := W) ?_
  filter_upwards [typical_hasUnit Q same, typical_mean Y c m Z f γ Q same R p, typical_mean Y c m Z f (δ * γ ·) Q same R p,
    typical_invariant Y (randomLaw_radii R) γ δ] with F ⟨u, k⟩ a b h
  let C : ℝ := Nat.card (Index α β) + 1
  have pos : 0 < C := by positivity
  replace h := h (fun i g => Q.reductionRankModulo (F.p i, F.v i) θ (series Y c m Z γ g (F.p i).frob) (ker f) / C)
    ⟨fun i => (Q.continuous_reductionRankModulo _ _ ((admissible Y c m Z γ Q R).continuous.continuous _) continuous_const).measurable.div_const _,
    fun i g => by grw [abs_of_nonneg (div_nonneg (Q.reductionRankModulo_nonneg ..) pos.le), div_le_one pos, Q.reductionRankModulo_le_card]; simp [C],
    fun A => test (u * θ) f ((sigma fun j => (sigma fun a => perm (c a) (A j (m a))).prod (F.limit.lim fun _ => Z (some j))).prod (F.limit.lim fun _ => Z none)) / C,
    fun g => ((k.tendsto_test _ f p).mono_right (by rw [lim_series]; rfl)).div_const _⟩
  refine Tendsto.eventually_mem ?_ n
  convert ((h.mul_const C).add a).sub b using 2
  · simp only [taylorTest, series_mul, integral_div, sub_mul, div_mul_cancel₀ _ pos.ne']; ring
  simp

include Q in
theorem typical_tendsto (δ) : ∀ᶠ F in typicalFar W, ∀ θ > 0, Tendsto (fun R =>
    ∫ g, test θ f (block Y c m Z γ F fun _ => g * ofInt δ) ∂boxLaw 0 R 1 - ∫ g, test θ f (block Y c m Z γ F fun _ => g) ∂boxLaw 0 R 1) atTop (𝓝 0) := by
  filter_upwards [typical_hasUnit Q same, typical_test_eq Y c m Z f γ Q same] with F ⟨u, k⟩ h θ p
  have := tendsto_taylorTest Y c m Z f γ Q same (exp_pos (log (θ / u))) δ
  simp only [← h u k] at this
  rwa [exp_log (div_pos p k.pos), mul_div_cancel₀ _ k.pos.ne'] at this

end RankTwoForms.Integers.Dense.Columns
