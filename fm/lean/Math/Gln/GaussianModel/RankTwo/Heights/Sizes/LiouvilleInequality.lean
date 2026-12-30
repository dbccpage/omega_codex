import Gln.GaussianModel.RankTwo.Heights.Sizes.MeanTestLimits
import Gln.GaussianModel.RankTwo.Heights.Sizes.PrimeMeans

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Square Filter Topology MeasureTheory Real ValuedField
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} {ι : Type} [Finite ι] {F : Far W} {c θ r y : ℝ}

theorem integral_legBox_le {D : MainLog → ℝ} (c : Continuous D) (pos : ∀ u, 0 ≤ D u) (o : 1 ≤ r) (i : Fin 2) : ∫ u in legBox 0 1, D u ≤
    ∫ u : MainLog in Set.Icc 0 (r + r) ×ˢ Metric.closedBall 0 2⁻¹, D ((![1, -1] i : ℝ) • ((r, fun _ => ![1, -1] i / 2) - u)) := by
  have key (e : MainLog ≃ₜ MainLog) (m : MeasurePreserving e volume volume) (s : e ⁻¹' legBox 0 1 ⊆ Set.Icc 0 (r + r) ×ˢ Metric.closedBall 0 2⁻¹) :
      ∫ u in legBox 0 1, D u ≤ ∫ u in Set.Icc 0 (r + r) ×ˢ Metric.closedBall 0 2⁻¹, D (e u) :=
    (m.setIntegral_preimage_emb e.measurableEmbedding D _).ge.trans (setIntegral_mono_set
      ((c.comp e.continuous).continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall ..))) (.of_forall fun _ => pos _) s.eventuallyLE)
  have : (volume : Measure MainLog).IsNegInvariant := Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
  fin_cases i
  · refine (key (.subLeft (r, fun _ => 1 / 2)) (Measure.measurePreserving_sub_left ..) fun u m => ?_).trans_eq (by simp)
    simp [mem_legBox, pi_norm_le_iff_of_nonneg] at m ⊢; grind
  · refine (key (.subRight (r, fun _ => -1 / 2)) (measurePreserving_sub_right ..) fun u m => ?_).trans_eq (by simp)
    simp [mem_legBox, pi_norm_le_iff_of_nonneg] at m ⊢; grind

variable (W) in
def lossAtPlace (θ : ℝ) (x : PrimePlace L) (X Z : L.Sub ι) : ℝ := exc X Z - (testAt (power W x.1 1) x.2).exc θ X Z

theorem lossAtPlace_nonneg (θ x) (X Z : L.Sub ι) : 0 ≤ lossAtPlace W θ x X Z := by simp [lossAtPlace]

theorem integrable_lossAtPlace (θ p) (X Z : L.Sub ι) : Integrable (fun v => lossAtPlace W θ (p, v) X Z) (places W p) := (integrable_const _).sub (by simp)

theorem sum_loss_le (o : 0 < θ) {S : Finset RayPrime} {m} (l : ∑ p ∈ S, log p ≤ exp y * m) (X Z : L.Sub ι) :
    ∑ p ∈ S, log p * ∫ v, lossAtPlace W θ (p, v) X Z ∂places W p ≤ classDeg * (exp y / θ) * (tiltAt y (m * θ) Z + tiltAt y (m * θ) X) := by
  have q : 0 ≤ exp y * (m * θ) := mul_assoc (exp y) .. ▸ mul_nonneg ((S.sum_nonneg fun _ _ => log_natCast_nonneg _).trans l) o.le
  have n : (1 : ℝ) ≤ classDeg := mod_cast classDeg_pos
  obtain ⟨⟨A, a, -, -, x⟩, B, b, -, -, z⟩ := And.intro (exists_tilt q Neutral.top (le_top (a := X))) (exists_tilt q Neutral.top (le_top (a := Z)))
  have h := Bdl.prod a b
  have sum := sum_integral_lossAt_le (.fst + .snd) (S := S) (fun p _ => placeLaw_power W p one_pos) (fun _ _ _ _ => power_inf zero_le_one zero_le_one) h
  have one p : θ * ∫ v, lossAtPlace W θ (p, v) X Z ∂places W p ≤ ∫ v, lossAt (power W p 1) v (.fst + .snd) (A.prod B) ∂places W p + θ * (dist A X + dist B Z) := by
    grw [← (placeLaw_power W p one_pos).mul_integral_loss_le _ h θ, ← mul_add]
    have i : Integrable (fun v => rk ((A.prod B).map (.fst + .snd)) - testAt (power W p 1) v θ (.fst + .snd) (A.prod B)) (places W p) := by fun_prop
    refine mul_le_mul_of_nonneg_left ((integral_mono (integrable_lossAtPlace ..) (i.add (integrable_const (dist A X + dist B Z))) fun v => ?_).trans_eq
      (by rw [integral_add' i (integrable_const _)]; simp)) o.le
    simpa [lossAtPlace, Tests.exc, exc, Lin.Sub.sup_eq_map X, dist_comm] using loss_testAt_le_add (.fst + .snd) (power W p 1) v θ (X.prod Z) (A.prod B)
  have all := S.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (one p) (log_natCast_nonneg p)
  simp only [mul_add (log _), Finset.sum_add_distrib, mul_left_comm (log _) θ, ← Finset.mul_sum, ← Finset.sum_mul] at all
  simp only [divisorDegree_power, one_mul, ht_prod a b, div_mul_eq_mul_div, ← Finset.sum_div] at sum
  grw [l] at all
  rw [tiltAt, tiltAt, ← add_div, mul_assoc, div_mul_div_cancel₀' (exp_ne_zero y), ← mul_div_assoc, le_div_iff₀ o]
  replace sum := (div_le_iff₀' (one_pos.trans_le n)).1 (sum.trans (c := ht A + ht B) (by
    linarith [ht_nonneg (X := A.prod B ⊓ .ker (.fst + .snd)) (Bdl.inf h (Bdl.comap Bdl.bot)), ht_nonneg (Bdl.map (f := .fst + .snd) h)]))
  linear_combination all + sum + (classDeg : ℝ) * (x + z) + exp y * (m * θ) * (dist A X + dist B Z) * n

theorem tiltAt_pi_le {n} (y b) (X : Fin n → L.Sub ι) : tiltAt y b (.pi X) ≤ ∑ k, tiltAt y b (X k) := by
  have (s : Finset (Fin n)) b : tilt ⊤ b b (s.inf fun k => (X k).comap (.pull (k, ·))) ≤ ∑ k ∈ s, tilt ⊤ b b (X k) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons k s _ h => grw [Finset.inf_cons, Finset.sum_cons, tilt_inf_le, tilt_comap_le, h]
  simp only [tiltAt, ← Finset.sum_div]; grw [← this]
  unfold Lin.Sub.pi Lin.Sub.inter; convert le_rfl

variable {y : LogLeg} [HasCopies L] (Q : Square Θ) (Y : Coordinate W) (i : Fin 2) (T : Trial Θ)

theorem Trial.sum_le (σ : SmallNumbers W) (P) (o : 0 < θ) {S : Finset RayPrime} {m} (l : ∑ p ∈ S, log p ≤ exp y.1 * m) :
    ∑ p ∈ S, log p * ∫ v, T.meanTestAtDirection Q Y i σ (lossAtPlace W θ (p, v)) P y ∂places W p ≤
      classDeg * (exp y.1 / θ) * (tiltAt y.1 (m * θ) (valueAt Q i T.Z y) + T.n * σ.points P fun z => tiltAt y.1 (m * θ) (T.e.valueAtDirection Q Y i y z)) := by
  simp only [Trial.meanTestAtDirection, Weight.IsFinite.integral _ fun _ => integrable_lossAtPlace ..]
  simpa [Weight.pow_eval _ fun z => tiltAt y.1 (m * θ) (T.e.valueAtDirection Q Y i y z), -Weight.prod_apply] using Weight.IsFinite.mono ((σ.points P).pow T.n) fun z =>
    (sum_loss_le (W := W) o l _ (valueAt Q i T.Z y)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (tiltAt_pi_le _ _ fun k => T.e.valueAtDirection Q Y i y (z k))) (by positivity))

theorem Trial.inWorld_lossAtPlace_nonneg (σ : SmallNumbers W) (θ x P y) : 0 ≤ T.meanTestAtDirection Q Y i σ (lossAtPlace W θ x) P y := Weight.IsFinite.nonneg _ fun _ => lossAtPlace_nonneg ..

theorem Trial.integrable (σ : SmallNumbers W) (θ p P y) : Integrable (fun v => T.meanTestAtDirection Q Y i σ (lossAtPlace W θ (p, v)) P y) (places W p) :=
  Weight.IsFinite.integrable ((σ.points P).pow T.n) (f := fun v z => lossAtPlace W θ (p, v) (.pi fun k => T.e.valueAtDirection Q Y i y (z k)) (valueAt Q i T.Z y))
    fun _ => integrable_lossAtPlace ..

theorem exists_orderOf (r : ℝ) : ∃ K : Finset ℤ, ∀ p q : RayPrime, |log p - log q| ≤ r → ∃ k ∈ K, orderOf k q = dyadicBase p := by
  obtain ⟨N, h⟩ := Archimedean.arch (r + 1) (log_pos one_lt_two)
  refine ⟨.Icc (-N) N, fun p q l => ⟨Nat.log 2 (p - 1) - Nat.log 2 (q - 1), Finset.mem_Icc.2 (abs_le.1 ((Int.cast_le (R := ℝ)).1 ?_)), by simp [orderOf, dyadicBase]⟩⟩
  have k : |log (dyadicBase p) - log (dyadicBase q)| ≤ r + 1 := by have := log_dyadicBase p; have := log_dyadicBase q; grind
  simpa [dyadicBase, ← sub_mul, abs_of_pos (log_pos one_lt_two), log_pos one_lt_two] using k.trans h

theorem Trial.sum_window_le (σ : SmallNumbers W) (o : 0 < θ) {K : Finset ℤ} {P : ℤ → ℕ} {M : ℤ → ℝ} {m}
    (order : ∀ p : RayPrime, |log p - y.1| ≤ r → ∃ k ∈ K, P k = dyadicBase p) (mass : ∑ p ∈ primesIn (r + r) (y.1 + -r), log p / p ≤ m)
    (size : ∀ k ∈ K, (tiltAt y.1 (exp r * m * θ) (valueAt Q i T.Z y) + T.n * σ.points (P k) fun z => tiltAt y.1 (exp r * m * θ) (T.e.valueAtDirection Q Y i y z)) ≤ M k) :
    ∑ p ∈ primesIn (r + r) (y.1 + -r), log p / p * ∫ v, T.meanTestAtDirection Q Y i σ (lossAtPlace W θ (p, v)) (dyadicBase p) y ∂places W p ≤ classDeg * exp r / θ * ∑ k ∈ K, M k := by
  generalize e : primesIn (r + r) (y.1 + -r) = S at *
  have range p (m : p ∈ S) := mem_primesIn.1 (e ▸ m)
  replace mass : ∑ p ∈ S, log p ≤ exp y.1 * (exp r * m) := by
    grw [← mass, ← mul_assoc, ← exp_add, Finset.mul_sum]
    refine Finset.sum_le_sum fun p m => ?_
    have := weight_nonneg p
    grw [← show log p ≤ y.1 + r by linarith [(range p m).2], exp_log (prime_pos p), mul_div_cancel₀ _ (prime_pos p).ne']
  calc
    _ ≤ ∑ p ∈ S, (∑ k ∈ K, log p * ∫ v, T.meanTestAtDirection Q Y i σ (lossAtPlace W θ (p, v)) (P k) y ∂places W p) / exp (y.1 + -r) := by
      refine Finset.sum_le_sum fun p m => ?_
      obtain ⟨k, l, e⟩ := order p (by have := range p m; grind)
      have z k (_ : k ∈ K) : 0 ≤ log p * ∫ v, T.meanTestAtDirection Q Y i σ (lossAtPlace W θ (p, v)) (P k) y ∂places W p :=
        mul_nonneg (log_natCast_nonneg p) (integral_nonneg fun _ => T.inWorld_lossAtPlace_nonneg ..)
      rw [div_mul_eq_mul_div, ← e]
      exact div_le_div₀ (K.sum_nonneg z) (K.single_le_sum z l) (exp_pos _) ((le_log_iff_exp_le (prime_pos p)).1 (range p m).1)
    _ ≤ (∑ k ∈ K, classDeg * (exp y.1 / θ) * M k) / exp (y.1 + -r) := by
      rw [← Finset.sum_div, Finset.sum_comm]; gcongr with k m
      grw [T.sum_le Q Y i σ _ o mass, size k m]
    _ = _ := by rw [← Finset.mul_sum, exp_add, exp_neg]; field

variable [Q.Crossings] [Q.Taylor]

def Reciprocal : Prop := ∀ (T : Trial Θ) {I : Type} {𝒰 : Ultrafilter I} {t} (x : MainLog) {θ}, Tendsto t 𝒰 atTop → 0 < θ → ∃ r, ∀ᶠ ω in around W 𝒰 t,
  ∀ h V c (u : (Legs.farOf 𝒰 ω h V : Far W).HasUnit Q c) i, T.mean Y i u (excMod (![1, exp (-x.1)] i * θ * c)) ((![1, -1] i : ℝ) • x) = r

variable {Q} (u : F.HasUnit Q c)

def Trial.loss (θ : ℝ) (x : MainLog) : ℝ := T.mean Y i u exc x - T.mean Y i u (excMod θ) x

theorem Trial.continuous_loss (o : 0 < θ) : Continuous (T.loss Y i u θ) := (T.continuous_mean Y i u isTest2_rankModulo).sub (T.continuous_mean Y i u (isTest₂_excMod o))

theorem Trial.loss_mem (o : 0 < θ) (x) : T.loss Y i u θ x ∈ Set.Icc 0 (Nat.card (Fin T.n × T.ι) : ℝ) := by
  rw [loss, mean, mean, ← Weight.map_sub]
  exact Weight.mem_Icc _ fun _ => ⟨sub_nonneg.2 (reducedExcess_le_excess _ _ o), (sub_le_self _ (excMod_nonneg _ _ o.le)).trans (isTest2_rankModulo.mem ..).2⟩

variable [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y} [Q.HasMembers Y] {R : S.Realises Y} (s : Setup Θ R)

theorem Setup.IsUsual.tendsto_mean {s : Setup Θ R} (h : s.IsUsual F) (x) : Tendsto (fun θ => T.mean Y i u (excMod θ) x) atTop (𝓝 (T.mean Y i u exc x)) := by
  have := ((s.isGeneric u h.good i x).tendsto_loss_pi (T.e.tracks _ _) T.n (farEmb u i x T.Z)).const_sub (T.mean Y i u exc x)
  simpa only [Weight.map_sub, Trial.mean, sub_sub_cancel, sub_zero] using this

theorem Setup.eventually_size {b M} (lt : letI σ := s.small F Q i; (ultralimitTilt σ.t b (σ.emb T.Z) + T.n * σ.w fun z => ultralimitTilt σ.t b (T.e.eval σ.emb (σ.Q.value z))) < M) (k) :
    ∀ᶠ n in F.𝒰, (tiltAt (legOf F n) b (valueAt Q i T.Z (sideLeg F i n)) +
      T.n * s.σ.points (orderOf k (F.p n)) fun z => tiltAt (legOf F n) b (T.e.valueAtDirection Q Y i (sideLeg F i n) z)) ≤ M / orderLaw.prob {k} := by
  simp only [← T.e.ultralimit_inWorld_eq_eval Q Y i (tendsto_sideLeg F i), atSide_eq Q i (tendsto_sideLeg F i)] at lt
  refine ((tendsto_ultralimitTilt F.𝒰 (legOf F) b fun n => valueAt Q i T.Z (sideLeg F i n)).add ((Weight.tendsto_ultralimit₃ (fun n => s.σ.points (orderOf k (F.p n)))
    (f := fun n z => tiltAt (legOf F n) b (T.e.valueAtDirection Q Y i (sideLeg F i n) z)) fun z => tendsto_ultralimitTilt F.𝒰 (legOf F) b
      fun n => T.e.valueAtDirection Q Y i (sideLeg F i n) (z n)).const_mul (T.n : ℝ))).eventually_le_const ((lt_div_iff₀' (orderLaw_pos k)).2 ?_)
  refine (orderLaw.markov (f := fun k => ultralimitTilt (legOf F) b (ulim F.𝒰 fun n => valueAt Q i T.Z (sideLeg F i n)) +
    T.n * s.meanAt F k fun z => ultralimitTilt (legOf F) b (ulim F.𝒰 fun n => T.e.valueAtDirection Q Y i (sideLeg F i n) (z n)))
    (fun _ => add_nonneg (ultralimitTilt_nonneg ..) (mul_nonneg T.n.cast_nonneg (Weight.nonneg _ fun _ => ultralimitTilt_nonneg ..))) (by rintro _ rfl; rfl)).trans_lt ?_
  simpa only [Weight.map_add, Weight.const, Weight.const_mul, Weight.IsMean.mass_eq, one_mul, Weight.bind_apply] using lt

variable (Q) in
structure Setup.Laws : Prop where
  same (p) : Θ.primes.div p = W.primes.div p
  usual : ∀ᶠ F in typicalFar W, s.IsUsual F
  reciprocal : Reciprocal Q Y

namespace Setup.Laws
variable {s} (k : s.Laws Q)
include k

theorem exists_far {I : Type} {𝒰 : Ultrafilter I} {t} (top : Tendsto t 𝒰 atTop) :
    ∀ᶠ ω in around W 𝒰 t, ∃ h V, s.IsUsual (Legs.farOf 𝒰 ω h V) ∧ ∃ c, (Legs.farOf 𝒰 ω h V : Far W).HasUnit Q c := eventually_iSup.2 fun c => by
  have l := tendsto_atTop_add_const_right _ c top
  filter_upwards [typical_exists_far W l, typical_of_typicalFar (k.usual.and (typical_hasUnit Q k.same)) l] with ω ⟨_, h, V, _⟩ k using ⟨h, V, k h V⟩

theorem exists_half : ∃ c > 0, ∀ᶠ p in cofinite, (places W p).real {v | ¬c ≤ Q.unit (p, v) / ord (power W p 1) v} ≤ 1 / 2 := by
  obtain ⟨c, o, h⟩ := Crossings.comparable (Q := Q) (.ofReal (1 / 2)) (by simp)
  have q : (0 : ℝ) < classDeg := mod_cast classDeg_pos
  refine ⟨c * classDeg, mul_pos o q, h.mono fun p h => ENNReal.toReal_le_of_le_ofReal (by simp) (le_trans ?_ h)⟩
  simp only [Integers.placesOver, k.same]
  refine measure_mono_ae ((withDensity_absolutelyContinuous ..).ae_le ((ae_ord_eq_order (W.primes.div p)).mono fun v e (m : ¬_) n => m ?_))
  rw [ord_power W _ _ zero_le_one, one_mul, e, div_mul_eq_mul_div, ← div_mul, mul_le_mul_iff_left₀ q]; exact n.1

variable (h : s.IsUsual F) (fine : Tendsto (fun n => (F.p n, F.v n)) F.𝒰 (Integers.most W.primes))
include h fine

theorem mean_eq (x : MainLog) (o : 0 < θ) : ∀ᶠ ω in around W F.𝒰 (legOf F), ∀ h V c' (u' : (Legs.farOf F.𝒰 ω h V : Far W).HasUnit Q c') i,
    T.mean Y i u' (excMod (![1, exp (-x.1)] i * θ * c')) ((![1, -1] i : ℝ) • x) = T.mean Y 0 u (excMod (θ * c)) x := by
  let G (a : PrimePlace L) := T.meanTestAtDirection Q Y 0 s.σ ((testAt (power W a.1 1) a.2).exc (θ * (Q.unit a / ord (power W a.1 1) a.2))) (dyadicBase a.1) (LogLeg.ofMain x + a.1.leg.log)
  have lim {F : Far W} {c} (u : F.HasUnit Q c) (h : s.IsUsual F) : Tendsto (fun n => G (F.p n, F.v n)) F.𝒰 (𝓝 (T.mean Y 0 u (excMod (θ * c)) x)) :=
    h.tendsto_reduced 0 u (y := fun n => LogLeg.ofMain x + (F.p n).leg.log) (by simp) T (u.tendsto.const_mul θ) (mul_pos o u.pos)
  have key {I : Type} {𝒰 : Ultrafilter I} {t} (top : Tendsto t 𝒰 atTop) :
      ∀ᶠ ω in around W 𝒰 t, Tendsto (fun n => G (ω n)) 𝒰 (𝓝 (k.reciprocal T x top o).choose) := by
    filter_upwards [k.exists_far top, (k.reciprocal T x top o).choose_spec] with ω ⟨h, V, a, c, u⟩ e
    rw [← e h V c u 0]; simpa using lim u a
  rw [tendsto_nhds_unique (lim u h) (tendsto_of_fine fine (fun _ l => ⟨_, key l⟩) (key (tendsto_legOf F)))]
  exact (k.reciprocal T x (tendsto_legOf F) o).choose_spec

theorem loss_le (o : 0 < θ) : ∀ᶠ ω in around W F.𝒰 (legOf F), ∀ h V c' (u' : (Legs.farOf F.𝒰 ω h V : Far W).HasUnit Q c'),
    ∀ d ∈ Set.Ioc 0 (exp (-r) * θ * c'), ∀ x : MainLog, |x.1| < r → T.loss Y 0 u (θ * c) x ≤ T.loss Y i u' d ((![1, -1] i : ℝ) • x) := by
  obtain ⟨D, count, dense⟩ := TopologicalSpace.exists_countable_dense MainLog
  have := count.to_subtype
  filter_upwards [eventually_countable_forall.2 fun x : D => (k.mean_eq T u h fine x o).and
    (eventually_countable_forall.2 fun n : ℕ => k.mean_eq T u h fine x n.cast_add_one_pos)] with ω e t V c' u' d ⟨p, l⟩ x
  have q (x : MainLog) : 0 < ![1, exp (-x.1)] i := by fin_cases i <;> simp [exp_pos]
  have := u.pos; have := u'.pos
  refine dense.denseRange_val.induction_on x (isClosed_imp (isOpen_lt continuous_fst.abs continuous_const)
    (isClosed_le (T.continuous_loss Y 0 u (by positivity)) ((T.continuous_loss Y i u' p).comp (continuous_const_smul _)))) fun x m => sub_le_sub ?_ ?_
  · refine le_of_tendsto' ((h.tendsto_mean 0 T u x).comp ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const u.pos)) fun n => ?_
    exact ((e x).2 n t V c' u' i).ge.trans (sub_nonneg.1 (T.loss_mem Y i u' (by have := q x; positivity) _).1)
  replace l : d ≤ ![1, exp (-x.1.1)] i * θ * c' := l.trans (by gcongr; fin_cases i <;> simp <;> grind)
  exact le_trans (Weight.mono _ (fun _ => excMod_le_excMod p l le_rfl le_rfl) ((isTest₂_excMod p).bdd ..) ((isTest₂_excMod (p.trans_le l)).bdd ..)) ((e x).1 t V c' u' i).le

theorem eventually_le_loss (o : 0 < θ) {a} (p : 0 < a) : ∀ᶠ ω in around W F.𝒰 (legOf F), (∀ᶠ n in F.𝒰, a ≤ Q.unit (ω n) / ord (power W (ω n).1 1) (ω n).2) →
    ∀ x : MainLog, x.1 ∈ Set.Icc 0 (r + r) → Tendsto (fun n => (ω n).1.leg.log - (legOf F n + -r, 0)) F.𝒰 (𝓝 (LogLeg.ofMain x)) →
      ∀ z < T.loss Y 0 u (θ * c) ((![1, -1] i : ℝ) • ((r, fun _ => ![1, -1] i / 2) - x)),
        ∀ᶠ n in F.𝒰, z ≤ T.meanTestAtDirection Q Y i s.σ (lossAtPlace W (exp (-(r + 1)) * θ * a) (ω n)) (dyadicBase (ω n).1) (sideLeg F i n) := by
  have d : 0 < exp (-(r + 1)) * θ * a := by positivity
  filter_upwards [k.exists_far (tendsto_legOf F), k.loss_le i T u h fine (r := r + 1) o] with ω ⟨t, V, h', c', u'⟩ le m x ⟨lo, hi⟩ lim z l
  have sign : |![1, -1] i| = (1 : ℝ) := by fin_cases i <;> simp
  replace l := l.trans_le (le t V c' u' _ ⟨d, mul_le_mul_of_nonneg_left (ge_of_tendsto u'.tendsto m) (by positivity)⟩ _
    (by rw [Prod.smul_fst, Prod.fst_sub, smul_eq_mul, abs_mul, sign, one_mul, abs_lt]; constructor <;> linarith))
  rw [smul_smul, ← abs_mul_abs_self, sign, one_mul, one_smul] at l
  obtain ⟨e, e0, l⟩ := ((eventually_gt_atTop 0).and (((h'.tendsto_mean i T u' _).sub_const _).eventually_const_lt l)).exists
  have key {θ} (p : 0 < θ) := h'.tendsto_reduced i u' (y := sideLeg F i) (x := (r, fun _ => ![1, -1] i / 2) - x)
    ((lim.const_sub (r, fun _ => ![1, -1] i / 2, 0)).congr fun _ => by ext <;> simp; ring) T tendsto_const_nhds p
  refine (((key e0).sub (key d)).eventually_const_le l).mono fun n l => l.trans ?_
  simp only [Trial.meanTestAtDirection, lossAtPlace, Weight.map_sub]
  exact sub_le_sub_right (Weight.IsFinite.mono _ fun _ => testAt_excess_le_excess ..) _

theorem integral_le (one : 1 ≤ r) : ∃ C ≥ 0, ∀ θ > 0, ∃ b ≥ 0, ∀ (T : Trial Θ) i M, letI σ := s.small F Q i
    (ultralimitTilt σ.t b (σ.emb T.Z) + T.n * σ.w fun z => ultralimitTilt σ.t b (T.e.eval σ.emb (σ.Q.value z))) < M → ∫ x in legBox 0 1, T.loss Y 0 u (θ * c) x ≤ C * M / θ := by
  obtain ⟨⟨a, pos, half⟩, K, order⟩ := And.intro k.exists_half (exists_orderOf r)
  have := u.pos
  have o := one_pos.trans_le one
  refine ⟨2 * classDeg * rayNum * exp r * (∑ k ∈ K, (orderLaw.prob {k})⁻¹) / (exp (-(r + 1)) * a), by have := K.sum_nonneg fun k _ => (inv_pos.2 (orderLaw_pos k)).le; positivity, fun θ p => ?_⟩
  have d : 0 < exp (-(r + 1)) * θ * a := by positivity
  refine ⟨exp r * (r + r + 1) * (exp (-(r + 1)) * θ * a), by positivity, fun T i M lt => ?_⟩
  have top := tendsto_atTop_add_const_right _ (-r) (tendsto_legOf F)
  have mem (x : MainLog) := T.loss_mem Y 0 u (mul_pos p u.pos) ((![1, -1] i : ℝ) • ((r, fun _ => ![1, -1] i / 2) - x))
  have shift : around W F.𝒰 (legOf F · + -r) ≤ around W F.𝒰 (legOf F) := iSup_le fun c => primeLaw_le_around (tendsto_legOf F) (B := |-r + c|) (by simp [add_assoc])
  have sum := ((K.eventually_all.2 fun k _ => s.eventually_size i T lt k).and (top.eventually ((Motives.PrimeWeights.tendsto_sum (add_pos o o).le).eventually_le_const
    (lt_add_one _)))).mono fun n h => T.sum_window_le (y := sideLeg F i n) Q Y i s.σ d (order · (F.p n)) h.2 h.1
  have key := integral_le_of_places (W := W) (U := {x | a ≤ Q.unit x / ord (power W x.1 1) x.2}) (D := fun x => T.loss Y 0 u (θ * c) ((![1, -1] i : ℝ) • ((r, fun _ => ![1, -1] i / 2) - x)))
    (f := fun n x => T.meanTestAtDirection Q Y i s.σ (lossAtPlace W (exp (-(r + 1)) * θ * a) x) (dyadicBase x.1) (sideLeg F i n)) top
    ((T.continuous_loss Y 0 u (mul_pos p u.pos)).comp' (by fun_prop)) (mem · |>.1) (.of_mem mem) (add_pos o o) (fun _ _ => T.inWorld_lossAtPlace_nonneg Q Y i s.σ _ _ _ _)
    (fun n p => T.integrable Q Y i s.σ _ p (dyadicBase p) (sideLeg F i n)) half ((k.eventually_le_loss i T u h fine (r := r) p pos).filter_mono shift) sum
  refine (integral_legBox_le (T.continuous_loss Y 0 u (mul_pos p u.pos)) (T.loss_mem Y 0 u (mul_pos p u.pos) · |>.1) one i).trans (key.trans_eq ?_)
  simp only [div_eq_mul_inv M, ← Finset.mul_sum]; field

theorem losses : ∃ C > 0, ∀ (ι : Type) [Finite ι] (n i H H' θ ε) (A : (Fun (IteratedFunctionField Θ)).Sub ι) (Z : (IteratedFunctionField Θ).Sub (Fin n × ι)),
    (s.small F Q i).Sized H A → (s.small F Q i).Sized H' (Fun.const _ Z) → 0 < θ → 0 < ε → ∃ D : MainLog → ℝ, Continuous D ∧ ∫ x in legBox 0 1, D x ≤ C * (H' + n * H) / θ + ε ∧
      ∀ x B, (s.farSample u 0 x).Values F.w (Fun.map (farEmb u 0 x) A) B →
        (F.w.pow n fun z => exc (.pi fun k => B (z k)) (farEmb u 0 x Z) - excMod θ (.pi fun k => B (z k)) (farEmb u 0 x Z)) ≤ D x + ε := by
  obtain ⟨C, o, key⟩ := k.integral_le u h fine le_rfl
  have := u.pos
  refine ⟨C * c + 1, by positivity, fun ι _ n i H H' θ ε A Z sA sZ p e => ?_⟩
  obtain ⟨β, q, key⟩ := key (θ / c) (by positivity)
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (max (2 * n) (C * c / θ * (2 * n * β + 1)))
  rw [max_mul_of_nonneg _ _ d.le, max_lt_iff] at small
  obtain ⟨f, near⟩ := exists_formula sA.field d
  let T : Trial Θ := ⟨f, Z⟩
  refine ⟨T.loss Y 0 u θ, T.continuous_loss Y 0 u p, ?_, fun x B v => ?_⟩
  · obtain ⟨B, v⟩ := (s.small F Q i).exists_values sA.field
    have size := (s.small F Q i).mean_le_add (f.tracks _ _) v β
    grw [sA.le v q, dist_comm, near.le, abs_of_nonneg q] at size
    specialize key T i (H' + n * (H + 2 * β * δ) + δ) ((add_le_add (Small.Sized.const_iff.1 sZ β q) (mul_le_mul_of_nonneg_left size n.cast_nonneg)).trans_lt (by simpa))
    rw [div_mul_cancel₀ _ u.pos.ne'] at key
    refine key.trans ?_
    have := sA.nonneg; have := sZ.nonneg
    grw [← small.2, ← le_add_of_nonneg_right (a := C * c) zero_le_one]; exact le_of_eq (by field)
  have m := (s.isGeneric u h.good 0 x).mean_dist v (f.tracks _ _)
  have t {Φ} (t : IsTest₂ Φ) := abs_sub_le_iff.1 ((t.dist_mean_le F.w B (f.atFar Y 0 u x) (farEmb u 0 x Z) (farEmb u 0 x Z)).trans
    (add_le_add (mul_le_mul_of_nonneg_left ((m.trans (Emb.dist_eq ..)).trans_le near.le) n.cast_nonneg) (dist_self _).le))
  rw [Weight.map_sub, Trial.loss, Trial.mean, Trial.mean]
  linarith [(t isTest2_rankModulo).1, (t (isTest₂_excMod p)).2]

end Setup.Laws
end RankTwoForms.Heights
