import Gln.GaussianModel.Varieties.Pascal.GaloisScaleAction
import Gln.GaussianModel.Foundations.Integers.Main

noncomputable section

namespace GaussianVarieties.Pascal
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers GaussianFoundations.Motives.Fields Filter Topology MeasureTheory NumberField Real
open Maass (Scale AllFields)
open GaussianFoundations.Motives (Qbar GalQ)

theorem eventually_frob_eq (n) (F F' : Gal(layer n/ℚ)) : ∀ᶠ p : Nat.Primes in cofinite, ∀ 𝔭, IsFrob p 𝔭 F → IsFrob p 𝔭 F' → F = F' := by
  obtain e | ne := eq_or_ne F F'
  · simp [e]
  obtain ⟨x, ne⟩ := not_forall.1 (mt (IsGaloisGroup.faithful (G := Gal(layer n/ℚ)) (B := 𝓞 (layer n)) ℤ).eq_of_smul_eq_smul ne)
  refine (Motives.eventually_primes_iff.2 (eventually_coprime (d := (Ideal.span {F • x - F' • x}).absNorm) (by simpa [sub_eq_zero]))).mono fun p co 𝔭 a b => ?_
  obtain ⟨u, w, e⟩ := co.cast (R := 𝓞 (layer n))
  exact (𝔭.isPrime.one_notMem (e ▸ add_mem (Ideal.mul_mem_left _ _ ((Ideal.span_singleton_le_iff_mem _).2 (by simpa using sub_mem (a.sub_mem x) (b.sub_mem x))
    (Ideal.absNorm_mem _))) (Ideal.mul_mem_left _ _ a.mem))).elim

variable {τ : Scale} {L : Lin} [World L] {ι : Type} [Finite ι]

theorem le_of_unit {N N' : SubField L} (a : constants L ≤ N) (b : constants L ≤ N') (h : ∀ X : L.Sub Unit, N X → N' X) : N ≤ N' := fun ι _ X x => by
  cases isEmpty_or_nonempty ι
  · convert N'.top (ι := ι); ext x; simp [Subsingleton.elim x 0]
  obtain ⟨S, c, o⟩ := exists_on X
  obtain ⟨Φ, p, n, off⟩ := Class.Ample.exists_packing ⟨⟨(constants L).closed, (constants L).perm_mem⟩, hasPackings le_rfl⟩ ι c
  exact (⟨⟨N'.closed, N'.perm_mem⟩, hasPackings b⟩ : N'.toClass.Ample).of_inf_pow (On.indep_compl o (Class.packBase _ off)) p.base_ne_bot
    (p.packs.unpack_pack X ▸ N'.unpack (b n) (h _ (N.pack (a n) x)))

variable [Sheaves L] [Places L] [Large L] {W : AllFields τ L} {X : L.Sub Unit} {θ : Classes W.splitting.toPrimeDivisors (.prod GalQ)}

variable (W X) in
def orbit (z : Flow.prod GalQ) : L.Sub Unit := translate W (Flow.pos _ z) (Flow.snd GalQ z)⁻¹ X

variable (x : field W X)
include x

theorem dist_translate (t σ s φ) : dist (translate W t σ X) (translate W s φ X) = dist (translate W (t - s) (φ⁻¹ * σ) X) X := by
  rw [← (translate W s φ).dist_eq (translate_mem x _ _) x, translate_translate x]; simp

theorem uniformContinuous_orbit : UniformContinuous (orbit W X) := by
  rw [UniformContinuous, tendsto_uniformity_iff_dist_tendsto_zero, uniformity_eq_comap_mul_inv_nhds_one]
  simp only [dist_comm (orbit W X (Prod.fst _))]
  simpa [orbit, dist_translate x, Function.comp_def, sub_eq_add_neg] using ((tendsto_iff_dist_tendsto_zero.1 (tendsto_translate x)).comp
    (((Flow.prod GalQ).continuous_pos.tendsto' 1 0 (by simp)).prodMk ((map_continuous (Flow.snd GalQ)).inv.tendsto' 1 1 (by simp)))).comp
      (tendsto_comap (f := fun z : Flow.prod GalQ × _ => z.2 * z.1⁻¹))

theorem sharp_orbit (s : W.splitting.Selects θ) : Sharp θ (orbit W X) := fun ε e => by
  have d : 0 < ε * ε / 2 := by positivity
  obtain ⟨h, k, (h0 : 0 < h)⟩ := (((eventually_thick W).1 ((thick_pos W).and (thick_translate x d))).and eventually_mem_nhdsWithin).exists
  obtain ⟨α, _, l, ξ, m, K, -, near⟩ := exists_approx x (half_pos d)
  obtain ⟨n, k, same⟩ := (k.and (eventually_all.2 fun a => eventually_conj_eq (m a))).exists
  refine ⟨h, h0, fun z => ?_⟩
  filter_upwards [k, s.above n, eventually_all.2 fun F => eventually_all.2 (eventually_frob_eq n F)] with p k above unique
  obtain ⟨T, hT⟩ := (Ideal.finite_factors (I := .span {(p.1 : 𝓞 (layer n))}) (by simpa using p.2.ne_zero)).exists_finset
  simp only [Set.mem_ofPred, Ideal.dvd_span_singleton] at hT
  have t0 := mul_pos (mul_pos h0 (Flow.exp_pos _ z)) (weight_pos p)
  simp only [thickDist, ← mul_assoc]
  generalize et : h * Flow.exp _ z * (log p / p) = t at t0
  have (𝔭 : Ideles.Place (layer n)) : ∃ Y, distAt (t • W.splitting.part n 𝔭) (orbit W X z) Y ≤ ε * ε / 2 ∧
      ∀ φ, IsFrob p 𝔭 (GalQ.res (layer n) φ) → dist (translate W (Flow.pos _ z - log p) (φ * (Flow.snd GalQ z)⁻¹) X) Y ≤ ε * ε / 2 := by
    obtain ⟨φ, f⟩ | no := em (∃ φ, IsFrob p 𝔭 (GalQ.res (layer n) φ))
    · refine ⟨translate W (Flow.pos _ z - log p) (φ * (Flow.snd GalQ z)⁻¹) X, ?_, fun ψ g => ?_⟩
      · rw [distAt_comm ((part_localRing W f.mem).smul t0)]; convert (k 𝔭 φ f).2 _ _ using 2
        · rw [← et, depth, exp_sub, exp_log (prime_pos p), Flow.exp]; ring_nf
        · simp [orbit]
      have a := near (Flow.pos _ z - log p) (ψ * (Flow.snd GalQ z)⁻¹)
      unfold moved at a; simp only [fun a => same a (ψ * (Flow.snd GalQ z)⁻¹) (φ * (Flow.snd GalQ z)⁻¹) (by simpa using unique _ _ 𝔭 g f)] at a
      rw [← base.dist_eq]; exact (dist_triangle_right ..).trans ((add_le_add a.le (near ..).le).trans (add_halves _).le)
    exact ⟨_, (distAt_self (.smul ⟨W.splitting.part_nonneg n 𝔭, W.splitting.divisorDegree_part_pos ..⟩ t0) _).trans_le d.le, fun φ f => (no ⟨φ, f⟩).elim⟩
  choose Y small close using this
  have c := (uniformContinuous_orbit x).continuous
  refine (placesOver_lt_le (.of_bound (measurable_locDist' (X := fun _ => orbit W X z) (Y := fun u => orbit W X (z * u⁻¹)) continuous_const (by fun_prop)
    measurable_id ((measurable_order _).const_mul _) (θ.measurable.comp measurable_prodMk_left)).aestronglyMeasurable _
      (.of_forall fun v => (norm_of_nonneg (locDist_nonneg ..)).trans_le (locDist_le_card ..))) (fun _ => locDist_nonneg ..) e).trans ?_
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ e).2 ?_)
  let f 𝔭 v := order (W.splitting.part n 𝔭) v * (locDist v (t * order (W.splitting.part n 𝔭) v) (orbit W X z) (Y 𝔭) + ε * ε / 2)
  have i 𝔭 := integrable_locDist (orbit W X z) (Y 𝔭) (integrable_order (W.splitting.part n 𝔭)) ((measurable_order (W.splitting.part n 𝔭)).const_mul t)
  have j 𝔭 := (integrable_order (W.splitting.part n 𝔭)).mul_const (ε * ε / 2)
  have f0 𝔭 v : 0 ≤ f 𝔭 v := mul_nonneg (order_nonneg ..) (add_nonneg (locDist_nonneg ..) d.le)
  rw [integral_placesOver]
  have int 𝔭 : Integrable (f 𝔭) := by simpa only [f, mul_add] using! (i 𝔭).add (j 𝔭)
  refine (integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (order_nonneg ..) (locDist_nonneg ..)) (integrable_finsetSum T fun x _ => int x) ?_).trans ?_
  · filter_upwards [(ae_withDensity_iff (measurable_order _).ennreal_ofReal).1 above] with v above
    obtain z | pos := (order_nonneg (W.splitting.div p) v).eq_or_lt
    · rw [← z, zero_mul]; exact Finset.sum_nonneg fun x _ => f0 x v
    obtain ⟨𝔭, F, le⟩ := above (by simpa)
    refine (Finset.single_le_sum (fun x _ => f0 x v) ((hT _).2 F.mem)).trans' (mul_le_mul le ?_ (locDist_nonneg ..) (order_nonneg ..))
    refine (monotone_locDist _ _ _ (mul_le_mul_of_nonneg_left le t0.le)).trans ((locDist_le_add ..).trans (add_le_add le_rfl ?_))
    simpa [orbit, θ.pos_cls, sub_eq_add_neg] using close 𝔭 _ F
  rw [integral_finsetSum _ fun x _ => int x]
  refine (Finset.sum_le_sum (g := fun 𝔭 => ddeg (W.splitting.part n 𝔭) * (ε * ε)) fun 𝔭 _ => ?_).trans_eq ?_
  · simp only [f, mul_add, integral_add (i 𝔭) (j 𝔭), integral_mul_const, integral_order (W.splitting.part_nonneg n 𝔭), integral_locDist_mul _ _ (W.splitting.part_nonneg n 𝔭) t0]
    nlinarith [small 𝔭, W.splitting.divisorDegree_part_pos n 𝔭]
  rw [← Finset.sum_mul, ← map_sum, W.splitting.sum_part T hT, W.splitting.divisorDegree_div, one_mul]

theorem generates (Θ : Integers.Theta L) (e : Θ.primes = W.splitting.toPrimeDivisors) (fixed : ∀ σ, translate W 0 σ X = X) (n : ¬Neutral X) :
    (fieldOf fun t => translate W t 1 X) = Θ.field ∧ ∀ t σ s, translate W t σ (Θ.A s) = Θ.A (s + t) := by
  replace fixed t σ : translate W t σ X = translate W t 1 X := by simpa [fixed] using (translate_translate x t 1 0 σ).symm
  let A (z : Flow.line) := translate W (Flow.line.pos z) 1 X
  obtain ⟨θ, full, code⟩ : ∃ θ : Classes Θ.primes .line, θ.Full ∧ θ.IsCode A := by
    obtain ⟨θ, s⟩ := W.splitting.exists_selects
    rw [e]; refine ⟨θ.toLine, s.full, ?_, fun ε p => (exists_bdl_near_translate_ht_le x p).imp fun _ h _ => h _ _, ?_⟩
    · simpa [Function.comp_def, orbit] using ((uniformContinuous_orbit x).comp (Flow.prod GalQ).isometry_real.uniformContinuous).comp Flow.line.lipschitz_pos.uniformContinuous
    refine fun ε p => ((sharp_orbit x s).crosses ε p).imp fun h => .imp_right fun k z => ?_
    simpa [A, orbit, Classes.toLine, Flow.exp, fixed _ (Flow.snd GalQ _)] using k ((Flow.prod GalQ).real (Flow.line.pos z))
  obtain ⟨Z, i, N, inj, pos, -, same, act, -⟩ := (theorem3 Θ).symmetries code ⟨1, by simpa [A, translate_zero x]⟩ full fun g h _ => h
  simp only [A, Flow.pos_mul, pos] at act
  replace same : N.field = fieldOf fun t => translate W t 1 X := same
  have le : N.field ≤ field W := same ▸ fieldOf_le.2 ⟨le_invariants, fun _ => translate_mem x _ _⟩
  refine ⟨same ▸ N.le.antisymm' fun _ _ Y m => N.fixed m fun g h => ?_, fun t σ s => ?_⟩
  · rw [(map_eq_one_iff i inj).1 ((pos g).trans h), N.act.one_apply m]
  refine (fieldOf_ext _ (N.act (Z.real t)) (same ▸ le) same.ge (fun n => (translate_neutral _ _ n).trans (N.act.const _ n).symm) (fun s => ?_)
    (same.le (N.le (Θ.mem s)))).trans (by simp [N.act_theta])
  simpa [translate_translate x, fixed _ σ] using (act (Z.real t) (Flow.line.real s)).symm

end GaussianVarieties.Pascal
