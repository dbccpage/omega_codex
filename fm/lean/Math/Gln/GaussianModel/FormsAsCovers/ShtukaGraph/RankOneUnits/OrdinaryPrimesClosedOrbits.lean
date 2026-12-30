import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.AnomaliesEqualLegs
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.ConstantOnClosedOrbits
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.ArithmeticCurve

namespace FormsAsCovers.Graph.Base
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Places Grand MeasureTheory Filter Topology Real

variable {L L' : Lin} [World L] [World L'] {Z : GaussianFoundations.Flow} {ε : ℝ} {x : Auto L} {V : L.Div}

theorem HasZeros.map (h : HasZeros ε V x) (φ : Ext L L') : HasZeros ε (φ.div V) (Auto.hom φ.toHom x) := by
  obtain ⟨B, b, l, d⟩ := h.size
  constructor <;> rw [Auto.graph_hom, φ.divisorDegree_div]
  exacts [⟨φ B, φ.bdl_iff.2 b, (φ.ht_eq b).trans_le l, (φ.dist_eq ..).trans_le d⟩, (φ.lenAt_eq ..).trans_le h.le]

variable [Arith L] [Sheaves L'] [Places L'] {N : Cover (thetaCode L) Z} (R : Realisation N L')

local instance ratField : HasField 1 := { Fld := ℚ, frank := 1, fieldRank_pos := one_pos, fieldRank_mul_finrank := by simp }

theorem legField_rat : legField L 1 ≤ intField L := fun _ _ _ h => FarPoint.intField_invariant h fun _ => ⟨_, eq_ratCast (show ℚ →+* _ from embeddingInAlgebraicClosure₂ 1) _⟩

theorem exists_zeros_prime (p : Nat.Primes) (e : 0 < ε) :
    ∃ x : Auto L, intField L x.1.graph ∧ ∀ t, HasZeros ε (exp t • (thetaCode L).primes.div p) (flow t x) := by
  have lp := log_prime_pos p
  have round : IsRound ((p : ℕ) : Fld 1) := fun _ _ => by simp
  have z : ((p : ℕ) : Fld 1) ≠ 0 := mod_cast p.2.ne_zero
  have div : -(matrices L).size (embeddingInAlgebraicClosure₂ 1 (p : ℕ)) ⊔ 0 = log p • (thetaCode L).primes.div p := by
    rw [map_natCast, (matrices L).size_prime, smul_sub, neg_sub, ← sub_self (log p • (matrices L).splitting.div p), ← sub_inf, Probe.smul_inf lp.le,
      (matrices L).infty_inf_div, smul_zero, sub_zero, thetaCode, Arith.primes_eq]
  obtain ⟨x, m, h⟩ := exists_imitation (L := L) (a := .mk0 _ z) round (ε := min (ε / 7) (ε / 7 * log p)) (by positivity)
  have c := legField_le_closure L 1 m
  rw [Units.val_mk0] at h
  refine ⟨flow (-log (log p)) x, graph_flow c _ ▸ intField_frob (legField_rat m) _, fun t => ?_⟩
  have := (h (t + -log (log p))).hasZeros (ε := ε / 7) one_pos (fun _ => hasDivisor_numAt (embeddingInAlgebraicClosure₂ 1) z round)
    (by rw [div, map_smul, PrimeDivisors.divisorDegree_div, smul_eq_mul, mul_one])
  rwa [div, smul_smul, mul_one, exp_add, exp_neg, exp_log lp, inv_mul_cancel_right₀ lp.ne', ← flow_flow c, mul_div_cancel₀ _ (by simp)] at this

theorem act_eq_frob (N : Cover (thetaCode L) Z) {ι : Type} [Finite ι] {X : L.Sub ι} (m : intField L X) (u) : N.act u X = frob L (Z.pos u) X :=
  fieldOf_ext (N.act u) (frob L (Z.pos u)) N.le (intField_le_closure L) (fun n => (N.act.const _ n).trans ((closedFlow L).neutral _ n).symm)
    (fun t => (N.act_theta u t).trans ((closedFlow L).theta _ t).symm) m

noncomputable abbrev primes : PrimeDivisors L' Nat.Primes := R.ext.weak.primes (thetaCode L).primes

theorem isSteady_prime (p) : IsSteady R.curve ((primes R).div p) := fun ε e => by
  obtain ⟨x, m, h⟩ := exists_zeros_prime (L := L) p e
  let K : SubField L := ⟨((intField L).toClass ⊓ Bdl).closure, Class.closed_closure _, fun g _ h => by
    obtain ⟨B, b, t⟩ := Class.closure_iff_seq.1 h
    exact Class.closure_iff_seq.2 ⟨_, fun n => ⟨(intField L).perm_mem g (b n).1, by simpa using (b n).2⟩, ((perm g).continuous.tendsto _).comp t⟩⟩
  obtain ⟨B, b, d⟩ := Metric.mem_closure_iff.1 ((fieldOf_le (F := K)).2 ⟨fun _ _ _ n => subset_closure ⟨(thetaCode L).constants_le n, Neutral.bdl n⟩,
    fun t => subset_closure ⟨(thetaCode L).mem t, ((thetaCode L).ht_le.choose_spec t).1⟩⟩ m) ε e
  have tr u : R.curve.tr u (R.ext B) = R.ext (frob L (Z.pos u) B) := by rw [R.tr_ext (N.le b.1), act_eq_frob N b.1]
  have le := intField_le_closure L
  refine ⟨R.ext B, ⟨R.alg (N.le b.1), R.ext.bdl_iff.2 b.2, fun u z => by rw [tr, z, (closedFlow L).zero (le b.1)]⟩, fun t =>
    ⟨Auto.hom R.ext.toHom (flow t x), ?_, by have := (h t).map R.ext; rwa [map_smul] at this⟩⟩
  rw [tr, Auto.graph_hom, R.ext.dist_eq, graph_flow (le m), Z.pos_real, (frob L t).dist_eq (le b.1) (le m), dist_comm]; exact d.le

instance instArithCurve : Crossings.Arith R.curve := have := Zeros.riemann Main.riemann; Crossings.arith (Motives.GaloisCurveConstruction.arithmetic R)

theorem eventually_isCyclic (lie : Z.Lie) : ∀ᶠ p in cofinite, IsCyclic R.curve p := by
  filter_upwards [Crossings.eventually_unramified R.curve ⟨.id _, Function.surjective_id, fun _ => rfl⟩ lie] with p un
  obtain ⟨f, -, pos, h⟩ := Crossings.exists_frob R.curve ⟨.id _, Function.surjective_id, fun _ => rfl⟩ p
  exact (h un).image_stab.mono fun v h o => ⟨⟨v, f v, (log_prime_pos p).trans_eq (pos v).symm, SetLike.ext' ((Set.image_id _).symm.trans (h o))⟩, rfl, pos v⟩

theorem eventually_ord_le (lie : Z.Lie) {a : ℝ} (l : a < 1) : ∀ᶠ p in cofinite, ∀ᵐ v, a * R.curve.ord p v ≤ order ((primes R).div p) v := by
  wlog z : 0 ≤ a
  · exact .of_forall fun p => .of_forall fun v => le_trans (by nlinarith [Crossings.ord_nonneg R.curve p v]) (order_nonneg _ v)
  filter_upwards [eventually_isCyclic R lie, (likely_iff.1 (Motives.GaloisCurveConstruction.likely_hasLength R)).eventually_lt_const (ENNReal.ofReal_pos.2 (sub_pos.2 l))]
    with p cyc small
  obtain h | h := (isSteady_prime R p).le_or_le ((primes R).div_nonneg p) ((R.curve.hasZeros Main.riemann).out (Motives.GaloisCurveConstruction.arithmetic R)) cyc z
  · exact h.mono fun v h => (Crossings.ord_nonneg R.curve p v).eq_or_lt.elim (fun e => by rw [← e, mul_zero]; exact order_nonneg ..) h
  have m := measurableSet_lt (measurable_const (a := 0)) (Crossings.measurable_ord R.curve p)
  have x : placesOver (primes R) p {v | 0 < R.curve.ord p v} ≤ .ofReal a := by
    rw [← mul_one a, ← Crossings.integral_ord R.curve p, ← integral_const_mul, placesOver, ← Measure.restrict_univ (μ := volume)]
    simpa using withDensity_le (T := .univ) m ((Crossings.integrable_ord R.curve p).const_mul a) (fun v => mul_nonneg z (Crossings.ord_nonneg ..)) h
  have y : placesOver (primes R) p {v | 0 < R.curve.ord p v}ᶜ < .ofReal (1 - a) :=
    (measure_mono_ae ((placesOver_ac ..).ae_le (R.curve.isLocal.mono fun v h => mt h.ord_pos))).trans_lt small
  have := ENNReal.add_lt_add_of_le_of_lt (measure_ne_top _ _) x y
  rw [measure_add_measure_compl m, ← ENNReal.ofReal_add z (by linarith)] at this; simp at this

theorem tendsto_ord (lie : Z.Lie) : Tendsto (fun p => ∫ v, |order ((primes R).div p) v - R.curve.ord p v|) cofinite (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ z => .of_forall fun _ => z.trans_le (by positivity), fun ε e =>
    (eventually_ord_le R lie (a := 1 - ε / 3) (by linarith)).mono fun p h => ?_⟩
  have i : Integrable (order ((primes R).div p)) := integrable_order _
  have j := Crossings.integrable_ord R.curve p
  calc _ ≤ ∫ v, order ((primes R).div p) v - (1 - 2 * ε / 3) * R.curve.ord p v :=
        integral_mono_ae (i.sub j).abs (i.sub (j.const_mul _)) (h.mono fun v h => abs_le.2 ⟨by dsimp; linarith, by dsimp; nlinarith [Crossings.ord_nonneg R.curve p v]⟩)
    _ < ε := by
      rw [integral_sub i (j.const_mul _), integral_const_mul, Crossings.integral_ord, integral_order ((primes R).div_nonneg p), PrimeDivisors.divisorDegree_div]; linarith

end FormsAsCovers.Graph.Base
