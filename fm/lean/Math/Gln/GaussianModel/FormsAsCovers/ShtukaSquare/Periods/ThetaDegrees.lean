import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Periods.ChainHypotheses
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Periods.Statement
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Volume.HodgeClassBig

noncomputable section
namespace FormsAsCovers.Blur.Periods
open Grand Grand.Toric 𝔸 Set Filter Topology NumberField Hodge MeasureTheory FormsAsCovers.Blur.True
open GaussianFoundations.Ideles (Place)
open Grand.Chow (of)
open scoped Pointwise

theorem points_hull {E ι : Type} [AddCommGroup E] [Module ℚ E] [Fintype ι] [Nonempty ι] {z : ι → E} {S} (c : Convex ℚ S) (m : ∀ i, z i ∈ S) : Toric.points (hull z) ⊆ S := fun ψ k => by
  obtain ⟨a, nn, rfl, one⟩ := exists_mean (s := .univ) (a := z) (ψ := ψ) fun G => (exists_hull z G).imp fun i e => ⟨Finset.mem_univ _, (k G).trans e.ge⟩
  exact c.sum_mem (fun i _ => nn i) one fun i _ => m i

variable {n : ℕ} [HasField n] [NeZero n] {c : Chain n} {v v' : Place (Fld n)} (p : Parameter v) (p' : Parameter v') {φ : Test (Fin n) ℝ} {t : ℚ}

variable (n) in
abbrev ζ : Exponent n := FormsAsCovers.Graph.anomalyExponent (FormsAsCovers.Graph.JointVariety.two n)

theorem seg_fmirror (φ : Exponent n) : seg φ.exponentFieldMirror (-c.val) = seg φ (-c.fieldMirror.val) := by simp only [seg, AddMonoidHom.neg_apply, c.fieldMirror_val]

theorem Parameter.log_pos : 0 < -Real.log ‖FinitePlace.embedding v p.a.1‖ := neg_pos.2 (Real.log_neg (norm_pos_iff.2 (embedding_ne v p.a)) p.small)

theorem Parameter.eventually_seg_le : ∀ᶠ C : ℕ in atTop, ∀ c : Chain n, c.IsFixed → seg p.ϖ (-c.val) ≤ C * seg (ζ n) (-c.val) ∧ seg (ζ n) (-c.val) ≤ C * seg p.ϖ (-c.val) := by
  have pos := p.log_pos
  have deg : (0 : ℝ) < fdeg n := mod_cast Module.finrank_pos
  have big {a : ℝ} (p : 0 < a) (b) := (tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually_ge_atTop b
  filter_upwards [big (div_pos pos deg) (Real.log 2), big (Real.log_pos one_lt_two) (-Real.log ‖FinitePlace.embedding v p.a.1‖ / fdeg n)] with C a b c f
  have one : seg (ζ n) (-c.val) = Real.log 2 * c.z := by
    rw [Chain.z, mul_div_cancel₀ _ (by positivity)]; simp [seg, FormsAsCovers.Graph.JointVariety.val_two, Chain.anomaly]
  have two : seg p.ϖ (-c.val) = -Real.log ‖FinitePlace.embedding v p.a.1‖ / fdeg n * c.z := by
    rw [seg, AddMonoidHom.neg_apply, p.eq f]
    obtain z | z := c.z_nonneg.eq_or_lt
    · rw [← z, zero_div, sub_zero, mul_zero, max_eq_right (neg_nonpos.2 (mul_nonneg pos.le (c.zFin_nonneg v)))]
    · rw [c.zFin_of_z_pos z, zero_sub, mul_neg, neg_neg, max_eq_left (by positivity)]; ring
  rw [one, two, ← mul_assoc, ← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right b c.z_nonneg, mul_le_mul_of_nonneg_right a c.z_nonneg⟩

theorem exists_base_le : ∃ C > (0 : ℕ), ∀ G ∈ places n, (point p p').A G ≤ C * (seg (ζ n) G + seg (ζ n).exponentFieldMirror G) ∧ seg (ζ n) G + seg (ζ n).exponentFieldMirror G ≤ C * (point p p').A G := by
  obtain ⟨C, pos, a, b⟩ := ((eventually_gt_atTop 0).and (p.eventually_seg_le.and p'.eventually_seg_le)).exists
  refine ⟨2 * C, by omega, ?_⟩
  rintro _ ⟨c, f, rfl⟩
  have e : (point p p').A (-c.val) = max (seg p.ϖ (-c.val)) (seg p'.ϖ.exponentFieldMirror (-c.val)) := sup_sup_distrib_right ..
  have nn (φ : Exponent n) (G) : 0 ≤ C * seg φ G := mul_nonneg C.cast_nonneg (seg_nonneg φ G)
  rw [e, seg_fmirror, seg_fmirror]; push_cast
  refine ⟨max_le ?_ ?_, by grw [(a c f).2, (b _ f.isFixed_fieldMirror).2, mul_assoc, two_mul]; gcongr <;> simp⟩ <;> linarith [a c f, b _ f.isFixed_fieldMirror, nn (ζ n) (-c.val), nn (ζ n) (-c.fieldMirror.val)]

theorem Parameter.exists_anomaly (b : (Fld n)ˣ) : ∃ r : ℝ, ∀ c, HasLeg c v → c.fieldAnomaly b = r * c.fieldAnomaly p.a :=
  ⟨Real.log (FinitePlace.mk v b.1) / Real.log ‖FinitePlace.embedding v p.a.1‖, fun c h => by
    have := neg_ne_zero.1 p.log_pos.ne'
    simp only [h.fixed.fieldAnomaly_of_sharp h.sharp]; rw [h.prime, FinitePlace.mk_apply v p.a.1]; field_simp⟩

theorem Parameter.exists_period_le (good : (latticeDenominator n : 𝓞 (Fld n)) ∉ v.asIdeal) (zero : φ 0 = 1) (pos : ∀ x, 0 ≤ φ x) :
    ∃ r : ℝ, ∀ c, HasLeg c v → period c (bell n) ≤ period c φ + r * c.fieldAnomaly p.a := by
  have z : (φ.level : ℚ) ≠ 0 := mod_cast φ.level_ne_zero
  let b : (Fld n)ˣ := .mk0 (φ.level : ℚ) (by simpa using z)
  refine (p.exists_anomaly b).imp fun r e c h => ?_
  have f : HasFactor v (cut 1) (bell n) := by simpa [cut_one] using hasFactor_bell good one_ne_zero
  have : 0 ≤ period c (φ - multGL n b • bell n) := by
    rw [period_of_zero c (by simp [zero])]
    refine setIntegral_nonneg measurableSet_on fun x (re : real x = 0) => sub_nonneg.2 ?_
    rw [Test.act_apply, ← map_inv, Chain.multGL_eq_scalarGL (inv_ne_zero z) (by simp [b]), Chain.scalarGL_mulVec, bell_apply]
    split; swap; exact pos x
    rename_i m
    rw [map_smul, smul_mem_lattice_iff (inv_ne_zero z), inv_inv, mul_one] at m
    simpa [re, zero] using (φ.hasLevel.periodic (x := x) (y := 0) (by simpa) (by simpa)).ge
  rw [h.period_sub, h.period_eq (f.mult b), h.lam_smul (isStable_cut (by simp)).1, e c h] at this
  rw [h.period_eq f]; simpa using this

variable (two : 2 ≤ frank n) (ne : v ≠ v') (good : (latticeDenominator n : 𝓞 (Fld n)) ∉ v.asIdeal) (good' : (latticeDenominator n : 𝓞 (Fld n)) ∉ v'.asIdeal)

include ne good good' in
theorem eventually_pole_le (z : 0 ≤ t) {ψ : Exponent n} (m : t • bell n + ψ.val ∈ degree n t) :
    ∀ᶠ C : ℕ in atTop, ∀ c, point p p' c ψ ≤ t * divisor c.1 (bell n) + C * (point p p').e c := by
  obtain ⟨_, ⟨φ, m, rfl⟩, χ, k, e⟩ := m
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 k
  obtain ⟨r, le⟩ := p.exists_period_le good m.2.1 m.1.nonneg
  obtain ⟨r', le'⟩ := p'.exists_period_le (φ := Test.realPartFourierTransform φ) good' (by simp [m.2.2]) fun x => Test.fmirror_apply φ x ▸ m.1.mirror_nonneg _
  obtain ⟨⟨s, es⟩, s', es'⟩ := And.intro (p.exists_anomaly (FormsAsCovers.Graph.JointVariety.two n)) (p'.exists_anomaly (FormsAsCovers.Graph.JointVariety.two n))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (t * r - a * s), tendsto_natCast_atTop_atTop.eventually_ge_atTop (t * r' - b * s')] with C l l' c
  obtain ⟨h, h'⟩ := point_over ne c
  have eq (φ) : c.1.G φ = period c.1 φ + period c.1.fieldMirror (Test.realPartFourierTransform φ) + divisor c.1 φ := by rw [h.G_eq, Chain.fmirror_eq, period_act]; simp [Test.twist_fmirror]
  have smul (q : ℚ) (φ : Test (Fin n) ℝ) : c.1.G (q • φ) = q * c.1.G φ := c.1.G.map_smul (q : ℝ) φ
  have e := congrArg c.1.G e
  simp only [map_add, smul, ← Chain.val_apply, ← c.1.fieldMirror_val, FormsAsCovers.Graph.val_anomalyExponent, es _ h.1, es' _ h'.1] at e
  rw [eq, eq, fmirror_bell] at e
  have mul {x y : ℝ} (l : x ≤ y) := mul_le_mul_of_nonneg_left l (Rat.cast_nonneg.2 z)
  rw [Point.e, (point_base c).1, (point_base c).2, point_val]
  linarith [mul (le _ h.1), mul (le' _ h'.1), mul (m.1.divisor_nonneg c.1), mul_le_mul_of_nonneg_right l h.pos.le, mul_le_mul_of_nonneg_right l' h'.pos.le]

def ofTheta (φ : thetas n) : Exponent n := ⟨φ.1 - bell n, by simp [φ.2.2.1], by rw [← Test.mirror_apply_zero, map_sub, Test.sub_apply, Test.mirror_apply_zero, φ.2.2.2]; simp⟩

include two ne good good' in
theorem exists_thetas {δ : ℝ} (pos : 0 < δ) : ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (φ : ι → thetas n),
    ∀ c, divisor c.1 (bell n) - δ * divisor c.1 (bell n) ≤ hull (ofTheta ∘ φ) (point p p' c) := by
  obtain ⟨q, ⟨prime, ⟨ι⟩⟩, k, o, o'⟩ := ((frequently_prime n).and_eventually ((eventually_divisor_le n two pos).and ((eventually_notMem v).and (eventually_notMem v')))).exists
  have o := o prime.out; have o' := o' prime.out
  have m : IsModel v' (latticeOf v 1) 1 1 (bell n) := by simpa using isModel_bell good good' one_pos zero_le_one
  have all (i) : IsModel v' (latticeOf v 1) 1 1 ((neighbour ι i)⁻¹ • bell n) := by
    obtain ⟨u, e, -, -, one⟩ := exists_special ι i
    simpa [e, one v o] using m.act (g := u⁻¹) (by simp [one v' o'])
  refine ⟨_, inferInstance, inferInstance, fun i => ⟨_, (all i).1, (all i).2, (all i).3⟩, fun c => ?_⟩
  obtain ⟨h, h'⟩ := point_over ne c
  obtain ⟨i, k⟩ := k ι c.1 h.toIsProper h.fixed (h.anomaly_eq_zero o) (by simpa using h'.anomaly_eq_zero o') 1 one_pos
  rw [widen_one, ← divisor_act _ (neighbour ι i)⁻¹, inv_smul_smul] at k
  refine le_trans ?_ (le_hull _ i _)
  simp only [point_val, Function.comp_apply, Chain.val_apply, ofTheta, map_sub, m.order_eq h.1 h'.1, (all i).order_eq h.1 h'.1]; linarith

theorem exists_generic_big {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Arith L] (𝓖 : Setting L n) : ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (φ : ι → thetas n),
    ∀ e > (0 : ℚ), 0 < Volume.genericVol 𝓖 ((e : ℝ) • hull (ofTheta ∘ φ)) := by
  obtain ⟨Q, q, -, big⟩ := Volume.exists_genericVol_pos 𝓖
  obtain ⟨s, -, top⟩ := isPolytope_iff.1 q
  have : Nonempty s := let ⟨ψ, m, _⟩ := top 0; ⟨ψ, m⟩
  obtain ⟨φ₀, θ, self, one, M, z, abs⟩ := Volume.exists_absorb (fun ψ : s => ψ.1.exponentFieldMirror.exponentFieldMirror.val) fun _ _ => Test.realPartFourierTransform_neg ..
  have m : φ₀ ∈ thetas n := ⟨θ, one, by rw [← Test.mirror_apply_zero, self, one]⟩
  let φ (ψ : s) : thetas n := ⟨_, abs ψ, by simp only [Test.add_apply, Test.smul_apply, Exponent.apply_zero, one]; simp, by
    simp only [← Test.mirror_apply_zero, map_add, map_smul]; simp only [Test.add_apply, Test.smul_apply, Test.mirror_apply_zero, Exponent.integral_eq, m.2.2]; simp⟩
  refine ⟨s, inferInstance, this, φ, fun e pos => lt_of_lt_of_le ?_ (Volume.genericVol_mono 𝓖 (P := ((e / M : ℚ) : ℝ) • Q + lin (e • ofTheta ⟨φ₀, m⟩))
    ((q.ratCast_smul (by positivity)).add (by fun_prop)) ((isPolytope_hull _).ratCast_smul pos.le) (.of_forall fun c => ?_))⟩
  · simpa only [Volume.genericVol, of_affine q, smul_pow, mul_smul_comm, LinearMap.map_smul, smul_eq_mul, mul_div_assoc] using mul_pos (pow_pos (by positivity) _) big
  obtain ⟨ψ, i, eq⟩ := top (-c.1.val)
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (le_hull (ofTheta ∘ φ) ⟨ψ, i⟩ _) (Rat.cast_nonneg.2 pos.le))
  have : c.1.G ψ.exponentFieldMirror.exponentFieldMirror.val = c.1.G ψ.val := by simp only [← Chain.val_apply, ← Chain.fieldMirror_val, Chain.fmirror_fmirror]
  simp only [Pi.add_apply, Pi.smul_apply, lin_apply, Val.map_rat, ← eq]
  simp only [AddMonoidHom.neg_apply, Chain.val_apply, Function.comp_apply, ofTheta, φ, map_sub, map_add, map_smul, this, smul_eq_mul]; push_cast; ring

end FormsAsCovers.Blur.Periods
