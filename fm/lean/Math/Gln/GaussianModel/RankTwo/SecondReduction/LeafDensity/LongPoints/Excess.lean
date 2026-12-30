import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.LongPoints.LatticeHaarLimit
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.SlopeAction
import Gln.GaussianModel.RankTwo.Points.Line.MemberDirections
import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.FarLineGenericitySample

noncomputable section
namespace RankTwoForms.Integers.Dense
open GaussianFoundations Maass Lattices Planes Points Line Filter Topology MeasureTheory Set
open GaussianFoundations.Motives (Qbar)
open scoped MatrixGroups
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {s w ε δ : ℝ} {r : Leg} {l : Leg × Leg} {m : Member} {g : G}

theorem continuous_ex (Y : Rules W) (m : Member) (s w) : Continuous fun B => Y.ex (m.problem ⟨B, s, w, 0⟩) := by
  refine continuous_iff_continuousAt.2 fun B => tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) (fun g => ?_)
    (Continuous.tendsto' (f := fun g => Y.C * move (m.g * g * (m.g * B)⁻¹)) ((continuous_move.comp' ((continuous_const_mul m.g).mul_const (m.g * B)⁻¹)).const_mul Y.C)
      B 0 (by simp only [mul_inv_cancel, move_one, mul_zero]))
  simpa [Real.dist_eq, Member.problem, mul_assoc] using Y.ex_near (Near.of_move (P := m.problem ⟨B, s, w, 0⟩) (m.g * g * (m.g * B)⁻¹)).symm

theorem tendsto_farLegs : Tendsto (·, 1) (atTop.comap Leg.toReal) farLegs := tendsto_comap_iff.2 (tendsto_comap.congr fun _ => by simp)

theorem eventually_fits (m : Member) : ∀ᶠ r in atTop.comap Leg.toReal, Fits (r, 1) (m.scale 1) (m.scale 0 * r) m :=
  ((tendsto_comap.const_mul_atTop (m.pos 0)).eventually_ge_atTop (m.scale 1 * (1 : Leg))).mono fun _ h => ⟨m.pos 1, by simp, h, le_rfl⟩

theorem markLen_eq (B : G) {γ γ' : IntMat} (e : γ 0 1 * γ' 1 1 = γ' 0 1 * γ 1 1) : markLen (mark (B * ofInt γ)) = markLen (mark (B * ofInt γ')) := by
  obtain ⟨u, n, -, k⟩ := IntMat.exists_unit_mul e
  rw [← pow_left_inj₀ (markLen_nonneg _) (markLen_nonneg _) fldDeg_pos.ne', show mark (B * ofInt γ') = (u : Adele) • mark (B * ofInt γ) from funext (k B),
    markLen_smul_pow, toAdele_fst, archNorm_int, Nat.isUnit_iff.1 (n.map intNorm), Nat.cast_one, one_mul]

theorem eventually_long (Y : Rules W) (f : Fits l w s m) (B) (e : limitEx Y (m.problem (direction B l 0)) < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ γ, T ≤ markLen (mark (B * ofInt γ)) → Y.ex (m.problem ⟨B * ofInt γ, l.1, l.2, 0⟩) ≤ ε := by
  obtain ⟨Z, -, h⟩ := exists_ex_le Y f B (sub_pos.2 e)
  have inj : Function.Injective intEmb := datum.emb.injective.comp NumberField.RingOfIntegers.coe_injective
  have one (P : IntMat → Prop) (h : ∀ γ γ', P γ → P γ' → γ 0 1 * γ' 1 1 = γ' 0 1 * γ 1 1) : ∀ᶠ T : ℕ in atTop, ∀ γ, T ≤ markLen (mark (B * ofInt γ)) → ¬P γ := by
    by_cases! k : ∀ γ, ¬P γ
    · simp [k]
    obtain ⟨γ', k⟩ := k
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (markLen (mark (B * ofInt γ')))] with T big γ long p
    exact big.not_ge (markLen_eq B (h _ _ p k) ▸ long)
  filter_upwards [one (· 1 1 = 0) (by simp +contextual), Z.eventually_all.2 fun z _ => one (fun γ => intEmb (γ 0 1) = z * intEmb (γ 1 1))
    fun _ _ a b => inj (by rw [map_mul, map_mul, a, b]; ring)] with T a b γ long
  have := h (intEmb (γ 0 1) / intEmb (γ 1 1)) fun m => b _ m γ long (div_mul_cancel₀ _ ((map_ne_zero_iff _ inj).2 (a γ long))).symm
  refine le_trans (Y.ex_eq ?_).le (this.trans_eq (add_sub_cancel ..))
  simpa [Member.problem, mul_assoc] using Near.rational (B := m.g * B) (by simpa only [Leg.coe_mul] using! f.ordered) (a γ long)

variable (Y : Coordinate W)

theorem eventually_limitEx (m : Member) (B) (e : 0 < ε) : ∀ᶠ r in atTop.comap Leg.toReal, limitEx Y.toRules (m.problem (direction B (r, 1) 0)) < ε := by
  filter_upwards [tendsto_farLegs.eventually (eventually_bind.1 ((Y.hasLimits.ex B (none, m)).eventually_lt_const ((Y.least_none m).trans_lt e))), eventually_fits m] with r h f
  obtain ⟨ζ, h⟩ := (eventually_map.1 h).exists
  exact (limitEx_le _ (m.problem (direction B (r, 1) ζ))).trans_lt ((Y.ex_eq (f.near B ζ)).ge.trans_lt h)

theorem eventually_lattices (m : Member) (e : 0 < ε) (d : 0 < δ) : ∀ᶠ r in atTop.comap Leg.toReal, ∃ (T : ℝ) (A : Set Lattices.Lat), MeasurableSet A ∧ volume.real A < δ ∧
    ∀ g, ε < Y.ex (m.problem ⟨g, r, 1, 0⟩) → ↑g ∈ A ∨ markLen (mark g) < T := by
  let A r (T : ℕ) := ⋃ γ, {Λ | T ≤ markLen (mark (basis Λ * ofInt γ)) ∧ ε < Y.ex (m.problem ⟨basis Λ * ofInt γ, r, 1, 0⟩)}
  have a r T : MeasurableSet (A r T) := by
    have := (continuous_ex Y.toRules m r 1).measurable
    refine .iUnion fun γ => measurableSet_setOfPred.2 (.and (by fun_prop) (measurable_const.lt (this.comp (f := (basis · * ofInt γ)) (by fun_prop))))
  have t := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (A := ∅) (atTop.comap Leg.toReal) volume (fun r => .iInter (a r)) fun Λ => by
    filter_upwards [eventually_limitEx Y m (basis Λ) e, eventually_fits m] with r h f
    obtain ⟨T, h⟩ := (eventually_long _ f _ h).exists
    simpa [A] using ⟨T, h⟩
  filter_upwards [t.eventually_lt_const (u := .ofReal δ) (by simpa)] with r h
  obtain ⟨T, h⟩ := ((tendsto_measure_iInter_atTop (fun T => (a r T).nullMeasurableSet)
    (fun _ _ l => iUnion_mono fun _ _ h => ⟨le_trans (mod_cast l) h.1, h.2⟩) ⟨0, by finiteness⟩).eventually_lt_const h).exists
  exact ⟨T, _, a r T, ENNReal.toReal_lt_of_lt_ofReal h, fun g h => (le_or_gt ..).imp_left fun l => mem_iUnion.2 ⟨coord g, by simpa using ⟨l, h⟩⟩⟩

def excess (m : Member) (g : G) : ℝ := Y.least (some (g * fricke), m)

theorem ofPoint_fricke (z : r.cls = 0) : Problem.ofPoint (g * fricke) r 1 = ⟨g * dil r * fricke, r, 1, 0⟩ := by
  simp [Problem.ofPoint, mul_assoc, dil_mul_fricke, dil_inv, z]

theorem excess_le (z : r.cls = 0) : excess Y m g ≤ Y.ex (m.problem ⟨g * dil r * fricke, r, 1, 0⟩) :=
  ofPoint_fricke (g := g) z ▸ ciInf_le_of_le ⟨0, forall_mem_range.2 fun _ => Y.ex_nonneg _⟩ ⟨⟨1, r, 1, 0⟩, rfl⟩ le_rfl

theorem tendsto_excess (m g) : Tendsto (fun r => Y.ex (m.problem (.ofPoint (g * fricke) r 1))) (atTop.comap Leg.toReal) (𝓝 (excess Y m g)) :=
  ((Limit.tendsto_ex_fixed Y (g * fricke) m).comp tendsto_farLegs).congr fun _ => by rw [Function.comp_apply]

theorem tendsto_excess_real (m g) : Tendsto (fun r => Y.ex (m.problem ⟨g * dil (.real r) * fricke, .real r, 1, 0⟩)) atTop (𝓝 (excess Y m g)) :=
  ((tendsto_excess Y m g).comp tendsto_real_leg).congr fun _ => by rw [Function.comp_apply, ofPoint_fricke rfl]

theorem measurable_excess (m) : Measurable (excess Y m) := measurable_of_tendsto_metrizable' atTop
  (fun r => ((continuous_ex Y.toRules m _ 1).comp' ((continuous_mul_const (dil (.real r))).mul_const fricke)).measurable) (tendsto_pi_nhds.2 (tendsto_excess_real Y m))

theorem tendsto_leg : Tendsto RayPrime.leg cofinite (atTop.comap Leg.toReal) := tendsto_comap_iff.2 (by simpa only [Function.comp_def, RayPrime.coe_leg] using tendsto_prime)

theorem longPoints_excess (m) (e : 0 < ε) : ∀ᶠ g in longPoints, excess Y m g < ε := by
  have a := measurableSet_le (measurable_const (a := ε)) (measurable_excess Y m)
  refine ⟨{g | ε ≤ excess Y m g}, by simp [subset_def], a, fun k => tendsto_order.2 ⟨fun _ n => .of_forall fun _ => n.trans_le measureReal_nonneg, fun δ d => ?_⟩⟩
  obtain ⟨r, T, A, c, v, h⟩ := (tendsto_real_leg.eventually (eventually_lattices Y m (half_pos e) d)).exists
  let s := (Leg.real r)⁻¹ * .mu
  filter_upwards [((tendsto_lattice (slide k * dil (.real r)) c).add (tendsto_short (W := 1) k (T * fldRoot (s * auxNorm s.cls)))).eventually_lt_const
    (u := δ) (by simpa)] with R l
  refine ((measureReal_mono fun g x => ?_).trans (measureReal_union_le ..)).trans_lt l
  refine (h _ ((half_lt_self e).trans_le (le_trans x (excess_le Y (legCls_real r))))).imp (fun h => ?_) fun h => ?_
  · rwa [mk_mul_fricke, mul_assoc] at h
  · rwa [fricke_eq, mul_assoc, ← mul_assoc (dil _), dil_mul_quarter, mul_assoc quarter, ← mul_assoc, ← dil_inv, ← dil_mul, markLen_mul_dil, div_lt_iff₀ (by positivity)] at h

theorem exists_round : ∃ C, ∀ x : Adele, ∃ j : FldInt, (x - j).2 = 0 ∧ ‖x - j‖ ≤ C := by
  choose a h using toModN_surjective
  obtain ⟨C, c⟩ := Finite.exists_le fun x => ‖(a x : Adele)‖
  refine ⟨Adele.cellSize + C, fun x => ⟨x.floor + a (x - x.floor).2, by simp [h], ?_⟩⟩
  grw [map_add, ← sub_sub, norm_sub_le, c, Adele.norm_sub_floor]

theorem eventually_excess_lower (h : excess Y m g < ε) : ∀ᶠ t in Bornology.cobounded _, excess Y m (g * slide t) < ε := by
  choose C j level near using exists_round
  have t : Tendsto (fun r : ℝ => fldRoot r⁻¹ ^ 2 * C) atTop (𝓝 0) := by
    simpa only [fldRoot_inv, zero_pow two_ne_zero, zero_mul] using! (tendsto_fldRoot.inv_tendsto_atTop.pow 2).mul_const C
  obtain ⟨ρ, h, f⟩ := ((((tendsto_excess_real Y m g).add (((t.const_mul ‖toAdele auxMu‖).const_mul (size (m.g * g) ^ 2)).const_mul Y.C)).eventually_lt_const (u := ε)
    (by simpa)).and (tendsto_real_leg.eventually (eventually_fits m))).exists
  have small x : ‖(Leg.real ρ)⁻¹.val * (x - j x)‖ ≤ fldRoot ρ⁻¹ ^ 2 * C := by
    grw [← near x]
    refine norm_prod_le_iff.2 ⟨ArchOf.norm_le_iff.2 fun v => ?_, by rw [Prod.snd_mul, level, mul_zero, norm_zero]; positivity⟩
    grw [Prod.fst_mul, ArchOf.mul_apply, norm_mul, Adele.norm_apply_le (x - _), ← Leg.real_inv, Leg.val_real, Complex.norm_of_nonneg (by positivity)]
  have main := legCls_real ρ
  generalize Leg.real ρ = r at *
  obtain ⟨δ, d, h⟩ := exists_pos_add_of_lt' h
  obtain ⟨Z, -, z⟩ := exists_ex_le Y.toRules f (g * dil r * fricke) (half_pos d)
  obtain ⟨M, big⟩ := ((Z.finite_toSet.preimage (f := fun j => intEmb (-j))
    ((datum.emb.injective.comp NumberField.RingOfIntegers.coe_injective).comp neg_injective).injOn).image fun j => ‖toAdele j‖).bddAbove
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (‖r⁻¹.val‖ * (C + M))] with t n
  specialize small (r.val * t)
  specialize near (r.val * t)
  generalize j (r.val * t) = j at small near
  have n : intEmb (-j) ∉ Z := fun k => n.not_ge (by grw [← big ⟨j, k, rfl⟩, ← near, ← norm_add_le, ← norm_mul_le]; simp [← mul_assoc])
  have z := (z _ n).trans (add_le_add_left (limitEx_le _ (m.problem ⟨g * dil r * fricke, r, 1, 0⟩)) _)
  have u := (Near.upper (B := m.g * (g * dil r * fricke)) (s := m.leg 0 * r) (w := m.leg 1 * 1) (α := 0) (by simpa only [Leg.coe_mul] using! f.ordered) (-j)).symm
  have v := Y.ex_near (u.trans ((Near.of_move (m.g * g * slide (r⁻¹.val * (r.val * t - j)) * (m.g * g)⁻¹)).mono (h' := size (m.g * g) ^ 2 * (‖toAdele auxMu‖ * (fldRoot ρ⁻¹ ^ 2 * C)))
    (by grw [move_conj_le, move_slide_le, small])))
  have e : m.g * g * slide (r⁻¹.val * (r.val * t - j)) * (m.g * g)⁻¹ * (m.g * (g * dil r * fricke) * upper (toAdele (-j))) = m.g * (g * slide t * dil r * fricke) := by
    suffices slide (r⁻¹.val * (r.val * t - j)) * dil r * (fricke * upper (-toAdele j)) = slide t * dil r * fricke by simpa [mul_assoc]
    rw [fricke_mul_upper, neg_neg, slide_mul_dil, slide_mul_dil, ← mul_assoc, mul_assoc (dil r), ← slide_add, ← mul_assoc r.val, r.val_mul_inv, one_mul, sub_add_cancel]
  rw [Problem.translate_mk, e] at v
  have := excess_le Y (m := m) (g := g * slide t) main
  simp only [Member.problem, direction, zero_add, Problem.sheet_mk, Problem.on_zero] at this v z h
  linarith [(abs_le.1 v).1]

end RankTwoForms.Integers.Dense
