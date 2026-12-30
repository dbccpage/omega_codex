import Gln.GaussianModel.RankTwo.Congruence.Rows.Block.RandomPoints.ClassLaw
import Gln.GaussianModel.RankTwo.Congruence.Rows.Block.RandomPoints.Fatou
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Sequences
import Gln.GaussianModel.RankTwo.Points.RandomPoints.SmallNumbers.Main
import Gln.GaussianModel.RankTwo.Points.Blocks.NearLegValues
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.VaryingPlaces

noncomputable section
namespace RankTwoForms.Congruence.Rows
open GaussianFoundations Maass Lattices Planes Points Filter Topology MeasureTheory
open scoped MatrixGroups
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {p : RayPrime} {h θ ε : ℝ}

namespace Passage

theorem isUnit_iff {d : FldInt} : IsUnit (p.residuePow p d) ↔ p.residue d ≠ 0 := by
  obtain ⟨n, e⟩ := ZMod.intCast_surjective (p.residuePow p d)
  rw [← cast_residuePow p.2.pos, ← e, map_intCast, ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow, IsCoprime.pow_left_iff p.2.pos,
    ← ZMod.coe_int_isUnit_iff_isCoprime, isUnit_iff_ne_zero]

theorem cast_secondSlope (γ) : ((secondSlope (p.residuePow p) γ).val : ZMod p.1) = secondSlope p.residue γ := by
  by_cases d : p.residue (γ 1 1) = 0
  · simp [secondSlope, d, Ring.inverse_non_unit _ (isUnit_iff.not_left.2 d)]
  have := congrArg (ZMod.castHom (dvd_pow_self _ p.2.ne_zero) (ZMod p.1)) (Ring.inverse_mul_cancel_right _ (p.residuePow p (γ 0 1)) (isUnit_iff.2 d))
  rw [map_mul, cast_residuePow p.2.pos, cast_residuePow p.2.pos, ← eq_mul_inv_iff_mul_eq₀ d, ZMod.castHom_apply] at this
  simpa [secondSlope] using this

theorem exists_cross {g : G} (n : misses p (classOf p g) = 0) : ((classOf p g).2.1 : ZMod p.1) ≠ (classOf p g).2.2 ∧
    ∃ δ ∈ keeps (p.asIdeal ^ p.1), g = crossBasis p (classOf p g).1 (classOf p g).2.1 (classOf p g).2.2 * ofInt δ := by
  simp only [misses, ite_eq_right_iff, one_ne_zero, imp_false, classOf, basisClass, cast_secondSlope, ZMod.natCast_zmod_val] at n
  obtain ⟨-, d, c⟩ : p.residue (coord (g * (toLine p)⁻¹)).det ≠ 0 ∧ p.residue (coord (g * (toLine p)⁻¹) 1 1) ≠ 0 ∧ p.residue (coord (g * (toLine p)⁻¹) 1 0) ≠ 0 := by
    simpa [firstSlope] using n
  simpa only [basis_mul_coord, inv_mul_cancel_right, classOf_eq, basisClass] using
    exists_crossBasis (p := p) (γ := coord (g * (toLine p)⁻¹)) (y := (classOf p g).2.1) (x := (classOf p g).2.2) p.2.pos le_rfl (by
      simp only [classOf, basisClass, ZMod.natCast_zmod_val, firstSlope, secondSlope, Ring.inverse_eq_inv, ← IntMat.det_eq, map_sub, map_mul]; field)
      (by simp only [classOf, basisClass, ZMod.natCast_zmod_val, secondSlope, Ring.inverse_mul_cancel_right _ _ (isUnit_iff.2 d)]) (g * (toLine p)⁻¹ : G)

variable (W) in
theorem congruent_class (m : Member) (θ) (k : 0 < h) : ∀ᶠ p : RayPrime in cofinite, ∀ g, ∀ γ ∈ keeps (p.asIdeal ^ p.1),
    Congruent W (power W p θ) h (m.problem ⟨g, p.leg, 1, 0⟩) (m.problem ⟨g * ofInt γ, p.leg, 1, 0⟩) := by
  filter_upwards [(tendsto_atTop.2 eventually_prime_ge).eventually (eventually_congruent W θ (m.scale 0) k (m.leg 1)), eventually_far_le m] with p c l g γ e
  simpa [Member.problem, mul_assoc] using c p (m.leg 0 * p.leg) (by simpa) (by simp) γ e (m.g * g)

variable (W) in
theorem congruent_cross (m : Member) (θ) (k : 0 < h) : ∀ᶠ p : RayPrime in cofinite, ∀ g, misses p (classOf p g) = 0 →
    Congruent W (power W p θ) h (m.problem ⟨g, p.leg, 1, 0⟩) (m.problem (far p (cross p g))) := by
  filter_upwards [congruent_class W m θ (half_pos k), eventually_crossBasis W m θ (half_pos k)] with p c l g n
  obtain ⟨n, δ, d, e⟩ := exists_cross n
  have c := (c (crossBasis p (classOf p g).1 (classOf p g).2.1 (classOf p g).2.2) δ d).symm
  rw [← e] at c
  exact (c.trans (l _ _ _ n)).mono (add_halves h).le

theorem eventually_le_line {E : G → ℝ} {C : ℝ} (c : 0 < C) (m : Measurable E) (b : ∀ g, |E g| ≤ C)
    (k : ∀ g, ∀ γ ∈ keeps (p.asIdeal ^ p.1), E (g * ofInt γ) ≤ E g + h) : ∀ᶠ R in atTop, ∫ g, E g ∂marked R ≤ lineLaw p E + 2 * h + 3 * C / p := by
  let f (g : G) := C⁻¹ * E (basis g * ofInt (coord g : _ ⧸ keeps (p.asIdeal ^ p.1)).out)
  have i : IsClassFn (p.asIdeal ^ p.1) f := ⟨(m.comp ((measurable_basis.comp QuotientGroup.measurable_coe).mul
      (measurable_coord fun γ => ofInt (γ : _ ⧸ keeps _).out))).const_mul _,
    fun _ => by rw [abs_mul, abs_inv, abs_of_pos c, inv_mul_le_one₀ c]; exact b _, fun g γ e => by simp [f, e]⟩
  have l g : E g ≤ C * f g + h ∧ C * f g ≤ E g + h := by
    obtain ⟨γ, e⟩ := QuotientGroup.mk_out_eq_mul (keeps (p.asIdeal ^ p.1)) (coord g)
    simpa [f, e, ← mul_assoc, c.ne'] using And.intro (k (g * ofInt γ) _ γ⁻¹.2) (k g _ γ.2)
  have : Bdd f := ⟨1, i.abs_le⟩
  have a R := integrable_marked R f i.measurable
  have b : Bdd E := ⟨C, b⟩
  filter_upwards [eventually_classFn i p.2.pos le_rfl, eventually_gt_atTop 0] with R n r
  have := isProbability_box (c := 0) r one_pos
  have x := integral_mono (integrable_marked R E) (((a R).const_mul C).add (integrable_const h)) fun g => (l g).1
  have y := (lineLaw p).mono fun g => (l g).2
  simp [integral_add ((a R).const_mul C), integral_const_mul] at x y
  linear_combination x + y + C * le_of_abs_le n

theorem near_crossing_mod {Λ} {y x : ℕ} (n : (y : ZMod p.1) ≠ x) {m : Member} (l : m.scale 1 ≤ m.scale 0 * p) :
    Near 0 (m.problem (far p (crossing p Λ (y % p) x))) (m.problem (far p (crossing p Λ y x))) :=
  (Near.trans (by simpa only [crossPoint, ZMod.natCast_mod] using (near_crossPoint (Λ := Λ) (y := y % p) (x := x) (by simpa) l).symm)
    (near_crossPoint n l)).mono (add_zero 0).le

theorem continuous_member_leg (Y : Rules W) (p : RayPrime) (m) : Continuous fun g => Y.member ⟨g, p.leg, 1, 0⟩ m :=
  Blocks.continuous_val Y (i := .zero) (s := m.leg 0 * p.leg) (w := m.leg 1 * 1) 0 (continuous_const_mul m.g)

theorem measurable_of_class {X : G → ℕ × ℕ → L.Sub Unit} (c : ∀ a, Continuous (X · a)) : StronglyMeasurable fun z : Lattices.Lat × _ => X (basis z.1) z.2 :=
  (continuous_prod_of_discrete_right (f := X.uncurry).2 c).comp_stronglyMeasurable (measurable_basis.prodMap measurable_id).stronglyMeasurable

theorem measurable_crossing (Y : Rules W) (p : RayPrime) (m) :
    StronglyMeasurable fun z : Lattices.Lat × ℕ × ℕ => Y.member (far p (crossing p z.1 z.2.1 z.2.2)) m :=
  measurable_of_class (X := fun B a => Y.member (far p (B * ofInt (.upper a.1 * .fricke), intEmb p.gen / (intEmb auxMu * (a.1 - a.2)))) m) fun a => by
    simp only [Rules.member, Member.problem, Points.far, mul_assoc]
    exact Blocks.continuous_val Y (i := ⟨-p.cls⟩) _ ((continuous_mul_const _).const_mul m.g)

variable [Sheaves L] [Places L] (Y : Rules W) (m : Member)

theorem passError_mem (θ p v g) : passError Y m θ p v g ∈ Set.Icc 0 1 := ⟨testAt_dist_nonneg .., (testAt_dist_le ..).trans (Y.dist_le_one ..)⟩

@[fun_prop] theorem bdd_passError {α : Type*} (p : α → RayPrime) (v : α → L.Place) (g : α → G) : Bdd fun a => passError Y m θ (p a) (v a) (g a) :=
  .of_mem fun _ => passError_mem ..

theorem measurable_passError (θ p) : Measurable fun z : L.Place × G => passError Y m θ p z.1 z.2 :=
  measurable_testAt_dist_prime (power W · 1) (p := fun _ => p) (v := Prod.fst) (θ := fun _ => θ)
    ((continuous_member_leg Y p m).stronglyMeasurable.comp_measurable measurable_snd)
    ((measurable_crossing Y p m).comp_measurable ((measurable_classOf p).comp measurable_snd))

theorem integral_passError_le {t : ℝ} (o : 0 < t) (l : θ ≤ t) (k : 0 < h) : ∀ᶠ p : RayPrime in cofinite, ∀ g,
    ∫ v, passError Y m θ p v g ∂places W p ≤ misses p (classOf p g) + h⁻¹ * localEx Y p t (m.problem ⟨g, p.leg, 1, 0⟩) + 2 * h := by
  filter_upwards [congruent_cross W m t (div_pos (pow_pos k 2) Y.C_pos)] with p c g
  have z := localEx_nonneg Y (p := p) (θ := t) (P := m.problem ⟨g, p.leg, 1, 0⟩)
  obtain e | e : misses p (classOf p g) = 1 ∨ misses p (classOf p g) = 0 := ite_eq_or_eq ..
  · refine (le_of_abs_le (abs_mean_le (R := 1) _ (.of_forall fun v => ?_))).trans (by rw [e, add_assoc, le_add_iff_nonneg_right]; positivity)
    exact (abs_of_nonneg (passError_mem ..).1).trans_le (passError_mem ..).2
  refine ((placeLaw_power W p one_pos).integral_dist_le o _ _ l).trans ?_
  have d := distAt_le_localEx Y o (c g e)
  rw [mul_div_cancel₀ _ Y.C_pos.ne'] at d
  simp only [smul_power, mul_one, e, Rules.member]; field_simp
  nlinarith [sq_nonneg (distAt (power W p t) (Y.val (m.problem ⟨g, p.leg, 1, 0⟩)) (Y.val (m.problem (far p (cross p g)))) - h)]

theorem slight_passError (Y : Coordinate W) (m θ) : Slight W (passError Y.toRules m θ) := by
  refine ⟨measurable_passError _ m θ, fun _ => bdd_passError .., fun _ _ _ => (passError_mem ..).1, fun ε e => ?_⟩
  obtain ⟨h, k, rfl⟩ : ∃ h > 0, ε = 25 * h := ⟨ε / 25, by positivity, by ring⟩
  have c := Y.C_pos
  obtain ⟨t, small, o, l⟩ := ((eventually_localEx (nonempty_smallNumbers W).some (scattered Y) m (pow_pos k 2)).and
    ((eventually_gt_atTop 0).and (eventually_ge_atTop θ))).exists
  let E (p : RayPrime) (g : G) := localEx Y.toRules p t (m.problem ⟨g, p.leg, 1, 0⟩)
  refine ⟨fun p => h⁻¹ * lineLaw p (E p) + 6 * h, small.mono fun P s => ?_, ?_⟩
  · grw [dyadicLaw_le_add (g := fun p => h⁻¹ * lineLaw p (E p)) (c := 6 * h) (by positivity) fun _ _ => le_rfl, Weight.const_mul, s]
    exact le_of_eq (by field)
  filter_upwards [integral_passError_le Y.toRules m o l k, congruent_class W m t (div_pos (pow_pos k 2) c), eventually_div_prime 4 k,
    eventually_div_prime (3 * (2 * Y.C)) (pow_pos k 2)] with p a b x y
  have n : Measurable (E p) := ((continuous_localEx _ (s := m.leg 0 * p.leg) (w := m.leg 1 * 1) o 0).comp (continuous_const_mul m.g)).measurable
  have : Bdd (E p) := bdd_localEx ..
  filter_upwards [eventually_le_line (mul_pos two_pos c) n (fun _ => (abs_of_nonneg (localEx_nonneg _)).trans_le (localEx_le _))
    fun g γ e => localEx_le_add _ o (b g γ e), eventually_misses p, eventually_gt_atTop 0] with R u v r
  have := isProbability_box (c := 0) r one_pos
  have i := (bdd_passError ..).integrable (μ := (places W p).prod (marked R)) (measurable_passError Y.toRules m θ p).aestronglyMeasurable
  rw [integral_prod_symm _ i]
  refine (integral_mono i.integral_prod_right (integrable_marked R fun g => misses p (classOf p g) + h⁻¹ * E p g + 2 * h) a).trans ?_
  rw [integral_add, integral_add, integral_const_mul]
  · grw [u, v, x, y]; simp; exact le_of_eq (by field)
  all_goals exact integrable_marked R _

end Passage
open Passage

theorem typical_passes [Sheaves L] [Places L] (Y : Coordinate W) : ∀ᶠ F in typicalFar W, ∃ 𝒰, Passes Y.toRules F 𝒰 := by
  obtain ⟨D, d⟩ := exists_dense_members
  have s (n : ℕ) : Slight W (∑ k ∈ .range n, passError Y.toRules (D k) n) := Finset.sum_induction _ _ (fun _ _ => .add) .zero fun _ _ => slight_passError ..
  filter_upwards [eventually_countable_forall.2 fun n => (s n).typical (Nat.one_div_pos_of_nat (n := n))] with F h
  obtain ⟨n, t, h⟩ := exists_slow h
  have : Nonempty {𝒰 : Ultrafilter ℝ // (𝒰 : Filter ℝ) ≤ atTop} := ⟨_, Ultrafilter.of_le _⟩
  obtain ⟨𝒰, h⟩ := (h.mono fun i h => Subtype.exists'.1 (bex_def.2 (h _ le_rfl))).choice
  refine ⟨(𝒰 ·), fun i => (𝒰 i).2, fun m θ => tendsto_order.2 ⟨fun a l => .of_forall fun i =>
    l.trans_le ((mean _).nonneg (fun _ => (passError_mem ..).1) (bdd_passError ..)), fun ε e => ?_⟩⟩
  have c := Y.C_pos
  obtain ⟨k, near⟩ := d.mem_nhds (eventually_near_member m (h := (ε / 4) ^ 2 / Y.C) (by positivity))
  have near P : dist (Y.member P m) (Y.member P (D k)) ≤ ε / 4 := le_of_sq_le_sq ((Y.dist_near (near P)).trans_eq (by field)) (by positivity)
  filter_upwards [h, t.eventually_gt_atTop k, (tendsto_natCast_atTop_iff.2 t).eventually_ge_atTop θ,
    t.eventually (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (half_pos e))] with i h l a b
  have := ((s (n i)).bdd (F.p i)).comp (F.v i, ·)
  refine ((mean _).mono (g := fun g => (∑ k ∈ .range (n i), passError Y.toRules (D k) (n i)) (F.p i) (F.v i) g + ε / 2) (fun g => ?_) (bdd_passError ..)
    (this.add (.const _))).trans_lt (by rw [Weight.map_add, Weight.const, Weight.IsMean.mass_eq]; linarith)
  simp only [Finset.sum_apply]
  grw [← Finset.single_le_sum (fun _ _ => (passError_mem ..).1) (Finset.mem_range.2 l)]
  refine (testAt_dist_le_add _ _ _ _ _ _ _).trans (add_le_add (testAt_dist_mono _ _ _ _ a) ?_)
  linarith [near ⟨g, (F.p i).leg, 1, 0⟩, near (far (F.p i) (cross (F.p i) g))]

end RankTwoForms.Congruence.Rows
