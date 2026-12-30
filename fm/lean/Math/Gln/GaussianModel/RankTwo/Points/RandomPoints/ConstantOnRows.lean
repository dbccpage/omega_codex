import Gln.GaussianModel.RankTwo.Points.RandomPoints.Rounding
import Gln.GaussianModel.RankTwo.Points.RandomPoints.SmallNumbers.Main
import Gln.GaussianModel.RankTwo.Points.Blocks.TypicalPlace

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology MeasureTheory ValuedField Real
open Blocks (MeanLE)
open scoped Nat
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {p : RayPrime} {m : Member} {θ Θ δ c : ℝ}

theorem congruent_row (lt : m.scale 0 < m.scale 1) (l : m.scale 1 ≤ m.scale 0 * p) (o : 0 < θ) {y x x' : ℕ} (n : (y : ZMod p.1) ≠ x) (n' : (y : ZMod p.1) ≠ x') (Λ) :
    Congruent W (power W p θ) (2 * (θ / m.scale 1)) (m.problem ⟨crossBasis p Λ y x, p.leg, 1, 0⟩) (m.problem (far p (crossing p Λ y x'))) := by
  have := mul_inv_cancel₀ (mul_ne_zero p.residue_mu (sub_ne_zero.2 n)); have := mul_inv_cancel₀ (mul_ne_zero p.residue_mu (sub_ne_zero.2 n')); have b := m.pos 1
  obtain ⟨γ, e, c, -⟩ := exists_conj (p := p)
    (δ := (.upper x * .slide (p.residue auxMu * (y - x))⁻¹.val)⁻¹ * (.upper x' * .slide (p.residue auxMu * (y - x'))⁻¹.val)) (by simp [IntMat.mul_mem_even]; grind)
  have low : 1 + (⌊((m.leg 0 * p.leg : Leg) : ℝ) / m.leg 1⌋₊ !).factorization p ≤ 1 := by
    rw [coe_far, m.coe_leg, Nat.factorization_factorial_eq_zero_of_lt ((Nat.floor_lt' p.2.ne_zero).2 ((div_lt_iff₀' b).2 (mul_lt_mul_of_pos_right lt (prime_pos p))))]
  have one := congruent_keeps W (γ := γ) (by simpa) (l.trans (coe_far m p).ge) (div_pos o b).le low (m.g * crossBasis p Λ y x)
  rw [show _ * ofInt γ = m.g * crossPoint p Λ y x' * toLine p by simp only [mul_assoc, ← e, crossBasis, crossPoint, map_mul _ _⁻¹, map_inv, mul_inv_cancel_left]] at one
  refine .congr ?_ .refl (near_crossPoint n' l).symm
  simpa [Member.problem, b.ne', two_mul, mul_assoc m.g] using one.trans (congruent_toLine W (l.trans (coe_far m p).ge) (div_pos o b).le (low.trans p.2.pos) _)

abbrev pairLaw (p : RayPrime) : Weight (Lattices.Lat × ℕ × ℕ × ℕ) := (Weight.ofMeasure volume).prod ((slopes p).prod ((slopes p).prod (slopes p)))

theorem pairLaw_distAt_le (Y : Rules W) (lt : m.scale 0 < m.scale 1) (l : m.scale 1 ≤ m.scale 0 * p) (o : 0 < Θ) (deep : Θ ≤ θ) (d : 0 < δ) :
    (pairLaw p fun a => distAt (power W p Θ) (Y.member (far p (crossing p a.1 a.2.1 a.2.2.1)) m) (Y.member (far p (crossing p a.1 a.2.1 a.2.2.2)) m)) ≤
      ((crossLaw p fun B => localEx Y p θ (m.problem ⟨B, p.leg, 1, 0⟩)) + 6 * Y.C * (θ / m.scale 1)) / δ + δ + 2 / p := by
  have v := (modulus_power (W := W) (p := p) o).toPosDiv; have O := o.trans_le deep; have := Y.C_pos; have := m.pos 1
  have one P Q : distAt (power W p Θ) (Y.val P) (Y.val Q) ≤ 1 := (distAt_le_dist (h := v) ..).trans (Y.dist_le_one ..)
  have rare (y : ZMod p.1) : (slopes p).prob {x | y = x} = (p : ℝ)⁻¹ := by
    simpa [Weight.uniform_apply, Weight.ite_const (slopes _)] using slopes_residue fun x => if y = x then 1 else 0
  refine (Weight.le_add_prob _ (g := fun a => (localEx Y p θ (m.problem ⟨crossBasis p a.1 a.2.1 a.2.2.1, p.leg, 1, 0⟩) + 6 * Y.C * (θ / m.scale 1)) / δ + δ) (c := 1)
    ({a : _ × ℕ × ℕ × ℕ | (a.2.1 : ZMod p.1) = a.2.2.1} ∪ {a | (a.2.1 : ZMod p.1) = a.2.2.2}) (fun a n => ?_)
    (fun _ _ => le_add_of_nonneg_of_le (by grw [← localEx_nonneg]; positivity) (one ..)) (.of_mem fun _ => ⟨distAt_nonneg (h := v) .., one ..⟩)).trans
    (add_le_add (by simp [crossLaw]) ?_)
  · obtain ⟨n, n'⟩ := not_or.1 n
    refine (distAt_smul_mono _ _ ((W.wide _).div_nonneg _) (mul_pos o (log_prime_pos p)) (by gcongr)).trans (le_of_sq_le ((distAt_le_localEx Y O
      ((congruent_row lt l O n n a.1).symm.trans (congruent_row lt l O n n' a.1))).trans ?_) d)
    grw [localEx_le_add Y O (congruent_row lt l O n n a.1)]; apply le_of_eq; ring
  grw [Weight.prob_union_le, add_mul, ← Weight.ite_const, ← Weight.ite_const]
  have (q : Prop) [Decidable q] : (slopes p).prob {_x | q} = if q then 1 else 0 := by split <;> simp [*]
  simp only [Weight.prod_apply]
  simp [this, Weight.ite_const, rare, div_eq_mul_inv, two_mul]

variable [Sheaves L] [Places L]

def Far.rowGap (F : Far W) (Y : Rules W) (Θ : ℝ) (m : Member) : ℝ :=
  F.lattice fun Λ => F.slope fun y => F.slope fun x => F.slope fun x' => distMod Θ (F.value Y (F.point Λ y x) m) (F.value Y (F.point Λ y x') m)

theorem Far.rowGap_eq (F : Far W) (Y : Rules W) : F.rowGap Y Θ m = F.lattice.prod (F.slope.prod (F.slope.prod F.slope)) fun a =>
    distMod Θ (F.value Y (F.point a.1 a.2.1 a.2.2.1) m) (F.value Y (F.point a.1 a.2.1 a.2.2.2) m) := rfl

theorem Far.bdd_distMod (F : Far W) (o : 0 < Θ) {α : Type} {A B : α → F.K.Sub Unit} : Bdd fun a => distMod Θ (A a) (B a) :=
  .of_le (fun _ => distMod_nonneg _ _) fun _ => distMod_le_dist _ _

theorem meanLE_rowGap (Y : Rules W) (lt : m.scale 0 < m.scale 1) (o : 0 < Θ) (deep : Θ ≤ θ) (d : 0 < δ)
    (h : ∀ᶠ P in atTop, (dyadicLaw P fun p => lineLaw p fun B => localEx Y p θ (m.problem ⟨B, p.leg, 1, 0⟩)) ≤ c) :
    MeanLE (Far.rowGap · Y Θ m) (6 * classDeg * (c / δ + 4 * (6 * Y.C * (θ / m.scale 1) / δ + 3 * δ))) := by
  let g (p : RayPrime) (v) (a : _ × ℕ × ℕ × ℕ) := gapAt Y m Θ p v (crossing p a.1 a.2.1 a.2.2.1) (crossing p a.1 a.2.1 a.2.2.2)
  have j p : Measurable fun x : _ × _ => g p x.1 x.2 := by
    have count {f : L.Place → Lattices.Lat × ℕ × ℕ × ℕ → ℝ} (h : ∀ a, Measurable fun x : _ × _ => f x.1 (x.2, a)) : Measurable fun x : _ × _ => f x.1 x.2 :=
      (measurable_from_prod_countable_left (f := fun x : (_ × _) × _ => f x.1.1 (x.1.2, x.2)) h).comp MeasurableEquiv.prodAssoc.symm.measurable
    refine count fun a => ?_
    have k : Measurable fun x : L.Place × _ => rowBasis x.2 a.1 := by unfold rowBasis; fun_prop
    simpa only [g, crossing] using measurable_gapAt_mk (Y := Y) measurable_fst k k m Θ p
      (intEmb p.gen / (intEmb auxMu * (a.1 - a.2.1))) (intEmb p.gen / (intEmb auxMu * (a.1 - a.2.2)))
  have err : IsError fun p v => pairLaw p (g p v) := ⟨fun _ _ => (Weight.mem_Icc _ fun _ => gapAt_mem Y).1, .of_mem fun _ => Weight.mem_Icc _ fun _ => gapAt_mem Y,
    fun p => Weight.IsIntegral.measurable _ (j p) (.of_mem fun _ => gapAt_mem Y)⟩
  refine fun ε e => ⟨_, measurable_from_prod_countable_right (f := fun x => pairLaw x.1 (g x.1 x.2)) err.measurable, err.bdd, fun _ => err.nonneg ..,
    (err.integral_le (f := fun _ p v => pairLaw p (g p v)) ?_).mono fun _ l => le_add_of_le_of_nonneg l e.le, fun F => ?_⟩
  · filter_upwards [h, eventually_dyadic ((randomBasis_cross.localEx_le (Y := Y) m (o.trans_le deep) (pow_pos d 2)).and
      ((eventually_div_prime 2 d).and ((tendsto_prime.const_mul_atTop (m.pos 0)).eventually_ge_atTop (m.scale 1))))] with P h k
    have := Y.C_pos; have := m.pos 1; have := o.trans_le deep
    grw [← h, ← Weight.div_const, dyadicMean_eq]
    refine dyadicLaw_le_add (by positivity) fun p mem => ?_
    rw [Weight.IsIntegral.integral _ (f := g p) _ (j p) (.of_mem fun _ => gapAt_mem Y)]
    simp only [g, gapAt, (placeLaw_power W _ one_pos).integral_dist o, smul_power, mul_one]
    grw [pairLaw_distAt_le Y lt (k p mem).2.2 o deep d, (k p mem).1, (k p mem).2.1]; apply le_of_eq; field_simp; ring
  have s := Weight.isLimit_ultralimit F.𝒰 fun i => slopes (F.p i)
  have t (z z' : F.Pt) : Tendsto (fun i => gapAt Y m Θ (F.p i) (F.v i) (z i) (z' i)) F.𝒰 (𝓝 (distMod Θ (F.value Y z m) (F.value Y z' m))) := by
    unfold gapAt Far.value Far.member; exact F.limit.tendsto_distMod _ _ o
  exact (ultrafilterLimitMean_eq (((Weight.isLimit_ultralimit F.𝒰 fun _ => .ofMeasure (volume : Measure Lattices.Lat)).map₂ (s.map₂ (s.map₂ s fun _ => Prod.mk) fun _ => Prod.mk)
    fun _ => Prod.mk).tendsto (f := fun i => g (F.p i) (F.v i)) (fun a => t (F.point (a · |>.1) (a · |>.2.1) (a · |>.2.2.1)) (F.point (a · |>.1) (a · |>.2.1) (a · |>.2.2.2)))
      (F.bdd_distMod o))).ge

theorem Far.equicontinuous_rowGap (F : Far W) (Y : Rules W) (o : 0 < Θ) : Equicontinuous fun u m => F.rowGap Y Θ (m * u) :=
  fun m => Metric.equicontinuousAt_iff_right.2 fun ε e => (eventually_near_member m (div_pos (pow_pos (div_pos e three_pos) 2) Y.C_pos)).mono fun m' n u => by
    have k z : distMod Θ (F.value Y z (m * u)) (F.value Y z (m' * u)) ≤ ε / 3 := (distMod_le_dist _ _).trans <| F.dist_member_le Y (by positivity) <|
      .of_forall fun i => by simpa [Member.problem, mul_assoc] using n (u.problem (far (F.p i) (z i)))
    rw [F.rowGap_eq, F.rowGap_eq]
    refine (Weight.abs_sub_le_const _ (c := 2 * (ε / 3)) fun a => ?_).trans_lt (by linarith)
    generalize F.point _ _ a.2.2.1 = z, F.point _ _ a.2.2.2 = z'
    have t (A B C D : F.K.Sub Unit) : distMod Θ A B ≤ distMod Θ C D + distMod Θ A C + distMod Θ B D := by
      linarith [distMod_triangle A C B o, distMod_triangle C D B o, distMod_comm (θ := Θ) B D]
    exact abs_sub_le_iff.2 ⟨by grw [t _ _ (F.value Y z (m' * u)) (F.value Y z' (m' * u)), k, k]; linarith,
      by simp only [distMod_comm (F.value Y _ (m * u))] at k; grw [t (F.value Y z (m' * u)) _ (F.value Y z (m * u)) (F.value Y z' (m * u)), k, k]; linarith⟩

def Far.HasVanishingRowGap (F : Far W) (Y : Rules W) : Prop := ∀ m, ∀ Θ > 0, Tendsto (fun r => F.rowGap Y Θ (m * .of 1 r)) atTop (𝓝 0)

abbrev rowExp : ℕ := 4 * datum.d + 13

variable (Y : Coordinate W)

theorem typical_rowGap (m : Member) (o : 0 < Θ) : ∀ᶠ F in typicalFar W, Tendsto (fun n : ℕ => F.rowGap Y.toRules Θ (m * .of 1 (n ^ rowExp))) atTop (𝓝 0) := by
  obtain ⟨C, -, h⟩ := dyadic_localEx (nonempty_smallNumbers W).some (scattered Y)
  have a := m.pos 0; have b := m.pos 1; have := m.skew_nonneg; have := one_half_pos.trans_le (Problem.half_le_log_size m.g)
  let c := m.scale 0 * (log (size m.g) + m.skew + rowExp)
  have t (k) (n : k ≠ 0) := (tendsto_pow_atTop (α := ℝ) n).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, k⟩ := eventually_atTop.1 <|
    show ∀ᶠ n : ℕ in atTop, MeanLE (Far.rowGap · Y.toRules Θ (m * .of 1 (n ^ rowExp))) (6 * classDeg * (C + 4 * (6 * Y.C * c / m.scale 1 + 3)) * (1 / n ^ 2)) by
    filter_upwards [eventually_gt_atTop 0, ((t rowExp (by simp)).const_mul_atTop b).eventually_gt_atTop (m.scale 0),
      ((t (4 * datum.d + 9) (by simp)).const_mul_atTop (r := c) (by positivity)).eventually_ge_atTop Θ] with n p lt deep
    have r : (0 : ℝ) < n ^ rowExp := by positivity
    refine (meanLE_rowGap _ (δ := 1 / n ^ 2) (by simpa [r] using lt) o deep (by positivity) (h (m * .of 1 (n ^ rowExp)) (n ^ 4) _ (by positivity) ?_)).mono (fun _ => le_rfl)
      (le_of_eq (by simp [r]; field_simp; ring))
    have s : (m * .of 1 (n ^ rowExp)).skew ≤ m.skew + rowExp * n := by
      simp only [Member.skew, Member.mul_scale, Member.of_zero one_pos, Member.of_one r, mul_one]
      grw [← div_div, log_div (by positivity) r.ne', abs_sub, log_pow, abs_of_nonneg (a := _ * log n) (by positivity), log_le_self n.cast_nonneg]
    have : log (size m.g) + (m.skew + rowExp * n) ≤ (log (size m.g) + m.skew + rowExp) * n := by nlinarith [(Nat.one_le_cast (α := ℝ)).2 p]
    simp only [Member.mul_scale, Member.mul_g, Member.of_g, Member.of_zero one_pos, mul_one]
    grw [s, this]; apply le_of_eq; simp [c]; ring
  exact (MeanLE.summable (fun n => k (n + N) le_add_self) (((summable_nat_add_iff N).2 (summable_one_div_nat_pow.2 one_lt_two)).mul_left _)
    fun _ F => (F.rowGap_eq _).ge.trans' (Weight.nonneg _ (fun _ => distMod_nonneg _ _) (F.bdd_distMod o))).mono fun _ s =>
      (tendsto_add_atTop_iff_nat N).1 s.tendsto_atTop_zero

theorem typical_rowGap_tendsto_zero : ∀ᶠ F in typicalFar W, F.HasVanishingRowGap Y.toRules := by
  obtain ⟨D, d⟩ := exists_dense_members
  filter_upwards [eventually_countable_forall.2 fun a : ℕ × ℕ => typical_rowGap Y (D a.1) a.2.cast_add_one_pos] with F h m Θ o
  have O := Nat.cast_add_one_pos (α := ℝ) ⌊Θ⌋₊
  refine squeeze_zero (g := fun r => F.rowGap Y.toRules (⌊Θ⌋₊ + 1) (m * .of 1 r))
    (fun _ => (F.rowGap_eq _).ge.trans' (Weight.nonneg _ (fun _ => distMod_nonneg _ _) (F.bdd_distMod o))) (fun _ => ?_) ?_
  · simp only [F.rowGap_eq]; exact Weight.mono _ (fun _ => distMod_mono _ _ (Nat.lt_floor_add_one Θ).le) (F.bdd_distMod o) (F.bdd_distMod O)
  have e := F.equicontinuous_rowGap Y.toRules O
  have all : Tendsto (fun n : ℕ => F.rowGap Y.toRules (⌊Θ⌋₊ + 1) (m * .of 1 (n ^ rowExp))) atTop (𝓝 0) :=
    d.induction_on m ((e.comp fun n : ℕ => .of 1 (n ^ rowExp)).isClosed_setOfPred_tendsto continuous_const) fun j => h (j, ⌊Θ⌋₊)
  have root := tendsto_rpow_atTop (y := (rowExp : ℝ)⁻¹) (by positivity)
  suffices Tendsto (fun ρ : ℝ => F.rowGap Y.toRules (⌊Θ⌋₊ + 1) (m * .of 1 (ρ ^ rowExp))) atTop (𝓝 0) from
    (this.comp root).congr' ((eventually_ge_atTop 0).mono fun r p => by rw [Function.comp, rpow_inv_natCast_pow p (by simp)])
  have near : Tendsto (fun ρ : ℝ => m * .of 1 (ρ ^ rowExp) * (Member.of 1 (⌊ρ⌋₊ ^ rowExp))⁻¹) atTop (𝓝 m) := by
    rw [nhds_induced, tendsto_comap_iff]
    refine .prodMk_nhds (by simp) (tendsto_pi_nhds.2 (Fin.forall_fin_two.2 ⟨by simp, ?_⟩))
    have t := (((tendsto_nat_floor_div_atTop (R := ℝ)).pow rowExp).inv₀ (by simp)).log (by simp)
    refine Tendsto.congr' ((eventually_ge_atTop 1).mono fun ρ p => ?_) (by
      simpa only [one_pow, inv_one, log_one, Prod.mk_zero_zero, Leg.exp_zero, mul_one] using
        ((Leg.continuous_exp.tendsto _).comp (t.prodMk_nhds (tendsto_const_nhds (x := 0)))).const_mul (m.leg 1))
    have := Nat.floor_pos.2 p
    change _ * Leg.real _ = _ * Leg.real _ * (Leg.real _)⁻¹
    rw [mul_assoc, ← Leg.real_inv, ← Leg.real_mul (by positivity) (by positivity), div_pow, inv_div, div_eq_mul_inv]
  refine (all.comp tendsto_nat_floor_atTop).congr_dist (Metric.tendsto_nhds.2 fun ε p => ?_)
  exact (near.eventually (Metric.equicontinuousAt_iff_right.1 (e m) ε p)).mono fun ρ k => by
    have := k (.of 1 (⌊ρ⌋₊ ^ rowExp)); rw [show ∀ a b : Member, a * b⁻¹ * b = a from inv_mul_cancel_right] at this; simpa using this

end RankTwoForms.Points
