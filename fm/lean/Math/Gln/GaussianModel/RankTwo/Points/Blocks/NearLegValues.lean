import Gln.GaussianModel.RankTwo.Points.Blocks.TypicalPlace
import Gln.GaussianModel.RankTwo.Points.Line.MemberDirections
import Gln.GaussianModel.RankTwo.Points.RowBasisChange
import Gln.GaussianModel.RankTwo.Planes.FactorExchange
import Gln.GaussianModel.RankTwo.Planes.Directions

noncomputable section
namespace RankTwoForms.Points.Blocks
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology MeasureTheory Finset Real Line
open GaussianFoundations.Motives (Qbar)
open scoped MatrixGroups
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {l l' : Leg × Leg} {h η : ℝ}

def farAt (σ : Bool) (l : Leg × Leg) (p : RayPrime) (z : G × ℕ × ℕ) : Problem :=
  let c := bif σ then z.2 else z.2.swap
  let l := bif σ then l.swap else l
  .on (-p.cls) (z.1 * ofInt (.upper c.1 * .fricke) * dil p.leg⁻¹) (l.1 * p.leg) l.2 (intEmb p.gen / (intEmb auxMu * (c.1 - c.2)))

def nearAt (l : Leg × Leg) (p : RayPrime) (z : G × ℕ × ℕ) : Problem := onLine z.1 l (z.2.1 % p)

theorem exists_crossing (B : G) {a b : Leg} {p : RayPrime} {y x : ℕ} (le : (b : ℝ) ≤ a * p) (n : y % p ≠ x % p) (k : 0 ≤ h) :
    ∃ γ : IntMat, γ 0 0 - y * γ 1 0 ∈ p.asIdeal ∧ γ 0 1 = x ∧ γ 1 1 = 1 ∧ Congruent W (power W p (h * a)) h ⟨B * ofInt γ, a, b, 0⟩
      (.on (-p.cls) (B * ofInt (.upper y * .fricke) * dil p.leg⁻¹) (a * p.leg) b (intEmb p.gen / (intEmb auxMu * (y - x)))) := by
  obtain ⟨v, e⟩ : ∃ v : ℕ, v * (p.residue auxMu * (y - x)) = 1 := ⟨(p.residue auxMu * (y - x))⁻¹.val, by
    rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ (mul_ne_zero p.residue_mu (sub_ne_zero.2 (mt (ZMod.natCast_eq_natCast_iff' ..).1 n)))]⟩
  have z : (y - x : Qbar) ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne (by grind))
  refine ⟨.upper x * .slide v, by simp [p.mem_ideal]; linear_combination -e, by simp, by simp, ?_⟩
  have r := near_row p (g := B * ofInt (.upper y * .fricke)) (s := a * p.leg) (w := b) (α := 0) (α' := intEmb p.gen / (intEmb auxMu * (y - x)))
    ((.upper y * .fricke)⁻¹ * (.upper x * .slide v)) (by simp [p.mem_ideal, mul_mem, -mul_inv_rev]; linear_combination p.residue auxMu * e)
    (by rwa [Leg.coe_mul, p.coe_leg]) (by simp [mul_mem, -mul_inv_rev]; have : intEmb auxMu ≠ 0 := (by simp [intEmb]); field_simp; ring)
  rw [mul_assoc B, ← map_mul, mul_inv_cancel_left] at r
  refine .congr ?_ .refl r.symm
  simpa [mul_comm a, dil_inv] using Congruent.first_on W (B * ofInt (.upper x * .slide v) * dil p.leg⁻¹) p (s := a) (w := b) k 1 (-p.cls)

theorem congruent_nearAt (σ) (le : (l.2 : ℝ) ≤ l.1) (k : 0 ≤ h) : ∀ᶠ p : RayPrime in cofinite, ∀ z : G × ℕ × ℕ, z.2.2 % p ≠ z.2.1 % p →
    Congruent W (power W p (h * l.2)) (h + h) (nearAt l p z) (farAt σ l p z) := by
  filter_upwards [tendsto_prime.eventually_gt_atTop ((l.1 : ℝ) / l.2)] with p big ⟨B, ζ, ξ⟩ n
  have line (γ : IntMat) (d : γ 0 1 - ζ * γ 1 1 ∈ p.asIdeal) : Congruent W (power W p (h * l.2)) h (nearAt l p (B, ζ, ξ)) ⟨B * ofInt γ, l.1, l.2, 0⟩ := by
    have := (Exact.rational (W := W) (B := B) (γ := .upper (ζ % p : ℕ)) (γ' := γ) {p} 1 le k (by
      simp only [mem_singleton, forall_eq, Nat.factorization_factorial_eq_zero_of_lt ((Nat.floor_lt' p.2.ne_zero).2 big)]
      simpa [p.mem_ideal] using d)).congruent
    simpa only [sum_singleton, Pi.one_apply, Nat.cast_one, mul_one, ofInt_upper, map_natCast, nearAt, onLine] using this
  cases σ
  · obtain ⟨γ, -, a, b, c⟩ := exists_crossing (W := W) B (le.trans (le_mul_of_one_le_right l.1.pos.le (one_lt_prime p).le)) n k
    exact (line γ (by simp [a, b])).trans (c.of_le (power_mono (mul_le_mul_of_nonneg_left le k)))
  · obtain ⟨γ, d, -, -, c⟩ := exists_crossing (W := W) B ((div_lt_iff₀' l.2.pos).1 big).le n.symm k
    exact (line (γ * .fricke) ((p.ideal.isPrime.mem_or_mem (x := γ.carry .fricke) (by
      convert neg_mem d using 1; rw [mul_sub, mul_left_comm, γ.mul_entry, γ.mul_entry]; simp; ring)).resolve_left
        fun m => p.mu_notMem (Ideal.mem_of_dvd _ (γ.carry_dvd _) m))).trans
      (c.congr (by simpa [mul_assoc] using Near.mirror (B := B * ofInt γ)) .refl)

theorem continuous_val (Y : Rules W) {s w : Leg} {i : DefaultSheet} (α) {g : G → G} (c : Continuous g) : Continuous fun B => Y.val ⟨g B, s, w, α⟩ :=
  (Y.continuous α).comp (f := fun B => (g B, s, w)) (by fun_prop)

def lineEx (Y : Rules W) (l : Leg × Leg) (B : G) : ℝ := limitEx Y ⟨B, l.1, l.2, 0⟩

theorem tendsto_lineEx (Y : Rules W) (le : (l.2 : ℝ) ≤ l.1) (B) : Tendsto (fun ζ => Y.ex (onLine B l ζ)) atTop (𝓝 (lineEx Y l B)) := by
  simpa [Member.problem, onLine, lineEx] using! tendsto_ex Y (l := l) (m := 1) (s := l.1) ⟨l.2.pos, by simp, by simpa using le, by simp⟩ B 0

theorem lineEx_eq (Y : Coordinate W) (le : (l.2 : ℝ) ≤ l.1) : lineEx Y.toRules l = lineEx Y.toRules (l.1 / l.2, 1) := funext fun B =>
  tendsto_nhds_unique (tendsto_lineEx _ le B) <| (tendsto_lineEx _ (by rwa [Leg.coe_one, Leg.coe_div, one_le_div l.2.pos]) B).congr fun _ =>
    (Y.ex_scale _ _ _ l.2).symm.trans (by simp [onLine])

@[fun_prop] theorem bdd_lineEx (Y : Rules W) (l) : Bdd (lineEx Y l) := .of_mem fun _ => ⟨limitEx_nonneg .., (limitEx_le ..).trans (Y.ex_le _)⟩

theorem measurable_lineEx (Y : Rules W) : Measurable (lineEx Y l) := by
  refine (upperSemicontinuous_ciInf (f := fun z B => Y.ex ⟨B, l.1, l.2, z⟩) (fun _ => ⟨0, Set.forall_mem_range.2 fun _ => Y.ex_nonneg _⟩) fun z => Continuous.upperSemicontinuous ?_).measurable
  refine continuous_iff_continuousAt.2 fun B => tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) (fun g => ?_)
    (((Lattices.continuous_move.comp' (continuous_mul_const B⁻¹)).const_mul Y.C).tendsto' B 0 (by simp))
  simpa [Real.dist_eq] using Y.ex_near (Near.of_move (P := ⟨B, l.1, l.2, z⟩) (g * B⁻¹)).symm

theorem size_onLine (le : (l.2 : ℝ) ≤ l.1) (B) : ∃ C, ∀ t ≥ 1, ∀ ζ : ℕ, ζ ≤ exp t → (onLine B l ζ).Size (C * t) := by
  refine ⟨8 * l.1 * (log (size B) + 3), fun t o ζ k => (Problem.size_line le).mono ?_⟩
  have b := size_pos B
  have : size (B * upper (ζ : Adele)) ≤ size B * exp (2 + t) := by
    grw [size_mul_le, size_upper, Adele.norm_natCast, exp_add]; gcongr; nlinarith [add_one_le_exp t, add_one_le_exp 2]
  rw [mul_assoc _ _ t]; gcongr
  grw [log_le_log (size_pos _) this, log_mul b.ne' (exp_ne_zero _), log_exp]; nlinarith [Problem.half_le_log_size B]

theorem rare_defect (Y : Rules W) (le : (l.2 : ℝ) ≤ l.1) {θ} (q : 0 < θ) (B) :
    Rare fun p => (slopes p).pow 1 fun ζ => Y.defect (power W p θ) (onLine B l (ζ 0 % p)) := by
  obtain ⟨C, c⟩ := size_onLine le B
  exact Rare.residues (n := 1) (d := fun p ζ => Y.defect (power W p θ) (onLine B l (ζ 0))) (C := Y.C * C / (θ / classDeg))
    (fun _ _ => Y.defect_nonneg ..) fun t o ζ z S => by
      have := classDeg_pos
      grw [div_mul_eq_mul_div, le_div_iff₀' (by positivity), mul_sum, mul_assoc Y.C,
        ← Y.sum_defect S (power W · θ) (c t o _ (z 0)) (fun _ _ => modulus_power q) fun _ _ _ _ => power_inf q.le q.le]
      gcongr 1 with p; rw [divisorDegree_power, ← mul_assoc, div_mul_eq_mul_div]; gcongr
      exacts [Y.defect_nonneg .., div_le_self (log_prime_pos p).le (one_le_sqrt.2 (one_lt_prime p).le)]

theorem continuous_farAt (Y : Rules W) (σ l p z) : Continuous fun B => Y.val (farAt σ l p (B, z)) := by
  dsimp only [farAt]; exact continuous_val Y _ ((continuous_mul_const _).mul_const _)

theorem continuous_nearAt (Y : Rules W) (l p z) : Continuous fun B => Y.val (nearAt l p (B, z)) := by
  dsimp only [nearAt, onLine]; exact continuous_val Y _ (continuous_mul_const _)

variable [Sheaves L] [Places L]

def nearGap (Y : Rules W) (σ : Bool) (μ : Weight G) (l' l : Leg × Leg) (F : Far W) : ℝ :=
  F.gap (fun p => μ.prod ((slopes p).prod (slopes p))) (fun p z => Y.val (nearAt l' p z)) fun p z => Y.val (farAt σ l p z)

theorem meanLE_nearGap (Y : Rules W) (σ) (μ : Weight G) [μ.IsIntegral] [μ.IsMean] (le : (l.2 : ℝ) ≤ l.1) (e : 0 < η) :
    MeanLE (nearGap Y σ μ l l) (η + 2 / η * μ (lineEx Y l)) := .of_forall_pos fun ε o => by
  obtain ⟨h, k, small⟩ := exists_pos_mul_lt o (2 / η * (2 * Y.C))
  have := measurable_lineEx Y (l := l)
  have θ := mul_pos k l.2.pos
  refine (meanLE_prod μ (fun p => (slopes p).prod (slopes p)) (c := fun B => η + 2 / η * lineEx Y l B + ε)
    (g := fun p v z => (testAt (power W p 1) v).dist (h * l.2) (Y.val (nearAt l p z)) (Y.val (farAt σ l p z))) (by fun_prop)
    (fun p v z => continuous_testAt_dist _ _ _ (continuous_nearAt ..) (continuous_farAt ..))
    (bdd_dist ..) (by simp) (by fun_prop) (by fun_prop) fun B => ?_).mono (fun F => F.gap_le _ _ _ θ) (by simp)
  have ex : Rare fun p => (slopes p fun ζ => Y.ex (onLine B l (ζ % p))) - lineEx Y l B := .of_tendsto <| by
    simp only [slopes_mod _ fun ζ => Y.ex (onLine B l ζ), tendsto_sub_nhds_zero_iff]
    exact (tendsto_lineEx Y le B).cesaro.comp (tendsto_natCast_atTop_iff.1 tendsto_prime)
  have defect := rare_defect Y le θ B
  refine ((Rare.of_tendsto tendsto_prime.inv_tendsto_atTop).add ((ex.add defect).mul (c := 2 / η) (by positivity))).mono ?_
  filter_upwards [congruent_nearAt (W := W) σ le k.le] with p c
  have m := modulus_power (W := W) (p := p) θ
  have key (ζ) : (slopes p fun ξ => distAt (power W p (h * l.2)) (Y.val (nearAt l p (B, ζ, ξ))) (Y.val (farAt σ l p (B, ζ, ξ)))) ≤ (p : ℝ)⁻¹ +
      slopes p fun _ => η + 2 / η * (Y.ex (onLine B l (ζ % p)) + Y.defect (power W p (h * l.2)) (onLine B l (ζ % p)) + Y.C * (h + h)) := by
    grw [← slopes_eq_le p (ζ % p), ← Weight.map_add]
    refine Weight.IsFinite.mono _ fun ξ => ?_
    split_ifs with n
    · have := Y.ex_nonneg (onLine B l (ζ % p)); have := Y.defect_nonneg (power W p (h * l.2)) (onLine B l (ζ % p)); have := Y.C_pos
      grw [distAt_le_dist m.1, Y.dist_le_one]; exact le_add_of_nonneg_right (by positivity)
    · have := Y.distAt_le m (c (B, ζ, ξ) n)
      rw [zero_add, ← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ e]
      exact le_trans (by nlinarith [sq_nonneg (distAt (power W p (h * l.2)) (Y.val (nearAt l p (B, ζ, ξ))) (Y.val (farAt σ l p (B, ζ, ξ))) - η)]) this
  simp only [(placeLaw_power W p one_pos).integral_dist θ, smul_power, mul_one, Weight.prod_apply]
  grw [Weight.IsFinite.mono _ key]
  simp [Weight.pow_succ_apply]; linarith

theorem nearGap_le (Y : Rules W) (σ) (μ : Weight G) [μ.IsMean] (F : Far W) (a b c : Leg × Leg) :
    nearGap Y σ μ a b F ≤ √(Y.C * dist a c) + nearGap Y σ μ c c F + √(Y.C * dist c b) := by
  have k (a b : Leg × Leg) : ‖b.1.log - a.1.log‖ ≤ dist a b ∧ ‖b.2.log - a.2.log‖ ≤ dist a b := by
    simp only [← dist_eq_norm']; exact max_le_iff.1 le_rfl
  refine (F.gap_triangle ..).trans (add_le_add ((F.gap_triangle ..).trans (add_le_add_left ?_ _)) ?_) <;>
    refine F.gap_le_dist _ fun p z => le_sqrt_of_sq_le (Y.dist_near ?_)
  · apply Near.of_legs <;> simp [k]
  · cases σ <;> apply Near.of_legs <;> simp [k]

theorem nearGap_congr (Y : Rules W) (σ μ k) (a : l'.1.log.1 = l.1.log.1) (b : l'.2.log.1 = l.2.log.1) (e : l'.1 * l'.2 = .unit k ^ 2 * (l.1 * l.2)) :
    nearGap Y σ μ l' l' = nearGap Y σ μ l l := by
  ext F; unfold nearGap; congr 1 <;> refine funext₂ fun p z => Y.val_eq (.legs k (congrArg exp ?_) ?_)
  exacts [a, e, by cases σ <;> simp [a, b], by
    rw [mul_right_comm _ p.leg, mul_right_comm _ p.leg, ← mul_assoc]; cases σ <;> simp [mul_comm l'.2, mul_comm l.2, e]]

def bases : Weight G := (Weight.ofMeasure volume).map basis

instance : bases.IsMean := inferInstanceAs (Weight.map _ _).IsMean
instance : bases.IsIntegral := .map _ measurable_basis

def HasRate (Y : Rules W) : Prop := ∃ C, ∃ c > (0 : ℝ), ∀ r : Leg, (1 : ℝ) ≤ r → ∫ Λ, limitEx Y ⟨basis Λ, r, 1, 0⟩ ≤ C * (r : ℝ) ^ (-c)

theorem HasRate.typical {Y : Coordinate W} (h : HasRate Y.toRules) (σ) : ∀ᶠ F in typicalFar W, ∀ ε > 0, ∀ᶠ r in atTop, ∀ l : Leg × Leg,
    (l.1 : ℝ) / l.2 = r → |log l.1| ≤ 2 * log r → ∀ᶠ l' in 𝓝 l, nearGap Y.toRules σ bases l' l F ≤ ε := by
  obtain ⟨C, c, o, h⟩ := h
  let E := Finset.Icc 0 fun i => (2 * datum.ord i : ℤ)
  let net (n : ℕ) : Finset (ℕ × ℕ × (Fin datum.d → ℕ) × Cls) := range (8 * n ^ 2) ×ˢ range n ×ˢ (Fintype.piFinset fun _ => range (2 * n)) ×ˢ E
  let pt (n : ℕ) (i : ℕ × ℕ × (Fin datum.d → ℕ) × Cls) : Leg × Leg :=
    (.exp (i.1 / n - 4 * n, fun j => i.2.2.1 j / n, i.2.2.2), .exp (i.1 / n - 4 * n - (n + i.2.1 / n), 0))
  let φ n i := nearGap Y.toRules σ bases (pt n i) (pt n i)
  have mean (n i) : MeanLE (φ n i) ((1 + 2 * |C|) * exp (-(c / 2) * n)) := by
    have le : ((pt n i).2 : ℝ) ≤ (pt n i).1 := by simp [pt]; positivity
    refine (meanLE_nearGap _ σ bases le (exp_pos (-(c / 2) * n))).mono (fun _ => le_rfl) ?_
    rw [lineEx_eq Y le, bases, Weight.map_apply, Weight.ofMeasure_apply
      (((bdd_lineEx ..).comp _).integrable ((measurable_lineEx _).comp measurable_basis).aestronglyMeasurable)]
    specialize h ((pt n i).1 / (pt n i).2)
    rw [show (((pt n i).1 / (pt n i).2 : Leg) : ℝ) = exp (n + i.2.1 / n) from congrArg exp (sub_sub_cancel ..)] at h
    simp only [lineEx]
    have : exp (n + i.2.1 / n) ^ (-c) ≤ exp (-(c / 2) * n) ^ 2 := by
      rw [← exp_mul, ← exp_nat_mul]; gcongr 1; push_cast; linarith [show 0 ≤ i.2.1 / n * c by positivity]
    grw [h (one_le_exp (by positivity)), mul_le_mul (le_abs_self C) this (by positivity) (abs_nonneg _)]; apply le_of_eq; field_simp
  have pos n i F : 0 ≤ φ n i F := F.gap_nonneg ..
  filter_upwards [MeanLE.summable (fun n => MeanLE.sum (s := net n) fun i _ => mean n i)
    (((summable_pow_mul_exp_neg_nat_mul (3 + datum.d) (half_pos o)).mul_left (8 * 2 ^ datum.d * #E * (1 + 2 * |C|))).congr fun n => by simp [net]; ring)
    fun n F => sum_nonneg fun _ _ => pos ..] with F s ε e
  have lim : Tendsto (fun n : ℕ => √(Y.C * (2 / n)) + ∑ i ∈ net n, φ n i F + √(Y.C * (2 / n))) atTop (𝓝 0) := by
    have := ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_mul Y.C).sqrt
    simpa only [mul_zero, sqrt_zero, add_zero] using (this.add s.tendsto_atTop_zero).add this
  filter_upwards [tendsto_log_atTop.eventually ((tendsto_nat_floor_atTop.eventually (lim.eventually_le_const e)).and (eventually_ge_atTop (1 : ℝ)))]
  rintro _ ⟨small, one⟩ l rfl le
  simp only [Leg.toReal, ← exp_sub, log_exp] at small one le
  generalize ratio : l.1.log.1 - l.2.log.1 = t at *
  have n1 : (1 : ℝ) ≤ ⌊t⌋₊ := by simpa
  have lo := Nat.floor_le (zero_le_one.trans one)
  have hi := Nat.lt_floor_add_one t
  generalize ⌊t⌋₊ = n at *
  have n0 := one_pos.trans_le n1
  have round (x : ℝ) (N : ℕ) (p : 0 ≤ x) (l : x * n < N) : ∃ i < N, i / n ≤ x ∧ x < i / n + 1 / n :=
    ⟨⌊x * n⌋₊, (Nat.floor_lt (by positivity)).2 l, (div_le_iff₀ n0).2 (Nat.floor_le (by positivity)), by rw [← add_div, lt_div_iff₀ n0]; exact Nat.lt_floor_add_one _⟩
  rw [abs_le] at le
  let k j := ⌊(l.1.log.2.1 j + l.2.log.2.1 j) / 2⌋
  have ord j : (0 : ℤ) < 2 * datum.ord j := by have := datum.ord_pos j; omega
  obtain ⟨i, mi, i₁, i₂⟩ := round (l.1.log.1 + 4 * n) (8 * n ^ 2) (by linarith) (by push_cast; nlinarith)
  obtain ⟨j, mj, j₁, j₂⟩ := round (t - n) n (by linarith) (by nlinarith)
  choose u mu u₁ u₂ using fun j => round (l.1.log.2.1 j + l.2.log.2.1 j - k j * 2) (2 * n) (Int.sub_floor_div_mul_nonneg _ two_pos)
    (by push_cast; exact mul_lt_mul_of_pos_right (Int.sub_floor_div_mul_lt _ two_pos) n0)
  let z : Leg × Leg := (.exp (i / n - 4 * n, fun j => u j / n + k j * 2 - l.2.log.2.1 j, l.1.log.2.2), .exp (i / n - 4 * n - (n + j / n), l.2.log.2))
  have near : dist l z < 2 / n := by
    change dist (l.1.log, l.2.log) (z.1.log, z.2.log) < _
    simp only [Prod.dist_eq, z, Leg.log_exp, max_lt_iff, dist_self, div_pos two_pos n0, and_true]
    simp only [dist_pi_lt_iff (div_pos two_pos n0), Real.dist_eq, abs_lt]
    rw [← mul_one_div 2]
    refine ⟨⟨?_, fun j => ?_⟩, ?_⟩ <;> constructor <;> first | linarith | linarith [u₁ j, u₂ j]
  filter_upwards [Metric.isOpen_ball.mem_nhds near] with b (m : dist _ _ < _)
  have := Y.C_pos
  refine (nearGap_le _ σ _ F b l z).trans (le_trans ?_ small)
  rw [dist_comm _ l, nearGap_congr _ σ _ (k, fun j => (l.1 * l.2).cls j / (2 * datum.ord j)) (l' := z)
    (l := pt n (i, j, u, fun j => (l.1 * l.2).cls j % (2 * datum.ord j))) rfl rfl (by ext <;> simp [z, pt, Leg.unit, Leg.cls, Int.emod_def] <;> ring)]; gcongr
  exact single_le_sum (f := (φ n · F)) (fun _ _ => pos ..) <| by
    simp [net, mi, mj, mu, E, Pi.le_def, Int.emod_nonneg _ (ord _).ne', (Int.emod_lt_of_pos _ (ord _)).le]

end RankTwoForms.Points.Blocks
