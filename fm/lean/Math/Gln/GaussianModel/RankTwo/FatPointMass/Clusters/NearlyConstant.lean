import Gln.GaussianModel.RankTwo.FatPointMass.Clusters.PointCluster
import Gln.GaussianModel.RankTwo.Points.Blocks.NearLegValues

noncomputable section
namespace RankTwoForms.Mass.Discs
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Blocks Filter Topology MeasureTheory Finset Real
open ValuedField (redMod distMod_eq_dist)
open scoped MatrixGroups
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {l : Leg × Leg} {h η θ δ : ℝ} {ρ : ℕ}

theorem dist_le_one {K : Lin} [Ranked K] (A B : K.Sub Unit) : dist A B ≤ 1 :=
  (dist_eq_rk A B).trans_le ((sub_le_self _ (rk_nonneg _)).trans ((rk_mono le_top).trans (by simp)))

theorem rare_disc {d : RayPrime → ℕ → ℝ} {C : ℝ} (r : 0 < ρ) (o : ∀ p n, 0 ≤ d p n) (h : ∀ t ≥ 1, ∀ n : ℕ, n ≤ exp t → ∀ S : Finset _, ∑ p ∈ S, log p.1 * d p n ≤ C * t) :
    Rare fun p => (∑ n ∈ range (p.1 ^ ρ), d p n) / p.1 ^ ρ := by
  have r : (1 : ℝ) ≤ ρ := mod_cast r
  have c : 0 ≤ C := by simpa using h 1 le_rfl 0 (by simp [exp_nonneg]) ∅
  refine .of_le (u := fun t => C * ρ * exp ρ * (t * exp (-t) + exp (-t)))
    (by simpa using ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add tendsto_exp_neg_atTop_nhds_zero).const_mul (C * ρ * exp ρ)) ?_
  filter_upwards [eventually_ge_atTop 0] with t z
  calc _ ≤ ∑ p ∈ primesIn 1 t, log p / exp t * ((∑ n ∈ range ⌊exp (t + 1) ^ ρ⌋₊, d p n) / exp t ^ ρ) := sum_le_sum fun p m => by
        obtain ⟨a, b⟩ := mem_primesIn.1 m
        rw [le_log_iff_exp_le (prime_pos p)] at a; rw [log_lt_iff_lt_exp (prime_pos p)] at b
        have s (N) : 0 ≤ ∑ n ∈ range N, d p n := sum_nonneg fun _ _ => o ..
        have := s (p.1 ^ ρ); have := s ⌊exp (t + 1) ^ ρ⌋₊
        rw [max_eq_left (by positivity)]; gcongr _ / ?_ * (?_ / ?_ ^ _)
        exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_floor (by push_cast; gcongr))) fun _ _ _ => o ..
    _ = (∑ n ∈ range ⌊exp (t + 1) ^ ρ⌋₊, ∑ p ∈ primesIn 1 t, log p * d p n) / (exp t * exp t ^ ρ) := by
        simp only [div_mul_div_comm, ← sum_div, mul_sum]; rw [sum_comm]
    _ ≤ exp (t + 1) ^ ρ * (C * (ρ * (t + 1))) / (exp t * exp t ^ ρ) := by
        grw [sum_le_sum fun n m => h (ρ * (t + 1)) (by nlinarith) n (exp_nat_mul .. ▸ (Nat.lt_of_lt_floor (mem_range.1 m)).le) _, sum_const, card_range,
          nsmul_eq_mul, Nat.floor_le (by positivity)]
    _ = _ := by rw [exp_add, mul_pow, exp_one_pow, exp_neg]; field_simp

abbrev nearDisc (ρ : ℕ) (l : Leg × Leg) (p : RayPrime) (z : G × ℕ × ℕ) : Problem := onLine z.1 l (z.2.2 % p.1 ^ ρ)

abbrev farDisc (l : Leg × Leg) (p : RayPrime) (z : G × ℕ × ℕ) : Problem := farAt true l.swap p z

theorem congruent_disc (le : (l.2 : ℝ) ≤ l.1) (k : 0 ≤ h) (a : θ ≤ h * l.1) (b : θ ≤ h * l.2 * ρ) : ∀ᶠ p : RayPrime in cofinite, ∀ z : G × ℕ × ℕ,
    z.2.1 % p ≠ z.2.2 % p → Congruent W (power W p θ) (h + h) (nearDisc ρ l p z) (farDisc l p z) := by
  filter_upwards [tendsto_prime.eventually_gt_atTop (⌊(l.1 : ℝ) / l.2⌋₊ : ℝ)] with p big z n
  obtain ⟨γ, -, x, y, c⟩ := exists_crossing (W := W) z.1 (le.trans (le_mul_of_one_le_right l.1.pos.le (one_lt_prime p).le)) n k
  have := (Exact.rational (W := W) (B := z.1) (γ := .upper (z.2.2 % p.1 ^ ρ : ℕ)) (γ' := γ) {p} (fun _ => ρ) le k (by
    have := (p.intCast_mem_pow (k := ρ)).2 (mod_cast (Nat.mod_modEq z.2.2 (p.1 ^ ρ)).dvd : (p.1 : ℤ) ^ ρ ∣ z.2.2 - (z.2.2 % p.1 ^ ρ : ℕ))
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
    simp [x, y, Nat.factorization_factorial_eq_zero_of_lt (Nat.cast_lt.1 big), this])).congruent
  rw [sum_singleton, ofInt_upper, map_natCast] at this
  exact (this.of_le (by gcongr)).trans (c.of_le (by gcongr))

theorem mean_lineEx (Y : Rules W) (le : (l.2 : ℝ) ≤ l.1) (g : G) : bases.map (g * ·) (lineEx Y l) ≤ ∫ Λ, lineEx Y l (basis Λ) := by
  have m := (measurable_lineEx Y (l := l)).comp measurable_basis
  rw [← integral_smul_eq_self (g := g), ← Weight.ofMeasure_apply (f := fun Λ => lineEx Y l (basis (g • Λ))) (Bdd.integrable (by fun_prop) (m.comp (measurable_const_smul g)).aestronglyMeasurable)]
  refine haar.mono (f := fun Λ => lineEx Y l (g * basis Λ)) fun Λ => ?_
  obtain ⟨γ, e⟩ := mk_eq_mk.1 (show (g * basis Λ : G) = (basis (g • Λ) : Lattices.Lat) from (congrArg (g • ·) (mk_basis Λ)).trans (mk_basis _).symm)
  have n : ∀ᶠ ζ : ℕ in atTop, intEmb (γ 1 0) * ζ + intEmb (γ 1 1) ≠ 0 := Nat.cofinite_eq_atTop ▸ eventually_cofinite.2 <| Set.Subsingleton.finite fun a x b y => by
    have d := congrArg intEmb γ.det_eq
    simp only [Set.mem_ofPred, not_not, map_sub, map_mul] at x y d
    exact Nat.cast_injective <| mul_left_cancel₀ (a := intEmb γ.det) (by simp [intEmb]) (by
      linear_combination (b - a : Motives.Qbar) * d + (intEmb (γ 0 0) * a + intEmb (γ 0 1)) * y - (intEmb (γ 0 0) * b + intEmb (γ 0 1)) * x)
  rw [← e]; refine ge_of_tendsto (Line.tendsto_limitEx Y (g * basis Λ * ofInt γ) 0 le) (n.mono fun ζ n => ?_)
  rw [Y.ex_eq (.basis γ le (mul_div_cancel₀ _ n))]
  exact le_of_eq_of_le (by rfl) (Line.limitEx_le ..)

variable [Sheaves L] [Places L] (Y : Rules W)

def discGap (ρ : ℕ) (l : Leg × Leg) (μ : Weight G) (θ : ℝ) (F : Far W) : ℝ :=
  F.gapAt (fun p => μ.prod ((slopes p).prod (slopes p))) (fun p z => Y.val (nearDisc ρ l p z)) (fun p z => Y.val (farDisc l p z)) θ

theorem meanLE_discGap (μ : Weight G) [μ.IsIntegral] [μ.IsMean] (r : 0 < ρ) (le : (l.2 : ℝ) ≤ l.1) (k : 0 ≤ h) (o : 0 < θ) (a : θ ≤ h * l.1)
    (b : θ ≤ h * l.2 * ρ) (e : 0 < η) : MeanLE (discGap Y ρ l μ θ) (η + 2 / η * (μ (lineEx Y l) + Y.C * (h + h))) := by
  have := measurable_lineEx Y (l := l)
  refine (meanLE_prod μ (fun p => (slopes p).prod (slopes p)) (c := fun B => η + 2 / η * (lineEx Y l B + Y.C * (h + h)))
    (g := fun p v z => (testAt (power W p 1) v).dist θ (Y.val (nearDisc ρ l p z)) (Y.val (farDisc l p z))) (by fun_prop)
    (fun p v z => continuous_testAt_dist _ _ _ (by dsimp only [nearDisc, onLine]; exact continuous_val Y _ (continuous_mul_const _)) (continuous_farAt ..))
    (bdd_dist ..) (by simp) (by fun_prop) (by fun_prop) fun B => ?_).mono (fun F => le_rfl) (by simp)
  have ex : Rare fun p => (∑ n ∈ range (p.1 ^ ρ), Y.ex (onLine B l n)) / p.1 ^ ρ - lineEx Y l B := .of_tendsto <| tendsto_sub_nhds_zero_iff.2 <| by
    have : Tendsto (fun p : RayPrime => p.1 ^ ρ) cofinite atTop := (tendsto_pow_atTop r.ne').comp (tendsto_natCast_atTop_iff.1 tendsto_prime)
    simpa [Function.comp_def, div_eq_inv_mul] using (tendsto_lineEx Y le B).cesaro.comp this
  obtain ⟨C, c⟩ := size_onLine le B
  have defect := rare_disc (d := fun p n => Y.defect (power W p θ) (onLine B l n)) (C := Y.C * C / (θ / classDeg)) r (fun _ _ => Y.defect_nonneg ..) fun t u n z S => by
    grw [div_mul_eq_mul_div, le_div_iff₀' (div_pos o (mod_cast classDeg_pos)), mul_sum, mul_assoc Y.C,
      ← Y.sum_defect S (power W · θ) (c t u _ z) (fun _ _ => modulus_power o) fun _ _ _ _ => power_inf o.le o.le]
    exact sum_le_sum fun _ _ => le_of_eq (by rw [divisorDegree_power]; ring)
  refine ((Rare.of_tendsto tendsto_prime.inv_tendsto_atTop).add ((ex.add defect).mul (c := 2 / η) (by positivity))).mono ?_
  filter_upwards [congruent_disc (W := W) le k a b, tendsto_prime.eventually_ge_atTop (ρ : ℝ)] with p c big
  have m := modulus_power (W := W) (p := p) o
  have key (y) : (slopes p fun x => distAt (power W p θ) (Y.val (nearDisc ρ l p (B, y, x))) (Y.val (farDisc l p (B, y, x)))) ≤ (p : ℝ)⁻¹ +
      slopes p fun x => η + 2 / η * (Y.ex (onLine B l (x % p.1 ^ ρ)) + Y.defect (power W p θ) (onLine B l (x % p.1 ^ ρ)) + Y.C * (h + h)) := by
    grw [← slopes_eq_le p (y % p), ← Weight.map_add]
    refine Weight.IsFinite.mono _ fun x => ?_
    split_ifs with n
    · have := Y.ex_nonneg (onLine B l (x % p.1 ^ ρ)); have := Y.defect_nonneg (power W p θ) (onLine B l (x % p.1 ^ ρ)); have := Y.C_pos
      grw [distAt_le_dist m.1, Y.dist_le_one]; exact le_add_of_nonneg_right (by positivity)
    · have := Y.distAt_le m (c (B, y, x) (Ne.symm n))
      rw [zero_add, ← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ e]
      exact le_trans (by nlinarith [sq_nonneg (distAt (power W p θ) (Y.val (nearDisc ρ l p (B, y, x))) (Y.val (farDisc l p (B, y, x))) - η)]) this
  simp only [(placeLaw_power W p one_pos).integral_dist o, smul_power, mul_one, Weight.prod_apply, ← slopes_low (Nat.cast_le.1 big)]
  grw [Weight.IsFinite.mono _ key]
  simp; linarith

theorem dist_cluster_le (F : Far W) (c : Cells δ) (ρ : ℕ) (m : Member) (o : 0 < θ) (e : 0 < η) :
    (F.w fun y => cluster F c ρ y fun z => dist (redMod θ (F.value Y z m)) (redMod θ (F.value Y y m))) ≤
      2 * (discGap Y ρ (m.leg 0, m.leg 1) (bases.map (m.g * ·)) θ F + (η + Y.C * size m.g ^ 2 / η * δ)) := by
  let N (i) (B : G) (x : ℕ) := Y.val (onLine (m.g * B) (m.leg 0, m.leg 1) (x % (F.p i).1 ^ ρ))
  let A i Λ y x := Y.val (farDisc (m.leg 0, m.leg 1) (F.p i) (m.g * basis Λ, y, x))
  let φ i B Λ y x := (testAt (power W (F.p i) 1) (F.v i)).dist θ (N i B x) (A i Λ y x)
  let Φ k Λ y (x : F.I → ℕ) := dist (redMod θ (F.limit.lim fun i => N i (c.base k) (x i))) (redMod θ (F.value Y (F.point Λ y x) m))
  have _ (P : F.I → Problem) : HasLim fun i => Y.val (P i) := .of_on Y.countable fun _ => Y.on _
  have t k Λ y x : Tendsto (fun i => φ i (c.base k) (Λ i) (y i) (x i)) F.𝒰 (𝓝 (Φ k Λ y x)) := by
    convert F.limit.tendsto_distMod (fun i => N i (c.base k) (x i)) (fun i => A i (Λ i) (y i) (x i)) o using 2
    rw [distMod_eq_dist _ _]; simp [Φ, N, A, Far.value, Far.member, Rules.member, Member.problem, farDisc, farAt, crossing, rowBasis, mul_assoc]
  have mean := mean_cluster F c ρ (φ := fun i k => φ i (c.base k)) t fun _ _ _ _ => abs_dist.trans_le (dist_le_one ..)
  calc _ ≤ F.lattice fun Λ₀ => F.slope fun y₀ => F.slope fun x => given F.lattice {Λ | cellOf F c Λ = cellOf F c Λ₀} fun Λ => F.slope fun y => F.slope fun t =>
        Φ (cellOf F c Λ₀) Λ y (inDisc F ρ x t) + Φ (cellOf F c Λ₀) Λ₀ y₀ x := by
        simp only [F.w_apply, cluster_point, clusterAt, Weight.map_apply, Weight.prod_apply, Φ, N, splice_mod]
        gcongr; exact dist_triangle_left ..
    _ = 2 * F.lattice fun Λ => F.slope fun y => F.slope (Φ (cellOf F c Λ) Λ y) := by simp [mean, two_mul]
    _ ≤ _ := ?_
  gcongr
  refine le_of_tendsto_of_tendsto' (Weight.tendsto_ultralimit₃ (fun _ => haar) (f := fun i Λ => slopes (F.p i) fun y => slopes (F.p i) (φ i (c.base (c.cell Λ)) Λ y))
    (fun Λ => Weight.tendsto_ultralimit₃ _ (fun y => Weight.tendsto_ultralimit₃ _ (fun x => (t ..).congr' ((exists_cell F c Λ).choose_spec.mono fun i e => by simp only [e]; rfl))
      (by unfold Φ; fun_prop)) (by unfold Φ; fun_prop)) (by unfold Φ; fun_prop)) ((tendsto_ultrafilterLimitMean F.𝒰 _).add_const _) fun i => ?_
  have := Y.C_pos
  grw [← c.near]
  calc _ ≤ haar fun Λ => slopes (F.p i) fun y => slopes (F.p i) fun x =>
        φ i (basis Λ) Λ y x + (η + Y.C * size m.g ^ 2 / η * min 1 (move (c.base (c.cell Λ) * (basis Λ)⁻¹))) := ?_
    _ = _ := by simp [bases, φ, N, A]
  unfold φ; gcongr with Λ y x
  refine (testAt_dist_le_add _ _ _ _ _ (N i (basis Λ) x) (A i Λ y x)).trans (add_le_add le_rfl ?_)
  have : dist (N i (c.base (c.cell Λ)) x) (N i (basis Λ) x) ^ 2 ≤ Y.C * size m.g ^ 2 * min 1 (move (c.base (c.cell Λ) * (basis Λ)⁻¹)) := by
    rw [mul_min_of_nonneg _ _ (by positivity), le_min_iff]; constructor
    · grw [Y.dist_le_one, ← Y.one_le, ← two_le_size]; norm_num
    · simpa [Problem.translate, N, onLine, mul_assoc] using Y.dist_near ((Near.of_move (P := onLine (basis Λ) (m.leg 0, m.leg 1) (x % (F.p i).1 ^ ρ))
        (c.base (c.cell Λ) * (basis Λ)⁻¹)).translate m.g).symm
  rw [dist_self, add_zero, ← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ e]
  exact le_trans (by nlinarith [sq_nonneg (dist (N i (c.base (c.cell Λ)) x) (N i (basis Λ) x) - η)]) this

end RankTwoForms.Mass.Discs
