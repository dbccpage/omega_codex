import Gln.GaussianModel.RankTwo.Points.RandomPoints.Laws

noncomputable section
namespace RankTwoForms.Points.Levels
open GaussianFoundations Lattices Planes Filter Topology MeasureTheory Real Finset
open Weight (uniform IsFinite ofMeasure)
open scoped MatrixGroups

variable {p : RayPrime} {n N J x y : ℕ} {γ : IntMat} {C ε t : ℝ}

def primeSum (t : ℝ) : Weight RayPrime := .ofFinset (primesIn 1 t) (fun p => log p / p) fun p _ => (weight_pos p).le

instance : (primeSum t).IsFinite := inferInstanceAs (Weight.ofFinset ..).IsFinite

theorem primeSum_apply (f) : primeSum t f = ∑ p ∈ primesIn 1 t, log p / p * f p := Weight.ofFinset_apply ..

theorem mass_primeSum (t) : (primeSum t).mass ≤ 9 * fldDeg := by
  have := fldDeg_pos; have := sum_primesIn_le 1 t
  grw [exp_one_lt_three, log_le_sub_one_of_pos (x := 4) (by simp)] at this
  simp [primeSum]; linarith

theorem primeSum_mono {f g : ℝ → RayPrime → ℝ} (h : ∀ᶠ p in cofinite, ∀ t, p ∈ primesIn 1 t → f t p ≤ g t p) :
    ∀ᶠ t in atTop, primeSum t (f t) ≤ primeSum t (g t) := by
  obtain ⟨a, far⟩ := ((eventually_cofinite.1 h).image fun p : RayPrime => log p).bddAbove
  filter_upwards [eventually_gt_atTop a] with t l
  simp only [primeSum_apply]
  exact sum_le_sum fun p m => mul_le_mul_of_nonneg_left (not_not.1 (fun n => (l.trans_le (mem_primesIn.1 m).1).not_ge (far ⟨p, n, rfl⟩)) t m) (weight_pos p).le

structure Meets (p : RayPrime) (J : ℕ) (γ : IntMat) (y x : ℕ) : Prop where
  first : p.residuePow J (γ 0 0) = y * p.residuePow J (γ 1 0)
  second : p.residuePow J (γ 0 1) = x * p.residuePow J (γ 1 1)

theorem isUnit_of_dvd_mu {a} (d : a ∣ auxMu) : IsUnit (p.residuePow J a) := isUnit_of_dvd_unit (map_dvd _ d) (p.isUnit_residuePow p.mu_notMem)

theorem det_zmod {N} (ρ : FldInt →+* ZMod N) (γ : IntMat) : ρ (γ 0 0) * ρ (γ 1 1) - ρ (γ 0 1) * ρ (γ 1 0) = ρ γ.det := by simpa using congrArg ρ γ.det_eq

theorem Meets.symm (h : Meets p J γ y x) : Meets p J (γ * .fricke) x y := by
  constructor <;> apply (isUnit_of_dvd_mu (γ.carry_dvd .fricke)).mul_left_cancel <;> rw [mul_left_comm, ← map_mul, ← map_mul, γ.mul_entry, γ.mul_entry] <;>
    simp [h.1, h.2, mul_assoc]

theorem exists_meets (h : p.residuePow J (γ 0 1) = x * p.residuePow J (γ 1 1)) :
    ∃ σ : ZMod (p.1 ^ J) → ZMod (p.1 ^ J), σ.Bijective ∧ ∀ y : ℕ, IsUnit (y - x : ZMod (p.1 ^ J)) → Meets p J (γ * .slide ((σ y).val : FldInt)) y x := by
  classical
  let ρ := p.residuePow J
  obtain ⟨a, d⟩ : IsUnit (p.residuePow J (γ 0 0) - x * p.residuePow J (γ 1 0)) ∧ IsUnit (p.residuePow J (γ 1 1)) := IsUnit.mul_iff.1 <| by
    convert isUnit_of_dvd_mu (p := p) (J := J) γ.det_dvd; linear_combination det_zmod ρ γ + ρ (γ 1 0) * h
  obtain ⟨e, inv⟩ := (d.mul (isUnit_of_dvd_mu dvd_rfl)).exists_right_inv
  let ι (z : ZMod (p.1 ^ J)) := if IsUnit z then Ring.inverse z else z
  have i : ι.Involutive := fun z => by by_cases u : IsUnit z <;> simp [ι, u, Ring.inverse_inverse]
  have u := IsUnit.of_mul_eq_one_right _ inv
  refine ⟨fun y => (ι (y - x) * (p.residuePow J (γ 0 0) - x * p.residuePow J (γ 1 0)) - p.residuePow J (γ 1 0)) * e,
    Finite.injective_iff_bijective.1 fun _ _ => by simp [u.mul_left_inj, a.mul_left_inj, i.injective.eq_iff], fun y k => ?_⟩
  have := Ring.mul_inverse_cancel _ k
  constructor <;> simp [Matrix.mul_apply, h, ι, k]; grind

theorem prob_not_unit (p : RayPrime) (J x : ℕ) : (slopes p).prob {y | ¬IsUnit (y - x : ZMod (p.1 ^ J))} ≤ 1 / p := by
  refine ((slopes p).prob_mono (t := {y : ℕ | (y : ZMod p.1) = x}) fun y => not_imp_comm.1 fun n => ?_).trans_eq ?_
  · have : IsCoprime ((p.1 ^ J : ℕ) : ℤ) (y - x) := by
      push_cast; exact ((Nat.prime_iff_prime_int.1 p.2).coprime_iff_not_dvd.2 (by simpa [← ZMod.intCast_zmod_eq_zero_iff_dvd, sub_eq_zero] using n)).pow_left
    simpa using (ZMod.coe_int_isUnit_iff_isCoprime _ _).2 this
  · rw [← mul_one (Weight.prob ..), ← Weight.ite_const, slopes_residue (p := p) fun y => if y = x then 1 else 0]; simp [Weight.uniform_apply]

theorem pow_le_mul {P : Type} {w v : Weight P} [w.IsFinite] [v.IsFinite] (o : 0 ≤ C) (h : ∀ f, (∀ z, 0 ≤ f z) → w f ≤ C * v f) (n) (f) (l : ∀ z, 0 ≤ f z) :
    w.pow n f ≤ C ^ n * v.pow n f := by
  induction n with
  | zero => simp
  | succ n k =>
    simp only [Weight.pow_succ_apply]
    grw [IsFinite.mono w fun z => k (fun y => f (Fin.cons z y)) fun _ => l _, Weight.const_mul, h _ fun _ => IsFinite.nonneg _ fun _ => l _, pow_succ, mul_assoc]

def columnLaw (p : RayPrime) (n : ℕ) : Weight (Lattices.Lat × ℕ × (Fin n → ℕ)) := (ofMeasure volume).prod ((slopes p).prod ((slopes p).pow n))

instance : (columnLaw p n).IsMean := inferInstanceAs (Weight.prod ..).IsMean
instance : (columnLaw p n).IsIntegral := inferInstanceAs (Weight.prod ..).IsIntegral

def Below (p : RayPrime) (J : ℕ) (u : Lattices.Lat × ℕ × (Fin n → ℕ) → ℝ) (D : G → (Fin n → ℕ) → ℝ) : Prop :=
  ∀ l x y γ (k : Fin n → ℕ), (∀ r, Meets p J (γ * .slide (k r : FldInt)) (y r) x) → u (l, x, y) ≤ D (basis l * ofInt γ) k

theorem Below.mean_le {u} {D : G → (Fin n → ℕ) → ℝ} (h : Below p J u D) (j : 0 < J) (le : J ≤ p) {μ} (r : Lattices.Random (Γm (p.asIdeal ^ J)) ε μ)
    (b : ∀ z, |u z| ≤ C) (m : ∀ k, Measurable (D · k)) (i : ∀ k, Integrable (D · k) μ) (pos : ∀ B k, 0 ≤ D B k) {η} (e : 0 < η) :
    columnLaw p n u ≤ η + C * ((n + 2) / p + ε + ((uniform (ZMod (p.1 ^ J))).map ZMod.val).pow n (∫ B, D B · ∂μ) / η) := by
  classical
  have := r.1
  have o : 0 ≤ C := (abs_nonneg _).trans (b ((1 : G), 0))
  set w := ((uniform (ZMod (p.1 ^ J))).map ZMod.val).pow n with hw
  let f (B : G) : ℝ := if ∀ δ ∈ keeps (p.asIdeal ^ J), η ≤ w (D (B * ofInt δ)) then 1 else 0
  have c : IsClassFn (p.asIdeal ^ J) f := ⟨.ite (measurableSet_setOfPred.2 <| .forall fun _ => .forall fun _ =>
      (measurableSet_le measurable_const ((IsFinite.measurable w m).comp (measurable_mul_const _))).mem) measurable_const measurable_const,
    fun _ => by unfold f; split <;> simp, fun B γ k => if_congr ⟨fun h δ l => by simpa [mul_assoc] using h (γ⁻¹ * δ) (mul_mem (inv_mem k) l),
      fun h δ l => by simpa [mul_assoc] using h _ (mul_mem k l)⟩ rfl rfl⟩
  have bf : Bdd f := ⟨1, c.abs_le⟩
  have bu : Bdd u := ⟨C, b⟩
  have markov : ∫ B, f B ∂μ ≤ w (∫ B, D B · ∂μ) / η := by
    rw [← IsFinite.integral w i, ← integral_div]
    refine integral_mono (bf.integrable c.1.aestronglyMeasurable) ((IsFinite.integrable w i).div_const _) fun B => ?_
    unfold f; split_ifs with h
    exacts [(one_le_div e).2 (by simpa using h 1 (one_mem _)), div_nonneg (IsFinite.nonneg w (pos B)) e.le]
  have key (l x) : ((slopes p).pow n fun y => u (l, x, y)) ≤ η + C * (n / p) + C * f (basis l * upper (x : Adele)) := by
    unfold f; split_ifs with k
    · exact (Weight.le_const _ (fun _ => le_of_abs_le (b _)) (bu.comp _)).trans (by simp; positivity)
    push Not at k
    obtain ⟨δ, k, small⟩ := k
    obtain ⟨σ, bij, meet⟩ := exists_meets (p := p) (J := J) (γ := .upper x * δ) (x := x) (by simp [Matrix.mul_apply, mem_keeps_pow.1 k, Matrix.vecMul, dotProduct])
    have eq : (slopes p).map (fun y : ℕ => (σ y).val) = (uniform (ZMod (p.1 ^ J))).map ZMod.val := Weight.ext fun f =>
      (slopes_zmod rfl le fun y => f (σ y).val).trans (uniform_bijective bij fun y => f y.val)
    rw [hw, ← eq, Weight.map_pow, Weight.map_apply] at small
    refine (IsFinite.mono _ (g := fun y => D (basis l * upper (x : Adele) * ofInt δ) (fun r => (σ (y r : ℕ)).val) +
      ∑ r, if ¬IsUnit (y r - x : ZMod (p.1 ^ J)) then C else 0) fun y => ?_).trans ?_
    · by_cases! a : ∀ r, IsUnit (y r - x : ZMod (p.1 ^ J))
      · simpa [a, mul_assoc] using h l x y _ _ fun r => meet _ (a r)
      · obtain ⟨r, a⟩ := a
        exact le_add_of_nonneg_of_le (pos ..) (le_trans (by simpa [a] using le_of_abs_le (b _)) (single_le_sum (fun _ _ => by positivity) (mem_univ r)))
    · simp only [Weight.map_add, Weight.map_sum, (slopes p).pow_eval (f := fun y : ℕ => if ¬IsUnit (y - x : ZMod (p.1 ^ J)) then C else 0)]
      grw [Weight.ite_const, prob_not_unit, small]
      apply le_of_eq; simp; ring
  have := (abs_le.1 (c.random j le r)).1
  have total : columnLaw p n u ≤ η + C * (n / p) + C * lineLaw p f := by
    simpa [columnLaw, lineLaw] using ((ofMeasure volume).prod (slopes p)).mono (fun z => key z.1 z.2) (Weight.bdd_apply _ (bu.comp _))
  grw [total, show lineLaw p f ≤ w (∫ B, D B · ∂μ) / η + (ε + 2 / p) by linarith]; apply le_of_eq; ring

theorem uniform_le_mul (J : ℕ) (mem : p ∈ primesIn 1 t) (f : ℕ → ℝ) (l : ∀ k, 0 ≤ f k) :
    (uniform (ZMod (p.1 ^ J))).map ZMod.val f ≤ exp J * (uniform (Fin ⌊exp (J * (t + 1))⌋₊)).map Fin.val f := by
  obtain ⟨lo, hi⟩ := mem_primesIn.1 mem
  have eq : ((p.1 ^ J : ℕ) : ℝ) = exp (J * log p) := by rw [exp_nat_mul, exp_log (prime_pos p), Nat.cast_pow]
  have a : p.1 ^ J ≤ ⌊exp (J * (t + 1))⌋₊ := Nat.le_floor (by grw [eq, hi])
  have b : ⌊exp (J * (t + 1))⌋₊ ≤ exp J * (p.1 ^ J : ℕ) := by grw [Nat.floor_le (exp_pos _).le, eq, ← exp_add, lo, mul_add_one, add_comm]
  have : ∑ z : ZMod (p.1 ^ J), f z.val ≤ ∑ z : Fin ⌊exp (J * (t + 1))⌋₊, f z := by
    rw [← sum_image (f := f) (ZMod.val_injective _).injOn, ← sum_range]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun z _ => mem_range.2 (z.val_lt.trans_le a)) fun _ _ _ => l _
  have := pow_pos p.2.pos J; have := this.trans_le a
  simp only [Weight.map_apply, Weight.uniform_apply, ZMod.card, Fintype.card_fin]
  grw [‹∑ _, _ ≤ _›, b]
  exacts [le_of_eq (by field_simp), sum_nonneg fun _ _ => l _]

theorem eventually_linear_le (a b : ℝ) : ∀ᶠ t : ℝ in atTop, a * t + b ≤ t ^ 2 := by
  filter_upwards [eventually_ge_atTop (a + 1), eventually_ge_atTop b, eventually_ge_atTop 0] with t _ _ _ using by nlinarith

theorem eventually_columns {u : _ → _ → ℝ} {D : RayPrime → G → (Fin n → ℕ) → ℝ} (h : ∀ᶠ p in cofinite, Below p J (u p) (D p)) (j : 0 < J)
    (b : Bdd fun z : _ × _ => u z.1 z.2) (m : ∀ p k, Measurable (D p · k)) (i : ∀ p k, Bdd (D p · k)) (pos : ∀ p B k, 0 ≤ D p B k)
    (small : ∀ ε > 0, ∀ᶠ t in atTop, ∀ k : Fin n → ℕ, (∀ r, k r ≤ exp (t ^ 2)) → (primeSum t fun p => ∫ B, D p B k ∂standard (exp (t ^ 2))) ≤ ε) (e : 0 < ε) :
    ∀ᶠ t in atTop, (primeSum t fun p => columnLaw p n (u p)) ≤ ε := by
  obtain ⟨C, o, b⟩ := b.exists_pos
  obtain ⟨η, hη, tiny⟩ := exists_pos_mul_lt e (9 * fldDeg * (1 + 2 * C) + C * exp J ^ n)
  obtain ⟨t₀, large⟩ := ((Lattices.eventually_standard (2 * J) hη).and (eventually_ge_atTop 1)).exists_forall_of_atTop
  let v (t : ℝ) := (uniform (Fin ⌊exp (J * (t + 1))⌋₊)).map Fin.val
  have := primeSum_mono (f := fun _ p => columnLaw p n (u p))
    (g := fun t p => (1 + 2 * C) * η + C * exp J ^ n / η * (v t).pow n fun k => ∫ B, D p B k ∂standard (exp (t ^ 2))) <| by
    filter_upwards [h, eventually_prime_ge J, eventually_div_prime (n + 2) hη, tendsto_log_prime.eventually_ge_atTop (t₀ + 1)] with p h le div far t mem
    obtain ⟨lo, hi⟩ := mem_primesIn.1 mem
    obtain ⟨r, one⟩ := large t (by linarith)
    replace r := r (p.asIdeal ^ J) (pow_ne_zero _ p.ideal.ne_bot) (by rw [← log_le_iff_le_exp (by simp [RankTwoForms.prime_pos p])]; simp; nlinarith [J.cast_nonneg (α := ℝ)]) 1 (by simp; positivity)
    simp only [dil_one, mul_one, Measure.map_id'] at r
    have := r.1
    grw [h.mean_le j le r (fun z => b (p, z)) (m p) (fun k => (i p k).integrable (m p k).aestronglyMeasurable) (pos p) hη, div,
      pow_le_mul (v := v t) (exp_pos J).le (uniform_le_mul J mem) n _ fun _ => integral_nonneg fun _ => pos ..]
    apply le_of_eq; ring
  filter_upwards [this, small (η * η) (by positivity), eventually_linear_le J J, eventually_ge_atTop 0] with t h small le _
  have : Nonempty (Fin ⌊exp (J * (t + 1))⌋₊) := ⟨0, Nat.floor_pos.2 (one_le_exp (by positivity))⟩
  grw [h, Weight.map_add, Weight.const, Weight.const_mul, IsFinite.comm ((v t).pow n), mass_primeSum, Weight.map_pow, Weight.map_apply,
    Weight.le_const _ (fun k => small _ fun r => ?_) (.of_finite _), ← tiny]
  · apply le_of_eq; field_simp
  · grw [(k r).2, Nat.floor_le (exp_pos _).le, mul_add_one, le]

end RankTwoForms.Points.Levels
