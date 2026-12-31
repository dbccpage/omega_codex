import Gln.GaussianModel.RankTwo.Square.Crossings.Vanishing
import Gln.GaussianModel.RankTwo.Square.Crossings.LocalLength

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Crossings GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs Filter Topology MeasureTheory Set
open Real (exp log)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) {ε : ℝ}

private theorem markov {D : PrimeDivisors L RayPrime} {p B} {g : L.Place → ℝ} (m : MeasurableSet B) (i : Integrable g) (n : ∀ v, 0 ≤ g v)
    (h : ∀ᵐ v, v ∈ B → order (D.div p) v ≤ g v) : placesOver D p B ≤ .ofReal (∫ v, g v) := by
  rw [placesOver, withDensity_apply _ m, ofReal_integral_eq_lintegral_ofReal i (.of_forall n)]
  exact (setLIntegral_mono_ae' m (h.mono fun _ h m => ENNReal.ofReal_le_ofReal (h m))).trans (setLIntegral_le_lintegral ..)

theorem tendsto_ord_nonpos : Tendsto (fun p => placesOver Θ.primes p {v | Q.orbitOrd p v ≤ 0}) cofinite (𝓝 0) := by
  simpa using likely_iff.1 Q.likely_orbitOrd_pos

theorem exists_le_ord (e : 0 < ε) : ∃ c > 0, ∀ᶠ p in cofinite,
    placesOver Θ.primes p {v | 0 < Q.orbitOrd p v ∧ Q.orbitOrd p v ≤ c * order (Θ.primes.div p) v} ≤ .ofReal (20 * ε) := by
  obtain ⟨F, one, -⟩ := Q.curve.square.exists_factor_eq countable_empty one_pos
  let K t := F.K (disc posFlow 1 (1 / 8) t)
  obtain ⟨Y, y, near⟩ : ∃ Y, Q.curve.Expr Y ∧ dist Y (K 0) ≤ ε :=
    let ⟨Y, y, t⟩ := Class.closure_iff_seq.1 (F.alg_K _); let ⟨n, h⟩ := (t.eventually (Metric.closedBall_mem_nhds _ e)).exists; ⟨Y n, y n, h⟩
  obtain ⟨b, -, C, con⟩ := Q.lipschitz_code.tr y
  obtain ⟨h, pos, small⟩ := exists_pos_mul_lt e C
  obtain ⟨x, lt⟩ := exists_gt (exp (1 / 8) * (1 + 1))
  have x₀ : 0 < x := lt.trans' (by positivity)
  refine ⟨h / 2 / x, by positivity, (con h pos).mono fun p con => ?_⟩
  have l := log_prime_pos p
  have d : 0 ≤ (h * log p) • Θ.primes.div p := smul_nonneg (by positivity) (Θ.primes.div_nonneg p)
  have i := integrable_order ((h * log p) • Θ.primes.div p)
  replace con : distAt ((h * log p) • Θ.primes.div p) (Q.curve.tr (posFlow.of p.frob) Y) Y ≤ ε := by simpa using (con 1 1 le_rfl).trans small.le
  have bound : excMod (order ((h * log p) • Θ.primes.div p)) (K (log p)) (K 0) ≤ h * log p * (5 / 2 * ε) := by
    have t : Q.curve.tr (posFlow.of p.frob) (K 0) = K (log p) := by simp [K, tr_disc]
    have m := mul_distAt_eq d (b (posFlow.of p.frob)) (Q.curve.isBundle_of_expr y)
    grw [excMod_le i (.of_forall (order_nonneg _)) _ _ (Q.curve.tr (posFlow.of p.frob) Y) Y, excMod_eq i (.of_forall (order_nonneg _)) (b _) (Q.curve.isBundle_of_expr y),
      ← t, (Q.curve.tr _).exc_apply_apply (F.alg_K _) (Q.curve.alg_of_expr y), integral_order d]
    simp only [map_smul, Θ.primes.divisorDegree_div, smul_eq_mul, mul_one, Q.curve.rk_tr] at m ⊢
    grw [excess_le_dist₂, excess_le_dist₂, dist_comm, near]
    linarith [mul_le_mul_of_nonneg_left con (mul_pos pos l).le]
  have m₁ := Q.measurable_orbitOrd p; have m₂ := measurable_order (Θ.primes.div p)
  refine (markov (by measurability) ((integrable_excessUpToDepth (K (log p)) (K 0) i).div_const (h * log p / 8)) (fun v => div_nonneg (excessUpToDepth_nonneg ..) (by positivity)) ?_).trans
    (ENNReal.ofReal_le_ofReal (by rw [integral_div, div_le_iff₀ (by positivity)]; exact bound.trans_eq (by ring)))
  filter_upwards [Q.ae_onOrbit p, order_smul (Θ.primes.div_nonneg p) (mul_pos pos l).le] with v o s ⟨q, le⟩
  have r t : IsProfile (disc posFlow 1 (1 / 8) t) := isProfile_band zero_le_one
  have m t : Rules.mass (disc posFlow 1 (1 / 8) t) = 1 / 4 := by rw [mass_intervalSlab] <;> linarith
  have w s t : Rules.mass (disc posFlow 1 (1 / 8) s ⊔ disc posFlow 1 (1 / 8) t) ≤ F.width :=
    le_of_add_le_of_nonneg_left ((Rules.mass_sup_add_inf (r s) (r t)).trans_le (by rw [m, m, one]; norm_num)) (Rules.mass_nonneg ((r s).inf (r t)))
  have full := excAt_kernel F (r 0) (r (0 + log p)) (w ..) v (log p * Q.orbitOrd p v * (x * exp 0))
  rw [(o q).crossTail_disc zero_le_one zero_le_one (by norm_num) lt, m, one, Nat.cast_one, one_mul, zero_add (log p), Real.exp_zero, mul_one] at full
  replace le := mul_le_mul_of_nonneg_left ((le_div_iff₀ x₀).1 (le.trans_eq (div_mul_eq_mul_div ..))) l.le
  have n : 0 ≤ log p * Q.orbitOrd p v * x := by positivity
  have k := (excTo_sub_mem (K (log p)) (K 0) v (b := h * log p * order (Θ.primes.div p) v) n (by linarith)).1
  rw [full] at k
  rw [s, le_div_iff₀ (by positivity)]; linarith [excessUpToDepth_nonneg (K (log p)) (K 0) v (log p * Q.orbitOrd p v * x)]

theorem ord_comparable {ε} (e : 0 < ε) :
    ∃ c > 0, ∀ᶠ p in cofinite, placesOver Θ.primes p {v | Q.orbitOrd p v / order (Θ.primes.div p) v ∉ Icc c c⁻¹} ≤ ε := by
  obtain ⟨δ, -, d, lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 e
  replace d : 0 < δ / 22 := by simpa using d
  obtain ⟨c, pos, h⟩ := Q.exists_le_ord d
  refine ⟨_, lt_min pos d, ?_⟩
  filter_upwards [h, Q.tendsto_ord_nonpos.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 d)), Q.eventually_hasOrbit] with p h₁ h₂ orbit
  have h₃ := markov (D := Θ.primes) (p := p) (measurableSet_le (measurable_order _) ((Q.measurable_orbitOrd p).const_mul (δ / 22)))
    ((Q.integrable_orbitOrd p).const_mul _) (fun v => mul_nonneg d.le (Q.orbitOrd_nonneg ..)) (.of_forall fun _ h => h)
  rw [integral_const_mul, orbit.integral_eq] at h₃
  refine (measure_mono fun v m => ?_).trans (((measure_union_le ..).trans (add_le_add h₁ ((measure_union_le ..).trans (add_le_add h₂ h₃)))).trans (le_trans ?_ lt.le))
  · by_contra n
    simp only [mem_union, mem_ofPred_eq, not_or, not_le, not_and] at n
    have o := (mul_pos d n.2.1).trans n.2.2
    refine m ⟨min_le_of_left_le ((le_div_iff₀ o).2 (n.1 n.2.1).le), ?_⟩
    rw [← inv_div]; exact inv_anti₀ (lt_min pos d) (min_le_of_right_le ((le_div_iff₀ n.2.1).2 n.2.2.le))
  rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add]; gcongr; all_goals linarith

instance crossings : Q.Crossings := by
  have h p := (Q.exists_unit p).choose_spec
  have e p := (h p).2.2.1; have o p := (h p).2.2.2
  have i p (h : Q.HasOrbit p) : ∫ v, (Q.exists_unit p).choose v = log p := by rw [← integral_congr_ae (e p), integral_const_mul, h.integral_eq, mul_one]
  refine ⟨fun x => (Q.exists_unit x.1).choose x.2, fun _ => (h _).1 _, fun p => (h p).2.1, fun p => ((Q.integrable_orbitOrd p).const_mul _).congr (e p),
    Q.eventually_hasOrbit.mono i, fun p => ?_, fun a b => (o _ _ a).prime_eq (o _ _ b), fun ε h => ?_,
    fun F _ _ _ _ _ _ k pos => (o _ _ pos).vanishes_K F k, fun F x χ ψ φ w a pos c q p b d l le z => ?_⟩
  · by_cases h : Q.HasOrbit p
    exacts [(i p h).le, (integral_congr_ae (e p)).ge.trans (by simp [orbitOrd, h, (log_prime_pos p).le])]
  · refine (Q.ord_comparable h).imp fun c => .imp_right fun h => h.mono fun p => le_trans (measure_mono_ae ((withDensity_absolutelyContinuous ..).ae_le ?_))
    filter_upwards [e p] with v e (m : _ ∉ _)
    rwa [← e, mul_div_mul_left _ _ (log_prime_pos p).ne'] at m
  rw [mass_add (c.add q) p, mass_add c q] at l
  rw [F.excTo_K_T c q p l le z, sub_sub_cancel]
  exact (o _ _ pos).crossTo_le q p b d z

theorem onOrbit {p v} : 0 < Q.unit (p, v) → Q.OnOrbit p v (Q.unit (p, v)) := (Q.exists_unit p).choose_spec.2.2.2 v

theorem ae_unit (p : RayPrime) : ∀ᵐ v, Q.unit (p, v) = log p * Q.orbitOrd p v := (Q.exists_unit p).choose_spec.2.2.1.symm

end RankTwoForms.Square
