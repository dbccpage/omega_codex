import Gln.GaussianModel.RankTwo.SignComparison.Places.FrobeniusInCubes
import Gln.GaussianModel.RankTwo.SignComparison.Places.FrobeniusLimit

namespace RankTwoForms.Same.Places
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Zeros Maass Arithmetic Arithmetic.Sampling Filter Topology MeasureTheory

variable {L : Lin} [World L] [Sheaves L] [GaussianFoundations.Places L] {Θ : Integers.Theta L} {Z : Flow} {ε : ℝ}

theorem eventually_small {a : RayPrime → ℂ} (h : Tendsto (fun P => ∑ p ∈ primesIn 1 P, Real.log p / p * ‖a p‖ ^ 2) atTop (𝓝 0)) (e : 0 < ε) :
    ∀ᶠ x in inMeasure atTop (window Θ.primes 1), ‖a x.1‖ ≤ ε := by
  have t := ENNReal.tendsto_ofReal (h.div_const (ε ^ 2))
  rw [zero_div, ENNReal.ofReal_zero] at t
  refine tendsto_nhds_bot_mono' t fun P => ?_
  rw [window_apply, Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases l : ‖a p‖ ≤ ε
  · simp [l.not_gt]
  grw [prob_le_one, mul_one, ← le_of_not_ge l, mul_div_cancel_right₀ _ (by positivity)]

theorem character_eq_one (χ : AddChar LogLeg Circle) (h : ∀ u, ‖u‖ ≤ 4⁻¹ → Tendsto (fun t => (χ (t, u) : ℂ).im) atTop (𝓝 0)) (x : MainLog) :
    χ (LogLeg.ofMain x) = 1 := by
  have sq (y : LogLeg) (l : ‖y.2‖ ≤ 4⁻¹) : χ y ^ 2 = 1 := by
    have t := ((h _ l).comp (tendsto_atTop_add_const_left _ y.1 tendsto_id)).abs.add (h 0 (by simp)).abs
    have : |(χ y : ℂ).im| ≤ _ := ge_of_tendsto' t fun t => by
      rw [show χ y = χ (y.1 + t, y.2) * (χ (t, 0))⁻¹ by simp [← χ.map_neg_eq_inv, ← χ.map_add_eq_mul], Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.mul_im]
      grw [abs_add_le, abs_mul, abs_mul, Complex.abs_re_le_norm, Complex.abs_re_le_norm]; simp [add_comm]
    ext; simpa [Complex.conj_eq_iff_im.2 (by simpa using this : (χ y : ℂ).im = 0), sq] using Complex.mul_conj' (χ y)
  obtain ⟨n, l⟩ := exists_nat_gt (2 * ‖x.2‖)
  have p : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) l
  have := congrArg (· ^ n) (sq (LogLeg.ofMain ((2 * n : ℝ)⁻¹ • x)) (by
    refine max_le (?_ : ‖(2 * n : ℝ)⁻¹ • x.2‖ ≤ _) (by simp)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]; linarith))
  rwa [← pow_mul, ← χ.map_nsmul_eq_pow, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_mul, Nat.cast_two, smul_inv_smul₀ (by positivity), one_pow] at this

variable [Large L] [Nonempty Θ.Over] (C : Closure Θ) {V : Set C.G}

theorem isConj_frob {N : Cover Θ Z} {Fr} (lie : Z.Lie) (F : N.AreClasses Fr) : ∀ᶠ x in inMeasure atTop (window Θ.primes 1), ∀ u,
    (∀ {ι : Type} [Finite ι] {B : L.Sub ι}, N.field B → N.act u B = C.move x.1.leg.log (frob C x) B) → N.posn u = x.1.frob → IsConj (Fr x.1) u := by
  refine Eventually.filter_mono ((le_iSup (fun ℓ => inMeasure atTop (window Θ.primes ℓ)) 1).trans most_le_likely) ?_
  filter_upwards [F.period, N.period_unique lie, val_frob C] with x ⟨w, per, c⟩ unique h u act p
  refine unique w per u (fun ι _ X m => (congrArg _ (act m)).trans (h ι X (cover_le C N m))) ?_ ▸ c
  obtain ⟨_, rfl⟩ := isConj_iff.1 c
  simp [p, F.posn]

theorem frequent_frob (n : V ∈ 𝓝 1) : Frequent Θ {x | frob C x ∈ V} := by
  obtain ⟨Z, N, π, lie, small, sub, -⟩ := C.exists_lie (interior_mem_nhds.2 n)
  obtain ⟨r, p, near⟩ := Metric.mem_nhds_iff.1 (((isOpen_interior (s := V)).isClosed_compl.isCompact.image
    (map_continuous π)).isClosed.compl_mem_nhds (x := 1) fun ⟨g, m, e⟩ => m (small g e))
  obtain ⟨Fr, F⟩ := HasFrobenius.out N lie
  refine (frequent_leg F (div_pos p three_pos)).principal.mp ((isConj_frob C lie F).mono fun x c ⟨(l : dist _ _ < _), z⟩ =>
    interior_subset (s := V) (by_contra fun m => near ?_ ⟨_, m, rfl⟩))
  obtain ⟨k, e⟩ := isConj_iff.1 (c _ (sub.act _ _ · z) (by rw [N.toLogPosition_mul, sub.position_pi_eq_zero, add_zero, N.position_leg, ← z]; rfl))
  rw [← dist_mul_left k, ← dist_mul_right _ _ k⁻¹, e, ← N.leg_comm, mul_inv_cancel_right] at l
  rw [Metric.mem_ball, ← dist_mul_left (N.leg x.1.leg.log), mul_one]
  linarith

theorem frequent_opposite {b : RayPrime → ℝ} {θ : AddChar LogLeg Circle} (phase : Continuous θ) (h : Arithmetic.Opposite Θ fun p => b p * θ p.leg.log) :
    ∀ V ∈ 𝓝 1, ∀ ε > 0, Frequent Θ {x | frob C x ∈ V ∧ |b x.1 + 2| ≤ ε} := by
  obtain ⟨Z, N, Fr, σ, lie, F, irr, two, near⟩ := h
  obtain ⟨M, π, c, pos, act⟩ := exists_res C N
  obtain ⟨χ, cont, eq⟩ := exists_scalar M irr
  obtain ⟨ψ, cont, mul⟩ : ∃ ψ : AddChar LogLeg Circle, Continuous ψ ∧ ∀ t, χ t = ψ t * θ t :=
    ⟨χ / θ, (cont.div' phase).congr fun t => (χ.div_apply' θ t).symm, fun t => by rw [χ.div_apply', div_mul_cancel]⟩
  have key : ∀ V ∈ 𝓝 1, ∀ ε > 0, Frequent Θ {x | frob C x ∈ V ∧ ‖b x.1 + 2 * (ψ x.1.leg.log : ℂ)‖ ≤ ε} := fun V v ε e => by
    have o : IsOpen {g | ‖2 - σ.char (π g)‖ < ε / 2} := isOpen_lt (by fun_prop) continuous_const
    refine (frequent_frob C (inter_mem v (o.mem_nhds (by simpa [URep.char, show Fintype.card σ.ι = 2 from two])))).principal.mp ?_
    filter_upwards [isConj_frob C lie F, eventually_small near (half_pos e)] with x c s ⟨m, z⟩
    obtain ⟨k, q⟩ := isConj_iff.1 (c _ (act _ _ z) (by rw [N.toLogPosition_mul, N.mem_ker.1 (π _).2, zero_add, pos, ← z]; rfl))
    have : σ.char (Fr x.1) = χ x.1.leg.log * σ.char (π (frob C x)) := by
      rw [← inv_mul_cancel_left k (Fr _), σ.char_comm, q]; simp [URep.char, eq]
    refine ⟨m.1, le_trans (le_of_eq ?_) ((norm_add_le_of_le s (a₂ := χ x.1.leg.log * (2 - σ.char (π (frob C x)))) (by simpa using le_of_lt m.2)).trans (add_halves ε).le)⟩
    rw [← mul_one ‖_‖, ← (θ x.1.leg.log).norm_coe, ← norm_mul, this, mul, Circle.coe_mul]; congr 1; ring
  suffices ∀ t, ψ (LogLeg.ofMain t) = 1 from fun V v ε e => (key V v ε e).principal.mp <| .of_forall fun x ⟨⟨m, l⟩, z⟩ => ⟨m, by
    rw [show x.1.leg.log = LogLeg.ofMain (LogLeg.main x.1.leg.log) from Prod.ext rfl (Prod.ext rfl z), this, Circle.coe_one, mul_one] at l; exact_mod_cast l⟩
  refine character_eq_one ψ fun u n => Metric.tendsto_nhds.2 fun ε e => ?_
  obtain ⟨c, p, many⟩ := key _ univ_mem ε e
  obtain ⟨δ, d, short⟩ := Metric.continuous_iff.1 (continuous_subtype_val.comp cont) 0 _ (half_pos e)
  obtain ⟨η, q, l⟩ := exists_between (lt_min d (inv_pos.2 four_pos))
  rw [lt_min_iff] at l
  filter_upwards [many η ⟨q, l.2.le⟩ u n] with t k
  obtain ⟨r, m, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (windowOn_apply Θ .. ▸ ((ENNReal.ofReal_pos.2 (by positivity)).trans_le k).ne')
  obtain ⟨v, -, k⟩ := nonempty_of_measure_ne_zero (right_ne_zero_of_mul ne)
  have s : dist (ψ ((t, u) - r.leg.log) : ℂ) (ψ 0) < _ := short _ (by rw [dist_zero_right]; exact (norm_le_of_mem m).trans_lt l.1)
  rw [dist_eq_norm, ← mul_one ‖_‖, ← (ψ r.leg.log).norm_coe, ← norm_mul, sub_mul] at s
  simp only [← Circle.coe_mul, ← ψ.map_add_eq_mul, sub_add_cancel, zero_add] at s
  replace s := (Complex.abs_im_le_norm _).trans_lt s
  replace k := (Complex.abs_im_le_norm _).trans k
  simp at s k ⊢; grind

end RankTwoForms.Same.Places
