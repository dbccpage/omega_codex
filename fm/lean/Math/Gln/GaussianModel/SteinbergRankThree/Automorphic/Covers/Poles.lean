import Gln.GaussianModel.SteinbergRankThree.Automorphic.Covers.EulerFactors
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Conductor.Basic
import Gln.GaussianModel.RankTwo.Automorphic.Primes.HeckeResidues
import Gln.GaussianModel.RankTwo.Automorphic.Primes.ConvolutionPole

noncomputable section

namespace SteinbergRankThree.Analysis.Covers

open NumberField Filter Topology Finset Real ComplexConjugate Automorphic Automorphic.Local Automorphic.Conductor GaussianFoundations.HeckeCharacters₂
open Complex (I)

variable {F G : Type} [Field F] [NumberField F] [Group G] [TopologicalSpace G] {f χ : G → ℂ} {d : ℕ}

theorem residue_le_mean {g : Place F → ℝ} {r m c} (k : Residue (g ·) 0 r) (p : ∀ v, 0 ≤ g v) (h : HasMean g m) (pos : 0 ≤ c) (lt : m < c) : r.re ≤ c := by
  obtain ⟨U, le⟩ := eventually_atTop.1 (((h.comp tendsto_exp_atTop).eventually_le_const lt).and (eventually_ge_atTop 1))
  have one := (le U le_rfl).2
  obtain ⟨B, l, a, b⟩ := k
  have T := ((tendsto_id.mono_left nhdsWithin_le_nhds).mul (((Complex.continuous_re.tendsto _).comp (a.comp (x := 𝓝[>] 0)
    ((Complex.continuous_ofReal.tendsto' 0 ((0 : ℝ) * I) (by simp)).inf (by simp)))).sub_const (c * U))).const_add r.re
  rw [zero_mul, add_zero] at T
  refine le_of_tendsto T (eventually_nhdsWithin_of_forall fun x (o : 0 < x) => ?_)
  suffices e : (r / (x - (0 : ℝ) * I) + B x).re ≤ c * (x⁻¹ + U) by simp at e ⊢; field_simp at e; linarith
  refine hasSum_le_of_sum_le (Complex.hasSum_re (b x o)) fun P => ?_
  let N (v : Place F) := ⌊log (pnorm v)⌋₊
  let w v := log (pnorm v) / pnorm v * g v
  let y := exp (-x)
  have lt : y < 1 := by simpa [y]
  have gap := sub_pos.2 lt
  have geo := hasSum_geometric_of_lt_one (exp_nonneg _) lt
  have tail (j : ℕ) : HasSum (fun n => if j ≤ n then y ^ n else 0) ((1 - y)⁻¹ * y ^ j) := (hasSum_nat_add_iff' j).1 <| by
    rw [sum_eq_zero fun n m => ite_eq_right (mem_range.1 m).not_ge]; simpa [pow_add] using geo.mul_right (y ^ j)
  have key := hasSum_le (fun n => ?_) (hasSum_sum (s := P) fun v _ => (tail (N v)).mul_left (w v))
    (((hasSum_coe_mul_geometric_of_norm_lt_one (r := y) (by simpa [y])).add (geo.mul_left U)).mul_left c)
  · calc _ ≤ (1 - y) * ∑ v ∈ P, w v * ((1 - y)⁻¹ * y ^ N v) := ?_
      _ ≤ c * (y / (1 - y) + U) := by grw [key]; exact le_of_eq (by simp only [y] at gap ⊢; field_simp)
      _ ≤ _ := by
        gcongr; rw [div_le_iff₀ gap]; simp only [y, exp_neg]; field_simp; linarith [add_one_le_exp x]
    rw [mul_sum]; refine sum_le_sum fun v _ => ?_
    rw [mul_left_comm, mul_inv_cancel_left₀ gap.ne', ← exp_nat_mul, mul_right_comm _ (g v)]
    norm_cast; rw [Complex.re_mul_ofReal, Complex.ofReal_re]
    have := p v
    gcongr ?_ * exp ?_ * _
    · unfold primeWeight; split_ifs; exacts [le_rfl, (weight_pos v).le]
    · nlinarith [show N v ≤ log (pnorm v) from Nat.floor_le (log_natCast_nonneg _)]
  simp only [mul_ite, mul_zero, ← sum_filter, ← sum_mul]
  rw [← add_mul, ← mul_assoc, mul_comm c]; gcongr
  have le := (le (n + U) (by simp)).1
  rw [Function.comp, log_exp, smul_eq_mul, inv_mul_le_iff₀ (by positivity)] at le
  refine (sum_le_sum_of_subset_of_nonneg (fun v m => mem_primes.2 ((log_le_iff_le_exp (pnorm_pos v)).1 ?_)) fun v _ _ => mul_nonneg (weight_pos v).le (p v)).trans le
  grw [← one, ← (mem_filter.1 m).2]; exact (Nat.lt_floor_add_one _).le

theorem isChar_adjoint (h : IsChar 2 f) : IsChar 3 (f * star f - 1) := by
  obtain ⟨s, k, sym⟩ := Curve.exists_symmetric h 2
  have roots := h.exists_roots
  obtain ⟨ρ, c, u, t⟩ := h
  have det : IsChar 1 fun g => (ρ g).det := isChar_one_iff.2 ⟨by fun_prop, fun g => CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary (u g)), by simp⟩
  refine (k.mul det.star).of_eq rfl fun g => ?_
  obtain ⟨α, β, a, b, e⟩ := roots g
  have e₁ : f g = α + β := by simpa using e 1
  have e₂ : (ρ g).det = α * β := calc
    _ = (f g ^ 2 - f (g ^ 2)) / 2 := by simp [← t, sq, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply]; ring
    _ = _ := by rw [e, e₁]; ring
  have : α ≠ 0 ∧ β ≠ 0 := by constructor <;> rintro rfl <;> simp at a b
  simp [sym g α β e₁ (e 2), sym_two, e₁, e₂, ← Complex.inv_eq_conj, a, b]; field_simp [this.1, this.2]; ring

variable [MeasurableSpace G] [OpensMeasurableSpace G] (W : Weil F G)

open GaussianFoundations.Zeros.LFun in
theorem euler_char (h : IsChar d f) : Euler (f <| W.Fr ·) fun s => Complex.exp (LSeries (GaussianFoundations.Zeros.LFun.logCoeff (W.terms f)) s) := by
  obtain ⟨b, le, sum, -, large⟩ := exists_traces W h
  replace le := le isChar_one
  replace sum := mul_one f ▸ sum isChar_one
  let g := onPrimes (f <| W.Fr ·)
  have S (σ : ℝ) (l : 1 < σ) : Summable fun v => ‖g v‖ / (pnorm v : ℝ) ^ σ :=
    (((summable_ideals F l).comp_injective IsDedekindDomain.HeightOneSpectrum.asIdeal_injective).mul_left (d : ℝ)).of_nonneg_of_le (fun _ => by positivity)
      fun v => mul_le_mul_of_nonneg_right (by simp only [g, onPrimes]; split_ifs <;> simp [h.norm_le]) (by positivity)
  let c (x : Power F) := b 1 x / (x.2 : ℕ) - if x.2 = 1 then g x.1 else 0
  have rest : Summable fun x => ‖c x‖ / (size x : ℝ) ^ (3 / 4 : ℝ) := by
    refine (((Primes.higher (F := F) (σ := 3 / 4) (by norm_num)).comp_injective (Function.injective_id.prodMap PNat.natPred_injective)).mul_left
      (d : ℝ)).of_norm_bounded_eventually ?_
    filter_upwards [((eventually_cofinite.1 large).prod (Set.finite_singleton (1 : ℕ+))).eventually_cofinite_notMem] with ⟨v, k⟩ n
    rw [norm_of_nonneg (by positivity)]
    simp only [Function.comp, Prod.map, id, PNat.natPred_add_one, show k.natPred = 0 ↔ k = 1 from PNat.natPred_inj (n := 1)]
    split_ifs with e
    · have := not_not.1 (not_and'.1 n e.1) (matches_trivial W) (GaussianFoundations.Statement.Hecke.primitive_of_top _ rfl)
      simp [c, g, onPrimes, e, this, values, GaussianFoundations.Statement.Hecke.one_χ v.ne_bot]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (le (v, k))) (by positivity)
    simpa [c, g, onPrimes, ← ite_and, e] using div_le_self (norm_nonneg (b 1 (v, k))) (Nat.one_le_cast.2 k.pos)
  refine ⟨S, fun s => Complex.exp (∑' x, c x / size x ^ s), fun s l => ⟨(dirichlet_deriv rest (by simp) (by linarith)).1.cexp, Complex.exp_ne_zero _⟩, fun s l => ?_⟩
  have a : HasSum (fun x : Power F => (if x.2 = 1 then g x.1 else 0) / size x ^ s) (primeSeries (f <| W.Fr ·) s) :=
    ((Prod.mk_left_injective (1 : ℕ+)).hasSum_iff (by simp +contextual [eq_comm])).1
      (((S _ l).of_norm_bounded fun v => (norm_div_cpow (s := s) (by linarith) (g v) (pnorm v)).le).hasSum.congr_fun (by simp [size]))
  simp only [c, sub_div, ((Curve.hasSum_powers le sum l).sub a).tsum_eq, ← Complex.exp_add, sub_add_cancel]

open GaussianFoundations.Zeros.LFun in
theorem residue_char (h : IsChar d f) (t) : ∃ m : ℕ, Residue (f <| W.Fr ·) t m := by
  obtain ⟨Λ, c⟩ : ∃ Λ, Completed (W.terms f) _ _ Λ := W.completed h
  obtain ⟨diff, two, -⟩ := poles_mem (W.poles f)
  have a : AnalyticAt ℂ (fun s => Λ s / Complex.exp (arch k0 (W.terms f) s + W.scale f * s)) (1 + t * I) :=
    DifferentiableOn.analyticAt (fun s p => ((c.entire s).div ((hasDerivAt_archimedean_k0 c.measurable (W.norm_terms_le h.norm_le) p).add
      (hasDerivAt_const_mul _)).differentiableAt.cexp (Complex.exp_ne_zero _)).differentiableWithinAt) ((GaussianFoundations.HeckeCharacters₂.isOpen_re 0).mem_nhds (by simp))
  have := (euler_char W h).residue (diff.analyticAt _) (fun e => two (by
    simpa using congrFun ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero _ diff.analyticAt).1 e) 2)) a fun s l => by
      simp [c.eq s l, GaussianFoundations.Motives.Conductors.logLocalFactorProduct, mul_div_assoc, ← Complex.exp_sub]
  rw [show analyticOrderNatAt (fun s => Λ s / _) _ = 0 from congrArg ENat.toNat (a.analyticOrderAt_eq_zero.2
    (div_ne_zero (fun z => by simpa using c.riemann _ z) (Complex.exp_ne_zero _))), Nat.cast_zero, sub_zero] at this
  exact ⟨_, this⟩

theorem poles_eq (h : IsChar 3 f) (mean : HasMean (fun v => ‖f (W.Fr v)‖ ^ 2) 1) (k : IsChar 1 χ) : W.poles (f * χ) = 0 := by
  refine Multiset.eq_zero_of_forall_notMem fun τ t => ?_
  obtain ⟨g, two, e⟩ : ∃ g, IsChar 2 g ∧ ∀ x, ‖f x‖ = ‖g x + 1‖ := by
    have u := (matches_power W τ).1
    refine ⟨_, (W.pole (d := 2) (h.mul k) t).mul u.star, fun x => ?_⟩
    simp [sub_mul, Complex.mul_conj', u.norm_eq, k.norm_eq]
  obtain ⟨m, a⟩ := residue_char W ((two.add two.star).add (isChar_adjoint two)) 0
  have := residue_le_mean (c := 3 / 2) ((a.add ((Primes.mean_one 0).mul 2)).congr fun v _ => by
    rw [e, Complex.ofReal_pow, ← Complex.mul_conj']; simp; ring) (fun _ => by positivity) mean (by norm_num) (by norm_num)
  simp at this; linarith [m.cast_nonneg (α := ℝ)]

end SteinbergRankThree.Analysis.Covers
