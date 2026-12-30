import Gln.GaussianModel.RankTwo.Automorphic.Covers.Traces
import Gln.GaussianModel.RankTwo.Arithmetic.GeometricHypotheses

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Zeros Filter Topology MeasureTheory ComplexConjugate
open Automorphic (Place pnorm primeSum degOne MeanSquare IsTrace)
open Complex (I)
variable {τ : Maass.Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {Fr : RayPrime → Z} {σ : URep Z}

namespace Glue

theorem eventually_ideal {Q : RayPrime → Prop} (h : ∀ᶠ p in cofinite, Q p) : ∀ᶠ v in degOne Fld, ∃ p, Q p ∧ p.ideal = v :=
  Automorphic.eventually_degOne.2 <| (datum.cofinite.union ((eventually_cofinite.1 h).image RayPrime.ideal)).eventually_cofinite_notMem.mono
    fun v n p => ⟨⟨_, p, ⟨v, by_contra fun m => n (.inl ⟨p, m⟩)⟩, rfl⟩, by_contra fun q => n (.inr ⟨_, q, rfl⟩), rfl⟩

theorem primeSum_eq {E : Type} [AddCommGroup E] [Module ℝ E] (ℓ) (g : Place Fld → E) :
    ∀ᶠ P in atTop, primeSum ℓ P g = ∑ p ∈ primesIn ℓ P, (Real.log p / p) • g p.ideal :=
  (Automorphic.eventually_primeWindow (eventually_ideal (.of_forall fun _ => trivial))).mono fun P h => .symm <|
    Finset.sum_nbij (t := Automorphic.primeWindow _ ℓ P) RayPrime.ideal (fun p => by simp [Automorphic.mem_primeWindow, p.2]) RayPrime.ideal_injective.injOn
      (fun v m => by obtain ⟨p, -, rfl⟩ := h ℓ v m; exact ⟨p, by simpa using (Automorphic.mem_primeWindow.1 m).2, rfl⟩) (by simp)

theorem squares (F : N.AreClasses Fr) (irr : σ.Irreducible) {ℓ} (l : 0 < ℓ) :
    Tendsto (fun P => ∑ p ∈ primesIn ℓ P, Real.log p / p * ‖σ.char (Fr p)‖ ^ 2) atTop (𝓝 ℓ) := by
  let w (p : RayPrime) := Real.log p / p * ‖σ.char (Fr p)‖ ^ 2
  have pos (p) : 0 ≤ w p := by positivity
  have lim (φ : ContDiffBump (ℓ / 2)) :
      Tendsto (fun P => ∑ p ∈ primesIn (2 * φ.rOut) (P + ℓ / 2 - φ.rOut), w p * φ (Real.log p - P)) atTop (𝓝 (∫ x, φ x)) := by
    have one : ∫ g, ‖σ.char g‖ ^ 2 ∂haar Z = 1 := Complex.ofReal_injective <| by
      simpa [← integral_complex_ofReal, Complex.mul_conj'] using irr.integral_char irr
    have := F.chebotarev (fun z => φ (Z.pos z) * ‖σ.char z‖ ^ 2) ((φ.continuous.comp Z.continuous_pos).mul (by fun_prop))
      (.intro (Z.isCompact_preimage_pos φ.hasCompactSupport) fun z n => by simp [image_eq_zero_of_notMem_tsupport n])
      fun x y => by simp [σ.char_comm x y, add_comm]
    rw [integral_pos_mul _ (by simp), one, mul_one] at this
    refine this.congr fun P => .trans (tsum_congr fun p => by simp [w, F.pos, sub_eq_add_neg]; ring) (tsum_eq_sum fun p n => ?_)
    rw [φ.zero_of_le_dist (not_lt.1 fun d => n ?_), mul_zero]
    have := abs_lt.1 (Real.dist_eq .. ▸ d); exact mem_primesIn.2 ⟨by linarith, by linarith⟩
  refine tendsto_order.2 ⟨fun m h => ?_, fun m h => ?_⟩
  · obtain ⟨r, a, b⟩ := exists_between (max_lt h l)
    obtain ⟨a, z⟩ := max_lt_iff.1 a
    let φ : ContDiffBump (ℓ / 2) := ⟨r / 2, ℓ / 2, half_pos z, by linarith⟩
    have : 2 * (r / 2) ≤ _ := (Real.volume_real_closedBall φ.rIn_pos.le).ge.trans (φ.measure_closedBall_le_integral volume)
    refine ((lim φ).eventually_const_lt (u := m) (by linarith)).mono fun P h => h.trans_le ?_
    rw [show φ.rOut = ℓ / 2 from rfl, mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right]
    exact Finset.sum_le_sum fun p _ => mul_le_of_le_one_right (pos p) φ.le_one
  · obtain ⟨r, a, b⟩ := exists_between h
    let φ : ContDiffBump (ℓ / 2) := ⟨ℓ / 2, r / 2, half_pos l, by linarith⟩
    have : _ ≤ 2 * (r / 2) := (φ.integral_le_measure_closedBall volume).trans_eq (Real.volume_real_closedBall φ.rOut_pos.le)
    refine ((lim φ).eventually_lt_const (u := m) (by linarith)).mono fun P h => h.trans_le' <| .trans (Finset.sum_le_sum fun p m => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (fun p m => ?_) fun p _ _ => mul_nonneg (pos p) φ.nonneg) <;> obtain ⟨c, d⟩ := mem_primesIn.1 m
    · rw [φ.one_of_mem_closedBall (show |Real.log p - P - ℓ / 2| ≤ ℓ / 2 from abs_le.2 ⟨by linarith, by linarith⟩), mul_one]
    · rw [show φ.rOut = r / 2 from rfl]; exact mem_primesIn.2 ⟨by linarith, by linarith⟩

theorem tight {a : RayPrime → ℝ} {b : Place Fld → ℂ} (e : ∀ p : RayPrime, ‖b p.ideal‖ = |a p|) (h : Automorphic.Tight b) : Arithmetic.Tight a :=
  ⟨h.1.imp fun _ h => h.mp ((primeSum_eq 1 _).mono fun _ k => by rw [k]; simp [e]), h.2.imp fun _ => .imp fun _ => .imp_right fun h =>
    h.mp ((primeSum_eq 1 _).mono fun _ k => by rw [k]; simp [e, Finset.sum_filter])⟩

end Glue

theorem correlates_traces [Integers.Large L] {W : Maass.AllFields τ L} (Γ : RayClassTheory.Ground W) (O : Θ.Over) (old : O.old = Γ.Θ)
    (div : O.div = RayClassTheory.primeDiv W datum.emb) [Automorphic.HasTempered] {a : RayPrime → ℝ} {θ : AddChar LogLeg Circle} {b : Place Fld → ℂ}
    (phase : Continuous θ) (e : ∀ p : RayPrime, (a p : ℂ) * θ p.leg.log = b p.ideal)
    (geo : Arithmetic.Tight a → ∀ θ : AddChar LogLeg Circle, Continuous θ →
      (Arithmetic.CorrelatesWithTrace Θ fun p => a p * θ p.leg.log) ∧ ¬Arithmetic.Opposite Θ fun p => a p * θ p.leg.log)
    (tight : Automorphic.Tight b) : (Automorphic.traces Γ datum.emb).CorrelatesWithTrace b := by
  replace geo := geo (Glue.tight (by simp [← e]) tight)
  obtain ⟨Z, N, Fr, σ, F, irr, dim, no⟩ := (geo θ⁻¹ (phase.comp continuous_neg)).1
  obtain ⟨t, tr⟩ : ∃ t : Place Fld → ℂ, ∀ p : RayPrime, t p.ideal = σ.char (Fr p) :=
    ⟨_, RayPrime.ideal_injective.extend_apply (σ.char ∘ Fr) 0⟩
  refine ⟨σ.dim, dim, t, (?_ : Automorphic.IsTrace Γ.Θ (RayClassTheory.primeDiv W datum.emb) σ.dim t), irr.dim_pos, fun ℓ l => ?_, ?_, fun two s h => ?_⟩
  · obtain ⟨Z', M, P, ρ, h⟩ := F.base.exists_part O F.lie
    have c := Automorphic.isChar_trace σ.hom σ.continuous σ.mem_unitary
    rw [← old, ← div]
    refine ⟨Z', M, P, _, c.comp ρ.toMonoidHom ρ.continuous, (Automorphic.degOne_iff.1 (Glue.eventually_ideal h)).mono ?_⟩
    rintro ⟨_, _⟩ ⟨p, j, rfl⟩
    exact ((tr p).trans (c.eq_of_isConj j)).symm
  · rw [mul_one]
    exact (Glue.squares F.base irr l).congr' ((Glue.primeSum_eq ℓ (‖t ·‖ ^ 2)).mono fun _ k => by simp [k, tr])
  · simp only [Arithmetic.Cancels, Metric.tendsto_nhds, not_forall, not_eventually, not_lt, dist_zero_right] at no
    obtain ⟨ℓ, m, c, pos, h⟩ := no
    refine ⟨ℓ, m.1, c, pos, h.mp ((Glue.primeSum_eq ℓ _).mono fun _ k h => h.trans_eq (congrArg _ (k.trans (Finset.sum_congr rfl fun p _ => ?_)).symm))⟩
    simp only [tr, ← e, Complex.real_smul, map_mul, AddChar.inv_apply', Circle.coe_inv_eq_conj, Complex.conj_ofReal]; ring
  · refine (geo ⟨fun x => θ x * .exp (-s * x.1), by simp, by simp [mul_add, θ.map_add_eq_mul, mul_mul_mul_comm]⟩
      (by exact phase.mul (Circle.exp.continuous.comp (continuous_fst.const_mul (-s))))).2 ⟨Z, N, Fr, σ, F.lie, F.base, irr, two, (mul_zero (1 : ℝ) ▸ h 1 one_pos).congr'
      ((Glue.primeSum_eq 1 _).mono fun _ k => k.trans (Finset.sum_congr rfl fun p _ => congrArg (fun x : ℝ => Real.log p / p * x ^ 2) ?_))⟩
    beta_reduce
    rw [← mul_one ‖_ + σ.char _‖, ← Complex.norm_exp_ofReal_mul_I (s * Real.log p), ← norm_mul, add_mul]
    simp [tr, ← e, Complex.cpow_def_of_ne_zero, p.2.ne_zero, mul_assoc]; ring_nf

end RankTwoForms
