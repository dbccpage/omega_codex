import Gln.GaussianModel.SteinbergForms.TrueCovers.Spin.VerticalLineFiniteness
import Gln.GaussianModel.FiniteCovers.InfinitePlace.LocalMap

noncomputable section
namespace SteinbergForms.Actual
open Filter Topology Complex MeasureTheory GaussianFoundations.Zeros.LFun QuaternionForms QuaternionForms.Cone QuaternionForms.Translations QuaternionForms.Spin QuaternionForms.Factors
open GaussianFoundations.Laurent (haarLaw)
open GaussianFoundations.Zeros (URep)
variable {Z : GaussianFoundations.Flow} {m : ℕ}

def low (m : ℕ) : Submodule ℂ (S3 → ℂ) := .span ℂ ((fun k q => (spinChar k q : ℂ)) '' Set.Iio m)

def Short {G : Type} [Group G] [TopologicalSpace G] (m : ℕ) (f : G → ℂ) : Prop := ∀ (j : S3 →ₜ* G) g, (∀ q, Commute g (j q)) → (fun q => f (g * j q)) ∈ low m

structure Probe (Z : GaussianFoundations.Flow) (m p : ℕ) where
  term : (Z → ℂ) →ₗ[ℂ] ℕ → ℂ
  twist (f) (w : ℝ → ℂ) : term (fun z => f z * w (Z.pos z)) = fun k => term f k * w (k * Real.log p)
  short {f} : Short m f → term f = 0

theorem exists_mean {X : Type} [MeasurableSpace X] (μ : Measure X) : ∃ l : (X → ℂ) →ₗ[ℂ] ℂ, ∀ f, Integrable f μ → l f = ∫ x, f x ∂μ := by
  let V : Submodule ℂ (X → ℂ) := ⟨⟨⟨{f | Integrable f μ}, Integrable.add⟩, integrable_zero ..⟩, fun c _ => Integrable.smul c⟩
  obtain ⟨l, e⟩ := LinearMap.exists_extend (p := V) (V' := ℂ) ⟨⟨fun f => ∫ x, f.1 x ∂μ, fun f g => integral_add f.2 g.2⟩, fun c f => integral_smul c f.1⟩
  exact ⟨l, fun f i => DFunLike.congr_fun e ⟨f, i⟩⟩

theorem finiteOnLine_det_one_sub_smul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {V : Submodule ℂ E} (T : V →ₗ[ℂ] V) (h : ∀ x, ‖T x‖ = ‖x‖) (p : Nat.Primes) {k : ℕ} (ne : k ≠ m) :
    FiniteZerosPolesOnLine (-m / 2) fun s => (1 - (p : ℂ) ^ (-(s + k / 2)) • T).det := by
  refine .of_entire ?_ (.of_forall fun t z => ne ?_)
  · have : NeZero (p : ℂ) := ⟨mod_cast p.2.ne_zero⟩
    simp only [← LinearMap.det_toMatrix (Module.finBasis ℂ V), map_sub, map_smul, Matrix.det_apply', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact .fun_sum fun _ _ => .const_mul (.fun_finsetProd fun _ _ => by fun_prop) _
  obtain ⟨x, e, n⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.det_eq_zero_iff_ker_ne_bot.1 z)
  have e := congrArg norm (sub_eq_zero.1 e).symm
  rw [LinearMap.smul_apply, Module.End.one_apply, norm_smul, h, mul_eq_right₀ (by simpa), norm_natCast_cpow_of_pos p.2.pos, Real.rpow_def_of_pos (mod_cast p.2.pos), Real.exp_eq_one_iff] at e
  have := (mul_eq_zero.1 e).resolve_left (log_prime_pos p).ne'
  simp at this; rify; linarith

section
variable {p : Nat.Primes} {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {j : K →* WeilGroup p × S3} (c : Continuous j) (onto : ∀ g, g ∈ j.range ↔ WeilGroup.deg g.1 = 0)
include μ c onto

set_option maxHeartbeats 600000 in
open WeilGroup (deg) in
theorem exists_finiteZerosPolesOnLine (ι : WeilGroup p × S3 →ₜ* Z) (pos : ∀ g, Z.pos (ι g) = deg g.1 * Real.log p) {θ : WeilGroup p} (d : deg θ = 1) : ∃ P : Probe Z m p, ∀ f L,
    FactorOf (WeilGroup.Basic p) (f ∘ ι) L → P.term f ∈ bounded ∧ FiniteZerosPolesOnLine (-m / 2) fun s => L s / exp (loc (P.term f) p (s + m / 2)) := by
  obtain ⟨mean, int⟩ := exists_mean μ
  obtain ⟨top, val⟩ : ∃ l : (S3 → ℂ) →ₗ[ℂ] ℂ, ∀ k, l (spinChar k ·) = if k = m then 1 else 0 :=
    have ⟨l, e⟩ := exists_mean (haarOn ⊤)
    ⟨l ∘ₗ .mulRight ℂ (spinChar m ·), fun k => (e (fun q => spinChar k q * spinChar m q) (Factors.integrable _ (by fun_prop))).trans (by
      simp only [← ofReal_mul, integral_complex_ofReal, integral_spinChar_mul]; split <;> rfl)⟩
  have degree (k : ℕ) (τ) : deg (θ ^ k * (j τ).1) = k := by have := (onto _).1 ⟨τ, rfl⟩; simp only [deg] at d this ⊢; simp [d, this]
  let T : (WeilGroup p × S3 → ℂ) →ₗ[ℂ] ℕ → ℂ := .pi fun k => mean ∘ₗ .pi fun τ => top ∘ₗ .funLeft ℂ ℂ (θ ^ k * (j τ).1, ·)
  have eq (χ k) : T χ k = mean fun τ => top fun q => χ (θ ^ k * (j τ).1, q) := rfl
  have smul {X : Type} (l : (X → ℂ) →ₗ[ℂ] ℂ) (z : ℂ) (f : X → ℂ) : l (fun x => z * f x) = z * l f := l.map_smul z f
  refine ⟨⟨T ∘ₗ .funLeft ℂ ℂ ι, fun f w => funext fun k => ?_, fun {f} h => funext fun k => .trans (congrArg mean (funext fun τ => ?_)) mean.map_zero⟩, fun f L h => ?_⟩
  · simp only [LinearMap.comp_apply, eq, LinearMap.funLeft_apply, pos, degree, mul_comm _ (w _), smul, Int.cast_natCast]
  · refine (Submodule.span_le (p := top.ker)).2 ?_ (show (fun q => f (ι (θ ^ k * (j τ).1, q))) ∈ low m from ?_)
    · rintro _ ⟨k, l, rfl⟩; exact (val k).trans (ite_eq_right (ne_of_lt l))
    simpa [← map_mul] using h (ι.comp (.inr _ _)) (ι (θ ^ k * (j τ).1, 1)) fun q => by simp [Commute, SemiconjBy, ← map_mul]
  change T (f ∘ ι) ∈ bounded ∧ FiniteZerosPolesOnLine _ fun s => L s / exp (loc (T (f ∘ ι)) p _)
  have right {s : ℂ} (l : 1 < s.re) : 0 < (s + m / 2).re := by simp; positivity
  generalize f ∘ ι = χ at h
  clear_value T
  induction h with
  | zero => simpa using FiniteZerosPolesOnLine.one
  | neg _ h => exact ⟨by simpa using h.1, h.2.inv.congr fun s _ => by rw [map_neg, ← neg_one_smul ℂ, loc_smul]; simp [exp_neg, inv_mul_eq_div]⟩
  | add _ _ h k => exact ⟨by simpa using add_mem h.1 k.1, (h.2.mul k.2).congr fun s l => by
      rw [map_add, loc_add p h.1 k.1 (right l), exp_add]; exact mul_div_mul_comm ..⟩
  | basic b =>
    obtain @⟨V, _, _, _, π, n, η, u, e⟩ := b
    let ρ := π.toInvariants (WeilGroup.inertia p)
    have same (w) (k : ℕ) (d : deg w = k) : ρ w = ρ η ^ k := by
      rw [← map_pow, ← mul_inv_cancel_left (η ^ k) w, map_mul]
      ext x : 1
      exact congrArg (ρ _) (Subtype.ext (x.2 ⟨_, show deg ((η ^ k)⁻¹ * w) = 0 by simp only [deg] at d e ⊢; simp [d, e]⟩))
    obtain rfl | ne := eq_or_ne n m
    · obtain ⟨le, det⟩ := isometry_factor (p := p) (ρ η) fun x => u.norm η x.1
      rw [show T _ = fun k => (ρ η ^ k).trace ℂ _ from funext fun k => ?_]
      · exact ⟨le, FiniteZerosPolesOnLine.one.congr fun s l => (div_eq_one_iff_eq (exp_ne_zero _)).2 (det _ (right l))⟩
      simp only [eq, smul, val, ite_true, mul_one]
      rw [int _ (Factors.integrable _ (u.continuous_trace.comp' (c.fst.const_mul _))), ← same _ k (degree k 1)]
      simpa [-map_mul, -map_pow] using! mean_trace μ c onto u (continuous_const (y := 1)) (θ ^ k)
    rw [show T _ = 0 from funext fun k => ?_]
    · exact ⟨zero_mem _, (finiteOnLine_det_one_sub_smul (ρ η) (fun x => u.norm η x.1) p ne).inv.congr fun _ _ => by simp only [loc_zero, exp_zero, div_one]; rfl⟩
    simp only [eq, smul, val, ne, ite_false, mul_zero]; exact mean.map_zero

end

variable (P : ∀ p : Nat.Primes, Probe Z m p) (Fr : Nat.Primes → Z)

def good : Submodule ℂ (Z → ℂ) where
  carrier := {f | (∀ p, (P p).term f ∈ bounded ∧ (f <| Fr p ^ ·) ∈ bounded) ∧ ∀ᶠ S : Finset Nat.Primes in atTop, ∃ A ∈ quiet (-m / 2), ∀ s : ℂ, 1 < s.re →
    HasSum (fun p => if p ∈ S then loc ((P p).term f) p (s + m / 2) else loc (f <| Fr p ^ ·) p s) (A s)}
  zero_mem' := ⟨fun _ => ⟨by simp, zero_mem _⟩, .of_forall fun _ => ⟨0, zero_mem _, by simp [loc]⟩⟩
  add_mem' := fun {f g} ⟨a, h⟩ ⟨b, k⟩ => ⟨fun p => ⟨by simpa using add_mem (a p).1 (b p).1, add_mem (a p).2 (b p).2⟩, (h.and k).mono fun S ⟨⟨A, q, h⟩, B, r, k⟩ =>
    ⟨_, add_mem q r, fun s l => ((h s l).add (k s l)).congr_fun fun p => by
      split
      · rw [map_add, loc_add p (a p).1 (b p).1 (by simp; positivity)]
      · exact loc_add p (a p).2 (b p).2 (by positivity)⟩⟩
  smul_mem' := fun c f ⟨a, h⟩ => ⟨fun p => ⟨by simpa using bounded.smul_mem c (a p).1, bounded.smul_mem c (a p).2⟩, h.mono fun S ⟨A, q, h⟩ =>
    ⟨_, Submodule.smul_mem _ c q, fun s l => ((h s l).mul_left c).congr_fun fun p => by rw [map_smul]; split <;> exact loc_smul p c⟩⟩

variable {P Fr} in
theorem good_shift (pos : ∀ p, Z.pos (Fr p) = Real.log p) {f} (τ : ℝ) : f ∈ good P Fr → (fun z => f z * exp (τ * Z.pos z * I)) ∈ good P Fr := fun ⟨a, h⟩ => by
  have bd {b} (t : ℕ → ℝ) (h : b ∈ bounded) : (fun k => b k * exp (τ * t k * I)) ∈ bounded := h.imp (by simp [norm_exp])
  have e (p) := (P p).twist f fun t => exp (τ * t * I)
  refine ⟨fun p => ⟨(e p).symm ▸ bd _ (a p).1, bd _ (a p).2⟩, h.mono fun S ⟨A, q, h⟩ => ⟨_, shift_mem_logFiniteOnLine τ q, fun s l => (h (s - τ * I) (by simpa)).congr_fun fun p => ?_⟩⟩
  simp only [e, Z.pos_pow, pos, loc_shift, add_sub_right_comm]

open GaussianFoundations.Laurent FiniteCoverTheory.Infinity LanglandsGroupTheory in
theorem exists_good {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {N : GaussianFoundations.Integers.Cover Θ Z} {K : Type} [CField K]
    {α : Translations K GaussianFoundations.Flow.line} [α.Integral] {X : α.Extension Z} {ψ : OpsIn X.L L} (k : ψ.PresentsCover N X.β) (H : α.Hypothesis) (m) :
    ∃ P : ∀ p : Nat.Primes, Probe Z m p, ∀ ρ : URep Z, ρ.char ∈ good P (frob N) := by
  obtain ⟨_, _, R, κ, c, A⟩ := exists_arithmetic k
  have (p : Nat.Primes) : ∃ P : Probe Z m p, ∀ ρ a, IsTerms κ ρ a → P.term ρ.char ∈ bounded ∧
      FiniteZerosPolesOnLine (-m / 2) fun s => exp (loc (fun j => a (j * Real.log p)) p s - loc (P.term ρ.char) p (s + m / 2)) := by
    obtain ⟨_, B⟩ := α.arithmetic
    obtain ⟨o, h⟩ := B.exists_place p
    obtain ⟨C⟩ := B.nonempty_completion o
    obtain ⟨T⟩ := H.largest C h
    obtain ⟨w, u⟩ := H.exists_product T h
    have l := T.localisation X
    obtain ⟨D, μ, S, -, e⟩ := A.exists_splits (l.above.isOver.2 h) l.B
    have loc := e ▸ l.local h T.obeys
    have deg (σ) : pos σ = WeilGroup.deg (w σ).1 * Real.log p := by
      have := congrArg (Real.log ‖·‖) (u σ).2
      simp [WeilGroup.weilToQuaternion, norm_smul, Real.log_rpow (x := p) (mod_cast p.2.pos)] at this; linarith
    obtain ⟨θ, q⟩ := (Spot.cyclic loc.periods).exists_frobenius
    have log := log_prime_pos p
    have one := Int.cast_eq_one.1 ((mul_eq_right₀ log.ne').1 ((deg θ).symm.trans q))
    let ι : WeilGroup p × S3 →ₜ* Z := ⟨.mk' (fun x => l.r (w.symm x)) (by simp), continuous_subtype_val.comp ((map_continuous l.r).comp w.symm.continuous)⟩
    obtain ⟨P, calm⟩ := exists_finiteZerosPolesOnLine (m := m) (haarLaw (inertia T.M.G)) (j := w.toMonoidHom.comp (inertia T.M.G).subtype) (w.continuous.comp continuous_subtype_val)
      (w.surjective.forall.2 fun σ => by simp [deg, log.ne', -Real.log_eq_zero, show ∀ a, (w : T.M.G ≃* _) a = w a from fun _ => rfl]) ι
      (fun g => (l.r.pos_map _).trans (by rw [deg, w.apply_symm_apply])) one
    refine ⟨P, fun ρ a t => ?_⟩
    obtain ⟨M, f⟩ := FiniteCoverTheory.Infinity.exists_factor ρ ι one
    refine (calm ρ.char M f).imp_right (·.congr fun s z => ?_)
    rw [exp_sub, factor_prime t S A.full T.bot loc w (u · |>.1) deg f (fun σ => congrArg (ρ.char <| l.r ·) (w.symm_apply_apply σ).symm) (by linarith)]; rfl
  choose P calm using this
  refine ⟨P, fun ρ => ?_⟩
  obtain ⟨a, t⟩ := A.crossing.choose_spec.exists_terms ρ
  replace calm (p) := calm p ρ a t
  obtain ⟨J⟩ := nonempty_atInfinity H X
  obtain ⟨μ, shifts⟩ := FiniteCoverTheory.exists_hasShifts ((toUnitary ρ).comp J.ι)
  obtain ⟨M, r, ⟨Q, _, Ξ, pos, -, entire, zeros, -, prod⟩, -, eq⟩ := J.equation A H t shifts.factorOf
  have whole : FiniteZerosPolesOnLine (-m / 2) fun s => exp (LSeries (logCoeff a) s) := by
    have : NeZero (Q : ℂ) := ⟨mod_cast pos.ne'⟩
    have x := FiniteZerosPolesOnLine.of_entire (σ := -m / 2) entire (.of_forall fun t z => by have := zeros _ z; simp at this; linarith [m.cast_nonneg (α := ℝ)])
    have y := FiniteZerosPolesOnLine.of_entire (σ := -m / 2) (f := fun s => (s * (s - 1)) ^ r * Q ^ s) (by fun_prop) <| (eventually_cofinite_ne 0).mono fun t n =>
      mul_ne_zero (pow_ne_zero _ (mul_ne_zero (ne_of_apply_ne im (by simpa)) (ne_of_apply_ne im (by simpa)))) (by simp [pos.ne'])
    refine (x.mul (y.mul (.prod μ .gamma)).inv).congr fun s l => ?_
    obtain ⟨z, p, e⟩ := prod s l
    obtain rfl := p.unique ((hasSum_loc t.bound l).cexp.congr_fun (eq · s l))
    simp only [← mul_assoc] at e
    have ne := mt (zeros s) (by linarith)
    rw [e] at ne ⊢
    exact (mul_div_cancel_left₀ _ (left_ne_zero_of_mul ne)).symm
  have large := t.large A.full (θ := fun p => if h : p.Prime then frob N ⟨p, h⟩ else 1) <|
    (GaussianFoundations.Integers.eventually_prime (ae_slice R c (toUnitary ρ) GaussianFoundations.Motives.Local.noSmall_unitary)).mono fun p h hp j z => (h hp j z).mono fun z c => by
      obtain ⟨u, c⟩ := isConj_iff.1 c
      change (toUnitary ρ z).1.trace = (toUnitary ρ _).1.trace
      rw [← c, Submonoid.coe_mul, Matrix.trace_mul_comm, ← Submonoid.coe_mul, inv_mul_cancel_left]; simp [hp]
  replace large := Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually (Nat.cofinite_eq_atTop ▸ large)
  refine ⟨fun p => ⟨(calm p).1, _, fun _ => ρ.norm_char_le _⟩, (eventually_ge_atTop (eventually_cofinite.1 large).toFinset).mono fun (S : Finset Nat.Primes) le => ?_⟩
  let B (p : Nat.Primes) (s : ℂ) := loc (fun j => a (j * Real.log p)) p s - loc ((P p).term ρ.char) p (s + m / 2)
  refine ⟨fun s => LSeries (logCoeff a) s - ∑ p ∈ S, B p s, mem_logFiniteOnLine_of_finiteOnLine_exp (fun s l => ?_) ((whole.mul (FiniteZerosPolesOnLine.prod S.1 (calm · |>.2)).inv).congr fun s _ => ?_), fun s l => ?_⟩
  · exact (LSeries_hasDerivAt (abscissa_lt t.bound l)).differentiableAt.sub <| .fun_sum fun p _ => (differentiableAt_loc p ⟨_, fun _ => t.bound _⟩ (by positivity)).sub
      ((differentiableAt_loc p (calm p).1 (by simp; positivity)).comp s (differentiableAt_id.add_const _))
  · rw [exp_sub, exp_sum]; rfl
  refine ((hasSum_loc t.bound l).sub (hasSum_subtype_iff_indicator.1 (S.hasSum (B · s)))).congr_fun fun p => ?_
  by_cases h : p ∈ S
  · simp [h, B]
  rw [Set.indicator_of_notMem h, sub_zero, ite_eq_right h]
  refine tsum_congr fun j => ?_
  simp only [not_not.1 (mt (@le p ∘ (eventually_cofinite.1 large).mem_toFinset.2) h) p.2 j j.2, dite_eq_left p.2]; rfl

end SteinbergForms.Actual
