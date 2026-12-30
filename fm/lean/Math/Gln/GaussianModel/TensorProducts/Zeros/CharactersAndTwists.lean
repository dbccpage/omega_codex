import Gln.GaussianModel.TensorProducts.Zeros.VonKoch
import Gln.GaussianModel.AllRanks.CuspForms.RankOne
import Gln.GaussianModel.AllRanks.CuspForms.Tempered
import Gln.GaussianModel.AllRanks.CuspForms.Dual
import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.LocalMatrices

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianTensorProducts.Zeros
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Grand.Cusp
open FormsOfAllRanks.Statement (Eigenform)
open Statement (Primes)
open scoped ComplexConjugate

variable {n : ℕ} (f : Eigenform n ℚ) {χ a : Primes → ℂ}

theorem norm_satake {p} (o : p ∉ f.S) (j) : ‖f.α p j‖ = 1 := (isForm_of_eigenform f).tempered f.cusp.ne_zero p o j

def characters : Submonoid (Primes → ℂ) where
  carrier := {χ | ∃ ω : Idele ℚ →ₜ* Circle, (∀ a, ω (GaussianFoundations.Ideles.diag a) = 1) ∧ ∀ᶠ p in cofinite, ∀ u, Valued.v u.1 = WithZero.exp (-1 : ℤ) → ω (atFin p u) = χ p}
  one_mem' := ⟨1, by simp, .of_forall fun _ => by simp⟩
  mul_mem' := fun ⟨ω, a, b⟩ ⟨ω', a', b'⟩ => ⟨ω * ω', by simp [a, a'], (b.and b').mono fun _ h u e => by simp [h.1 u e, h.2 u e]⟩

theorem inv_mem_characters : χ ∈ characters → χ⁻¹ ∈ characters
  | ⟨ω, a, b⟩ => ⟨ω⁻¹, fun x => inv_eq_one.2 (a x), b.mono fun _ h u e => congrArg (·⁻¹) (h u e)⟩

theorem det_mem : (fun p => ∏ j, f.α p j) ∈ characters := by
  have c := isForm_of_eigenform f
  obtain ⟨ω, e⟩ := exists_character f.S f.α
  obtain ⟨g, ne⟩ := Function.ne_iff.1 f.cusp.ne_zero
  have value {z x} (h : f.φ (Spectrum.centre z * g) = x * f.φ g) : (ω z : ℂ) = x := mul_right_cancel₀ ne ((e _ c z g).symm.trans h)
  exact ⟨ω, fun a => Circle.ext (value (by rw [Spectrum.centre_diag, c.left]; simp)),
    f.S.eventually_cofinite_notMem.mono fun p o u h => value (Spectrum.apply_uniformiser (f.satake p o) h g)⟩

def forms : Set (Primes → ℂ) := {a | ∃ n ≥ 2, ∃ f : Eigenform n ℚ, ∀ᶠ p in cofinite, ∑ j, f.α p j = a p}

theorem det_unipotent {R : Type} [CommRing R] (k) (x : Fin n → Fin n → R) : (unipotent k x).det = 1 := Units.ext <|
  (det_of_isUpperTriangular fun i j (l : j < i) => by simp [unipotent, l.ne']; omega).trans (Finset.prod_eq_one fun i _ => by simp [unipotent])

open RamanujanBound.Change.Constant (det_matrixAt) in
theorem exists_twist (m : χ ∈ characters) : ∃ F : Eigenform n ℚ, ∀ p j, F.α p j = χ p * f.α p j := by
  classical
  obtain ⟨ω, rat, loc⟩ := m
  obtain ⟨S, bad⟩ := (eventually_cofinite.1 loc).exists_finset
  refine ⟨⟨fun g => ω g.det * f.φ g, f.S ∪ S, fun p j => χ p * f.α p j, ⟨?_, ?_, ?_, fun γ g => ?_, fun μ _ k a b g => ?_⟩, fun p o => ?_⟩, fun _ _ => rfl⟩
  · simpa [funext_iff] using f.cusp.ne_zero
  · exact (continuous_subtype_val.comp (ω.continuous.comp GeneralLinearGroup.continuous_det)).mul f.cusp.continuous
  · simpa using f.cusp.bounded
  · rw [f.cusp.left, map_mul, map_mul, show GeneralLinearGroup.det _ = GaussianFoundations.Ideles.diag γ.det from GeneralLinearGroup.map_det _ γ, rat, one_mul]
  · simp only [map_mul, det_unipotent, one_mul, MeasureTheory.integral_const_mul, f.cusp.cuspidal μ k a b g, mul_zero]
  rw [Finset.notMem_union] at o
  have s := f.satake p o.1
  have val := not_not.1 ((bad p).not.1 o.2)
  have unit {k} (m : k ∈ maximalCompact n p) : ω (matrixAt p k).det = 1 := by
    obtain ⟨ϖ, e⟩ := exists_uniformiser p
    obtain ⟨k, rfl⟩ := m
    rw [det_matrixAt]
    generalize h : GeneralLinearGroup.det (GeneralLinearGroup.map (algebraMap _ (p.adicCompletion ℚ)) k) = u
    have v : Valued.v u.1 = 1 := by
      rw [← h, GeneralLinearGroup.map_det]
      exact IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.1 k.det.isUnit
    simpa using (val (ϖ * u) (by rw [Units.val_mul, map_mul, v, mul_one, e])).trans (val _ e).symm
  refine ⟨fun k m g => by simp only [map_mul, unit m, mul_one, s.unramified k m], fun ϖ e j lo hi g => ?_⟩
  have hecke : (ω (matrixAt p (heckeMatrix (n := n) ϖ j)).det : ℂ) = χ p ^ j := by
    rw [det_matrixAt, show (heckeMatrix (n := n) ϖ j).det = ϖ ^ j from Units.ext (by simp [heckeMatrix, apply_ite Units.val, Finset.prod_ite, Fin.card_filter_val_lt, hi])]
    simp [val ϖ e]
  rw [finsum_mem_congr (g := fun x => ω g.det * χ p ^ j * f.φ (g * matrixAt p x.out)) rfl, ← mul_finsum_mem, s.hecke ϖ e j lo hi,
    Finset.sum_congr (f := fun s => ∏ i ∈ s, χ p * f.α p i) rfl fun s m => by rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.1 m).2], ← Finset.mul_sum]
  · ring
  rintro _ ⟨k, rfl⟩
  obtain ⟨l, h⟩ := QuotientGroup.mk_out_eq_mul (maximalCompact n p) (k.1 * heckeMatrix ϖ j)
  congr 1
  refine (congrArg (fun x => (ω (g * matrixAt p x).det : ℂ)) h).trans ?_
  simp only [map_mul, unit k.2, unit l.2, one_mul, mul_one, Circle.coe_mul, hecke]

theorem twist_mem (m : χ ∈ characters) (h : a ∈ Subsemigroup.closure forms) : χ * a ∈ Subsemigroup.closure forms := by
  induction h using Subsemigroup.closure_induction with
  | mul x y _ b a _ => exact mul_assoc χ x y ▸ mul_mem a b
  | mem a h =>
    obtain ⟨n, two, f, e⟩ := h
    obtain ⟨F, h⟩ := exists_twist f m
    exact Subsemigroup.subset_closure ⟨n, two, F, e.mono fun p e => by simp [h, ← e, Finset.mul_sum]⟩

theorem exists_traces (h : a ∈ Subsemigroup.closure forms) : ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (f : I → Σ n, Eigenform n ℚ),
    (∀ i, 2 ≤ (f i).1) ∧ (fun p => ∏ i, ∑ j, (f i).2.α p j) =ᶠ[cofinite] a := by
  induction h using Subsemigroup.closure_induction with
  | mem a h => obtain ⟨n, two, f, e⟩ := h; exact ⟨Unit, inferInstance, inferInstance, fun _ => ⟨n, f⟩, fun _ => two, e.mono (by simp)⟩
  | mul _ _ _ _ x y =>
    obtain ⟨⟨I, _, _, f, a, e⟩, J, _, _, g, b, e'⟩ := And.intro x y
    exact ⟨I ⊕ J, inferInstance, inferInstance, Sum.elim f g, Sum.rec a b, (e.mul e').mono fun _ h => by simp only [Fintype.prod_sum_type]; exact h⟩

def algebra : Subalgebra ℂ (Primes → ℂ) := Algebra.adjoin ℂ (characters ∪ forms)

theorem algebra_le {V : Submodule ℂ (Primes → ℂ)} (x : ∀ a ∈ characters, a ∈ V) (y : ∀ a ∈ Subsemigroup.closure forms, a ∈ V) (h : a ∈ algebra) : a ∈ V := by
  refine (Algebra.adjoin_toSubmodule_le ℂ).2 (fun a m => Or.elim ?_ (x a) (y a)) h
  induction m using Submonoid.closure_induction with
  | one => exact .inl (one_mem _)
  | mem _ h => exact h.imp_right (Subsemigroup.subset_closure ·)
  | mul u v _ _ a b =>
    obtain ⟨a | a, b | b⟩ := And.intro a b
    exacts [.inl (mul_mem a b), .inr (twist_mem a b), .inr (mul_comm u v ▸ twist_mem b a), .inr (mul_mem a b)]

theorem char_mem (h : a ∈ characters) : a ∈ algebra := Algebra.subset_adjoin (.inl h)

theorem trace_mem : (fun p => ∑ j, f.α p j) ∈ algebra := by
  obtain _ | _ | n := n
  exacts [zero_mem algebra, by simpa using char_mem (det_mem f), Algebra.subset_adjoin (.inr ⟨_, by omega, f, .of_forall fun _ => rfl⟩)]

def conjugate : Eigenform n ℚ :=
  have c := (isForm_of_eigenform f).conjugate
  ⟨_, f.S, _, isCuspForm_iff.2 ⟨by simpa [funext_iff] using f.cusp.ne_zero, c.1⟩, c.satake⟩

theorem symmetric_mem (le : n ≤ 3) {F : MvPolynomial (Fin n) ℂ} (s : F.IsSymmetric) : (fun p => F.eval (f.α p)) ∈ algebra := by
  obtain ⟨G, e⟩ := (MvPolynomial.esymmAlgHom_fin_bijective ℂ n).2 ⟨F, s⟩
  obtain rfl := (MvPolynomial.esymmAlgHom_apply G).symm.trans (congrArg Subtype.val e)
  clear e s
  induction G using MvPolynomial.induction_on with
  | C z => simp; exact algebra.algebraMap_mem z
  | add _ _ a b => simp only [map_add]; exact add_mem a b
  | mul_X G i h =>
    simp only [map_mul, MvPolynomial.aeval_X]
    refine algebra.mul_mem h ?_
    obtain e | e | ⟨rfl, e⟩ : i.1 = 0 ∨ i.1 + 1 = n ∨ n = 3 ∧ i.1 + 1 = 2 := by omega
    · simpa [e] using trace_mem f
    · have := Finset.powersetCard_self (.univ : Finset (Fin n))
      rw [Finset.card_fin] at this
      simpa [e, MvPolynomial.esymm, this] using char_mem (det_mem f)
    obtain ⟨F, h⟩ := exists_twist (conjugate f) (det_mem f)
    refine Algebra.subset_adjoin (.inr ⟨3, by simp, F, f.S.eventually_cofinite_notMem.mono fun p o => ?_⟩)
    have u (j) : f.α p j * conj (f.α p j) = 1 := by simp [Complex.mul_conj', norm_satake f o]
    simp +decide [h, conjugate, e, MvPolynomial.esymm, show Finset.powersetCard 2 (.univ : Finset (Fin 3)) = {{0, 1}, {0, 2}, {1, 2}} by decide, Fin.sum_univ_three, Fin.prod_univ_three]
    linear_combination f.α p 1 * f.α p 2 * u 0 + f.α p 0 * f.α p 2 * u 1 + f.α p 0 * f.α p 1 * u 2

theorem exists_bound (h : a ∈ algebra) : ∃ A, ∀ p, ‖a p‖ ≤ A := by
  have ev {a : Primes → ℂ} (A) (h : ∀ᶠ p in cofinite, ‖a p‖ ≤ A) : ∃ A, ∀ p, ‖a p‖ ≤ A :=
    (isBoundedUnder_of_eventually_le h).bddAbove_range_of_cofinite.imp fun _ l p => l ⟨p, rfl⟩
  induction h using Algebra.adjoin_induction with
  | algebraMap z => exact ⟨‖z‖, fun _ => le_rfl⟩
  | add _ _ _ _ a b => exact ⟨_, fun p => norm_add_le_of_le (a.choose_spec p) (b.choose_spec p)⟩
  | mul _ _ _ _ a b => exact ⟨_, fun p => norm_mul_le_of_le (a.choose_spec p) (b.choose_spec p)⟩
  | mem a h =>
    obtain ⟨ω, -, e⟩ | ⟨n, -, f, e⟩ := h
    · exact ev 1 (e.mono fun p e => by simp [← e _ (exists_uniformiser p).choose_spec])
    exact ev _ ((e.and f.S.eventually_cofinite_notMem).mono fun p e => e.1 ▸ norm_sum_le_of_le .univ fun j _ => (norm_satake f e.2 j).le)

open Real MeasureTheory in
theorem regular_power (τ) : (fun p : ℕ => exponentialCharacter₂ τ (log p)) ∈ regular := by
  let w : ℂ := 1 + τ * .I
  have ne : w ≠ 0 := Complex.ne_zero_of_re_pos (by simp [w])
  refine (Submodule.sub_mem_iff_left _ (Submodule.mem_sup_left (trigonometricPolynomials₃.smul_mem w⁻¹ (tone_mem_trig τ)))).1 (Submodule.mem_sup_right fun κ k => ?_)
  obtain ⟨C, koch⟩ : ∃ C, ∀ u ≥ 0, ‖(cheb u - 1 : ℂ)‖ ≤ C * exp (-κ * u) := by
    obtain ⟨C, pos, b⟩ := (small_cheb κ k).exists_pos
    obtain ⟨T, b⟩ := b.bound.exists_forall_of_atTop
    refine ⟨C + (log 4 + 1) * exp (κ * T), fun u _ => ?_⟩
    rw [add_mul]
    obtain l | l := le_total T u
    · exact le_add_of_le_of_nonneg (by simpa using b u l) (by positivity)
    have : 0 ≤ cheb u := mul_nonneg (exp_pos _).le (Chebyshev.theta_nonneg _)
    rw [mul_assoc, ← exp_add]
    exact le_add_of_nonneg_of_le (by positivity) (.trans (norm_sub_le_of_le (by simpa [abs_of_nonneg this] using cheb_le u) norm_one.le)
      (le_mul_of_one_le_right (by positivity) (one_le_exp (by nlinarith [k.1]))))
  have cp : 0 ≤ C := by simpa using (norm_nonneg _).trans (koch 0 le_rfl)
  have kp : 0 < 1 - κ := by linarith [k.2]
  refine .of_bound (C + ‖τ * .I / w‖ + |τ| * (C / (1 - κ))) ((eventually_ge_atTop 0).mono fun t tp => ?_)
  have der (u) : HasDerivAt (exponentialCharacter₂ τ) (exponentialCharacter₂ τ u * (τ * .I)) u := ((hasDerivAt_const_mul τ).ofReal_comp.mul_const _).cexp
  have int (u) : exponentialCharacter₂ τ u * (exp u * (cheb u - 1)) = exponentialCharacter₂ τ u * Chebyshev.theta (exp u) - Complex.exp (w * u) := by
    simp [cheb, mul_sub, w, exponentialCharacter₂, add_mul, Complex.exp_add, Complex.exp_neg]; ring_nf
  have mono {F : ℝ → ℝ} (m : Monotone F) : IntervalIntegrable (fun u => exponentialCharacter₂ τ u * F u) volume 0 t :=
    .continuousOn_mul ⟨m.intervalIntegrable.1.ofReal, m.intervalIntegrable.1.ofReal⟩ (Continuous.continuousOn (by fun_prop))
  have abel : ∑ p ∈ Nat.primesLE ⌊exp t⌋₊, log p * exponentialCharacter₂ τ (log p) = exponentialCharacter₂ τ t * Chebyshev.theta (exp t) - τ * .I * ∫ u in 0..t, exponentialCharacter₂ τ u * Chebyshev.theta (exp u) := by
    rw [intervalIntegral.integral_congr (g := fun u => ∑ p ∈ Nat.primesLE ⌊exp t⌋₊, log p * (exponentialCharacter₂ τ u * step (log p) u)),
      intervalIntegral.integral_finsetSum fun p _ => (mono fun _ _ _ => by unfold step; grind).const_mul _]
    · simp only [Chebyshev.theta_eq_sum_primesLE, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, intervalIntegral.integral_const_mul]
      refine Finset.sum_congr rfl fun p m => ?_
      rw [Nat.mem_primesLE] at m
      have le := (le_floor_exp m.2.ne_zero).1 m.1
      have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := log p) (b := t) (fun u _ => der u) (Continuous.intervalIntegrable (by fun_prop) ..)
      have : ∫ u in 0..t, exponentialCharacter₂ τ u * step (log p) u = ∫ u in log p..t, exponentialCharacter₂ τ u := by
        have := log_natCast_nonneg p
        simp only [intervalIntegral.integral_of_le, tp, le, ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
        congr with u
        simp only [Set.indicator, step, Set.mem_Icc]; split_ifs <;> first | (simp; done) | grind
      rw [intervalIntegral.integral_mul_const, ← this] at e; linear_combination (log p : ℝ) * e
    intro u m
    rw [Set.uIcc_of_le tp] at m
    simp only [Chebyshev.theta_eq_sum_primesLE, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_subset_zero_on_sdiff (Nat.primesLE_mono (by gcongr; exact m.2)) (fun p m => ?_) fun p m => ?_
    all_goals simp only [Finset.mem_sdiff, Nat.mem_primesLE] at m
    exacts [by simp [step, (le_floor_exp m.1.2.ne_zero).not.1 fun h => m.2 ⟨h, m.1.2⟩], by simp [step, (le_floor_exp m.2.ne_zero).1 m.1, mul_comm]]
  have : (sums (fun p : ℕ => exponentialCharacter₂ τ (log p)) - w⁻¹ • exponentialCharacter₂ τ) t =
      exponentialCharacter₂ τ t * (cheb t - 1) + τ * .I / w * exp (-t) - τ * .I * (exp (-t) * ∫ u in 0..t, exponentialCharacter₂ τ u * (exp u * (cheb u - 1))) := by
    simp only [int]
    rw [intervalIntegral.integral_sub (mono (F := fun u => Chebyshev.theta (exp u)) (Chebyshev.theta_mono.comp exp_monotone)) (Continuous.intervalIntegrable (by fun_prop) ..), integral_exp_mul_complex ne,
      show Complex.exp (w * t) = exp t * exponentialCharacter₂ τ t by simp [w, exponentialCharacter₂, add_mul, Complex.exp_add, mul_right_comm]]
    simp only [Pi.sub_apply, sums, LinearMap.coe_mk, AddHom.coe_mk, abel, cheb, Real.exp_neg]
    simp; field_simp; ring
  have le : ‖∫ u in 0..t, exponentialCharacter₂ τ u * (exp u * (cheb u - 1))‖ ≤ C / (1 - κ) * exp ((1 - κ) * t) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun u => C * exp ((1 - κ) * u)) tp (.of_forall fun u m => ?_) (Continuous.intervalIntegrable (by fun_prop) ..)).trans ?_
    · grw [norm_mul, norm_mul, koch u m.1.le]; apply le_of_eq; simp [sub_mul, exp_sub, Real.exp_neg]; ring
    grw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ kp.ne', integral_exp, smul_eq_mul, sub_le_self _ (exp_pos _).le]; apply le_of_eq; ring
  rw [this, add_mul, add_mul, norm_eq_abs, abs_exp]
  refine norm_sub_le_of_le (norm_add_le_of_le (by simpa using koch t tp) (norm_mul_le_of_le le_rfl ?_)) ?_
  · rw [Complex.norm_real, norm_eq_abs, abs_exp, exp_le_exp]; nlinarith
  simp only [norm_mul, Complex.norm_real, norm_eq_abs, abs_exp, Complex.norm_I]
  grw [le, show -κ * t = -t + (1 - κ) * t by ring, exp_add]; apply le_of_eq; ring

theorem regular_of_character (m : χ ∈ characters) : χ ∘ place ∈ regular := by
  obtain ⟨ω, rat, loc⟩ := m
  obtain ⟨ψ, same, -⟩ := (GaussianFoundations.Main.hecke_ideles.2 ℚ).1
    ⟨QuotientGroup.lift _ ω.toMonoidHom (by rintro _ ⟨a, rfl⟩; exact rat a), (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ω.continuous⟩
  have cop : ∀ᶠ p : Primes in cofinite, IsCoprime p.asIdeal ψ.𝔪 := (Ideal.finite_factors ψ.ne_bot).eventually_cofinite_notMem.mono fun p o =>
    Ideal.isCoprime_iff_sup_eq.2 (p.isMaximal.1.2 _ (left_lt_sup.2 (mt Ideal.dvd_iff_le.2 o)))
  refine (regular.sub_mem_iff_right ?_).1 (regular_sub (a := (ψ.χ ·.asIdeal)) ((loc.and cop).mono fun p h =>
    let ⟨u, e⟩ := exists_uniformiser p; (same p u h.2 e).symm.trans (h.1 u e)))
  by_cases! h : ∀ s, ψ.IsPower s → s = 0
  · exact (Submodule.sub_mem_iff_left _ (Submodule.mem_sup_left (trigonometricPolynomials₃.smul_mem _ (tone_mem_trig 0)))).1 (Submodule.mem_sup_right (small_hecke ψ h))
  obtain ⟨s, h, -⟩ := h
  have (p : ℕ) (pr : p.Prime) : (p : ℂ) ^ s = exponentialCharacter₂ s.im (Real.log p) := by
    rw [Complex.cpow_def_of_ne_zero (mod_cast pr.ne_zero), ← Complex.natCast_log, exponentialCharacter₂]; congr 1; apply Complex.ext <;> simp [h.re, mul_comm, -Complex.natCast_log]
  refine (regular.sub_mem_iff_right ?_).1 (regular_sub (a := fun p => (p.val : ℂ) ^ s) (cop.mono fun p c => (h _ p.ne_bot c).symm))
  exact (regular.sub_mem_iff_right (regular_power s.im)).1 (regular_of_finite (.of_forall fun p pr => by simp [val_place pr, this p pr]))

end GaussianTensorProducts.Zeros
