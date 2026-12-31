import Gln.Results.Clauses.Motives.Correspondences.AdicCoefficientSteps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)
open EtaleCohomologyTheory (EtaleHypercohomology done puL DerivedArrowOver Coef IsQuasiCompactSeparated)

namespace MainClauses.ArithmeticGeometry.Chow

namespace Prime

variable {κ : Type} [Field κ] {ℓ : ℕ} [Fact ℓ.Prime] {d : ℕ} {Z : Scheme.{0}}

variable (ℓ) in
structure Chart (φ : Z ⟶ Space κ d) : Prop where
  ex (n : ℕ) : ∃ (P : _) (u : DerivedArrowOver φ 0 (done (ZMod (ℓ ^ (n + 1))) Z) P) (_ : u.IsPush) (τ : _), HasWeight u τ 1
  inj (n : ℕ) (P) (u : DerivedArrowOver φ 0 (done (ZMod (ℓ ^ (n + 1))) Z) P) (hu : u.IsPush) (τ) : HasWeight u τ 1 → Function.Injective (EtaleCohomologyTheory.trL hu τ (2 * d : ℕ))
  loc (n : ℕ) (P) (u : DerivedArrowOver φ 0 (done (ZMod (ℓ ^ (n + 1))) Z) P) (hu : u.IsPush) (τ) : HasWeight u τ 1 → ∀ ψ : Z ⟶ Space κ d,
    ψ ≫ Space.π κ d = φ ≫ Space.π κ d → ∀ m, HasDegree ψ m → ∀ x, EtaleCohomologyTheory.trL hu τ (2 * d : ℕ) (puL _ ψ (2 * d : ℕ) x) = m • x

theorem chart [IsAlgClosed κ] (hl : (ℓ : κ) ≠ 0) (generic : All Generic) (inj : All Injective) (loc : All Local) [IrreducibleSpace Z]
    (φ : Z ⟶ Space κ d) [IsFinite φ] (V : (Space κ d).Opens) (hV : Nonempty V) (hV' : Nonempty (φ ⁻¹ᵁ V)) (e : Etale (φ ∣_ V)) : Chart ℓ φ where
  ex n := by
    obtain ⟨P, u, -, hu⟩ := DerivedArrowOver.exists_push φ (done (ZMod (ℓ ^ (n + 1))) Z) 0
    exact ⟨P, u, hu, (generic _ ℓ (n + 1) κ hl d Z φ P u hu V hV e).1⟩
  inj n P u hu τ hτ := inj _ ℓ (n + 1) κ hl d Z φ P u hu V hV e τ hτ
  loc n P u hu τ hτ ψ hψ m hm x := (loc _ ℓ (n + 1) κ hl d Z φ ψ P u hu V hV' e hψ τ hτ m hm x).trans (Nat.cast_smul_eq_nsmul _ _ _)

theorem level_nsmul {i : ℕ} (m : ℕ) (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ Z i) (n : ℕ) : level (m • x) n = m • level x n := map_nsmul (EtaleCohomologyTheory.levelCohomologyEquiv Z (n + 1) i) m (x.1 (n + 1))

theorem level_sum {i : ℕ} {I : Type} (s : Finset I) (x : I → EtaleCohomologyTheory.IntegralAdicCohomology ℓ Z i) (n : ℕ) : level (∑ j ∈ s, x j) n = ∑ j ∈ s, level (x j) n := by
  unfold level
  rw [← map_sum, Submodule.coe_sum, Finset.sum_apply]

theorem rat_nsmul (cup : St_cup ℓ) {i : ℕ} (m : ℕ) (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ Z i) : rat (m • x) = (m : ℚ_[ℓ]) • rat x := by
  rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], cup.rat_smul, PadicInt.coe_natCast]

theorem rat_sum (cup : St_cup ℓ) {i : ℕ} {I : Type} (s : Finset I) (x : I → EtaleCohomologyTheory.IntegralAdicCohomology ℓ Z i) : rat (∑ j ∈ s, x j) = ∑ j ∈ s, rat (x j) :=
  map_sum (AddMonoidHom.mk' rat cup.rat_add) x s

theorem pow_ne (m : ℕ) : (ℓ : ℚ_[ℓ]) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)

variable {φ : Z ⟶ Space κ d} {m : ℕ} (c : Chart ℓ φ) (hm : HasDegree φ m)
include c hm

omit [Fact ℓ.Prime] in
theorem Chart.pull_tr {n : ℕ} {P} {u : DerivedArrowOver φ 0 (done (ZMod (ℓ ^ (n + 1))) Z) P} (hu : u.IsPush) {τ} (hτ : HasWeight u τ 1) (y) :
    puL _ φ (2 * d : ℕ) (EtaleCohomologyTheory.trL hu τ (2 * d : ℕ) y) = m • y :=
  c.inj n P u hu τ hτ (by rw [c.loc n P u hu τ hτ φ rfl m hm, map_nsmul])

omit [Fact ℓ.Prime] in
theorem Chart.cancel {n : ℕ} {x x' : EtaleHypercohomology (done (ZMod (ℓ ^ (n + 1))) (Space κ d)) (2 * d : ℕ)} (h : puL _ φ _ x = puL _ φ _ x') : m • x = m • x' := by
  obtain ⟨P, u, hu, τ, hτ⟩ := c.ex n
  rw [← c.loc n P u hu τ hτ φ rfl m hm, h, c.loc n P u hu τ hτ φ rfl m hm]

theorem Chart.pushes (y : EtaleCohomologyTheory.IntegralAdicCohomology ℓ Z (2 * d)) : ∃ x, Pushes φ (m • y) x := by
  choose P u hu τ hτ using c.ex
  let s n : EtaleCohomologyTheory.TorsionEtaleCohomology ℓ (Space κ d) (n + 1) (2 * d) := (EtaleCohomologyTheory.levelCohomologyEquiv _ (n + 1) (2 * d)).symm (EtaleCohomologyTheory.trL (hu n) (τ n) _ (level y n))
  have h₁ n : EtaleCohomologyTheory.ConstantSheafCohomology.pull φ _ _ (s n) = m • y.1 (n + 1) := (EtaleCohomologyTheory.levelCohomologyEquiv _ (n + 1) (2 * d)).injective (by
    rw [EtaleCohomologyTheory.levelCohomologyEquiv_pull, AddEquiv.apply_symm_apply, c.pull_tr hm _ (hτ n), map_nsmul]
    rfl)
  have h₂ n k (e : k + 1 ≤ n + 1) : EtaleCohomologyTheory.red _ e _ (m • s n) = m • s k := (EtaleCohomologyTheory.levelCohomologyEquiv _ (k + 1) (2 * d)).injective (by
    rw [map_nsmul, map_nsmul, map_nsmul]
    refine c.cancel hm ?_
    rw [← EtaleCohomologyTheory.levelCohomologyEquiv_pull, ← EtaleCohomologyTheory.levelCohomologyEquiv_pull, h₁, ← y.2 _ _ e, ← map_nsmul (EtaleCohomologyTheory.red Z e _), ← h₁]
    exact congrArg _ (EtaleCohomologyTheory.ConstantSheafCohomology.pull_map φ _ _ _))
  refine ⟨⟨fun n => EtaleCohomologyTheory.red _ n.le_succ _ (m • s n), fun n k e => ?_⟩, fun n P' u' hu' τ' hτ' => ?_⟩
  · beta_reduce
    rw [← h₂ n k (by omega), EtaleCohomologyTheory.red_red, EtaleCohomologyTheory.red_red]
  · rw [level_nsmul, map_nsmul]
    refine Eq.trans ?_ (congrArg (EtaleCohomologyTheory.levelCohomologyEquiv _ (n + 1) (2 * d)) (h₂ (n + 1) n (by omega))).symm
    rw [map_nsmul, AddEquiv.apply_symm_apply]
    refine c.cancel hm ?_
    rw [c.pull_tr hm _ hτ', c.pull_tr hm _ (hτ n)]

variable (cup : St_cup ℓ)
include cup

theorem Chart.pull_rat {y : EtaleCohomologyTheory.IntegralAdicCohomology ℓ Z (2 * d)} {x} (h : Pushes φ y x) : pull φ _ (rat x) = (m : ℚ_[ℓ]) • rat y := by
  rw [cup.rat_pull, ← rat_nsmul cup]
  refine congrArg _ (cup.ext _ _ fun n => ?_)
  obtain ⟨P, u, hu, τ, hτ⟩ := c.ex n
  rw [cup.level_pull, level_nsmul, ← h n P u hu τ hτ, c.pull_tr hm hu hτ]

theorem Chart.compare (ψ : Z ⟶ Space κ d) (hψ : ψ ≫ Space.π κ d = φ ≫ Space.π κ d) {m' : ℕ} (hm' : HasDegree ψ m') (v : H ℓ (Space κ d) (2 * d)) :
    (m : ℚ_[ℓ]) • pull ψ _ v = (m' : ℚ_[ℓ]) • pull φ _ v := by
  obtain ⟨a, x, hx⟩ := cup.rat_surj v
  refine smul_right_injective _ (pow_ne (ℓ := ℓ) a) ?_
  change (ℓ : ℚ_[ℓ]) ^ a • _ = (ℓ : ℚ_[ℓ]) ^ a • _
  rw [smul_comm _ (m : ℚ_[ℓ]), smul_comm _ (m' : ℚ_[ℓ]), ← map_smul (pull ψ _) (_ ^ a : ℚ_[ℓ]), ← map_smul (pull φ _) (_ ^ a : ℚ_[ℓ]), hx, cup.rat_pull, cup.rat_pull, ← rat_nsmul cup, ← rat_nsmul cup]
  refine congrArg _ (cup.ext _ _ fun n => ?_)
  obtain ⟨P, u, hu, τ, hτ⟩ := c.ex n
  refine c.inj n P u hu τ hτ ?_
  rw [level_nsmul, level_nsmul, cup.level_pull, cup.level_pull, map_nsmul, map_nsmul, c.loc n P u hu τ hτ φ rfl m hm,
    c.loc n P u hu τ hτ ψ hψ m' hm', smul_comm]

theorem Chart.bijective (h0 : 0 < m) : Function.Bijective (pull (ℓ := ℓ) φ (2 * d)) := by
  have h0' : (m : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun v => ?_⟩
  · obtain ⟨a, x, hx⟩ := cup.rat_surj v
    obtain ⟨b, hb⟩ := cup.rat_eq (pullInt φ _ x) (0 • pullInt φ _ x) (by
      rw [rat_nsmul cup, ← cup.rat_pull, ← hx, map_smul, hv, smul_zero, smul_zero])
    rw [← map_nsmul, ← map_smul, ← map_smul] at hb
    have : m • (ℓ : ℤ_[ℓ]) ^ b • x = m • (ℓ : ℤ_[ℓ]) ^ b • 0 • x := cup.ext _ _ fun n => by
      rw [level_nsmul, level_nsmul m]
      refine c.cancel hm ?_
      rw [← cup.level_pull, ← cup.level_pull, hb]
    have := congrArg rat this
    rw [rat_nsmul cup, rat_nsmul cup, cup.rat_smul, cup.rat_smul, rat_nsmul cup, ← hx, Nat.cast_zero, zero_smul, smul_zero, smul_zero,
      PadicInt.coe_pow, PadicInt.coe_natCast] at this
    exact (smul_eq_zero_iff_right (pow_ne a)).1 ((smul_eq_zero_iff_right (pow_ne b)).1 ((smul_eq_zero_iff_right h0').1 this))
  · obtain ⟨a, y, hy⟩ := cup.rat_surj v
    obtain ⟨x, hx⟩ := c.pushes hm y
    refine ⟨((m : ℚ_[ℓ]) * m * ℓ ^ a)⁻¹ • rat x, ?_⟩
    rw [map_smul, c.pull_rat hm cup hx, rat_nsmul cup, ← hy, smul_smul (m : ℚ_[ℓ]), smul_smul (_ * _ : ℚ_[ℓ]),
      inv_smul_smul₀ (mul_ne_zero (mul_ne_zero h0' h0') (pow_ne a))]

theorem Chart.isTrace (h0 : 0 < m) : IsTrace (φ ≫ Space.π κ d) (primeTrace ℓ d (φ ≫ Space.π κ d)) := by
  let e := LinearEquiv.ofBijective _ (c.bijective hm cup h0)
  refine Classical.epsilon_spec (p := IsTrace (φ ≫ Space.π κ d)) ⟨e.symm.toLinearMap ∘ₗ ((m : ℚ_[ℓ]) • LinearMap.id), fun ψ hψ m' hm' x => ?_⟩
  change e.symm ((m : ℚ_[ℓ]) • pull ψ _ x) = _
  rw [c.compare hm cup ψ hψ hm', map_smul]
  exact congrArg _ (e.symm_apply_apply x)

end Prime

open Chow.Prime in
theorem st_prime (cup : Cup) (proj : St_projection) (degreeAt : St_degreeAt) (keep : St_keep) (generic : All Generic) (inj : All Injective)
    (loc : All Local) (add : All Additive) : St_prime := by
  intro κ _ _ ℓ _ hl d Z
  have ex : ∀ (Z : Scheme.{0}) (z : Z ⟶ Sp κ), IsPrime d z → ∃ (φ : Z ⟶ Space κ d) (m : ℕ), φ ≫ Space.π κ d = z ∧ IsFinite φ ∧ Chart ℓ φ ∧
      HasDegree φ m ∧ 0 < m := by
    rintro Z z ⟨_, hz⟩
    obtain ⟨n, e, _, rfl⟩ := hz.1
    obtain ⟨M, φ, V, hM, _, hV, he, hd, -⟩ := proj κ d n Z e hz ⊥ (by simp)
    have hV' : Nonempty (φ ⁻¹ᵁ V) := hd.nonempty.to_subtype
    obtain ⟨m, hm, h0⟩ := (degreeAt κ d Z φ).2.2 V hV he
    exact ⟨φ, m, hM.1, ‹_›, chart hl generic inj loc φ V hV hV' he, hm, h0 hV'⟩
  have tr : ∀ (Z : Scheme.{0}) (z : Z ⟶ Sp κ), IsPrime d z → IsTrace z (primeTrace ℓ d z) := fun Z z hz => by
    obtain ⟨φ, m, rfl, -, c, hm, h0⟩ := ex Z z hz
    exact c.isTrace hm (cup ℓ) h0
  refine ⟨fun z hz => ?_, fun φ _ C hC y => ?_⟩
  · obtain ⟨φ, m, hφ, _, c, hm, h0⟩ := ex Z z hz
    have bij := c.bijective hm (cup ℓ) h0
    have ht := tr Z z hz φ hφ m hm
    have := hz.1
    refine ⟨tr Z z hz, fun t h => LinearMap.ext fun v => ?_, ?_, fun Z' ρ hρ hb => LinearMap.ext fun v => ?_⟩
    · obtain ⟨x, rfl⟩ := bij.2 v
      exact (h φ hφ m hm x).trans (ht x).symm
    · refine (Function.Bijective.of_comp_iff _ bij).1 ?_
      rw [show primeTrace ℓ d z ∘ pull φ (2 * d) = fun x => (m : ℚ_[ℓ]) • x from funext ht]
      exact MulAction.bijective₀ (Nat.cast_ne_zero.2 h0.ne')
    · obtain ⟨x, rfl⟩ := bij.2 v
      refine Eq.trans ?_ (ht x).symm
      rw [← tr Z' _ hρ (ρ ≫ φ) (by rw [Category.assoc, hφ]) m (keep κ d Z Z' ρ φ m hb hm) x, EtaleCohomologyTheory.W_pull_comp]
      rfl
  · classical
    let := C.fin
    obtain ⟨hι, V, hV, he, hi, -⟩ := id hC
    have c i : Chart ℓ (C.ι i ≫ φ) := by
      have := (C.prime i).1
      exact chart hl generic inj loc _ V hV (hi i).2 (hi i).1
    choose m hm h0 using fun i => (degreeAt κ d _ (C.ι i ≫ φ)).2.2 V hV (hi i).1
    replace h0 i := (h0 i (hi i).2).ne'
    choose x hx using fun i => (c i).pushes (hm i) (pullInt (C.ι i) _ y)
    choose k hk using fun i => Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    refine ⟨(∏ i, m i : ℕ), ∑ i, k i • x i, Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => h0 i), fun n P u hu τ hτ => ?_, ?_⟩
    · choose Q v hv σ hσ using fun i => (c i).ex n
      rw [add _ ℓ (n + 1) κ hl d Z φ C hC P u hu τ hτ Q v hv σ hσ, level_sum, Nat.cast_smul_eq_nsmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [level_nsmul (k i), ← hx i n _ _ (hv i) _ (hσ i), level_nsmul, level_nsmul, (cup ℓ).level_pull, map_nsmul, map_nsmul, map_nsmul, hk i,
        mul_nsmul]
    · rw [rat_sum (cup ℓ), PadicInt.coe_natCast, Cycle.trace, LinearMap.sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := tr _ _ (C.prime i) (C.ι i ≫ φ) (Category.assoc _ _ _) _ (hm i) (rat (x i))
      have h' := (c i).pull_rat (hm i) (cup ℓ) (hx i)
      rw [show (EtaleCohomologyTheory.W ℓ).pull (C.ι i ≫ φ) (2 * d) (rat (x i)) = _ from h', map_smul, rat_nsmul (cup ℓ), map_smul, ← (cup ℓ).rat_pull] at h
      rw [rat_nsmul (cup ℓ), ← smul_right_injective _ (Nat.cast_ne_zero.2 (h0 i)) h, hk i, Nat.cast_mul, mul_comm (m i : ℚ_[ℓ]), mul_smul]
      rfl

end MainClauses.ArithmeticGeometry.Chow
