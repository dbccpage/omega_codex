import Gln.PadicHodgeTheory.DeRham.PeriodRings.TateVanishing
import Gln.Reciprocity.AllWeights.RigidGeometry.DiscCover.Defs

noncomputable section

open DeRhamLocal

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable {d : ℕ} {Γ : Subgroup (PadicAbsoluteGaloisGroup₃ p)} [Γ.FiniteIndex]

namespace PoleAux

theorem chi_mul (g h : PadicAbsoluteGaloisGroup₃ p) : 1 + cyclotomicCharSubOne (g * h) = (1 + cyclotomicCharSubOne g) * (1 + cyclotomicCharSubOne h) := by
  simp [cyclotomicCharSubOne]

theorem padicComplexGalois_smul (g : PadicAbsoluteGaloisGroup₃ p) (r : ℚ_[p]) (c : ℂ_[p]) : galoisPadicComplex g (r • c) = r • galoisPadicComplex g c := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ControlsAux.galoisPadicComplex_algebraMap]

end PoleAux

open PoleAux in
theorem eq_zero_of_eigen {n : ℤ} (ne : n ≠ 0) {c : ℂ_[p]} (eig : ∀ g ∈ Γ, galoisPadicComplex g c = (1 + cyclotomicCharSubOne g) ^ n • c) : c = 0 := by
  letI := Fintype.ofFinite (PadicAbsoluteGaloisGroup₃ p ⧸ Γ)
  let φ : PadicAbsoluteGaloisGroup₃ p → ℂ_[p] := fun σ => ((1 + cyclotomicCharSubOne σ) ^ n)⁻¹ • galoisPadicComplex σ c
  have nz : ∀ σ : PadicAbsoluteGaloisGroup₃ p, (1 + cyclotomicCharSubOne σ) ^ n ≠ 0 := fun σ => zpow_ne_zero n (ControlsAux.chi_ne σ)
  have right : ∀ σ, ∀ γ ∈ Γ, φ (σ * γ) = φ σ := fun σ γ hγ => by
    simp only [φ]
    rw [padicComplexGalois_mul, eig γ hγ, padicComplexGalois_smul, chi_mul, mul_zpow, smul_smul, mul_inv, inv_mul_cancel_right₀ (nz γ)]
  have left : ∀ g σ, galoisPadicComplex g (φ σ) = (1 + cyclotomicCharSubOne g) ^ n • φ (g * σ) := fun g σ => by
    simp only [φ]
    rw [padicComplexGalois_smul, padicComplexGalois_mul, chi_mul, mul_zpow, smul_smul, mul_inv, mul_inv_cancel_left₀ (nz g)]
  have out : ∀ (g : PadicAbsoluteGaloisGroup₃ p) (x : PadicAbsoluteGaloisGroup₃ p ⧸ Γ), φ (g * x.out) = φ (g • x).out := fun g x => by
    obtain ⟨γ, hγ⟩ := QuotientGroup.mk_out_eq_mul Γ (g * x.out)
    rw [← right _ γ γ.2, ← hγ, ← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq']
  have zero : ∏ x : PadicAbsoluteGaloisGroup₃ p ⧸ Γ, φ x.out = 0 := by
    refine ControlsAux.eq_zero_of_eigen (n := n * Fintype.card (PadicAbsoluteGaloisGroup₃ p ⧸ Γ))
      (mul_ne_zero ne (Int.natCast_ne_zero.2 Fintype.card_ne_zero)) fun g => ?_
    rw [map_prod]
    simp only [left, out]
    rw [Finset.prod_smul, Finset.prod_const, Finset.card_univ, zpow_mul, zpow_natCast]
    exact congrArg _ (Equiv.prod_comp (MulAction.toPerm g) fun x : PadicAbsoluteGaloisGroup₃ p ⧸ Γ => φ x.out)
  obtain ⟨x, -, hx⟩ := Finset.prod_eq_zero_iff.1 zero
  exact (map_eq_zero _).1 ((smul_eq_zero.1 hx).resolve_left (inv_ne_zero (nz _)))

namespace PoleAux

theorem exists_bound {V : Type} [AddCommGroup V] [Module ℂ_[p] V] [Module.Finite ℂ_[p] V] (S : Γ → V →+ V) (T : Γ → V →ₗ[ℂ_[p]] V)
    (semi : ∀ g c v, S g (c • v) = galoisPadicComplex g.1 c • S g v) (inj : ∀ g, Function.Injective (T g)) :
    ∃ k : ℕ, ∀ m > k, ∀ v, (∀ g : Γ, S g v = algebraMap ℚ_[p] ℂ_[p] (1 + cyclotomicCharSubOne g.1) ^ m • T g v) → v = 0 := by
  classical
  let W : Set ℕ := {m | ∃ v ≠ 0, ∀ g : Γ, S g v = algebraMap ℚ_[p] ℂ_[p] (1 + cyclotomicCharSubOne g.1) ^ m • T g v}
  choose v nz eig using fun m : W => m.2
  have ind : LinearIndependent ℂ_[p] v := by
    refine linearIndependent_iff'.2 fun s => ?_
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      intro c hc
      rw [Finset.sum_insert ha] at hc
      have ca : c a = 0 := by
        by_contra ne
        have e : v a + ∑ i ∈ s, ((c a)⁻¹ * c i) • v i = 0 := by
          simpa only [smul_add, inv_smul_smul₀ ne, Finset.smul_sum, smul_smul, smul_zero, inv_mul_cancel₀ ne, one_smul]
            using congrArg ((c a)⁻¹ • ·) hc
        have all : ∀ i ∈ s, (c a)⁻¹ * c i = 0 := fun i hi => by
          refine eq_zero_of_eigen (Γ := Γ) (n := (a.1 : ℤ) - i.1)
            (sub_ne_zero.2 fun h => ha (by rwa [Subtype.ext (Int.natCast_inj.1 h)])) fun g hg => ?_
          set χ := algebraMap ℚ_[p] ℂ_[p] (1 + cyclotomicCharSubOne g) with hχ
          have e₁ : χ ^ a.1 • v a + ∑ i ∈ s, (galoisPadicComplex g ((c a)⁻¹ * c i) * χ ^ i.1) • v i = 0 := by
            apply inj ⟨g, hg⟩
            have := congrArg (S ⟨g, hg⟩) e
            simp only [map_add, map_sum, semi, eig, map_zero, smul_smul] at this
            simpa only [map_add, map_sum, map_smul, map_zero, hχ] using this
          have e₂ := ih (fun i => galoisPadicComplex g ((c a)⁻¹ * c i) * χ ^ i.1 - χ ^ a.1 * ((c a)⁻¹ * c i)) (by
            simp only [sub_smul, Finset.sum_sub_distrib, mul_smul (χ ^ a.1), ← Finset.smul_sum]
            rw [eq_neg_of_add_eq_zero_right e, eq_neg_of_add_eq_zero_right e₁, smul_neg, sub_self]) i hi
          have χne : χ ≠ 0 := (map_ne_zero _).2 (ControlsAux.chi_ne g)
          rw [Algebra.smul_def, map_zpow₀, ← hχ, zpow_sub₀ χne, zpow_natCast, zpow_natCast, div_mul_eq_mul_div,
            eq_div_iff (pow_ne_zero _ χne)]
          exact sub_eq_zero.1 e₂
        rw [Finset.sum_eq_zero fun i hi => by rw [all i hi, zero_smul], add_zero] at e
        exact nz a e
      rw [ca, zero_smul, zero_add] at hc
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      exacts [ca, ih c hc i hi]
  obtain ⟨k, hk⟩ := (Set.finite_coe_iff.1 ind.finite_of_isNoetherian : W.Finite).bddAbove
  exact ⟨k, fun m hm v hv => by_contra fun ne => hm.not_ge (hk ⟨v, ne, hv⟩)⟩

theorem eq_of_tI_pow_smul_matrix_eq (j : ℕ) {X Y : Matrix (Fin d) (Fin d) (ExtendedRobbaInterval p)} (h : tI p ^ j • X = tI p ^ j • Y) : X = Y := by
  obtain ⟨c, -, -, hc⟩ := exists_period_bound (p := p)
  induction j with
  | zero => simpa using h
  | succ j ih =>
    refine ih (Matrix.ext fun a b => ?_)
    have e := congrFun (congrFun h a) b
    simp only [pow_succ', Matrix.smul_apply, smul_eq_mul, mul_assoc] at e ⊢
    have := hc (tI p ^ j * X a b - tI p ^ j * Y a b)
    rw [mul_sub, e, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

abbrev Θ : Matrix (Fin d) (Fin d) (ExtendedRobbaInterval p) →ₐ[ℚ_[p]] Matrix (Fin d) (Fin d) ℂ_[p] := (thetaI p).mapMatrix

theorem theta_eq_zero {X : Matrix (Fin d) (Fin d) (ExtendedRobbaInterval p)} : Θ X = 0 ↔ ∃ Y, X = tI p • Y := by
  constructor
  · intro h
    choose Y hY using fun a b => ControlsAux.thetaI_eq_zero.1 (congrFun (congrFun h a) b)
    exact ⟨Matrix.of Y, Matrix.ext hY⟩
  · rintro ⟨Y, rfl⟩
    exact Matrix.ext fun a b => ControlsAux.thetaI_eq_zero.2 (dvd_mul_right _ _)

theorem theta_act (r : Matrix (Fin d) (Fin d) ℚ_[p]) (g : PadicAbsoluteGaloisGroup₃ p) (X : Matrix (Fin d) (Fin d) (ExtendedRobbaInterval p)) :
    Θ (r.map (algebraMap ℚ_[p] _) * X.map (g • ·)) = (algebraMap ℚ_[p] ℂ_[p]).mapMatrix r * (galoisPadicComplex g).mapMatrix (Θ X) := by
  rw [map_mul]
  congr 1
  · exact Matrix.ext fun a b => (thetaI p).commutes _
  · exact Matrix.ext fun a b => thetaI_smul g _

theorem map_smul_cyclotomicPeriod_pow_smul (g : PadicAbsoluteGaloisGroup₃ p) (j : ℕ) (X : Matrix (Fin d) (Fin d) (ExtendedRobbaInterval p)) :
    (tI p ^ j • X).map (g • ·) = tI p ^ j • (1 + cyclotomicCharSubOne g) ^ j • X.map (g • ·) := by
  ext a b
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, smul_mul', smul_pow', smul_period, smul_pow, smul_mul_assoc, mul_smul_comm]

end PoleAux

open PoleAux in
theorem exists_pole {ρ : PadicAbsoluteGaloisGroup₃ p → Matrix (Fin d) (Fin d) ℚ_[p]} (unit : ∀ g ∈ Γ, IsUnit (ρ g)) {L : ℕ → Matrix (Fin d) (Fin d) (ExtendedRobbaInterval p)}
    (zero : IsUnit (L 0)) (h : ∀ g ∈ Γ, ∃ D : ℕ → Matrix (Fin d) (Fin d) (ExtendedRobbaInterval p), ∀ n,
      (1 + cyclotomicCharSubOne g) ^ n • ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, L ij.1 * (tI p ^ ij.2 • D ij.2) = (ρ g).map (algebraMap ℚ_[p] _) * (L n).map (g • ·)) :
    ∃ k, ∀ n, ∃ M : Matrix (Fin d) (Fin d) (ExtendedRobbaInterval p), tI p ^ k • L n = tI p ^ n • M := by
  choose D hD using fun g : Γ => h g.1 g.2
  have unitD : ∀ g, IsUnit (Θ (D g 0)) := fun g => by
    have e := congrArg Θ (hD g 0)
    rw [theta_act, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, pow_zero, pow_zero, one_smul, one_smul, map_mul] at e
    have u := ((unit g.1 g.2).map (algebraMap ℚ_[p] ℂ_[p]).mapMatrix).mul ((zero.map Θ).map (galoisPadicComplex g.1).mapMatrix)
    rw [← e] at u
    exact (Units.isUnit_units_mul (zero.map Θ).unit _).1 u
  obtain ⟨k, hk⟩ := exists_bound (Γ := Γ) (V := Matrix (Fin d) (Fin d) ℂ_[p])
    (fun g => (AddMonoidHom.mulLeft ((algebraMap ℚ_[p] ℂ_[p]).mapMatrix (ρ g.1))).comp (galoisPadicComplex g.1).mapMatrix.toAddMonoidHom)
    (fun g => LinearMap.mulRight ℂ_[p] (Θ (D g 0)))
    (fun g c v => by
      change _ * (c • v).map (galoisPadicComplex g.1) = _ • (_ * v.map (galoisPadicComplex g.1))
      rw [← mul_smul_comm]
      congr 1
      exact Matrix.ext fun a b => map_mul (galoisPadicComplex g.1) c (v a b))
    (fun g => (unitD g).mul_left_injective)
  refine ⟨k, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have key : ∀ j, k + j ≤ n → ∃ M, L n = tI p ^ j • M := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨L n, by simp⟩
    | succ j ihj =>
      intro le
      obtain ⟨X, hX⟩ := ihj (by omega)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le le
      suffices Θ X = 0 by
        obtain ⟨Y, rfl⟩ := theta_eq_zero.1 this
        exact ⟨Y, by rw [hX, pow_succ, mul_smul]⟩
      refine hk (k + 1 + m) (by omega) _ fun g => ?_
      obtain ⟨R, hR⟩ : ∃ R, ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (k + (j + 1) + m)).erase (k + (j + 1) + m, 0),
          L ij.1 * (tI p ^ ij.2 • D g ij.2) = tI p ^ j • tI p • R := by
        refine Finset.sum_induction _ (fun Z => ∃ R, Z = tI p ^ j • tI p • R) ?_ ⟨0, by simp⟩ ?_
        · rintro _ _ ⟨R, rfl⟩ ⟨R', rfl⟩
          exact ⟨R + R', by rw [smul_add, smul_add]⟩
        · rintro ⟨a, b⟩ hab
          rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal, Ne, Prod.mk.injEq] at hab
          obtain ⟨M, hM⟩ := ih a (by omega)
          refine ⟨tI p ^ m • (M * D g b), eq_of_tI_pow_smul_matrix_eq k ?_⟩
          rw [← smul_mul_assoc, hM, smul_mul_smul_comm, ← pow_add, hab.2, smul_smul, smul_smul, smul_smul]
          congr 1
          ring
      have e := hD g (k + (j + 1) + m)
      rw [← Finset.add_sum_erase _ _ (a := (k + (j + 1) + m, 0)) (by simp), hR, hX, map_smul_cyclotomicPeriod_pow_smul, pow_zero, one_smul,
        smul_mul_assoc, ← smul_add, smul_comm, mul_smul_comm, mul_smul_comm] at e
      have e' := congrArg Θ (eq_of_tI_pow_smul_matrix_eq j e)
      rw [map_smul, map_smul, theta_act, map_add, theta_eq_zero.2 ⟨R, rfl⟩, add_zero, map_mul,
        show k + (j + 1) + m = j + (k + 1 + m) by omega, pow_add, mul_smul] at e'
      have e'' := smul_right_injective _ (pow_ne_zero j (ControlsAux.chi_ne g.1)) e'
      rw [← map_pow, algebraMap_smul]
      exact e''.symm
  rcases le_total k n with le | le
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    obtain ⟨M, hM⟩ := key j le_rfl
    exact ⟨M, by rw [hM, pow_add, mul_smul]⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    exact ⟨tI p ^ j • L n, by rw [pow_add, mul_smul]⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
