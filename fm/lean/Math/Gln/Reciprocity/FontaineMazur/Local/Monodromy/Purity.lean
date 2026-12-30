import Gln.Reciprocity.FontaineMazur.Local.Monodromy.Induction
import Gln.Reciprocity.FontaineMazur.Local.Monodromy.Grothendieck
import Gln.Reciprocity.FontaineMazur.Character.Reduction.Trace
import Gln.Reciprocity.FontaineMazur.WeightMonodromyStatement

noncomputable section

open NumberField Matrix Filter Topology Polynomial
open IsNilpotent (exp)
open scoped Kronecker

namespace FontaineMazurTheory.Local.Monodromy

open Character

variable {Ω : Type} [Field Ω] [CharZero Ω] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {w q f Q : ℕ} {𝔔 : Ideal (𝓞 Ω)}
  {α : PadicAlgCl ℓ} {n : Type} [Fintype n] [DecidableEq n] {A : Type} [Group A] {i : A →* Gal(Ω/ℚ)}
  {ρ : A →* Matrix n n (PadicAlgCl ℓ)} {N : Matrix n n (PadicAlgCl ℓ)} {σ : A}

variable (ρ) in
@[simps] def square : A →* Matrix (n × n) (n × n) (PadicAlgCl ℓ) where
  toFun a := ρ a ⊗ₖ ρ a
  map_one' := by simp
  map_mul' _ _ := by simp [mul_kronecker_mul]

variable (ρ) in
@[simps] def dual (χ : A →* PadicAlgCl ℓ) : A →* Matrix n n (PadicAlgCl ℓ) where
  toFun a := χ a • (ρ a⁻¹)ᵀ
  map_one' := by simp
  map_mul' a _ := by simp [smul_smul, mul_comm (χ a)]

theorem IsArithmeticRep.square (h : IsArithmeticRep i w ρ) : IsArithmeticRep i (w + w) (square ρ) :=
  have ⟨bad, _, ar, trace⟩ := h
  ⟨bad, _, ar.mul ar, by simp [trace, trace_kronecker]⟩

theorem IsArithmeticRep.dual (h : IsArithmeticRep i w ρ) {χ : Gal(Ω/ℚ) →* PadicAlgCl ℓ} (hχ : IsTate χ) :
    IsArithmeticRep i w (dual ρ (χ.comp i ^ w)) :=
  have ⟨bad, _, ar, trace⟩ := h
  ⟨bad, _, ar.dual hχ, fun a => by simp only [← map_inv i, trace]; simp⟩

variable [TopologicalSpace A] {I : Subgroup A}

theorem IsMonodromy.shifts (h : IsMonodromy I σ Q ρ N) (hQ : Q ≠ 0) : Shifts (ρ σ⁻¹) N (Q : PadicAlgCl ℓ)⁻¹ := by
  rw [Shifts, eq_inv_smul_iff₀ (by simpa), ← Matrix.mul_smul, ← h.conj]
  simp [← mul_assoc, ← map_mul]

theorem IsMonodromy.dual [IsTopologicalGroup A] (h : IsMonodromy I σ Q ρ N) {χ : A →* PadicAlgCl ℓ} (one : ∀ a ∈ I, χ a = 1) :
    IsMonodromy I σ Q (dual ρ χ) Nᵀ where
  isNilpotent := isNilpotent_transpose_iff.2 h.isNilpotent
  eventually := by
    filter_upwards [(continuous_inv.tendsto' (1 : A) 1 inv_one).eventually h.eventually] with a ha mem
    refine (ha (inv_mem mem)).imp fun c hc => ?_
    rw [dual_apply, one a mem, one_smul, hc, ← transpose_smul, exp_transpose (h.isNilpotent.smul c)]
  conj := by
    rw [← transpose_smul, ← h.conj]
    simp [smul_smul, mul_assoc, ((Group.isUnit σ).map χ).ne_zero]

section

variable [IsGalois ℚ Ω] [IsAlgClosed Ω] (h : Setting ℓ q 𝔔)
include h

theorem Setting.tate_eq {χ : Gal(Ω/ℚ) →* PadicAlgCl ℓ} (hχ : IsTate χ) {g : Gal(Ω/ℚ)} (hg : Raises 𝔔 g (q ^ f)) :
    χ g⁻¹ = q ^ f := by
  have := h.max
  have good : q ∉ ({ℓ} : Finset ℕ) := by simpa using h.ne
  obtain ⟨φ, hφ : Raises 𝔔 φ⁻¹ q⟩ := Primes.exists_inv_smul_sub_pow_mem h.prime 𝔔 h.mem
  rw [← hχ.apply ⟨h.prime, good, 𝔔, h.max, h.mem, hφ⟩, ← map_pow,
    ← hχ.isArithmetic.unramified _ (inertia_le_inertiaOutside good h.prime h.max h.mem (hg.mul_inv_mem (hφ.pow f))) g⁻¹,
    inv_mul_cancel_left, inv_pow, inv_inv]

variable (hi : IsOpenEmbedding i) (hf : f ≠ 0) (hσ : Raises 𝔔 (i σ) (q ^ f))
include hi hf hσ

theorem Setting.upper (ar : IsArithmeticRep i w ρ) (hN : IsMonodromy ((𝔔.inertia Gal(Ω/ℚ)).comap i) σ (q ^ f) ρ N)
    {v} {j : ℕ} (ne : v ≠ 0) (eq : ρ σ⁻¹ *ᵥ v = α • v) (zero : N ^ j *ᵥ v = 0) (e : PadicAlgCl ℓ →+* ℂ) :
    ‖e α‖ ^ 2 ≤ ((q ^ f : ℕ) : ℝ) ^ (w + j - 1 : ℤ) := by
  have pos : 0 < q ^ f := pow_pos h.prime.pos f
  induction j with
  | zero => simp [ne] at zero
  | succ j ih =>
  by_cases short : N ^ j *ᵥ v = 0
  · exact (ih short).trans (zpow_le_zpow_right₀ (mod_cast pos) (by omega))
  obtain ⟨B, hB, killed, eigen⟩ := (hN.shifts pos.ne').exists_square eq zero short
  have small := (h.isSmall hi ar.square hf hσ (v := B.vec) (by simpa using hB)
    (hN.eventually.mono fun a ha mem => by
      obtain ⟨c, hc⟩ := ha mem
      have nil := hN.isNilpotent.smul c
      have := semiconjBy_exp (u := B) (isNilpotent_transpose_iff.2 nil) nil.neg (by simp [SemiconjBy, killed])
      rw [square_apply, kronecker_mulVec_vec, hc, ← exp_transpose nil, mul_assoc, this.eq, ← mul_assoc,
        nil.exp_mul_exp_neg_self, one_mul])
    (by rw [square_apply, kronecker_mulVec_vec, eigen, vec_smul])).2 e
  generalize q ^ f = Q at pos small
  rw [← mul_two, pow_mul, sq_le_sq₀ (by positivity) (by positivity)] at small
  rw [show (w + (j + 1 : ℕ) - 1 : ℤ) = (j + w : ℕ) by omega, zpow_natCast, pow_add _ j, ← inv_mul_le_iff₀ (by positivity)]
  simpa using small

theorem Setting.hasBounds [IsTopologicalGroup A] (ar : IsArithmeticRep i w ρ)
    (hN : IsMonodromy ((𝔔.inertia Gal(Ω/ℚ)).comap i) σ (q ^ f) ρ N) : HasBounds (ρ σ⁻¹) N (q ^ f) w where
  two_le := Nat.one_lt_pow hf h.prime.one_lt
  isUnit := (Group.isUnit _).map ρ
  shifts := hN.shifts (pow_ne_zero _ h.prime.ne_zero)
  integral ne eq zero := (h.isSmall hi ar hf hσ ne (hN.eventually.mono fun a ha mem => by
    obtain ⟨c, hc⟩ := ha mem
    rw [hc, exp_mulVec (hN.isNilpotent.smul c) (by simp [smul_mulVec, zero])]) eq).1
  upper := h.upper hi hf hσ ar hN
  lower {α v j} ne eq zero e := by
    obtain ⟨χ, hχ⟩ := exists_isTate Ω ℓ
    have pos : 0 < q ^ f := pow_pos h.prime.pos f
    have inv : α • (ρ σ)ᵀ *ᵥ v = v := by
      rw [← mulVec_smul, ← eq, mulVec_mulVec, ← transpose_mul, ← map_mul]; simp
    have hα : α ≠ 0 := by rintro rfl; exact ne (by simpa using inv.symm)
    have bound := h.upper hi hf hσ (α := ((q ^ f : ℕ) : PadicAlgCl ℓ) ^ (w : ℤ) * α⁻¹) (ar.dual hχ)
      (hN.dual fun a ha => by simp [show χ (i a) = 1 by simpa using h.tate_eq hχ (f := 0) (raises_one.2 ha)]) ne
      (by rw [dual_apply, inv_inv, smul_mulVec, (eq_inv_smul_iff₀ hα).2 inv, smul_smul, MonoidHom.pow_apply,
        MonoidHom.comp_apply, map_inv i, h.tate_eq hχ hσ]; simp) zero e
    generalize q ^ f = Q at pos bound
    have : 0 < ‖e α‖ := by simpa
    rw [norm_zpow_mul pos.ne', map_inv₀, norm_inv, inv_pow, ← div_eq_mul_inv, div_le_comm₀ (by positivity) (by positivity),
      ← zpow_sub₀ (by positivity)] at bound
    exact bound.trans_eq' (by congr 1; ring)

end

theorem mem_aroots_minpoly_iff (hα : IsIntegral ℚ α) {z : ℂ} :
    z ∈ (minpoly ℚ α).aroots ℂ ↔ ∃ e : PadicAlgCl ℓ →+* ℂ, e α = z := by
  rw [mem_aroots, and_iff_right (minpoly.ne_zero hα)]
  refine ⟨fun root => ?_, fun ⟨e, eq⟩ => eq ▸ minpoly.aeval_algHom ℚ e.toRatAlgHom α⟩
  have := Fact.mk (minpoly.irreducible hα)
  refine (exists_complexEmbedding (AdjoinRoot.lift _ α (minpoly.aeval ℚ α)) (AdjoinRoot.lift _ z root)).imp fun e he => ?_
  have := RingHom.congr_fun he (AdjoinRoot.root _)
  exact (congrArg e (AdjoinRoot.lift_root _)).symm.trans (this.trans (AdjoinRoot.lift_root _))

theorem weightSpace_eq {r : ℕ} (Φ : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)) (Q : ℕ) (m : ℤ) :
    weightSpace Φ Q m = weightPart Φ Q m := by
  refine iSup_congr fun α => iSup_congr_Prop (and_congr_right fun hα => ?_) fun _ => rfl
  simp only [mem_aroots_minpoly_iff hα.tower_top, forall_exists_index, forall_apply_eq_imp_iff]
  refine forall_congr' fun e => ?_
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), ← Real.rpow_mul_natCast (by positivity)]
  simp

theorem isGalois_rat (F Ω : Type) [Field F] [NumberField F] [Field Ω] [CharZero Ω] [Algebra F Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic F Ω] : IsGalois ℚ Ω :=
  have : IsAlgClosure ℚ Ω := ⟨‹_›, .trans ℚ F Ω⟩
  inferInstance

open Euler Traces.Galois in
theorem weightMonodromy_of_eigenvalueBound
    (bound : ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] (ℓ : ℕ) [Fact ℓ.Prime], EigenvalueBound Ω ℓ) :
    WeightMonodromyForPureRepresentations := by
  intro F E _ _ _ _ ℓ hℓ j w r ρ S P hρ polynomials integral pure 𝔮 𝔔 σ away max lies frob
  let _ : Algebra ℚ (AlgebraicClosure F) := DivisionRing.toRatAlgebra
  have := isGalois_rat F (AlgebraicClosure F)
  have ar : IsArithmeticRep (inclusion _ F) w ((Units.coeHom _).comp ρ) :=
    ⟨_, _, HasPolynomials.isArithmetic polynomials hρ integral fun 𝔭 out e α root => by
      rw [pure 𝔭 out e α root, ← pow_residueDegree, Real.sqrt_eq_rpow, Nat.cast_pow,
        ← Real.rpow_natCast_mul (by positivity), ← Real.rpow_mul_natCast (by positivity)]
      congr 1; push_cast; ring, extendedTrace_inclusion ρ⟩
  have mem := residueChar_mem lies
  have h : Setting ℓ 𝔮.residueChar 𝔔 := ⟨bound _ ℓ, 𝔮.residueChar_prime,
    fun eq => away (by simpa [lies.over, eq] using mem), max, mem⟩
  have hi := isOpenEmbedding_inclusion (Ω := AlgebraicClosure F) (K := F)
  have hf := (residueDegree_pos 𝔮).ne'
  simp only [weightSpace_eq, ← pow_residueDegree] at frob ⊢
  have hσ : Raises 𝔔 (inclusion _ F σ) _ := frob
  obtain ⟨N, hN, attained⟩ := ((hσ.isInertia (pow_ne_zero _ h.prime.ne_zero) h.prime mem).comap hi.isInducing).exists_isMonodromy
    ((Nat.coprime_primes hℓ.out h.prime).2 h.ne.symm) (Nat.one_lt_pow hf h.prime.one_lt) ((Units.coeHom _).comp ρ)
    (Units.continuous_val.comp hρ)
  have bounds := h.hasBounds hi hf hσ ar hN
  exact ⟨bounds.iSup_eq_top, N, hN.isNilpotent, attained, hN.eventually, bounds.bijOn (nonempty_complexEmbedding ℓ).some⟩

end FontaineMazurTheory.Local.Monodromy
