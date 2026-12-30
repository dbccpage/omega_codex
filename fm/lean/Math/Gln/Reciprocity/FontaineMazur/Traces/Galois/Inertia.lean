import Gln.Reciprocity.FontaineMazur.Traces.Galois.HenselBound
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.FontaineMazur.Primes.AbsoluteFrobenius

noncomputable section

open NumberField IsDedekindDomain
open scoped Pointwise Nat

namespace FontaineMazurTheory.Traces.Galois

variable {Ω : Type} [Field Ω] [CharZero Ω] {first first' p : ℕ} {N N' : Subgroup Gal(Ω/ℚ)}

def UnramifiedFrom (first : ℕ) (N : Subgroup Gal(Ω/ℚ)) : Prop :=
  ∀ p : ℕ, p.Prime → first ≤ p → ∀ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal → (p : 𝓞 Ω) ∈ 𝔓 →
    𝔓.inertia Gal(Ω/ℚ) ≤ N

def FiniteInertia (p : ℕ) (N : Subgroup Gal(Ω/ℚ)) : Prop :=
  ∀ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal → (p : 𝓞 Ω) ∈ 𝔓 → N.relIndex (𝔓.inertia Gal(Ω/ℚ)) ≠ 0

def WildDvd (N : Subgroup Gal(Ω/ℚ)) (m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal ∧ (p : 𝓞 Ω) ∈ 𝔓 ∧
    ∀ k, p ^ k ∣ N.relIndex (𝔓.inertia Gal(Ω/ℚ)) → p ^ k ∣ m

theorem UnramifiedFrom.mono (h : UnramifiedFrom first N) (le : first ≤ first') (sub : N ≤ N') :
    UnramifiedFrom first' N' :=
  fun p hp ge 𝔓 max mem => (h p hp (le.trans ge) 𝔓 max mem).trans sub

theorem UnramifiedFrom.inf (h : UnramifiedFrom first N) (h' : UnramifiedFrom first N') :
    UnramifiedFrom first (N ⊓ N') :=
  fun p hp ge 𝔓 max mem => le_inf (h p hp ge 𝔓 max mem) (h' p hp ge 𝔓 max mem)

theorem FiniteInertia.mono (h : FiniteInertia p N) (sub : N ≤ N') : FiniteInertia p N' :=
  fun 𝔓 max mem => mt (Subgroup.relIndex_eq_zero_of_le_left sub) (h 𝔓 max mem)

theorem exists_conj_inertia {𝔓 : Ideal (𝓞 Ω)} (max : 𝔓.IsMaximal) (mem : (p : 𝓞 Ω) ∈ 𝔓)
    (τ : Gal(Ω/ℚ)) : ∃ 𝔔 : Ideal (𝓞 Ω), 𝔔.IsMaximal ∧ (p : 𝓞 Ω) ∈ 𝔔 ∧
      ∀ σ ∈ 𝔓.inertia Gal(Ω/ℚ), τ * σ * τ⁻¹ ∈ 𝔔.inertia Gal(Ω/ℚ) := by
  refine ⟨𝔓.comap (MulSemiringAction.toRingEquiv _ (𝓞 Ω) τ⁻¹), inferInstance, ?_, fun σ hσ x => ?_⟩
  · rwa [Ideal.mem_comap, map_natCast]
  · simpa [mul_smul, smul_sub] using hσ (τ⁻¹ • x)

theorem UnramifiedFrom.normalCore (h : UnramifiedFrom first N) : UnramifiedFrom first N.normalCore := by
  intro p hp ge 𝔓 max mem σ hσ τ
  obtain ⟨𝔔, max, mem, conj⟩ := exists_conj_inertia max mem τ
  exact h p hp ge 𝔔 max mem (conj σ hσ)

theorem FiniteInertia.normalCore (h : FiniteInertia p N) (H : Subgroup Gal(Ω/ℚ)) [H.FiniteIndex]
    (normal : ∀ τ ∈ H, ∀ σ ∈ N, τ * σ * τ⁻¹ ∈ N) : FiniteInertia p N.normalCore := by
  intro 𝔓 max mem
  have le : ⨅ q : Gal(Ω/ℚ) ⧸ H, N.comap (MulAut.conj q.out⁻¹).toMonoidHom ≤ N.normalCore := by
    intro σ hσ τ
    obtain ⟨k, eq⟩ := QuotientGroup.mk_out_eq_mul H τ⁻¹
    have := normal k k.2 _ (Subgroup.mem_iInf.1 hσ (τ⁻¹ : Gal(Ω/ℚ)))
    rw [eq] at this
    simpa [mul_assoc] using this
  refine mt (Subgroup.relIndex_eq_zero_of_le_left le) (Subgroup.relIndex_iInf_ne_zero fun q => ?_)
  obtain ⟨𝔔, max, mem, conj⟩ := exists_conj_inertia max mem q.out⁻¹
  rw [Subgroup.relIndex_comap]
  refine mt (Subgroup.relIndex_eq_zero_of_le_right ?_) (h 𝔔 max mem)
  exact Subgroup.map_le_iff_le_comap.2 conj

variable (Ω) in
abbrev restrict (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [Algebra F Ω] :
    Gal(Ω/ℚ) →* Gal(F/ℚ) := AlgEquiv.restrictNormalHom F

variable [IsGalois ℚ Ω]

variable (Ω) in
theorem exists_isMaximal_mem (hp : p.Prime) : ∃ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal ∧ (p : 𝓞 Ω) ∈ 𝔓 :=
  (Primes.isFrobenius_frob Ω hp).imp fun _ h => ⟨h.1, h.2.1⟩

theorem wildDvd_index (N : Subgroup Gal(Ω/ℚ)) [N.Normal] : WildDvd N N.index := fun _ hp =>
  (exists_isMaximal_mem Ω hp).imp fun _ h =>
    ⟨h.1, h.2, fun _ dvd => dvd.trans (N.relIndex_dvd_index_of_normal _)⟩

theorem exists_field (U : Subgroup Gal(Ω/ℚ)) [hU : U.Normal] (isOpen : IsOpen (U : Set Gal(Ω/ℚ))) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F) (_ : Algebra F Ω),
      (restrict Ω F).ker = U := by
  obtain ⟨F, rfl⟩ : ∃ F : IntermediateField ℚ Ω, F.fixingSubgroup = U :=
    ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen isOpen⟩⟩
  have finite := (InfiniteGalois.isOpen_iff_finite F).1 isOpen
  have galois := (InfiniteGalois.normal_iff_isGalois F).1 hU
  exact ⟨F, inferInstance, { to_finiteDimensional := finite }, galois, inferInstance,
    F.restrictNormalHom_ker⟩

variable (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [Algebra F Ω]

variable (Ω) in
theorem restrict_surjective : Function.Surjective (restrict Ω F) :=
  AlgEquiv.restrictNormalHom_surjective Ω

omit [IsGalois ℚ Ω] in
theorem algebraMap_restrict_smul (σ : Gal(Ω/ℚ)) (x : 𝓞 F) :
    algebraMap (𝓞 F) (𝓞 Ω) (restrict Ω F σ • x) = σ • algebraMap (𝓞 F) (𝓞 Ω) x :=
  RingOfIntegers.ext (σ.restrictNormal_commutes F x)

theorem map_inertia (𝔓 : Ideal (𝓞 Ω)) [𝔓.IsPrime] :
    (𝔓.inertia Gal(Ω/ℚ)).map (restrict Ω F) = (𝔓.under (𝓞 F)).inertia Gal(F/ℚ) := by
  have iff (σ) : restrict Ω F σ ∈ (𝔓.under (𝓞 F)).inertia Gal(F/ℚ) ↔
      ∀ x, σ • algebraMap (𝓞 F) (𝓞 Ω) x - algebraMap (𝓞 F) (𝓞 Ω) x ∈ 𝔓 :=
    forall_congr' fun x => by rw [← algebraMap_restrict_smul, ← map_sub]; rfl
  refine le_antisymm (Subgroup.map_le_iff_le_comap.2 fun σ hσ => (iff σ).2 fun _ => hσ _) fun τ hτ => ?_
  have : IsGalois F Ω := .tower_top_of_isGalois ℚ F Ω
  let : TopologicalSpace (𝓞 Ω) := ⊥
  have : DiscreteTopology (𝓞 Ω) := ⟨rfl⟩
  have : ContinuousSMul Gal(Ω/F) (𝓞 Ω) := continuousSMul_iff_stabilizer_isOpen.2 fun x =>
    Subgroup.isOpen_mono (fun _ h => RingOfIntegers.ext h) (stabilizer_isOpen_of_isIntegral (x : Ω))
  have : SMulCommClass Gal(Ω/F) (𝓞 F) (𝓞 Ω) := ⟨fun g a x => by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    exact congrArg (· * g • x) (RingOfIntegers.ext (g.commutes a))⟩
  have : Algebra.IsInvariant (𝓞 F) (𝓞 Ω) Gal(Ω/F) := ⟨fun x fixed => by
    obtain ⟨r, eq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (x : Ω)).2
      fun τ => congrArg RingOfIntegers.val (fixed τ)
    exact ⟨⟨r, (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap F Ω).injective).1
      (by rw [eq]; exact x.isIntegral_coe)⟩, RingOfIntegers.ext eq⟩⟩
  have triv (g : Gal(Ω/F)) : restrict Ω F (g.restrictScalars ℚ) = 1 := AlgEquiv.ext fun x =>
    (algebraMap F Ω).injective (((g.restrictScalars ℚ).restrictNormal_commutes F x).trans (g.commutes x))
  obtain ⟨σ, rfl, stab⟩ : ∃ σ, restrict Ω F σ = τ ∧ σ • 𝔓 = 𝔓 := by
    obtain ⟨σ, rfl⟩ := restrict_surjective Ω F τ
    obtain ⟨g, eq⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := 𝓞 F)
      (G := Gal(Ω/F)) (σ • 𝔓) 𝔓 (by
        ext x
        rw [Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_comap,
          ← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem,
          Ideal.Quotient.eq.2 ((iff σ⁻¹).1 (by rw [map_inv]; exact inv_mem hτ) x)])
    exact ⟨g.restrictScalars ℚ * σ, by rw [map_mul, triv, one_mul], (mul_smul ..).trans eq.symm⟩
  let e := Ideal.quotientEquiv 𝔓 𝔓 (MulSemiringAction.toRingEquiv _ _ σ) stab.symm
  obtain ⟨g, eq⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Gal(Ω/F))
    (𝔓.under (𝓞 F)) 𝔓 (.ofRingEquiv (f := e) fun x => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.Quotient.eq.2 ((iff σ).1 hτ x))
  refine ⟨σ * g.1⁻¹.restrictScalars ℚ, fun x => ?_, by rw [map_mul, triv, mul_one]⟩
  have : σ • g.1⁻¹ • x - g.1 • g.1⁻¹ • x ∈ 𝔓 :=
    Ideal.Quotient.eq.1 congr($eq (Ideal.Quotient.mk 𝔓 (g.1⁻¹ • x))).symm
  rwa [smul_inv_smul] at this

variable {F}

theorem card_inertia_eq_relIndex (w : HeightOneSpectrum (𝓞 F)) (𝔓 : Ideal (𝓞 Ω)) [𝔓.IsPrime]
    (mem : (w.residueChar : 𝓞 Ω) ∈ 𝔓) :
    Nat.card (w.asIdeal.inertia Gal(F/ℚ)) = (restrict Ω F).ker.relIndex (𝔓.inertia Gal(Ω/ℚ)) := by
  have := Fact.mk w.residueChar_prime
  let P : Ideal ℤ := .span {(w.residueChar : ℤ)}
  have max : P.IsMaximal := Int.ideal_span_isMaximal_of_prime _
  have : 𝔓.LiesOver P := ⟨max.eq_of_le Ideal.IsPrime.ne_top' (by simpa [P] using mem)⟩
  have : w.asIdeal.LiesOver P := w.liesOver_span_residueChar
  rw [Subgroup.relIndex_ker, map_inertia, Ideal.card_inertia_eq_ramificationIdxIn P,
    Ideal.card_inertia_eq_ramificationIdxIn P]

theorem UnramifiedFrom.lt_of_mem_ramified (h : UnramifiedFrom first (restrict Ω F).ker)
    (bad : p ∈ Primes.ramified F) : p < first := by
  obtain ⟨hp, dvd⟩ := Primes.mem_ramified.1 bad
  obtain ⟨w, rfl, ne⟩ := (dvd_discr_iff_exists_ramificationIdx_ne_one F hp).1 dvd
  obtain ⟨𝔓, max, mem⟩ := exists_isMaximal_mem Ω hp
  refine not_le.1 fun le => ne ?_
  rw [← card_inertia, card_inertia_eq_relIndex w 𝔓 mem, Subgroup.relIndex_eq_one]
  exact h _ hp le 𝔓 max mem

theorem UnramifiedFrom.logRootDiscr_le (h : UnramifiedFrom first (restrict Ω F).ker) {m : ℕ}
    (hm : m ≠ 0) (wild : WildDvd (restrict Ω F).ker m) :
    logRootDiscr F ≤ Real.log (first ! * m : ℕ) := by
  refine logRootDiscr_le_log first.factorial_ne_zero hm (fun p hp dvd =>
    Nat.dvd_factorial hp.pos (h.lt_of_mem_ramified (Primes.mem_ramified.2 ⟨hp, dvd⟩)).le) fun w => ?_
  obtain ⟨𝔓, max, mem, dvd⟩ := wild _ w.residueChar_prime
  rwa [card_inertia_eq_relIndex w 𝔓 mem]

end FontaineMazurTheory.Traces.Galois
