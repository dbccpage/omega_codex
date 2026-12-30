import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.Defs
import Gln.Reciprocity.FontaineMazur.Automorphy.Galois.Rational
import Gln.Reciprocity.FontaineMazur.Automorphy.AuxiliaryFields.Restriction
import Gln.Reciprocity.FontaineMazur.DeRham.Purity.FrobeniusPolynomials

open NumberField Filter

namespace FontaineMazurTheory.Automorphy.Completion

open Character Character.Euler Traces.Galois

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime]
  {F : Type} [Field F] [NumberField F] [Algebra F Ω] {σ : PadicAlgCl ℓ →+* ℂ} {bad bad' : Finset ℕ} {w w' n p : ℕ}
  {τ τ' : Gal(Ω/ℚ) → PadicAlgCl ℓ} {Z Z' : System F}

theorem inertiaOutside_le_iff_discr : inertiaOutside Ω bad ≤ (inclusion Ω F).range ↔ ∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr F → q ∈ bad := by
  have isOpen : IsOpen ((inclusion Ω F).range : Set Gal(Ω/ℚ)) := (isOpenEmbedding_inclusion Ω F).isOpen_range
  have closed := Subgroup.isClosed_of_isOpen _ isOpen
  refine ⟨fun le q hq dvd => ?_, fun h => inertiaOutside_le_of_isClosed closed fun q good hq 𝔓 max mem g hg => ?_⟩
  · have := finiteIndex_of_isOpen_galois isOpen
    obtain ⟨L, _, _, _, _, ker⟩ := Fields.exists_ker_restrict_eq (inclusion Ω F).range.normalCore
      (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ closed))
    have : IsGalois L Ω := .tower_top_of_isGalois ℚ L Ω
    have mem (x : F) : algebraMap F Ω x ∈ (algebraMap L Ω).fieldRange := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) _).2 fun g =>
      (mem_range_inclusion_iff (φ := inclusion Ω L g)).1 (Subgroup.normalCore_le _ (ker.le (AlgEquiv.ext fun y =>
        (algebraMap L Ω).injective (((inclusion Ω L g).restrictNormal_commutes L y).trans (g.commutes y))))) x
    let _ := ((algebraMap L Ω).rangeRestrictFieldEquiv.symm.toRingHom.comp ((algebraMap F Ω).codRestrict _ mem)).toAlgebra
    exact (inertiaOutside_le_ker_iff L).1 ((Subgroup.normal_le_normalCore.2 le).trans ker.ge) (Primes.mem_ramified.2 ⟨hq, dvd.trans (discr_dvd_discr F L)⟩)
  · have := charP_quotient hq mem
    exact mem_range_inclusion (RingHom.congr_fun (ringHom_eq_of_not_dvd_discr (p := q) (ι := g.toRingHom.comp (algebraMap F Ω))
      (ι' := algebraMap F Ω) (Ideal.Quotient.mk 𝔓) (mt (h q hq) good) fun a => Ideal.Quotient.eq.2 (hg (algebraMap (𝓞 F) (𝓞 Ω) a))))

open scoped Pointwise in
theorem trace_pow_eq_of_isFrobeniusOver (h : IsPureTrace bad (inclusion Ω F).range w τ) {v : Place F} (good : v.residueChar ∉ bad) {φ ψ}
    (hφ : IsFrobeniusOver v φ) (hψ : IsFrobeniusOver v ψ) (i : ℕ) : τ (φ ^ i) = τ (ψ ^ i) := by
  obtain ⟨𝔓, max, lies, acts⟩ := hφ
  obtain ⟨𝔔, max', lies', acts'⟩ := hψ
  have : IsGalois F Ω := .tower_top_of_isGalois ℚ F Ω
  obtain ⟨γ, mem, rfl⟩ : ∃ γ ∈ (inclusion Ω F).range, 𝔓 = γ • 𝔔 :=
    let ⟨γ, e⟩ := DeRham.Purity.exists_smul_eq_of_liesOver lies' lies
    ⟨_, ⟨γ, rfl⟩, e⟩
  have inertia : (γ⁻¹ * φ * γ)⁻¹ * ψ ∈ inertiaOutside Ω bad := inertia_le_inertiaOutside good v.residueChar_prime max' (residueChar_mem lies') fun x => by
    simpa [mul_smul, smul_sub] using 𝔔.sub_mem (Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 (acts (γ • ψ • x))) (acts' (ψ • x))
  rw [← h.isTrace.conj γ mem, ← inv_mul_mul_pow]
  exact h.apply_eq_of_coe_eq (by rw [QuotientGroup.mk_pow, QuotientGroup.mk_pow, QuotientGroup.eq.2 inertia])

variable (σ) in
theorem exists_matchesOutside (h : IsArithmetic bad (inclusion Ω F).range w τ) (rank : τ 1 = n) :
    ∃ a : Place F → Fin n → ℂ, IsUnitary a ∧ MatchesOutside σ bad w τ (ofFn a) := by
  have each (v : Place F) : ∃ a : Fin n → ℂ, (∀ i, ‖a i‖ = 1) ∧ (v.residueChar ∉ bad → ∀ ψ, IsFrobeniusOver v ψ → ∀ j : ℕ,
      σ (τ (ψ ^ j)) / (√v.residueChar : ℝ) ^ (j * w) = powerSum (residueDegree v) (Finset.univ.val.map a) j) := by
    by_cases good : v.residueChar ∈ bad
    · exact ⟨1, by simp, absurd good⟩
    obtain ⟨φ, hφ⟩ := exists_isFrobeniusOver Ω v
    have mem := hφ.pow_mem_iff (mt (inertiaOutside_le_iff_discr.1 h.inertia_le _ v.residueChar_prime) good)
    obtain ⟨⟨Y⟩, unit, hY⟩ := exists_unitary_eigenvalues (σ := σ) h.1 (isGoodFrobenius_of_over hφ good) ((mem _).2 dvd_rfl)
    obtain rfl : n = Y.length := by simpa [rank] using hY 0
    refine ⟨Y.get, fun i => unit _ (Y.get_mem i), fun _ ψ hψ j => ?_⟩
    rw [trace_pow_eq_of_isFrobeniusOver h.1 good hψ hφ, Fin.univ_val_map, List.ofFn_get]
    by_cases dvd : residueDegree v ∣ j
    · obtain ⟨k, rfl⟩ := dvd
      exact (hY k).trans (powerSum_mul (residueDegree_pos v) ..).symm
    · simp [powerSum, dvd, h.isTrace.zero _ (mt (mem j).1 dvd)]
  choose a unit eq using each
  exact ⟨a, unit, h, eq⟩

theorem Matches.exists_outside (h : Matches σ w τ Z) : ∃ bad, MatchesOutside σ bad w τ Z := by
  obtain ⟨bad, ar⟩ := h.1
  obtain ⟨S, hS⟩ := (eventually_cofinite.1 (eventually_above h.2)).exists_finset
  exact ⟨bad ∪ S, ar.mono Finset.subset_union_left, fun v good => not_not.1 (mt (hS _).2 (Finset.notMem_union.1 good).2) v rfl⟩

namespace MatchesOutside

theorem not_dvd_discr (h : MatchesOutside σ bad w τ Z) (hp : p.Prime) (good : p ∉ bad) : ¬(p : ℤ) ∣ discr F :=
  mt (inertiaOutside_le_iff_discr.1 h.1.inertia_le p hp) good

theorem mono (h : MatchesOutside σ bad w τ Z) (le : ∀ q ∈ bad, q.Prime → q ∈ bad') : MatchesOutside σ bad' w τ Z := by
  have good {q : ℕ} (hq : q.Prime) (k : q ∉ bad') : q ∉ bad := fun mem => k (le q mem hq)
  have frob {q} {φ : Gal(Ω/ℚ)} (k : IsGoodFrobenius bad' q φ) : IsGoodFrobenius bad q φ := ⟨k.1, good k.1 k.2, k.3⟩
  have inertia : inertiaOutside Ω bad' ≤ inertiaOutside Ω bad :=
    inertiaOutside_le_of_isClosed isClosed_inertiaOutside fun q k hq _ => inertia_le_inertiaOutside (good hq k) hq
  obtain ⟨h, eq⟩ := h
  exact ⟨⟨⟨le _ h.ell_mem Fact.out, h.isOpen, inertia.trans h.inertia_le, h.isTrace, h.continuous, fun g k => h.unramified g (inertia k),
    fun k => h.pure (frob k)⟩, h.rational.imp fun _ e => ⟨e.1, fun k => e.2 (frob k)⟩⟩, fun v k => eq v (good v.residueChar_prime k)⟩

theorem congr (h : MatchesOutside σ bad w τ Z) (eq : ∀ v : Place F, v.residueChar ∉ bad → Z v = Z' v) : MatchesOutside σ bad w τ Z' :=
  ⟨h.1, fun v good => eq v good ▸ h.2 v good⟩

protected theorem product (h : MatchesOutside σ bad w τ Z) (h' : MatchesOutside σ bad w' τ' Z') :
    MatchesOutside σ bad (w + w') (τ * τ') (product Z Z') :=
  ⟨h.1.mul h'.1, fun v good ψ hψ i => by rw [powerSum_product, ← h.2 v good ψ hψ, ← h'.2 v good ψ hψ, Pi.mul_apply, map_mul]; ring⟩

protected theorem baseChangeTo (h : MatchesOutside σ bad w τ Z) (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra E Ω]
    [IsScalarTower F E Ω] (ramified : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr E → q ∈ bad) :
    MatchesOutside σ bad w (res (inclusion Ω E).range τ) (baseChangeTo E Z) := by
  refine ⟨h.1.restrict (by rintro _ ⟨g, rfl⟩; exact ⟨g.restrictScalars F, rfl⟩) (isOpenEmbedding_inclusion Ω E).isOpen_range
    (inertiaOutside_le_iff_discr.2 ramified), fun u good ψ hψ i => ?_⟩
  have mem := hψ.pow_mem_iff (mt (ramified _ u.residueChar_prime) good) i
  by_cases dvd : residueDegree u ∣ i
  swap; · simp [powerSum, dvd, res_of_notMem (mt mem.1 dvd)]
  have char := u.residueChar_under (K := F)
  have : u.asIdeal.LiesOver (u.under (𝓞 F)).asIdeal := ⟨rfl⟩
  have below : IsFrobeniusOver (u.under (𝓞 F)) ψ := hψ.imp fun 𝔓 ⟨max, _, acts⟩ => ⟨max, .trans 𝔓 u.asIdeal _, char ▸ acts⟩
  have degree : residueDegree u = residueDegree (u.under (𝓞 F)) * u.asIdeal.inertiaDeg (𝓞 F) := Ideal.inertiaDeg_tower ..
  rw [res_of_mem (mem.2 dvd), ← char, h.2 _ (char ▸ good) ψ below]
  obtain ⟨k, rfl⟩ := dvd
  rw [powerSum_mul (residueDegree_pos u), degree, mul_assoc, powerSum_mul (residueDegree_pos _)]
  simp [baseChangeTo, pow_mul]

theorem ind_eq (h : MatchesOutside σ bad w τ Z) {φ} (hφ : IsGoodFrobenius bad p φ) (i : ℕ) :
    σ (ind (inclusion Ω F).range τ (φ ^ i)) / (√p : ℝ) ^ (i * w) = fieldSums Z p i := by
  have := h.1.finiteIndex
  have := Fintype.ofFinite (Gal(Ω/ℚ) ⧸ (inclusion Ω F).range)
  rw [fieldSums, ← ind_pow_eq_sum (τ := fun g => σ (τ g) / (√p : ℝ) ^ (i * w)) (fun γ hγ g => by simp only [h.1.isTrace.conj γ hγ]) hφ.1
    (h.not_dvd_discr hφ.1 hφ.2) hφ.3 fun v ψ e hψ => e ▸ h.2 v (e ▸ hφ.2) ψ hψ i]
  simp only [ind, finsum_eq_sum_of_fintype, map_sum, Finset.sum_div]

end MatchesOutside

end FontaineMazurTheory.Automorphy.Completion
