import Gln.Reciprocity.FontaineMazur.Character.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.FontaineMazur.Traces.Galois.Inertia
import Gln.Reciprocity.FontaineMazur.Primes.FrobeniusDense

noncomputable section

open NumberField Filter Topology FontaineMazurTheory.Traces.Galois
open scoped Pointwise

namespace FontaineMazurTheory.Character

variable {Ω : Type} [Field Ω] [CharZero Ω] {bad bad' : Finset ℕ} {H : Subgroup Gal(Ω/ℚ)} {p : ℕ}
  {φ φ' : Gal(Ω/ℚ)}

theorem inertia_le_inertiaOutside (good : p ∉ bad) (hp : p.Prime) {𝔓 : Ideal (𝓞 Ω)} (max : 𝔓.IsMaximal)
    (mem : (p : 𝓞 Ω) ∈ 𝔓) : 𝔓.inertia Gal(Ω/ℚ) ≤ inertiaOutside Ω bad := fun _ hσ =>
  Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨p, good, hp, 𝔓, max, mem, hσ⟩)

instance isClosed_inertiaOutside : IsClosed (inertiaOutside Ω bad : Set Gal(Ω/ℚ)) :=
  Subgroup.isClosed_topologicalClosure _

theorem inertiaOutside_le_of_isClosed (closed : IsClosed (H : Set Gal(Ω/ℚ)))
    (h : ∀ p ∉ bad, p.Prime → ∀ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal → (p : 𝓞 Ω) ∈ 𝔓 → 𝔓.inertia Gal(Ω/ℚ) ≤ H) :
    inertiaOutside Ω bad ≤ H :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2
    fun _ ⟨p, good, hp, 𝔓, max, mem, hσ⟩ => h p good hp 𝔓 max mem hσ) closed

instance inertiaOutside_normal : (inertiaOutside Ω bad).Normal := by
  refine ⟨fun σ hσ γ => ?_⟩
  refine inertiaOutside_le_of_isClosed (H := (inertiaOutside Ω bad).comap (MulAut.conj γ).toMonoidHom)
    (isClosed_inertiaOutside.preimage (f := fun x => γ * x * γ⁻¹) (by fun_prop)) ?_ hσ
  intro p good hp 𝔓 max mem σ hσ
  obtain ⟨𝔔, max, mem, conj⟩ := exists_conj_inertia max mem γ
  exact inertia_le_inertiaOutside good hp max mem (conj σ hσ)

theorem inertiaOutside_anti (le : bad ⊆ bad') : inertiaOutside Ω bad' ≤ inertiaOutside Ω bad :=
  inertiaOutside_le_of_isClosed isClosed_inertiaOutside fun _ good hp _ =>
    inertia_le_inertiaOutside (mt (le ·) good) hp

theorem IsGoodFrobenius.conj (h : IsGoodFrobenius bad p φ) (γ : Gal(Ω/ℚ)) :
    IsGoodFrobenius bad p (γ⁻¹ * φ * γ) :=
  ⟨h.prime, h.good, by simpa using h.isFrobenius.conj γ⁻¹⟩

theorem IsGoodFrobenius.anti (h : IsGoodFrobenius bad' p φ) (le : bad ⊆ bad') : IsGoodFrobenius bad p φ :=
  ⟨h.prime, mt (le ·) h.good, h.isFrobenius⟩

variable [IsGalois ℚ Ω]

variable (Ω) in
theorem isGoodFrobenius_frob (hp : p.Prime) (good : p ∉ bad) : IsGoodFrobenius bad p (Primes.frob Ω p) :=
  ⟨hp, good, Primes.isFrobenius_frob Ω hp⟩

variable (Ω bad) in
theorem dense_goodFrobenius : Dense {φ : Gal(Ω/ℚ) | ∃ p, IsGoodFrobenius bad p φ} := by
  refine (Primes.dense_conj_frobenius (fun _ => Primes.isFrobenius_frob Ω) bad).mono ?_
  rintro _ ⟨p, γ, hp, good, rfl⟩
  exact ⟨p, hp, good, (Primes.isFrobenius_frob Ω hp).conj γ⟩

theorem finiteIndex_of_isOpen_galois (h : IsOpen (H : Set Gal(Ω/ℚ))) : H.FiniteIndex :=
  have := H.quotient_finite_of_isOpen h
  H.finiteIndex_of_finite_quotient

theorem exists_field_ker_subset {U : Set Gal(Ω/ℚ)} (h : U ∈ 𝓝 1) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F) (_ : Algebra F Ω),
      ((restrict Ω F).ker : Set Gal(Ω/ℚ)) ⊆ U := by
  obtain ⟨V, sub, isOpen, one⟩ := mem_nhds_iff.1 h
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen one
  obtain ⟨F, a, b, c, d, eq⟩ := exists_field N.toSubgroup N.isOpen
  exact ⟨F, a, b, c, d, eq ▸ hN.trans sub⟩

section Field

variable (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [Algebra F Ω]

variable (Ω) in
theorem isOpen_ker_restrict : IsOpen ((restrict Ω F).ker : Set Gal(Ω/ℚ)) := by
  let b := Field.powerBasisOfFiniteOfSeparable ℚ F
  refine Subgroup.isOpen_mono (fun σ hσ => ?_) (stabilizer_isOpen_of_isIntegral (algebraMap F Ω b.gen))
  exact AlgEquiv.coe_algHom_injective (b.algHom_ext
    ((algebraMap F Ω).injective ((σ.restrictNormal_commutes F b.gen).trans hσ)))

theorem inertiaOutside_le_ker_iff : inertiaOutside Ω bad ≤ (restrict Ω F).ker ↔ Primes.ramified F ⊆ bad := by
  constructor
  · intro le p ram
    obtain ⟨hp, dvd⟩ := Primes.mem_ramified.1 ram
    obtain ⟨w, rfl, ne⟩ := (dvd_discr_iff_exists_ramificationIdx_ne_one F hp).1 dvd
    obtain ⟨𝔓, max, mem⟩ := exists_isMaximal_mem Ω hp
    refine by_contra fun good => ne ?_
    rw [← card_inertia, card_inertia_eq_relIndex w 𝔓 mem, Subgroup.relIndex_eq_one]
    exact (inertia_le_inertiaOutside good hp max mem).trans le
  · refine fun sub => inertiaOutside_le_of_isClosed (Subgroup.isClosed_of_isOpen _ (isOpen_ker_restrict Ω F)) ?_
    intro p good hp 𝔓 max mem
    obtain ⟨g, pos⟩ := Primes.exists_law_pos F hp
    obtain ⟨w, rfl, -⟩ := Primes.law_pos_iff.1 pos
    rw [← Subgroup.relIndex_eq_one, ← card_inertia_eq_relIndex w 𝔓 mem, card_inertia]
    exact by_contra fun ne => good (sub (Primes.mem_ramified.2
      ⟨hp, (dvd_discr_iff_exists_ramificationIdx_ne_one F hp).2 ⟨w, rfl, ne⟩⟩))

end Field

theorem eventually_inertiaOutside_le (h : IsOpen (H : Set Gal(Ω/ℚ))) :
    ∀ᶠ bad in atTop, inertiaOutside Ω bad ≤ H := by
  obtain ⟨F, _, _, _, _, sub⟩ := exists_field_ker_subset (h.mem_nhds H.one_mem)
  exact (eventually_ge_atTop (Primes.ramified F)).mono fun _ le => ((inertiaOutside_le_ker_iff F).2 le).trans sub

theorem exists_smul_eq_of_natCast_mem (hp : p.Prime) {𝔓 𝔔 : Ideal (𝓞 Ω)} [𝔓.IsPrime] [𝔔.IsPrime]
    (mem : (p : 𝓞 Ω) ∈ 𝔓) (mem' : (p : 𝓞 Ω) ∈ 𝔔) : ∃ γ : Gal(Ω/ℚ), 𝔔 = γ • 𝔓 := by
  have := Fact.mk hp
  have max := Int.ideal_span_isMaximal_of_prime p
  let : TopologicalSpace (𝓞 Ω) := ⊥
  have : DiscreteTopology (𝓞 Ω) := ⟨rfl⟩
  have : ContinuousSMul Gal(Ω/ℚ) (𝓞 Ω) := continuousSMul_iff_stabilizer_isOpen.2 fun x =>
    Subgroup.isOpen_mono (fun _ h => RingOfIntegers.ext h) (stabilizer_isOpen_of_isIntegral (x : Ω))
  have : Algebra.IsInvariant ℤ (𝓞 Ω) Gal(Ω/ℚ) := ⟨fun x fixed => by
    obtain ⟨r, eq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (x : Ω)).2
      fun τ => congrArg RingOfIntegers.val (fixed τ)
    have int : IsIntegral ℤ r := (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ Ω).injective).1
      (by rw [eq]; exact x.isIntegral_coe)
    obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 int
    exact ⟨n, RingOfIntegers.ext (by simpa using eq)⟩⟩
  exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := ℤ) 𝔓 𝔔
    ((max.eq_of_le Ideal.IsPrime.ne_top' (by simpa using mem)).symm.trans
      (max.eq_of_le Ideal.IsPrime.ne_top' (by simpa using mem')))

theorem IsGoodFrobenius.exists_eq (h : IsGoodFrobenius bad p φ) (h' : IsGoodFrobenius bad p φ') :
    ∃ γ, ∃ σ ∈ inertiaOutside Ω bad, φ' = γ⁻¹ * φ * γ * σ := by
  obtain ⟨𝔓, max, mem, acts⟩ := h.isFrobenius
  obtain ⟨𝔔, max', mem', acts'⟩ := h'.isFrobenius
  obtain ⟨γ, rfl⟩ := exists_smul_eq_of_natCast_mem h.prime mem' mem
  refine ⟨γ, γ⁻¹ * φ⁻¹ * γ * φ', inertia_le_inertiaOutside h.good h.prime max' mem' fun x => ?_, by group⟩
  simpa [mul_smul, smul_sub] using
    𝔔.sub_mem (Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 (acts (γ • φ' • x))) (acts' (φ' • x))

end FontaineMazurTheory.Character
