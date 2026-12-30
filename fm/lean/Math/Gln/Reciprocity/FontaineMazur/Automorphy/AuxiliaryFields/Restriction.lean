import Gln.Reciprocity.FontaineMazur.Character.Galois.Inertia
import Gln.Reciprocity.FontaineMazur.Character.Reduction.Frobenius

open NumberField

namespace FontaineMazurTheory.Automorphy.Fields

open Character Character.Euler Traces.Galois

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]

theorem exists_ker_restrict_eq (J : Subgroup Gal(Ω/ℚ)) [normal : J.Normal] (isOpen : IsOpen (J : Set Gal(Ω/ℚ))) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F) (_ : Algebra F Ω), (restrict Ω F).ker = J := by
  obtain ⟨F, rfl⟩ : ∃ F : IntermediateField ℚ Ω, F.fixingSubgroup = J :=
    ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨J, J.isClosed_of_isOpen isOpen⟩⟩
  obtain ⟨finite, galois⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois F).1 ⟨isOpen, normal⟩
  exact ⟨F, inferInstance, { to_finiteDimensional := finite }, galois, inferInstance,
    @IntermediateField.restrictNormalHom_ker _ _ _ _ _ F galois.to_normal⟩

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [Algebra E Ω]

omit [IsGalois ℚ Ω] in
theorem ker_restrict_le_range : (restrict Ω E).ker ≤ (inclusion Ω E).range := fun g (h : g.restrictNormal E = 1) =>
  mem_range_inclusion fun x => by rw [← g.restrictNormal_commutes E, h]; rfl

theorem ker_sup_inertiaOutside {bad : Finset ℕ} (h : Disjoint (Primes.ramified E) bad) : (restrict Ω E).ker ⊔ inertiaOutside Ω bad = ⊤ := by
  obtain ⟨F, _, _, _, _, e⟩ := exists_ker_restrict_eq ((restrict Ω E).ker ⊔ inertiaOutside Ω bad)
    (Subgroup.isOpen_mono le_sup_left (isOpen_ker_restrict Ω E))
  have empty := h ((inertiaOutside_le_ker_iff F).1 (((inertiaOutside_le_ker_iff E).2 le_rfl).trans (le_sup_left.trans e.ge)))
    ((inertiaOutside_le_ker_iff F).1 (le_sup_right.trans e.ge))
  have one : (discr F).natAbs = 1 := Nat.eq_one_iff_not_exists_prime_dvd.2 fun p hp dvd =>
    Finset.notMem_empty p (empty (Primes.mem_ramified.2 ⟨hp, Int.natCast_dvd.2 dvd⟩))
  have : Subsingleton Gal(F/ℚ) := by
    rw [← Finite.card_le_one_iff_subsingleton, IsGalois.card_aut_eq_finrank]
    exact not_lt.1 fun lt => absurd (abs_discr_gt_two lt) (by rw [Int.abs_eq_natAbs, one]; simp)
  exact e ▸ top_unique fun g _ => Subsingleton.elim (restrict Ω F g) 1

theorem isIrreducibleTrace_res {ℓ w : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} (h : IsPureTrace bad ⊤ w τ)
    (irr : IsIrreducibleTrace ⊤ τ) (disjoint : Disjoint (Primes.ramified E) bad) :
    IsIrreducibleTrace (inclusion Ω E).range (res (inclusion Ω E).range τ) := by
  obtain ⟨n, pos, ρ, span, eq⟩ := irr.2
  refine ⟨fun _ => res_of_notMem, n, pos, ρ.comp (Subgroup.inclusion le_top), top_unique (span.ge.trans (Submodule.span_mono ?_)),
    fun g => (res_of_mem g.2).trans (eq ⟨g, trivial⟩)⟩
  rintro _ ⟨g, rfl⟩
  obtain ⟨x, hx, s, hs, e⟩ := Subgroup.mem_sup_of_normal_left.1 ((ker_sup_inertiaOutside disjoint).ge g.2)
  refine ⟨⟨x, ker_restrict_le_range hx⟩, Matrix.ext_iff_trace_mul_left.2 fun A => ?_⟩
  refine LinearMap.congr_fun (LinearMap.ext_on_range (f := Matrix.traceLinearMap _ _ _ ∘ₗ LinearMap.mulRight _ (ρ ⟨x, trivial⟩))
    (g := Matrix.traceLinearMap _ _ _ ∘ₗ LinearMap.mulRight _ (ρ g)) span fun y => ?_) A
  change (ρ y * ρ _).trace = (ρ y * ρ g).trace
  rw [← map_mul, ← map_mul, ← eq, ← eq, Subgroup.coe_mul _ y g, ← e, ← mul_assoc, h.unramified s hs]; rfl

end FontaineMazurTheory.Automorphy.Fields
