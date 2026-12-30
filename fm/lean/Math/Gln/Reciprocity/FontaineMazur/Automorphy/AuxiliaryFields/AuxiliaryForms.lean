import Gln.Reciprocity.FontaineMazur.Automorphy.AuxiliaryFields.Monomial
import Gln.Reciprocity.FontaineMazur.Automorphy.AuxiliaryFields.Artin
import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.Systems
import Gln.Reciprocity.FontaineMazur.Automorphy.Defs

open NumberField Filter Topology Matrix

namespace FontaineMazurTheory.Automorphy.Fields

open Character Character.Euler Traces.Galois

variable {E : Type} [Field E] [NumberField E]

private theorem exists_tuple {q : ℕ} (Z : Multiset ℂ) (h : Z.card = q) : ∃ t : Fin q → ℂ, Finset.univ.val.map t = Z := by
  obtain ⟨l, rfl⟩ : ∃ l : List ℂ, l = Z := ⟨_, Z.coe_toList⟩
  obtain rfl : l.length = q := h
  exact ⟨l.get, by simp⟩

section

variable (Ω : Type) [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [Algebra E Ω]

private theorem eventually_exists_frobenius : ∀ᶠ v : Place E in cofinite, ∃ (σ : Gal(Ω/E)) (P : Ideal (𝓞 Ω)),
    P.IsMaximal ∧ P.LiesOver v.asIdeal ∧ ∀ x : 𝓞 Ω, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ P := by
  filter_upwards [(finite_setOf_residueChar_dvd (Int.natAbs_ne_zero.2 (discr_ne_zero E))).eventually_cofinite_notMem] with v good
  obtain ⟨φ, hφ⟩ : ∃ φ : Gal(Ω/ℚ), IsFrobeniusOver v φ := exists_isFrobeniusOver ..
  exact (hφ.exists_pow_eq (mt Int.natCast_dvd.1 good)).imp fun _ h => h.2

variable {Ω}

private theorem exists_representation [IsAlgClosed Ω] [IsAbelianGalois ℚ E] {q : ℕ} [NeZero q] (hq : q.Prime) (three : 3 ≤ q)
    (big : Nat.card Gal(E/ℚ) < q) {ψ : Gal(Ω/ℚ) →* Multiplicative (Fin q)} (onto : Function.Surjective ψ)
    (isOpen : IsOpen (ψ.ker : Set Gal(Ω/ℚ))) :
    ∃ ρ : Gal(Ω/E) →* Matrix (Fin q) (Fin q) ℂ, IsSigned (ψ.comp (inclusion Ω E)) ρ ∧ Continuous ρ.toHomUnits ∧
      (ArtinSatoTate.rep ρ.toHomUnits).IsIrreducible ∧
      ∀ᶠ v : Place E in cofinite, ∀ P : Ideal (𝓞 Ω), P.IsMaximal → P.LiesOver v.asIdeal → ∀ s, (∀ x, s • x - x ∈ P) → ρ s = 1 := by
  obtain ⟨ρ, signed, near, c, a, hc⟩ := exists_signed (hq.odd_of_ne_two (by omega)) onto isOpen
  have cont : Continuous ρ.toHomUnits := continuous_of_continuousAt_one _
    (EventuallyEq.continuousAt (y := 1) (near.mono fun _ h => Units.ext h))
  refine ⟨ρ.comp (inclusion Ω E), fun g => signed _, cont.comp (isOpenEmbedding_inclusion Ω E).continuous,
    { exists_pair_ne := ⟨⊥, ⊤, ne_of_apply_ne Subrepresentation.toSubmodule bot_ne_top⟩, eq_bot_or_eq_top := fun W => ?_ }, ?_⟩
  · refine (signed.irreducible three hc (H := (restrict Ω E).ker) (W := W.toSubmodule) (fun x => ?_) (fun g g' => ?_) fun g hg w hw => ?_).imp
      (Subrepresentation.toSubmodule_injective ·) (Subrepresentation.toSubmodule_injective ·)
    · obtain ⟨g, rfl⟩ := ((powCoprime (n := Nat.card Gal(E/ℚ)) (G := Multiplicative (Fin q))
        (by simpa using Nat.coprime_of_lt_prime Nat.card_pos.ne' big hq)).surjective.comp onto) x
      exact ⟨g ^ Nat.card Gal(E/ℚ), (map_pow ..).trans pow_card_eq_one', map_pow ..⟩
    · simp only [MonoidHom.mem_ker, map_mul, map_inv, mul_comm' _ (restrict Ω E c), mul_inv_cancel_right, mul_inv_cancel]
    · obtain ⟨g, rfl⟩ := ker_restrict_le_range hg
      exact W.apply_mem_toSubmodule g hw
  obtain ⟨bad, le⟩ := (eventually_inertiaOutside_le (ρ.ker.isOpen_of_mem_nhds near)).exists
  filter_upwards [Completion.tendsto_residueChar.eventually bad.eventually_cofinite_notMem] with v good P max lies s hs
  exact le (inertia_le_inertiaOutside good v.residueChar_prime max (residueChar_mem lies) (x := inclusion Ω E s) hs)

end

theorem MonomialArtin.hasAuxiliaryForms (artin : MonomialArtin) [IsCMField E] [IsAbelianGalois ℚ E] : HasAuxiliaryForms E := by
  intro k
  obtain ⟨q, big, hq⟩ := Nat.exists_infinite_primes (k + Nat.card Gal(E/ℚ) + 3)
  have : NeZero q := ⟨hq.ne_zero⟩
  have closure (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra E Ω] [Algebra.IsAlgebraic E Ω] : IsGalois ℚ Ω :=
    have : IsAlgClosure ℚ Ω := ⟨‹_›, .trans ℚ E Ω⟩
    inferInstance
  have := closure (AlgebraicClosure E)
  obtain ⟨l, ψ, hψ, cover⟩ := exists_cyclic_cover (AlgebraicClosure E) hq
  choose ρ signed cont irr unramified using fun i => exists_representation (E := E) hq (by omega) (by omega) (hψ i).1 (hψ i).2
  obtain ⟨σ, frob⟩ := Filter.skolem.1 (eventually_exists_frobenius (E := E) (AlgebraicClosure E))
  choose t ht using fun i v => exists_tuple (q := q) (ρ i (σ v)).charpoly.roots (by simp [IsAlgClosed.card_roots_eq_natDegree])
  refine ⟨l, fun _ => q, t, fun i => ⟨by simp only; omega, fun v r => (signed i).norm_root (g := σ v) (by simp [← ht]), ?_⟩, .of_forall fun v e => ?_⟩
  · obtain ⟨φ, cusp, sat⟩ := artin E q _ _ hq (cont i) (irr i) fun g h => ⟨_, ((signed i).exists_diagonal h).choose_spec⟩
    refine ⟨φ, cusp, ?_⟩
    filter_upwards [sat, frob, unramified i] with v sat ⟨P, max, lies, acts⟩ inertia
    rw [ht]
    exact sat P _ max.isPrime lies.1.symm (fun s hs => Units.ext (inertia P max lies s hs)) acts
  obtain ⟨i, hi⟩ := cover (inclusion _ E (σ v ^ e))
  have ne := (signed i).trace_ne_zero (hq.odd_of_ne_two (by omega)) (g := σ v ^ e) hi
  rw [map_pow, Linear.trace_pow, ← ht, Multiset.map_map] at ne
  exact ⟨i, ne⟩

end FontaineMazurTheory.Automorphy.Fields
