import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.Systems
import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Hypothesis
import Gln.Reciprocity.FontaineMazur.Automorphy.Hypotheses
import Gln.Reciprocity.FontaineMazur.Automorphy.AuxiliaryFields.Quadratic
import Gln.Reciprocity.FontaineMazur.Automorphy.AuxiliaryFields.AuxiliaryForms

open NumberField Filter Topology

namespace FontaineMazurTheory.Automorphy.Completion

open Character Character.Euler Traces.Galois

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime]

private theorem conj_smul_ne {E : Type} [Field E] [NumberField E] [IsCMField E] {k : Fin 3 → ℤ} {ω : Fin 3 → 𝓞 E} (h : Fields.Generates k ω)
    (i : Fin 3) : (IsCMField.complexConj E).restrictScalars ℚ • ω i ≠ ω i := fun e => by
  obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := inferInstance
  exact h.conj_ne φ i ((IsCMField.complexEmbedding_complexConj E φ _).symm.trans (congrArg (fun x : 𝓞 E => φ x) e))

private theorem places {E : Type} [Field E] [NumberField E] [IsCMField E] {k : Fin 3 → ℤ} {ω : Fin 3 → 𝓞 E} (h : Fields.Generates k ω)
    (v : Place E) (i : Fin 3) : (Fields.SplitsAt (k i) v.residueChar → UnitaryLift.cP v ≠ v) ∧
      (¬(v.residueChar : ℤ) ∣ 4 * k i - 1 → v.valuation E (star (ω i : E) - ω i) = 1) := by
  refine ⟨fun split e => conj_smul_ne h i (h.fixed_of_splitsAt split fun x hx => ?_), fun good => ?_⟩
  · rwa [← e] at hx
  · exact (v.valuation_eq_one_iff_notMem (K := E)).2
      (mt (h.fixed_of_sub_mem v.residueChar_prime ((natCast_mem_iff v _).2 dvd_rfl) good) (conj_smul_ne h i))

theorem exists_field {bad : Finset ℕ} {w N : ℕ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} (h : IsPureTrace bad ⊤ w τ) (irr : IsIrreducibleTrace ⊤ τ)
    (hN : 0 < N) : ∃ (E : CharactersWithLocalConditions.Fld) (_ : NumberField E) (_ : IsCMField E) (_ : Algebra E Ω) (M p : ℕ), IsAbelianGalois ℚ E ∧
      AreBadPrimes E M p ∧ N ∣ M ∧ (∀ v : Place E, v.residueChar ∣ N → residueDegree v = 1) ∧
      IsIrreducibleTrace (inclusion Ω E).range (res (inclusion Ω E).range τ) := by
  obtain ⟨p, big, hp⟩ := Nat.exists_infinite_primes (2 * N + 1)
  obtain ⟨P, k, all⟩ := Fields.exists_three_primes (bad.sup id + p) (N := 2 * N * p) (by simp [hN.ne', hp.ne_zero])
  choose prime large eq dvd next using all
  obtain ⟨E, _, ω, gen⟩ : ∃ (E : CharactersWithLocalConditions.Fld) (_ : NumberField E) (ω : Fin 3 → 𝓞 E), Fields.Generates k ω :=
    Fields.exists_generates CharactersWithLocalConditions.Qb fun i => by have := eq i; omega
  have abelian := gen.isAbelianGalois
  have cm := gen.isCMField
  obtain ⟨e⟩ : Nonempty (E →+* Ω) := inferInstance
  let _ := e.toAlgebra
  have only {r : ℕ} {i} (hr : r.Prime) (h : (r : ℤ) ∣ 4 * k i - 1) : P i = r :=
    ((Nat.prime_dvd_prime_iff_eq hr (prime i)).1 (Int.natCast_dvd_natCast.1 (eq i ▸ h))).symm
  have ramified {r} (h : r ∈ Primes.ramified E) : ∃ i, P i = r := by
    simpa using (inertiaOutside_le_ker_iff E).1 (gen.inertiaOutside_le Ω (S := Finset.univ.image P) fun r off hr i h =>
      off (by simp [← only hr h])) h
  have disc {r : ℕ} (hr : r.Prime) (h : r ∣ (discr E).natAbs) := ramified (Primes.mem_ramified.2 ⟨hr, Int.natCast_dvd.2 h⟩)
  have split (v : Place E) (h : v.residueChar ∣ 2 * N * p) (i) := Fields.splitsAt_of_dvd v.residueChar_prime (h.natCast.trans (dvd i))
  refine ⟨E, ‹_›, cm, e.toAlgebra, (discr E).natAbs * (2 * N), p, abelian,
    ⟨fun v inert => ⟨ω 0, (places gen v 0).2 fun h => (places gen v _).1 (only v.residueChar_prime h ▸ next 0) inert⟩,
      by simp [hN, discr_ne_zero], (dvd_mul_right ..).mul_left _, dvd_mul_right .., hp,
      hp.not_dvd_mul (fun h => ?_) (Nat.not_dvd_of_pos_of_lt (by omega) big), fun v hv => ?_⟩,
    (dvd_mul_left ..).mul_left _, fun v hv => gen.residueDegree_eq_one (split v ((hv.mul_left 2).mul_right p)),
    Fields.isIrreducibleTrace_res h irr (Finset.disjoint_left.2 fun r hr mem => ?_)⟩
  · obtain ⟨i, hi⟩ := disc hp h
    have := large i; omega
  · rw [Divides, natCast_mem_iff, mul_assoc, v.residueChar_prime.dvd_mul] at hv
    rcases hv with hv | hv
    · obtain ⟨i, hi⟩ := disc v.residueChar_prime hv
      exact (places gen v _).1 (hi ▸ next i)
    · exact (places gen v 0).1 (split v hv 0)
  · obtain ⟨i, rfl⟩ := ramified hr
    exact (large i).not_ge (le_add_right (Finset.le_sup (f := id) mem))

theorem hasAuxiliaryForms [Borrowed] (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E] : HasAuxiliaryForms E :=
  @Fields.MonomialArtin.hasAuxiliaryForms E _ _ Borrowed.monomialArtin _ ‹_›

end FontaineMazurTheory.Automorphy.Completion
