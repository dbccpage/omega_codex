import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.DescentForCuspForms
import Gln.Reciprocity.AllWeights.AutomorphicForms.Descent.GaloisCuspFormOfTrace

open Filter
open NumberField hiding Place

namespace CuspFormDescent

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.Completion FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler FontaineMazurTheory.Traces.Galois

section

variable [Borrowed] {F Ω : Type} [Field F] [NumberField F] [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] [Algebra F Ω]
  {ℓ w : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {Z : Completion.System F} (σ : PadicAlgCl ℓ ≃+* ℂ)

theorem _root_.ReciprocityAllWeights.AdmissibleFields₃.exists_form_of_trace (fields : ReciprocityAllWeights.AdmissibleFields₃.Fields) (transfers : ReciprocityAllWeights.AdmissibleFields₃.Transfers) (hF : SolubleTowers.Admissible F)
    (h : IsArithmetic bad (inclusion Ω F).range w τ) (irr : IsIrreducibleTrace (inclusion Ω F).range τ) :
    ∃ (f : RamanujanSelberg.Form F) (Z : Completion.System F), Matches σ.toRingHom w τ Z ∧ ∀ᶠ v in cofinite, RamanujanSelberg.Sat v f.φ (Z v) := by
  have := Subgroup.quotient_finite_of_isOpen _ h.isOpen
  have : (inclusion Ω F).range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨n, pos, rank, -⟩ := irr.exists_rank
  obtain ⟨a, ha, exact⟩ := exists_matchesOutside σ.toRingHom h rank
  have card (v : Place F) : (ofFn a v).card = n := (Multiset.card_map ..).trans (Finset.card_fin n)
  have unit (v : Place F) : ofFn a v ≠ 0 ∧ ∀ z ∈ ofFn a v, ‖z‖ = 1 :=
    ⟨Multiset.card_pos.1 (pos.trans_eq (card v).symm), Multiset.forall_mem_map_iff.2 fun i _ => ha v i⟩
  have changes : CuspFormDescent.setting.HasChangesWithin (fun K _ _ => SolubleTowers.Admissible K) bad (ofFn a) := fun K _ _ _ _ => by
    let _ : Algebra K Ω := (IsAlgClosed.lift : K →ₐ[F] Ω).toAlgebra
    have : IsScalarTower F K Ω := .of_algebraMap_eq fun x => ((IsAlgClosed.lift : K →ₐ[F] Ω).commutes x).symm
    refine CuspFormDescent.induced σ ((exact.mono fun q mem _ => Finset.mem_union_left _ mem).baseChangeTo K fun q hq dvd => Finset.mem_union_right _
      (Nat.mem_primeFactors.2 ⟨hq, Int.natCast_dvd.1 dvd, Int.natAbs_ne_zero.2 (discr_ne_zero K)⟩)) fun u => ⟨?_, ?_⟩
    · exact mt Multiset.map_eq_zero.1 (unit _).1
    · exact Multiset.forall_mem_map_iff.2 fun z hz => by rw [norm_pow, (unit _).2 z hz, one_pow]
  obtain ⟨Y, ⟨f, sat⟩, eq⟩ := (CuspFormDescent.within fields transfers).exists_cuspidal hF (Z := ofFn a) (bad := bad) changes (CuspFormDescent.induced σ exact unit)
    (fun p mem => by_contra fun good => exact.not_dvd_discr (Nat.prime_of_mem_primeFactors mem) good
      (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors mem)))
    ⟨n, fun v => (norm_multiset_sum_le _).trans (by rw [Multiset.map_congr rfl (unit v).2, Multiset.map_const', Multiset.sum_replicate, card, nsmul_one])⟩
    (EllipticTwists.hasInner_of_irreducible exact.matches irr)
  exact ⟨f, _, exact.matches, (tendsto_residueChar.eventually bad.eventually_cofinite_notMem).mono fun v good =>
      eq v good (fun k => by simpa using (unit v).2 0 k) ▸ sat v good⟩

end

end CuspFormDescent
