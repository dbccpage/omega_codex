import Gln.Reciprocity.FontaineMazur.Automorphy.Galois.Rational
import Gln.Reciprocity.FontaineMazur.Automorphy.GoodPrimes.Factors
import Gln.Reciprocity.FontaineMazur.Automorphy.GoodPrimes.Spherical
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions

open NumberField Filter

namespace FontaineMazurTheory.Automorphy.Completion

open Character Character.Euler Equations
open AutomorphicRepresentationsGL (Cusp)

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime]
  {σ : PadicAlgCl ℓ →+* ℂ} {w n : ℕ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {a : ℕ → Fin n → ℂ} {E : CharactersWithLocalConditions.Fld} [NumberField E]

theorem Equations.exists_copy {F : Type} [Field F] [NumberField F] (e : E ≃+* F) (hn : 0 < n) {ψ : RamanujanSelberg.G F n → ℂ}
    (cusp : RamanujanSelberg.IsCuspForm ψ) : ∃ (place : Place F ≃ Place E) (π : Cusp E (Fin n)) (φ : RamanujanSelberg.G F n → ℂ),
      (∀ v, (place v).residueChar = v.residueChar) ∧ π.Unitary ∧ RamanujanSelberg.IsCuspForm φ ∧
      (∀ v Y, RamanujanSelberg.Sat v ψ Y → HasSatake (place v) π Y) ∧ ∀ v Y, HasSatake (place v) π Y → RamanujanSelberg.Sat v φ Y := by
  obtain ⟨π₀, α, unitary, hα⟩ := Bridges.exists_cusp hn cusp
  obtain ⟨place, mem, move⟩ := RamanujanSelberg.tr E F e
  obtain ⟨⟨⟨m, π⟩, _, u⟩, (rfl : m = n), -, same⟩ := move ⟨⟨n, π₀⟩, hn, unitary⟩
  obtain ⟨⟨k, _, φ, form⟩, (rfl : k = m), sat, -⟩ := RamanujanSelberg.up F ⟨⟨m, π₀⟩, hn, unitary⟩
  refine ⟨place, π, φ, fun v => Nat.dvd_right_iff_eq.1 fun N => ?_, u, form, fun v Y h => ?_, fun v Y h => ?_⟩
  · rw [← natCast_mem_iff, ← natCast_mem_iff, mem, map_natCast]
  · obtain ⟨hecke, rfl⟩ := hα v Y h
    obtain ⟨-, -, iff, eq⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds F k π₀ v
    obtain ⟨-, -, iff', eq'⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds E k π (place v)
    have sph := iff.2 ⟨_, hecke⟩
    obtain ⟨β, hβ⟩ := iff'.1 ((same v).1.2 sph)
    exact ⟨β, hβ, (eq' β hβ).symm.trans (((same v).2.1 sph).trans (eq _ hecke))⟩
  · have sph := (same v).1.1 h.sph
    exact (((same v).2.1 sph).symm.trans h.eq : RamanujanSelberg.satR π₀ v = Y) ▸ sat v sph

private theorem IsRational.hasSatake (h : IsRational σ w τ (ofFn a)) (hn : 0 < n) (unit : ∀ p i, ‖a p i‖ = 1)
    (one : Module.finrank ℚ E = 1) {π : Cusp E (Fin n)} (u : π.Unitary) (almost : ∀ᶠ v in cofinite, HasSatake v π (ofFn a v.residueChar))
    {v : Place E} (regular : IsRegular (sums (ofFn a)) v.residueChar) : HasSatake v π (ofFn a v.residueChar) := by
  have hp := v.residueChar_prime
  have degree (v : Place E) : residueDegree v = 1 :=
    le_antisymm ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_primesAbove_singleton.2 rfl)).trans
      ((sum_residueDegree_le E v.residueChar_prime).trans_eq one)) (residueDegree_pos v)
  have alone : {v} = primesAbove E {v.residueChar} := Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.2 (mem_primesAbove_singleton.2 rfl)) (by simpa [degree] using (sum_residueDegree_le E hp).trans_eq one)
  obtain ⟨complete, zeta, eq⟩ := h.terms_baseChange E .rfl .rfl
  have power (j : ℕ) := terms_eq_inverseRoots hn u (almost.mono fun v k => by simpa [baseChange, degree] using k)
    (h.obeysRiemann E) complete hp j
  simp only [eq _ hp regular, terms_zeta zeta hp] at power
  have padded : ofFn a v.residueChar = inverseRoots π v + .replicate (n - (inverseRoots π v).card) 0 := by
    refine Linear.eq_of_powerSums fun j => ?_
    rcases j with _ | j
    · simp only [pow_zero, Multiset.map_const', Multiset.card_add, Multiset.card_replicate,
        Nat.add_sub_cancel' (card_inverseRoots_le hn v)]
      simp [ofFn]
    · simpa [fieldSums, ← alone, degree, powerSum, sums] using power j
  refine hasSatake_of_hasRoots hn u ?_ (by simp [ofFn]) (by simp [ofFn, unit])
  rw [padded, hasRoots_add_zeros fun _ => Multiset.eq_of_mem_replicate]
  exact hasRoots_inverseRoots hn v

theorem IsRational.exists_exact (h : IsRational σ w τ (ofFn a)) (hn : 0 < n) (unit : ∀ p i, ‖a p i‖ = 1)
    (cusp : IsCuspidal fun v : Place ℚ => a v.residueChar) : ∃ φ : RamanujanSelberg.G ℚ n → ℂ, RamanujanSelberg.IsCuspForm φ ∧
      ∀ v : Place ℚ, IsRegular (sums (ofFn a)) v.residueChar → RamanujanSelberg.Sat v φ (ofFn a v.residueChar) := by
  obtain ⟨E, _, ⟨e⟩⟩ : ∃ (E : CharactersWithLocalConditions.Fld) (_ : NumberField E), Nonempty (E ≃+* ℚ) :=
    have e : (⊥ : CharactersWithLocalConditions.Fld) ≃+* ℚ := (IntermediateField.botEquiv ℚ _).toRingEquiv
    ⟨⊥, .of_ringEquiv ℚ _ e.symm, ⟨e⟩⟩
  obtain ⟨ψ, cusp, almost⟩ := cusp
  obtain ⟨place, π, φ, char, u, form, down, up⟩ := exists_copy e hn cusp
  refine ⟨φ, form, fun v regular => up v _ ?_⟩
  rw [← char] at regular ⊢
  refine h.hasSatake hn unit ((AlgEquiv.ofRingEquiv (R := ℚ) (f := e) (by simp)).toLinearEquiv.finrank_eq.trans (by simp)) u
    ((place.symm.injective.tendsto_cofinite.eventually almost).mono fun v k => ?_) regular
  simpa only [← char, Equiv.apply_symm_apply, ofFn] using down _ _ k

end FontaineMazurTheory.Automorphy.Completion
