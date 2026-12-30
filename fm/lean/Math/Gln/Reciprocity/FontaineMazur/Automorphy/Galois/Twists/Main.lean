import Gln.Reciprocity.FontaineMazur.Automorphy.Galois.Twists.HeckeEigenvalues
import Gln.Reciprocity.FontaineMazur.Automorphy.Galois.Twists.Purity
import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Hypothesis
import Gln.Reciprocity.FontaineMazur.Automorphy.Hypotheses
import Gln.Reciprocity.FontaineMazur.Character.Reduction

open NumberField Filter Topology

namespace FontaineMazurTheory.Automorphy.Completion

open Character Character.Euler Traces.Galois

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime]
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {M p c r : ℕ} {τ₀ τ : AutomorphicRepresentationsGL.Cusp E (Fin (2 * r + 1))} {t : Place E → Fin (2 * r + 1) → ℂ}

namespace Definite

variable {K : Type} [Field K] [NumberField K] [IsCMField K]

theorem split_of_degree_one (unr : UnitaryLift.Unr K) {w : Place K} (one : residueDegree w = 1) : AutomorphyLiftingStatement.conjPlace K w ≠ w := fun e => by
  obtain ⟨b, unit⟩ := unr w e
  have : Fact w.residueChar.Prime := ⟨w.residueChar_prime⟩
  have card : Nat.card (𝓞 K ⧸ w.asIdeal) = w.residueChar := by rw [card_residueField, one, pow_one]
  obtain ⟨n, hn⟩ := mem_zmultiples_of_prime_card card (g := 1) (g' := Ideal.Quotient.mk w.asIdeal b) one_ne_zero
  have h1 : b - n ∈ w.asIdeal := Ideal.Quotient.eq.1 (by simpa using hn.symm)
  have h2 : IsCMField.ringOfIntegersComplexConj K (b - n) ∈ w.asIdeal := (congrArg (b - n ∈ ·.asIdeal) e).mpr h1
  have h3 := sub_mem h2 h1
  rw [map_sub, map_intCast, sub_sub_sub_cancel_right] at h3
  exact ((w.valuation_lt_one_iff_mem (K := K) _).2 h3).ne unit

open Polynomial in
open scoped Pointwise in
theorem exists_representation [Borrowed] [Algebra K Ω] (σ : PadicAlgCl ℓ ≃+* ℂ) {f : RamanujanSelberg.Form K} (rank : f.n = 2 * r + 1) (regular : UnitaryTraceFormula.RegAlg f)
    (selfDual : UnitaryTraceFormula.ConjSelfDual f) {Z : System K} (sat : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v f.φ (Z v)) :
    ∃ (ρ : Gal(Ω/K) →* GL (Fin f.n) (PadicAlgCl ℓ)) (S : _) (Q : _), Continuous ρ ∧ HasPolynomials S ρ Q ∧
      ∀ v, (Q v).roots.map σ = (Z v).map ((v.asIdeal.absNorm : ℂ) ^ r * ·) := by
  obtain ⟨ρ, cont, -, all⟩ := Borrowed.galWeak K f ℓ σ regular selfDual
  have : IsAlgClosure K Ω := ⟨‹_›, .tower_top (K := ℚ) K⟩
  have e := IsAlgClosure.equiv K Ω (AlgebraicClosure K)
  have finite := eventually_cofinite.1 (sat.and (finite_setOf_residueChar_dvd (NeZero.ne ℓ)).eventually_cofinite_notMem)
  refine ⟨ρ.comp e.autCongr.toMonoidHom, finite.toFinset,
    fun v => (((Z v).map fun z => σ.symm (v.asIdeal.absNorm ^ r * z)).map (X - C ·)).prod, cont.comp (Euler.continuous_autCongr e),
    HasPolynomials.comp (fun v hv 𝔓 max lies => ?_) e, fun v => by rw [roots_multiset_prod_X_sub_C]; simp⟩
  obtain ⟨sat, off⟩ : RamanujanSelberg.Sat v f.φ (Z v) ∧ ¬v.residueChar ∣ ℓ := by_contra fun no => hv (finite.mem_toFinset.2 no)
  obtain ⟨unramified, frobenius⟩ := all v _ (mt (natCast_mem_iff v ℓ).1 off) sat
  refine ⟨unramified 𝔓 max.isPrime lies, fun g hg => ?_⟩
  have stable : g⁻¹ • 𝔓 = 𝔓 := Ideal.ext fun x => by
    rw [Ideal.mem_inv_pointwise_smul_iff, ← sub_add_cancel (g • x) (x ^ v.asIdeal.absNorm), 𝔓.add_mem_iff_right (hg x),
      max.isPrime.pow_mem_iff_mem _ (pow_residueDegree v ▸ pow_pos v.residueChar_prime.pos _)]
  refine Polynomial.map_injective (σ : PadicAlgCl ℓ →+* ℂ) σ.injective
    ((frobenius ⟨𝔓, max.isPrime, lies, ⟨g, (inv_smul_eq_iff.1 stable).symm⟩, hg⟩).trans ?_)
  simp [Polynomial.map_multiset_prod, rank, sqrt_pow_two_mul]

theorem descends_of_isTwist (bad : AreBadPrimes E M p) (hr : 0 < r) (h : IsTwist M p c τ₀ τ t) : Descends τ := by
  refine ⟨bad.unramified, hr, h.unitary, h.selfDual, ?_, h.supercuspidal.imp fun w k =>
    ⟨bad.split w ((natCast_mem_iff ..).2 (((natCast_mem_iff ..).1 k.1).mul_right p)), k.2⟩, fun w e => (h.satake w fun k => bad.split w k e).1⟩
  have all (φ : E →+* ℂ) : ∃ a, ∃ k ≥ 2, τ.inf φ = AutomorphicRepresentationsGL.ms (UnitaryLift.apL r a k) := by
    obtain ⟨a, k, hk, h1, h2⟩ := h.regular ⟨.mk φ, IsTotallyComplex.isComplex _⟩
    rcases InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding (.mk φ)) with e | e
    · exact ⟨a, k, hk, (congrArg τ.inf e).symm.trans h1⟩
    refine ⟨-a - 2 * r * k, k, hk, (congrArg τ.inf e).symm.trans (h2.trans ?_)⟩
    rw [AutomorphicRepresentationsGL.ms, ← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp [UnitaryLift.apL, Nat.cast_sub i.is_le]; ring
  choose a k hk eq using all
  refine ⟨fun φ i => -a φ - r - (k φ - 1) * i, fun φ => ⟨fun i j le => ?_, (eq φ).trans (Multiset.map_congr rfl fun i _ => ?_)⟩⟩
  · exact sub_le_sub_left (mul_le_mul_of_nonneg_left (by omega) (by have := hk φ; omega)) _
  · rw [UnitaryLift.apL, AutomorphicRepresentationsGL.rhoB]; push_cast; ring

end Definite

theorem isGaloisSystem_of_isTwist [Borrowed] [Algebra E Ω] (σ : PadicAlgCl ℓ ≃+* ℂ) (bad : AreBadPrimes E M p) (hr : 0 < r)
    (h : IsTwist M p c τ₀ τ t) : IsGaloisSystem Ω σ.toRingHom (ofFn t) := by
  have descends := Definite.descends_of_isTwist bad hr h
  have satake : ∀ᶠ w in cofinite, AutomorphicRepresentationsGL.HeckeM (τ.loc w) (t w) :=
    (finite_setOf_residueChar_dvd (Nat.mul_pos bad.pos bad.prime.pos).ne').eventually_cofinite_notMem.mono fun w k =>
      h.satake w (mt (natCast_mem_iff ..).1 k)
  obtain ⟨f, rank, regular, selfDual, sat⟩ := descends.exists_form
  obtain ⟨ρ, S, Q, cont, poly, roots⟩ := Definite.exists_representation (Ω := Ω) (Z := ofFn t) σ rank regular selfDual (satake.mono fun w => sat w _)
  obtain ⟨k, integral⟩ := descends.exists_integral
  obtain ⟨F, _, _, j, rational⟩ := descends.exists_field
  refine Definite.isGaloisSystem_of_integral (j := σ.symm.toRingHom.comp j) (k := k) f.pos cont poly roots
    (satake.mono fun w => Definite.norm_sq_lt h.unitary) ?_
  filter_upwards [satake, integral] with w hw integral one
  have split := Definite.split_of_degree_one bad.unramified one
  obtain ⟨x, hx, le⟩ := rational w split _ hw
  exact ⟨x, (σ.apply_symm_apply _).trans hx, (isIntegral_algHom_iff j.toIntAlgHom j.injective).1 (by simpa [hx] using integral split _ hw),
    rank.symm ▸ le⟩

end FontaineMazurTheory.Automorphy.Completion
