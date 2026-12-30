import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.FunctorialLifts
import Gln.Reciprocity.AllWeights.AutomorphicForms.Descent.PrescribedSplitting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace MainClauses.ArithmeticGeometry.Dict
open LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob satI)

variable {D : Datum} {k K : Fld} [NumberField k] [NumberField K] [Algebra k K]

theorem weil_under (i : RamanujanSelberg.Inc k K) {w : AutomorphicTensorProduct.Pl K} {p : Nat.Primes} {x : D.Z} {σ : GQ} {m : ℤ} (h : D.Weil (inc K) w p x σ m) :
    D.Weil (inc k) (w.under (𝓞 k)) p x σ (w.asIdeal.inertiaDeg (𝓞 k) * m) := by
  have := w.isPrime
  have : w.asIdeal.LiesOver (w.under (𝓞 k)).asIdeal := ⟨rfl⟩
  refine ⟨fun a => ?_, fun a => ?_, WeilAux.deg_of_pow ?_⟩
  · have e : RingOfIntegers.mapRingHom (inc K) (algebraMap (𝓞 k) (𝓞 K) a) = RingOfIntegers.mapRingHom (inc k) a := RingOfIntegers.ext (i a)
    rw [← e, ← h.1]
    rfl
  · have e : inc K (algebraMap k K a) = inc k a := i a
    rw [← e]
    exact h.2.1 _
  · rw [Ideal.absNorm_pow_inertiaDeg]
    exact h.2.2

theorem s_baseChange : St_baseChange := by
  intro Ed k _ K _ _ i P A A' hA hA'
  obtain ⟨D, B, cp⟩ := exists_base
  have hk : k ≤ K := fun a ha => (show ((algebraMap k K ⟨a, ha⟩ : K) : Qb) = a from i ⟨a, ha⟩) ▸ (algebraMap k K ⟨a, ha⟩).2
  obtain ⟨ρ, h⟩ := (B.lawsA k).par A hA.1
  have hρ := h.2.1
  have t : Tendsto (fun w : AutomorphicTensorProduct.Pl K => w.under (𝓞 k)) cofinite cofinite := Tendsto.cofinite_of_finite_preimage_singleton fun v => ReciprocityAllWeights.finite_over K v
  have h' : IsAttachedParameter A' D ρ := by
    refine ⟨hA'.1, ⟨hρ.one, fun g h a b => hρ.mul g h (Tr.H_sub B hk a) (Tr.H_sub B hk b), fun g a => hρ.unitary g (Tr.H_sub B hk a),
      hρ.cont.mono fun g a => Tr.H_sub B hk a⟩, ?_⟩
    filter_upwards [hA'.2, t.eventually hA.2, t.eventually h.2.2,
      t.eventually (Hodge.eventually_members P fun π => ((Ed k).foundations.invariants π).unramified)] with w h1 h2 h3 h4 p x σ m c hw
    have e := (((Ed k).extension.1 K).of_baseChange P w _ ⟨Multiset.sum_eq_zero fun z hz => by
      obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 hz
      exact (h4 π hπ).1, rfl⟩).2
    have u := weil_under i hw
    rw [mul_neg, ← Nat.cast_mul] at u
    rw [h3 p x σ _ c u, h1, e, h2, Multiset.map_map]
    simp only [Function.comp_def, pow_mul]
  have cA := cp k A _ ρ h
  have cA' := cp K A' _ ρ h'
  refine ⟨fun 𝔓 c σ hσ => ?_, fun e u => ?_⟩
  · by_cases hP : 𝔓.IsMaximal
    · obtain ⟨p, x, rfl⟩ := B.weil.onto 𝔓 hP
      rw [← cA'.fin p x c σ hσ, cA.fin p x c σ ((Ind.mem_sub hk hP σ).1 hσ).1]
    · rw [Tr.finiteParameterCharacter_of_not_isMaximal _ hP, Tr.finiteParameterCharacter_of_not_isMaximal _ hP]
  · obtain ⟨x, rfl⟩ := B.weil.embOnto e
    rw [Tr.along_one, Tr.along_one]
    refine ⟨by rw [← cA'.complex, cA.complex], fun re => ?_⟩
    have j := (B.weil.real K (inc K) x).2 re
    rw [← cA'.real x u j, cA.real x u (Tr.H_sub B hk j)]

end MainClauses.ArithmeticGeometry.Dict
