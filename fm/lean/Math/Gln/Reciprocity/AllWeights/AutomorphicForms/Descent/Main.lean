import Gln.Reciprocity.AllWeights.AutomorphicForms.Descent.GaloisCuspFormOfTrace
import Gln.Reciprocity.AllWeights.AutomorphicForms.Descent.Statement
import Gln.Reciprocity.FontaineMazur.Automorphy.NumberFields.Main

open Filter
open NumberField hiding Place

namespace CuspFormDescent

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.Completion FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler FontaineMazurTheory.Traces.Galois

open CMFields in
theorem exists_isAttached [Borrowed] {ℓ w : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ} (σ : PadicAlgCl ℓ ≃+* ℂ) {F : CharactersWithLocalConditions.Fld} [NumberField F]
    {τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ} (laws : setting.Laws) (h : IsArithmetic bad (galois F) w τ) (irr : IsIrreducibleTrace (galois F) τ) :
    ∃ π : AutomorphicRepresentationsGL.UC F, IsAttached σ.toRingHom w τ π := by
  obtain ⟨f, Z, hZ, sat⟩ := exists_form_of_trace σ laws h irr
  obtain ⟨π, α, unitary, hα⟩ := Bridges.exists_cusp f.pos f.cusp
  exact ⟨⟨⟨f.n, π⟩, f.pos, unitary⟩, Z, hZ, sat.mono fun v k => ⟨α v, hα v _ k⟩⟩

end CuspFormDescent

namespace FontaineMazurTheory

open Automorphy Automorphy.CMFields Automorphy.Parameters Character.Euler

theorem _root_.ReciprocityAllWeights.fromTransfers_of [Borrowed] [Inputs.EllipticCurves] [Correspondence] [Modularity] : ReciprocityAllWeights.FromTransfers := by
  intro transfers induction
  have laws := CuspFormDescent.laws induction transfers.baseChange transfers.tensor
  refine ⟨⟨LocalCoefficients.recs Correspondence.supercuspidal, fun F _ i ℓ prime σ r ρ cont pos irr ramified deRham => ?_⟩,
    fun F _ _ => CuspFormDescent.automorphic laws (AlgebraicClosure F)⟩
  obtain ⟨m, w, bad, ρ', twist, cont, deRham, arithmetic, irr⟩ := exists_isArithmetic_twist i cont pos irr ramified deRham
  obtain ⟨π, h⟩ := CuspFormDescent.exists_isAttached σ laws arithmetic irr
  have hF := transfers.exact F
  have above (v : Automorphy.Place F) := (Completion.natCast_mem_iff v ℓ).trans (Nat.prime_dvd_prime_iff_eq v.residueChar_prime prime.out)
  refine ⟨m, w, ρ', π, twist, ?_, fun v => (LocalCoefficients.locF_holds _ _ π.1.2 v).1, fun v => (((LocalCoefficients.locInf _ _ π.1.2).1 v).1 _).2 rfl,
    fun v => (((LocalCoefficients.locInf _ _ π.1.2).2 v).1 _).2 rfl, hF.tempered h, fun v k => hF.matchesAway h cont (mt (above v).2 k),
    fun v k => hF.matchesAbove h cont deRham ((above v).1 k), hF.isAlgebraicAtInfinity h, EveryField.matchesWeights transfers h cont deRham⟩
  obtain ⟨Z, hZ, sat⟩ := h
  obtain ⟨v, ⟨rank, -⟩, α, -, e⟩ := (hZ.eventually_unitary.and sat).exists
  rw [extendedTrace_one, map_natCast, Nat.cast_inj, ← e] at rank
  simp [rank, AutomorphicRepresentationsGL.ms]

end FontaineMazurTheory
