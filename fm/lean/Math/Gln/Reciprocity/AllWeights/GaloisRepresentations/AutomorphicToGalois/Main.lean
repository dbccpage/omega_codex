import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.AwayFromEllStatement
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.Uniqueness
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.TateTwist
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.InfinitesimalCharacter
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.IrreducibleGeometric
import Gln.Reciprocity.AllWeights.AutomorphicForms.Transfers.DescentHypotheses

open Filter Matrix
open NumberField hiding Place

namespace ReciprocityAllWeights.GaloisAwayFromEll

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Automorphy.Parameters FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler FontaineMazurTheory.Checks.DeRhamExamples

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r w : ℕ} [Fact ℓ.Prime] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) {σ : PadicAlgCl ℓ ≃+* ℂ}
  {ρ ρ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} {P P₁ : AutomorphicRepresentationsGL.Cusp F (Fin r)} {bad : Finset ℕ} {τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ}

variable [Borrowed] [Inputs.EllipticCurves] [Correspondence] [Modularity]

theorem isLAlgebraic_of_exponents (pos : 0 < r) (m : ℤ) (h : ∀ e : F →+* ℂ, ∀ x ∈ P.parameterAtEmbedding e, ∃ a ≤ w, x = ((w - 2 * a : ℤ), 0)) :
    IsLAlgebraic (P.twAbs ((m : ℂ) - w / 2)) := fun e z hz => by
  rw [inf_twAbs pos, infinitesimalCharacter_eq_of_archimedeanParameter, AutomorphicRepresentationsGL.pz, Multiset.map_map] at hz
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
  obtain ⟨a, -, rfl⟩ := h e x hx
  exact ⟨m - a, by simp only [Function.comp_apply]; push_cast; ring⟩

theorem exists_form (seam : ReciprocityAllWeights.ExactInductionAndTransfers) (σ : PadicAlgCl ℓ ≃+* ℂ) (pos : 0 < r) (geometric : IsIrreducibleGeometric ρ) :
    ∃ P, IsLAlgebraic P ∧ Matches σ ρ P ∧ IsCompatible i σ ρ P := by
  obtain ⟨transfers, induction⟩ := ReciprocityAllWeights.transfers_and_induction_overEveryField seam
  have laws := CuspFormDescent.laws induction transfers.baseChange transfers.tensor
  obtain ⟨m, w, bad, ρ', twist, cont, deRham, arithmetic, irr⟩ := exists_isArithmetic_twist i geometric.1 pos geometric.2 geometric.3 geometric.4
  obtain ⟨⟨⟨n, π⟩, u⟩, h⟩ := CuspFormDescent.exists_isAttached σ laws arithmetic irr
  obtain rfl : n = r := by
    obtain ⟨Z, hZ, sat⟩ := h
    obtain ⟨v, ⟨rank, -⟩, α, -, e⟩ := (hZ.eventually_unitary.and sat).exists
    rw [extendedTrace_one, map_natCast, Nat.cast_inj, ← e] at rank
    simpa [AutomorphicRepresentationsGL.ms] using rank.symm
  have hF := transfers.exact F
  have above (v : Automorphy.Place F) := (Completion.natCast_mem_iff v ℓ).trans (Nat.prime_dvd_prime_iff_eq v.residueChar_prime Fact.out)
  refine ⟨π.twAbs (((m : ℤ) : ℂ) - w / 2), isLAlgebraic_of_exponents pos m (hF.exponents h),
    matches_of_isAttached i m u (fun g => by rw [zpow_natCast]; exact twist g) h, m, w, ρ', π, u, twist, ?_, hF.tempered h,
    fun v k => hF.matchesAway h cont (mt (above v).2 k), fun v k => hF.matchesAbove h cont deRham ((above v).1 k), hF.isAlgebraicAtInfinity h,
    EveryField.matchesWeights transfers h cont deRham⟩
  rw [AutomorphicRepresentationsGL.Cusp.twAbs_val, Int.cast_natCast]

theorem exists_shift {π : AutomorphicRepresentationsGL.Cusp F (Fin r)} (pos : 0 < r) {x : ℝ} (algebraic : ∀ e : F →+* ℂ, ∀ z ∈ π.inf e, ∃ a : ℤ, z + x = a)
    (h : ∀ e : F →+* ℂ, ∀ y ∈ π.parameterAtEmbedding e, ∃ a ≤ w, y = ((w - 2 * a : ℤ), 0)) : ∃ m : ℤ, (x : ℂ) = m - w / 2 := by
  obtain ⟨e⟩ : Nonempty (F →+* ℂ) := inferInstance
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero (inf_ne_zero (P := π) pos e)
  obtain ⟨b, hb⟩ := algebraic e z hz
  rw [infinitesimalCharacter_eq_of_archimedeanParameter, AutomorphicRepresentationsGL.pz] at hz
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  obtain ⟨a, -, rfl⟩ := h e y hy
  refine ⟨a + b, ?_⟩
  push_cast at hb ⊢
  linear_combination hb

include i in
theorem exists_representation (seam : ReciprocityAllWeights.ExactInductionAndTransfers) (existence : AlgebraicFormsHaveRepresentations F) (deRham : ArithmeticRepresentationsAreDeRham)
    (σ : PadicAlgCl ℓ ≃+* ℂ) (pos : 0 < r) (h : IsLAlgebraic P) : ∃ ρ, IsIrreducibleGeometric ρ ∧ Matches σ ρ P := by
  obtain ⟨transfers, induction⟩ := ReciprocityAllWeights.transfers_and_induction_overEveryField seam
  obtain ⟨π, x, unitary, rfl⟩ := exists_unitary pos P
  have algebraic (e : F →+* ℂ) (z) (hz : z ∈ π.inf e) : ∃ a : ℤ, z + x = a := h e _ (inf_twAbs (P := π) pos x e ▸ Multiset.mem_map_of_mem _ hz)
  obtain ⟨w, ρ₁, geometric, attached⟩ := exists_geometric i (CuspFormDescent.laws induction transfers.baseChange transfers.tensor) existence deRham σ
    ⟨pos, unitary⟩ algebraic
  obtain ⟨m, hm⟩ := exists_shift pos algebraic ((transfers.exact F).exponents attached)
  obtain ⟨ρ, geometric', twisted⟩ := geometric.exists_twist m
  refine ⟨ρ, geometric', hm ▸ matches_of_isAttached i m ⟨pos, unitary⟩ (fun g => ?_) attached⟩
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, twisted]

theorem fromInputs_of : FromInputs := fun seam existence deRham =>
  ⟨LocalCoefficients.recs Correspondence.supercuspidal, fun F _ i ℓ _ σ r pos =>
    { components P := ⟨fun v => (LocalCoefficients.locF_holds _ _ P v).1, fun v => (((LocalCoefficients.locInf _ _ P).1 v).1 _).2 rfl, fun v => (((LocalCoefficients.locInf _ _ P).2 v).1 _).2 rfl⟩
      galois _ := exists_representation i seam (existence F) deRham σ pos
      automorphic _ h := (exists_form i seam σ pos h).imp fun _ k => ⟨k.1, k.2.1⟩
      form_unique _ _ _ := form_unique pos
      representation_unique _ _ _ := representation_unique pos
      compatible _ _ h k := let ⟨_, _, a, b⟩ := exists_form i seam σ pos h; form_unique pos a k ▸ b }⟩

theorem awayFromEll_of (seam : ReciprocityAllWeights.ExactInductionAndTransfers) (existence : ∀ (F : Type) [Field F] [NumberField F], AlgebraicFormsHaveRepresentations F) : AwayFromEll := by
  refine ⟨LocalCoefficients.recs Correspondence.supercuspidal, fun F _ ℓ _ σ r P pos h => ?_⟩
  have : IsAlgClosure F CharactersWithLocalConditions.Qb := ⟨inferInstance, .tower_top (K := ℚ) F⟩
  have : Algebra.IsIntegral F CharactersWithLocalConditions.Qb := .tower_top (R := ℚ)
  have i := IsAlgClosure.equiv F CharactersWithLocalConditions.Qb (AlgebraicClosure F)
  obtain ⟨transfers, induction⟩ := ReciprocityAllWeights.transfers_and_induction_overEveryField seam
  obtain ⟨π, x, unitary, rfl⟩ := exists_unitary pos P
  have algebraic (e : F →+* ℂ) (z) (hz : z ∈ π.inf e) : ∃ a : ℤ, z + x = a := h e _ (inf_twAbs (P := π) pos x e ▸ Multiset.mem_map_of_mem _ hz)
  obtain ⟨w, ρ, cont, irr, -, attached, -⟩ := exists_irreducible i (CuspFormDescent.laws induction transfers.baseChange transfers.tensor) (existence F) σ
    ⟨pos, unitary⟩ algebraic
  have hF := transfers.exact F
  obtain ⟨m, hm⟩ := exists_shift pos algebraic (hF.exponents attached)
  have cont' : Continuous (ρ.comp i.autCongr.toMonoidHom) := cont.comp (Euler.continuous_autCongr i)
  have above (v : Automorphy.Place F) := (Completion.natCast_mem_iff v ℓ).trans (Nat.prime_dvd_prime_iff_eq v.residueChar_prime Fact.out)
  refine ⟨m, w, _, π, ⟨pos, unitary⟩, cont', fun W stable => irr W fun g v mem => ?_, by rw [AutomorphicRepresentationsGL.Cusp.twAbs_val, hm], hF.tempered attached,
    fun v k => hF.matchesAway attached cont' (mt (above v).2 k), hF.isAlgebraicAtInfinity attached⟩
  have := stable (i.autCongr.symm g) v mem
  rwa [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at this

end ReciprocityAllWeights.GaloisAwayFromEll
