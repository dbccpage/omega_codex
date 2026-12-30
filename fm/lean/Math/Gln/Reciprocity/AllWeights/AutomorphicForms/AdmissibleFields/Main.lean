import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.IrreducibleGeometric
import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.Statement
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.Main

open Filter Matrix
open NumberField hiding Place

namespace ReciprocityAllWeights.AdmissibleFields₃

open ReciprocityAllWeights.GaloisAwayFromEll FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Automorphy.Parameters FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler FontaineMazurTheory.Checks.DeRhamExamples

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r w : ℕ} [Fact ℓ.Prime] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) {σ : PadicAlgCl ℓ ≃+* ℂ}
  {ρ ρ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} {P P₁ : AutomorphicRepresentationsGL.Cusp F (Fin r)} {bad : Finset ℕ} {τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ}

variable [Borrowed] [Inputs.EllipticCurves] [Correspondence] [Modularity]

theorem At.exists_form (here : At F) (σ : PadicAlgCl ℓ ≃+* ℂ) (pos : 0 < r) (geometric : IsIrreducibleGeometric ρ) :
    ∃ P, IsLAlgebraic P ∧ Matches σ ρ P ∧ IsCompatible i σ ρ P := by
  obtain ⟨m, w, bad, ρ', twist, cont, deRham, arithmetic, irr⟩ := exists_isArithmetic_twist i geometric.1 pos geometric.2 geometric.3 geometric.4
  obtain ⟨⟨⟨n, π⟩, u⟩, h⟩ := here.exists_isAttached σ arithmetic irr
  obtain rfl : n = r := by
    obtain ⟨Z, hZ, sat⟩ := h
    obtain ⟨v, ⟨rank, -⟩, α, -, e⟩ := (hZ.eventually_unitary.and sat).exists
    rw [extendedTrace_one, map_natCast, Nat.cast_inj, ← e] at rank
    simpa [AutomorphicRepresentationsGL.ms] using rank.symm
  have hF := here.exact
  have above (v : Automorphy.Place F) := (Completion.natCast_mem_iff v ℓ).trans (Nat.prime_dvd_prime_iff_eq v.residueChar_prime Fact.out)
  refine ⟨π.twAbs (((m : ℤ) : ℂ) - w / 2), isLAlgebraic_of_exponents pos m (hF.exponents h),
    matches_of_isAttached i m u (fun g => by rw [zpow_natCast]; exact twist g) h, m, w, ρ', π, u, twist, ?_, hF.tempered h,
    fun v k => hF.matchesAway h cont (mt (above v).2 k), fun v k => hF.matchesAbove h cont deRham ((above v).1 k), hF.isAlgebraicAtInfinity h,
    here.weights h cont deRham⟩
  rw [AutomorphicRepresentationsGL.Cusp.twAbs_val, Int.cast_natCast]

include i in
theorem At.exists_representation (here : At F) (existence : AlgebraicFormsHaveRepresentations F) (deRham : ArithmeticRepresentationsAreDeRham)
    (σ : PadicAlgCl ℓ ≃+* ℂ) (pos : 0 < r) (h : IsLAlgebraic P) : ∃ ρ, IsIrreducibleGeometric ρ ∧ Matches σ ρ P := by
  obtain ⟨π, x, unitary, rfl⟩ := exists_unitary pos P
  have algebraic (e : F →+* ℂ) (z) (hz : z ∈ π.inf e) : ∃ a : ℤ, z + x = a := h e _ (inf_twAbs (P := π) pos x e ▸ Multiset.mem_map_of_mem _ hz)
  obtain ⟨w, ρ₁, geometric, attached⟩ := here.exists_geometric i existence deRham σ
    ⟨pos, unitary⟩ algebraic
  obtain ⟨m, hm⟩ := exists_shift pos algebraic (here.exact.exponents attached)
  obtain ⟨ρ, geometric', twisted⟩ := geometric.exists_twist m
  refine ⟨ρ, geometric', hm ▸ matches_of_isAttached i m ⟨pos, unitary⟩ (fun g => ?_) attached⟩
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, twisted]

theorem At.reciprocity (here : At F) (existence : AlgebraicFormsHaveRepresentations F) (deRham : ArithmeticRepresentationsAreDeRham)
    (σ : PadicAlgCl ℓ ≃+* ℂ) (pos : 0 < r) : ReciprocityFor r i σ where
  components P := ⟨fun v => (LocalCoefficients.locF_holds _ _ P v).1, fun v => (((LocalCoefficients.locInf _ _ P).1 v).1 _).2 rfl, fun v => (((LocalCoefficients.locInf _ _ P).2 v).1 _).2 rfl⟩
  galois _ := here.exists_representation i existence deRham σ pos
  automorphic _ h := (here.exists_form i σ pos h).imp fun _ k => ⟨k.1, k.2.1⟩
  form_unique _ _ _ := form_unique pos
  representation_unique _ _ _ := representation_unique pos
  compatible _ _ h k := let ⟨_, _, a, b⟩ := here.exists_form i σ pos h; form_unique pos a k ▸ b

theorem At.away (here : At F) (existence : AlgebraicFormsHaveRepresentations F) : AwayFromEllOver F := by
  intro ℓ _ σ r P pos h
  have : IsAlgClosure F CharactersWithLocalConditions.Qb := ⟨inferInstance, .tower_top (K := ℚ) F⟩
  have : Algebra.IsIntegral F CharactersWithLocalConditions.Qb := .tower_top (R := ℚ)
  have i := IsAlgClosure.equiv F CharactersWithLocalConditions.Qb (AlgebraicClosure F)
  obtain ⟨π, x, unitary, rfl⟩ := exists_unitary pos P
  have algebraic (e : F →+* ℂ) (z) (hz : z ∈ π.inf e) : ∃ a : ℤ, z + x = a := h e _ (inf_twAbs (P := π) pos x e ▸ Multiset.mem_map_of_mem _ hz)
  obtain ⟨w, ρ, cont, irr, -, attached, -⟩ := here.exists_irreducible i existence σ
    ⟨pos, unitary⟩ algebraic
  have hF := here.exact
  obtain ⟨m, hm⟩ := exists_shift pos algebraic (hF.exponents attached)
  have cont' : Continuous (ρ.comp i.autCongr.toMonoidHom) := cont.comp (Euler.continuous_autCongr i)
  have above (v : Automorphy.Place F) := (Completion.natCast_mem_iff v ℓ).trans (Nat.prime_dvd_prime_iff_eq v.residueChar_prime Fact.out)
  refine ⟨m, w, _, π, ⟨pos, unitary⟩, cont', fun W stable => irr W fun g v mem => ?_, by rw [AutomorphicRepresentationsGL.Cusp.twAbs_val, hm], hF.tempered attached,
    fun v k => hF.matchesAway attached cont' (mt (above v).2 k), hF.isAlgebraicAtInfinity attached⟩
  have := stable (i.autCongr.symm g) v mem
  rwa [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at this

theorem At.forms (here : At F) : GeometricRepresentationsHaveTheirFormsOver F := by
  intro i ℓ prime σ r ρ cont pos irr ramified deRham
  obtain ⟨m, w, bad, ρ', twist, cont, deRham, arithmetic, irr⟩ := exists_isArithmetic_twist i cont pos irr ramified deRham
  obtain ⟨π, h⟩ := here.exists_isAttached σ arithmetic irr
  have hF := here.exact
  have above (v : Automorphy.Place F) := (Completion.natCast_mem_iff v ℓ).trans (Nat.prime_dvd_prime_iff_eq v.residueChar_prime prime.out)
  refine ⟨m, w, ρ', π, twist, ?_, fun v => (LocalCoefficients.locF_holds _ _ π.1.2 v).1, fun v => (((LocalCoefficients.locInf _ _ π.1.2).1 v).1 _).2 rfl,
    fun v => (((LocalCoefficients.locInf _ _ π.1.2).2 v).1 _).2 rfl, hF.tempered h, fun v k => hF.matchesAway h cont (mt (above v).2 k),
    fun v k => hF.matchesAbove h cont deRham ((above v).1 k), hF.isAlgebraicAtInfinity h, here.weights h cont deRham⟩
  obtain ⟨Z, hZ, sat⟩ := h
  obtain ⟨v, ⟨rank, -⟩, α, -, e⟩ := (hZ.eventually_unitary.and sat).exists
  rw [extendedTrace_one, map_natCast, Nat.cast_inj, ← e] at rank
  simp [rank, AutomorphicRepresentationsGL.ms]

end ReciprocityAllWeights.AdmissibleFields₃
