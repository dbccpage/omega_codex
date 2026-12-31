import Gln.Reciprocity.LocalLanglands.LocalFactors.Propositions
import Gln.Reciprocity.LocalLanglands.GodementJacquet.RankinSelbergFactors
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.GodementJacquetFactors

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex MeasureTheory

namespace LocalLanglandsTheory.LocalFactorsConductors
open WeilDeligneTheory (Pt)
open GeneralLinearForms.GodementJacquetLocalFactors (GLv laurent integrand dualCoeffs)
open GeneralLinearForms.LocalBijection (Irr IsZeta quotients)
open GeneralLinearForms.LocalLanglandsComparisonSteps (underlyingRep)
open MainClauses.ArithmeticGeometry.Dict.Zeta (quot_unique laurent1 eval_eulP)

namespace Zeta
variable {x : Pt} {n : ℕ} {ψ : AddChar x.K Circle}

theorem sup_eq (u : GLv x.v n) : GeneralLinearForms.SymmetricFunctions.sup 0 u = SymplecticTransfer.supA u.val :=
  .trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => if_congr (and_iff_right (Nat.zero_le _)) rfl rfl) (JModel.above_eq u.val)

theorem model_eq (π : Irr x.v n) : GeneralLinearForms.Pairs.whittakerModel π.ρ (complexChar x ψ) = AutomorphicRepresentationsGL.Wh (underlyingRep π) ψ := Set.ext fun _ =>
  ⟨fun ⟨Λ, y, h, e⟩ => ⟨Λ, fun u hu z => sup_eq u ▸ h u z ((JModel.unipotent_iff u).2 hu), y, e⟩,
    fun ⟨Λ, h, y, e⟩ => ⟨Λ, y, fun u z hu => (sup_eq u).symm ▸ h u ((JModel.unipotent_iff u).1 hu) z, e⟩⟩

variable {β : Multiset ℂ} {Φ : WeightedShifting.Mx n x.K → ℂ} {c : GLv x.v n → ℂ} {F : ℂ → ℂ}

theorem integrand_eq (Φ : WeightedShifting.Mx n x.K → ℂ) (c : GLv x.v n → ℂ) (s : ℂ) : integrand Φ c s = Φ * WeightedShifting.weighted c s :=
  funext fun _ => (congrArg (· * _) (mul_comm _ _)).trans (mul_assoc _ _ _)

theorem integrable (h : IsZeta (selfDual x ψ) β Φ c F) : ∀ᶠ s in Germ.far, Integrable (Φ * WeightedShifting.weighted c s) (WeightedShifting.mat (selfDual x ψ) n) :=
  h.2.mono fun s b => integrand_eq Φ c s ▸ b.1

theorem quot (h : IsZeta (selfDual x ψ) β Φ c F) : AutomorphicRepresentationsGL.Quot x.v (AutomorphicTensorProduct.eulerPolynomial₂ β) (godementJacquetZeta x ψ Φ c) F :=
  ⟨laurent1 h.1, Germ.far_iff.1 (h.2.mono fun s b => by
    rw [b.2, eval_eulP, integrand_eq, mul_comm]
    rfl)⟩

theorem genL_godementJacquetZeta {S : Set (GLv x.v n → ℂ)} (all : ∀ Φ, WeightedShifting.IsTest Φ → ∀ c ∈ S, ∃ F, IsZeta (selfDual x ψ) β Φ c F) (span : quotients (selfDual x ψ) β S = laurent x.v) :
    AutomorphicRepresentationsGL.GeneratesLFactorIdeal x.v {Z | ∃ Φ, WeightedShifting.IsTest Φ ∧ ∃ c ∈ S, Z = godementJacquetZeta x ψ Φ c} (AutomorphicTensorProduct.eulerPolynomial₂ β) := by
  refine ⟨by simp [eval_eulP, GeneralLinearForms.SatakeSystemBackground.eulerFactorPolynomial], ?_, ?_⟩
  · rintro _ ⟨Φ, t, c, m, rfl⟩
    exact (all Φ t c m).imp fun _ => quot
  have one : (1 : ℂ → ℂ) ∈ laurent x.v := Submodule.subset_span ⟨0, funext fun s => zpow_zero _⟩
  have cover (F : ℂ → ℂ) (hF : F ∈ quotients (selfDual x ψ) β S) : ∃ Z ∈ Submodule.span ℂ {Z | ∃ Φ, WeightedShifting.IsTest Φ ∧ ∃ c ∈ S, Z = godementJacquetZeta x ψ Φ c},
      ∀ᶠ s in Germ.far, F s = Z s * (AutomorphicTensorProduct.eulerPolynomial₂ β).eval ((SymplecticTransfer.qv x.v : ℂ) ^ (-s)) := by
    induction hF using Submodule.span_induction with
    | mem F m =>
      obtain ⟨Φ, t, c, m, q⟩ := m
      exact ⟨_, Submodule.subset_span ⟨Φ, t, c, m, rfl⟩, Germ.far_iff.2 (quot q).2⟩
    | zero => exact ⟨0, Submodule.zero_mem _, .of_forall fun _ => (zero_mul _).symm⟩
    | add f g _ _ p p' =>
      obtain ⟨Z, m, p⟩ := p
      obtain ⟨Z', m', p'⟩ := p'
      exact ⟨Z + Z', Submodule.add_mem _ m m', (p.and p').mono fun s b => by rw [Pi.add_apply, Pi.add_apply, b.1, b.2, add_mul]⟩
    | smul a f _ p =>
      obtain ⟨Z, m, p⟩ := p
      exact ⟨a • Z, Submodule.smul_mem _ _ m, p.mono fun s b => by rw [Pi.smul_apply, Pi.smul_apply, b, smul_eq_mul, smul_eq_mul, mul_assoc]⟩
  obtain ⟨Z, m, p⟩ := cover 1 (span ▸ one)
  exact ⟨Z, m, laurent1 one, Germ.far_iff.1 p⟩

theorem onto (g : WeilDeligneTheory.GoodPsi x ψ) (pos : 0 < n) (t : WeightedShifting.IsTest Φ) : ∃ Ψ, WeightedShifting.IsTest Ψ ∧ WeightedShifting.transform (selfDual x ψ) (complexChar x ψ) Ψ = Φ := by
  obtain ⟨δ, sd⟩ := (j_measure x ψ g).1
  obtain ⟨a, b⟩ := (given.1 x.K _ _ δ n sd pos).1 (Φ ∘ Homeomorph.neg _) ⟨t.1.comp_continuous (Homeomorph.continuous _), t.2.comp_homeomorph _⟩
  exact ⟨_, a, funext fun y => (b y).trans (congrArg Φ (neg_neg y))⟩

end Zeta

open Zeta in
theorem s_zeta : St_zeta := fun x n π ψ => ⟨by rw [Irr.Generic, model_eq]; rfl, fun β β' P g ⟨E, L, L'⟩ => by
  have left Φ (t : WeightedShifting.IsTest Φ) c (m : c ∈ WeightedShifting.coeffs π.ρ) : ∃ F, IsZeta (selfDual x ψ) β Φ c F := (E Φ t c m).imp fun _ h => h.elim fun _ h => h.1
  have right Φ (t : WeightedShifting.IsTest Φ) c (m : c ∈ WeightedShifting.coeffs π.ρ) : ∃ F, IsZeta (selfDual x ψ) β' Φ (WeightedShifting.inverted c) F := by
    obtain ⟨Ψ, u, rfl⟩ := onto g π.pos t
    obtain ⟨_, F, -, p, -⟩ := E Ψ u c m
    exact ⟨F, p⟩
  have twice (c : GLv x.v n → ℂ) : WeightedShifting.inverted (WeightedShifting.inverted c) = c := funext fun h => congrArg c (inv_inv h)
  refine ⟨fun Φ t c m => ?_, genL_godementJacquetZeta left L, ?_, fun Φ t c m e e' q q' s => ?_⟩
  · obtain ⟨_, p⟩ := left Φ t c m
    obtain ⟨_, p'⟩ := right Φ t c m
    exact (integrable p).and (integrable p')
  · refine cast (congrArg (AutomorphicRepresentationsGL.GeneratesLFactorIdeal x.v · _) (Set.ext fun Z => exists_congr fun Φ => and_congr_right fun _ => ⟨?_, ?_⟩))
      (genL_godementJacquetZeta (S := dualCoeffs π.ρ) (fun Φ t c m => twice c ▸ right Φ t (WeightedShifting.inverted c) m) L')
    · rintro ⟨c, m, rfl⟩
      exact ⟨WeightedShifting.inverted c, m, congrArg _ (twice c).symm⟩
    · rintro ⟨c, m, rfl⟩
      exact ⟨_, show WeightedShifting.inverted (WeightedShifting.inverted c) ∈ WeightedShifting.coeffs π.ρ from (twice c).symm ▸ m, rfl⟩
  · obtain ⟨F, F', p, p', eq⟩ := E Φ t c m
    rw [quot_unique q (quot p), quot_unique q' (quot p'), eq]⟩

end LocalLanglandsTheory.LocalFactorsConductors
