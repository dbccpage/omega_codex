import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.PolarisedStatement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.Statement
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.PowerSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.SchurDensity
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.OperatorsCommute
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.CliffordPrimeRank
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.FamilyMembers
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.KolchinFlag
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.GaloisGroups
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.SplitSupercuspidal
section
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.IwahoriEigenvectorRoots
variable {p : ℕ} [Fact p.Prime]

theorem fundamentalCoweight_coe_succ (N : ℕ) (i j : Fin N) :
    NonPolarizableAndCovers.fundamentalCoweight N ((i : ℕ) + 1) j = NonPolarizableAndCovers.fundamentalCoweight N i j + (if j = i then 1 else 0) := by
  simp only [NonPolarizableAndCovers.fundamentalCoweight]
  by_cases h1 : (j : ℕ) < i
  · have h2 : (j : ℕ) < i + 1 := by omega
    have h3 : j ≠ i := fun e => by rw [e] at h1; omega
    simp [h1, h2, h3]
  · by_cases h4 : j = i
    · subst h4; simp
    · have h5 : ¬ (j : ℕ) < i + 1 := by
        have : (j : ℕ) ≠ i := fun e => h4 (Fin.ext e)
        omega
      simp [h1, h4, h5]

theorem uEigenvalue_fundamentalCoweight_coe_succ {E : Fld} [NumberField E] (w : Pl E) {N : ℕ} (α : Fin N → ℂ) (hα : ∀ i, α i ≠ 0) (i : Fin N) :
    NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight N ((i : ℕ) + 1)) =
      NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight N i) * ((SymplecticTransfer.qv w : ℂ) ^ AutomorphicRepresentationsGL.rhoB N i * α i) := by
  have hq : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by
    have : Ideal.absNorm w.asIdeal ≠ 0 := fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
    simp [SymplecticTransfer.qv, this]
  simp only [NonPolarizableAndCovers.refinementEigenvalue, fundamentalCoweight_coe_succ]
  have s1 : (∑ j : Fin N, AutomorphicRepresentationsGL.rhoB N j * (((NonPolarizableAndCovers.fundamentalCoweight N i j + if j = i then 1 else 0 : ℤ)) : ℂ)) =
      (∑ j : Fin N, AutomorphicRepresentationsGL.rhoB N j * ((NonPolarizableAndCovers.fundamentalCoweight N i j : ℤ) : ℂ)) + AutomorphicRepresentationsGL.rhoB N i := by
    simp only [Int.cast_add, mul_add, Finset.sum_add_distrib]
    congr 1
    simp
  have s2 : (∏ j : Fin N, α j ^ (NonPolarizableAndCovers.fundamentalCoweight N i j + if j = i then 1 else 0 : ℤ)) =
      (∏ j : Fin N, α j ^ (NonPolarizableAndCovers.fundamentalCoweight N i j : ℤ)) * α i := by
    simp only [zpow_add₀ (hα _), Finset.prod_mul_distrib]
    congr 1
    simp [apply_ite]
  rw [s1, s2, Complex.cpow_add _ _ hq]
  ring

end EichlerShimuraIwahori.IwahoriEigenvectorRoots
end
end
section
open scoped NumberField Matrix Classical Pointwise
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.IwahoriRootIdentification
variable {p : ℕ} [Fact p.Prime]

theorem refinementRoot_eq_residueCard_pow_mul {K : Fld} [NumberField K] (ι : Ql p ≃+* ℂ) (w' : TameTaylorWilesSystems.Pl K) {E : Fld} [NumberField E] (w : Pl E) {N : ℕ}
    (α : Fin N → ℂ) (hα : ∀ i, α i ≠ 0) (u : ℕ → Ql p) (hu0 : ∀ j ≤ N, u j ≠ 0)
    (hu : ∀ j ≤ N, ι (u j) = refinementEigenvalue w α (fundamentalCoweight N j)) (hn : Ideal.absNorm w'.asIdeal = Ideal.absNorm w.asIdeal) (i : Fin N) :
    ι (FramedDeformation.IwahoriSelfPatching.aU w' u i) = (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α i := by
  have hq : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by
    have : Ideal.absNorm w.asIdeal ≠ 0 := fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
    simp [SymplecticTransfer.qv, this]
  have hqq : ((Ideal.absNorm w.asIdeal : ℕ) : ℂ) = (SymplecticTransfer.qv w : ℂ) := by simp [SymplecticTransfer.qv]
  have hU : refinementEigenvalue w α (fundamentalCoweight N i) ≠ 0 := by
    rw [← hu i i.is_lt.le]; exact (map_ne_zero ι).2 (hu0 i i.is_lt.le)
  have e : (SymplecticTransfer.qv w : ℂ) ^ AutomorphicRepresentationsGL.rhoB N i = (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) / (SymplecticTransfer.qv w : ℂ) ^ (i : ℕ) := by
    rw [AutomorphicRepresentationsGL.rhoB, Complex.cpow_sub _ _ hq, ← Complex.cpow_natCast]
  simp only [FramedDeformation.IwahoriSelfPatching.aU, map_div₀, map_mul, map_pow, map_natCast]
  rw [hu _ (by omega), hu _ i.is_lt.le, EichlerShimuraIwahori.IwahoriEigenvectorRoots.uEigenvalue_fundamentalCoweight_coe_succ w α hα i, hn, hqq, e]
  have hqi : (SymplecticTransfer.qv w : ℂ) ^ (i : ℕ) ≠ 0 := pow_ne_zero _ hq
  field_simp

end EichlerShimuraIwahori.IwahoriRootIdentification
end
end
section
open scoped Matrix Classical
open Polynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.CharpolyOfTraceLimit
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {N : ℕ}
theorem zero_not_root (A : Matrix (Fin N) (Fin N) K) (h : A.det ≠ 0) : (0 : K) ∉ A.charpoly.roots := by
  intro h0
  rw [Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero, Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero] at h0
  apply h
  rw [Matrix.det_eq_sign_charpoly_coeff, h0, mul_zero]
theorem charpoly_eq_prod_of_trace_pow₂ (A : Matrix (Fin N) (Fin N) K) (h : A.det ≠ 0) (L : Multiset K) (hL : (0 : K) ∉ L)
    (ht : ∀ j, 1 ≤ j → (A ^ j).trace = (L.map (· ^ j)).sum) : A.charpoly = (L.map fun z => X - C z).prod := by
  have hr : A.charpoly.roots = L := UnitarySimilitudeShimura.D.SchurDensity.psum_eq (zero_not_root A h) hL 1 fun j hj => by
    rw [← ht j hj, DworkFamily.G.JacobiEigenspaceCharacter.tr_pow_roots]
  rw [← hr]
  exact (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic _)
    IsAlgClosed.card_roots_eq_natDegree).symm
theorem trace_pow_of_charpoly_eq_prod (A : Matrix (Fin N) (Fin N) K) (L : Multiset K) (h : A.charpoly = (L.map fun z => X - C z).prod)
    (j : ℕ) : (A ^ j).trace = (L.map (· ^ j)).sum := by
  rw [DworkFamily.G.JacobiEigenspaceCharacter.tr_pow_roots, h, Polynomial.roots_multiset_prod_X_sub_C]
section lim
variable {l : ℕ} [Fact l.Prime] {k : Fld}
def rootsL (c : Fin N → Ol l) (b : ℕ → Ol l) : Multiset (Ql l) :=
  Finset.univ.val.map fun i : Fin N => (c i : Ql l) * (b ((i : ℕ) + 1) : Ql l) / (b i : Ql l)
def Good (φ : G) (c : Fin N → Ol l) (ρ : Rep N (Ol l)) (b : ℕ → Ol l) : Prop :=
  (∀ i ≤ N, b i ≠ 0) ∧ (gen ρ φ⁻¹).val.charpoly = ((rootsL c b).map fun z => X - C z).prod
def uProd : MvPolynomial (Gal k ⊕ ℕ) (Ol l) := ∏ i : Fin N, MvPolynomial.X (Sum.inr (i : ℕ))
def trPoly (c : Fin N → Ol l) (g : Gal k) (j : ℕ) : MvPolynomial (Gal k ⊕ ℕ) (Ol l) :=
  uProd (N := N) ^ j * MvPolynomial.X (Sum.inl g) - ∑ i : Fin N, (MvPolynomial.C (c i) *
    MvPolynomial.X (Sum.inr ((i : ℕ) + 1)) * ∏ i' ∈ Finset.univ.erase i, MvPolynomial.X (Sum.inr (i' : ℕ))) ^ j
theorem hom_pow (H : Subgroup G) (ρ : Rep N (Ol l)) (h : IsHom H ρ) (g : G) (hg : g ∈ H) (j : ℕ) :
    ρ (g ^ j) = ρ g ^ j := by
  have h1 : ρ 1 = 1 := by
    have := h 1 H.one_mem 1 H.one_mem
    rw [one_mul] at this
    exact (mul_eq_left.1 this.symm)
  induction j with
  | zero => simpa using h1
  | succ j ih => rw [pow_succ, h _ (H.pow_mem hg j) _ hg, ih, pow_succ]
theorem gen_pow (H : Subgroup G) (ρ : Rep N (Ol l)) (h : IsHom H ρ) (g : G) (hg : g ∈ H) (j : ℕ) :
    (gen ρ (g ^ j)).val = (gen ρ g).val ^ j := by
  unfold gen
  rw [hom_pow H ρ h g hg j, map_pow]
  rfl
theorem tr_gen (ρ : Rep N (Ol l)) (g : G) :
    (gen ρ g).val.trace = algebraMap (Ol l) (Ql l) (ρ g).val.trace := by
  unfold gen
  simp [Matrix.trace, map_sum, Matrix.GeneralLinearGroup.map]
theorem eval_trPoly_eq_prod_pow_mul_trace_sub (c : Fin N → Ol l) (ρ : Rep N (Ol l)) (b : ℕ → Ol l) (g : Gal k) (j : ℕ) (hb : ∀ i ≤ N, b i ≠ 0) :
    algebraMap (Ol l) (Ql l) (MvPolynomial.eval (Sum.elim (fun g : Gal k => (ρ g).val.trace) b) (trPoly c g j)) =
      (∏ i : Fin N, (b i : Ql l)) ^ j * ((gen ρ g).val.trace - ((rootsL c b).map (· ^ j)).sum) := by
  have hb' : ∀ i : Fin N, (b i : Ql l) ≠ 0 := fun i h => hb i i.2.le (by exact_mod_cast h)
  have key : ∀ i : Fin N, (c i : Ql l) * (b ((i : ℕ) + 1) : Ql l) * ∏ i' ∈ Finset.univ.erase i, (b i' : Ql l) =
      (c i : Ql l) * (b ((i : ℕ) + 1) : Ql l) / (b i : Ql l) * ∏ i : Fin N, (b i : Ql l) := by
    intro i
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin N => (b i : Ql l)) (Finset.mem_univ i)]
    field_simp
    rw [mul_div_cancel_right₀ _ (hb' i)]
  simp only [trPoly, uProd, map_sub, map_mul, map_pow, map_prod, map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Sum.elim_inl, Sum.elim_inr, tr_gen]
  simp only [rootsL, Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum]
  have e : ∀ x : Ol l, algebraMap (Ol l) (Ql l) x = (x : Ql l) := fun _ => rfl
  simp only [e]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← mul_pow]
  rw [key i, mul_comm]
theorem coe_ne {x : Ol l} (h : x ≠ 0) : (x : Ql l) ≠ 0 := fun e => h (Subtype.ext e)
theorem lam_ne (c : Fin N → Ol l) (b : ℕ → Ol l) (hc : ∀ i, c i ≠ 0) (hb : ∀ i ≤ N, b i ≠ 0) :
    (0 : Ql l) ∉ rootsL c b := by
  simp only [rootsL, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, not_exists]
  intro i h
  exact div_ne_zero (mul_ne_zero (coe_ne (hc i)) (coe_ne (hb _ (Nat.succ_le_of_lt i.2)))) (coe_ne (hb _ i.2.le)) h
theorem good_of_cl (r : Rep N (Ol l)) (a : ℕ → Ol l) (φ : G) (hφ : φ ∈ Gal k) (c : Fin N → Ol l) (hc : ∀ i, c i ≠ 0)
    (ha : ∀ i ≤ N, a i ≠ 0) (hr : IsRep (Gal k) r)
    (hcl : ∀ Q : MvPolynomial (Gal k ⊕ ℕ) (Ol l), (∀ ρ b, IsRep (Gal k) ρ → Good φ c ρ b →
      MvPolynomial.eval (Sum.elim (fun g : Gal k => (ρ g).val.trace) b) Q = 0) →
      MvPolynomial.eval (Sum.elim (fun g : Gal k => (r g).val.trace) a) Q = 0) :
    Good φ c r a := by
  refine ⟨ha, ?_⟩
  have hi : φ⁻¹ ∈ Gal k := (Gal k).inv_mem hφ
  have hg : ∀ j, φ⁻¹ ^ j ∈ Gal k := fun j => (Gal k).pow_mem hi j
  have hdet : (gen r φ⁻¹).val.det ≠ 0 := by
    have := (Matrix.GeneralLinearGroup.det (gen r φ⁻¹)).ne_zero
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using this
  refine charpoly_eq_prod_of_trace_pow₂ _ hdet (rootsL c a) (lam_ne c a hc ha) fun j hj => ?_
  have h0 := hcl (trPoly c ⟨φ⁻¹ ^ j, hg j⟩ j) fun ρ b hρ hgd => by
    have e := eval_trPoly_eq_prod_pow_mul_trace_sub c ρ b ⟨φ⁻¹ ^ j, hg j⟩ j hgd.1
    rw [gen_pow (Gal k) ρ hρ.1 φ⁻¹ hi j, trace_pow_of_charpoly_eq_prod _ _ hgd.2 j, sub_self, mul_zero] at e
    exact Subtype.ext e
  have e := eval_trPoly_eq_prod_pow_mul_trace_sub c r a ⟨φ⁻¹ ^ j, hg j⟩ j ha
  rw [h0, map_zero, gen_pow (Gal k) r hr.1 φ⁻¹ hi j] at e
  have hD : (∏ i : Fin N, (a i : Ql l)) ^ j ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => coe_ne (ha i i.2.le))
  exact sub_eq_zero.1 ((mul_eq_zero.1 e.symm).resolve_left hD)
theorem good_lim (hL : TracePolynomialIdentityLimit) (r : Rep N (Ol l)) (a : ℕ → Ol l) (φ : G) (hφ : φ ∈ Gal k) (c : Fin N → Ol l)
    (hc : ∀ i, c i ≠ 0) (ha : ∀ i ≤ N, a i ≠ 0) (hr : IsRep (Gal k) r) [NumberField k]
    (hap : ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (ρ : J → Rep N (Ol l)) (b : J → ℕ → Ol l) (D : Set G),
      D ⊆ Gal k ∧ (Gal k : Set G) ⊆ closure D ∧ (∀ j, IsRep (Gal k) (ρ j) ∧ Good φ c (ρ j) (b j)) ∧
      ∀ Q : MvPolynomial (D ⊕ ℕ) (Ol l), (∀ j, MvPolynomial.eval (Sum.elim (fun g : D => (ρ j g).val.trace) (b j)) Q = 0) →
        (l : Ol l) ^ m ∣ MvPolynomial.eval (Sum.elim (fun g : D => (r g).val.trace) a) Q) :
    Good φ c r a :=
  good_of_cl r a φ hφ c hc ha hr (hL l N k r a hr (Good φ c) hap).1
end lim
end EichlerShimuraIwahori.CharpolyOfTraceLimit
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.HeckeRootPowerCriterion
open EichlerShimuraIwahori.CharpolyOfTraceLimit
variable {p : ℕ} [Fact p.Prime] {N : ℕ}

def cPow (N q : ℕ) : Fin N → Ol p := fun i => (q : Ol p) ^ (i : ℕ)

theorem cPow_ne_zero {q : ℕ} (hq : q ≠ 0) (i : Fin N) : cPow (p := p) N q i ≠ 0 := by
  unfold cPow
  refine pow_ne_zero _ fun e => hq ?_
  have : ((q : Ol p) : Ql p) = 0 := by rw [e]; rfl
  exact_mod_cast this

theorem roots_map (ι : Ql p ≃+* ℂ) {k : Fld} [NumberField k] (w : Pl k) (α : Fin N → ℂ) (hα : ∀ i, α i ≠ 0)
    (u : ℕ → Ol p) (hu : ∀ i ≤ N, ι (u i) = refinementEigenvalue w α (fundamentalCoweight N i)) :
    (((rootsL (cPow N (Ideal.absNorm w.asIdeal)) u).map fun z => X - C z).prod).map ι.toRingHom = UnitaryTraceFormula.NormalizedHeckePolynomial N w (EichlerShimuraIwahori.ms α) := by
  have hq : (SymplecticTransfer.qv w : ℂ) = (Ideal.absNorm w.asIdeal : ℂ) := by simp [SymplecticTransfer.qv]
  have hH : UnitaryTraceFormula.NormalizedHeckePolynomial N w (EichlerShimuraIwahori.ms α) = ∏ i : Fin N, (X - C ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α i)) := by
    unfold UnitaryTraceFormula.NormalizedHeckePolynomial EichlerShimuraIwahori.ms; rw [Multiset.map_map]; rfl
  rw [hH, rootsL, Multiset.map_map, Polynomial.map_multiset_prod, Multiset.map_map]
  rw [Finset.prod_eq_multiset_prod]
  congr 1
  refine Multiset.map_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, Polynomial.map_sub, map_X, map_C]
  congr 2
  have e := EichlerShimuraIwahori.IwahoriEigenvalueRecursion.uEigenvalue_succ_mul_residueCard_pow w α hα i i.2
  have u0 : refinementEigenvalue w α (fundamentalCoweight N i) ≠ 0 := EichlerShimuraIwahori.IwahoriPolynomialFrobeniusNilpotent.uEigenvalue_ne_zero₂ w α hα _
  rw [← hu _ i.2, ← hu _ i.2.le] at e
  rw [← hu _ i.2.le] at u0
  simp only [Nat.succ_eq_add_one, Fin.eta] at e
  have c1 : ι.toRingHom ((((Ideal.absNorm w.asIdeal : ℕ) : Ol p) ^ (i : ℕ) : Ol p) : Ql p) =
      (Ideal.absNorm w.asIdeal : ℂ) ^ (i : ℕ) := by
    rw [show ((((Ideal.absNorm w.asIdeal : ℕ) : Ol p) ^ (i : ℕ) : Ol p) : Ql p) =
      ((Ideal.absNorm w.asIdeal : ℕ) : Ql p) ^ (i : ℕ) by push_cast; rfl]
    simp
  simp only [cPow]
  rw [map_div₀, map_mul, c1]
  simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [div_eq_iff u0, ← hq]
  linear_combination e

theorem good_iff (ι : Ql p ≃+* ℂ) {k : Fld} [NumberField k] (w : Pl k) (α : Fin N → ℂ) (hα : ∀ i, α i ≠ 0)
    (u : ℕ → Ol p) (hu : ∀ i ≤ N, ι (u i) = refinementEigenvalue w α (fundamentalCoweight N i)) (φ : G) (σ : Rep N (Ol p)) :
    (gen σ φ⁻¹).val.charpoly.map ι.toRingHom = UnitaryTraceFormula.NormalizedHeckePolynomial N w (EichlerShimuraIwahori.ms α) ↔
      Good φ (cPow N (Ideal.absNorm w.asIdeal)) σ u := by
  have u0 : ∀ i ≤ N, u i ≠ 0 := fun i hi e => EichlerShimuraIwahori.IwahoriPolynomialFrobeniusNilpotent.uEigenvalue_ne_zero₂ w α hα (fundamentalCoweight N i) (by rw [← hu i hi, e]; simp)
  rw [← roots_map ι w α hα u hu]
  exact ⟨fun h => ⟨u0, Polynomial.map_injective _ ι.injective h⟩, fun h => by rw [h.2]⟩

end EichlerShimuraIwahori.HeckeRootPowerCriterion
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.ApproximantFrobeniusCharpoly
open EichlerShimuraIwahori.IwahoriCharpolyStatements EichlerShimuraIwahori.CharpolyOfTraceLimit EichlerShimuraIwahori.HeckeRootPowerCriterion EichlerShimuraIwahori.FrobeniusTraceCongruence₂
open EichlerShimuraIwahori.FrobeniusTraceCongruence (split_ne)
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {n : ℕ}

def PolAt (ι : Ql p ≃+* ℂ) (a : (k →+* ℂ) → Fin (n + 1) → ℤ) {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (w₀ : Pl k) : Prop :=
  ∀ (P : Cusp k (Fin (n + 1))) (r : Rep (n + 1) (Ol p)) α, Coh a P → SphIn P → AutomorphicRepresentationsGL.SC (P.loc w₀) → HasIwahoriEigenvector (P.loc w) α →
    IsRep (Gal k) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) →
    (∀ (u : Pl k) (v' : UnitarySimilitudeShimura.Over k u), u ∉ ovP k p → (P.loc u).Sph → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P r (NormalizedHeckePolynomial (n + 1) u (AutomorphicTensorProduct.sat (P.loc u)))) →
    HasCharpolyAtPrime ι k v.P r (NormalizedHeckePolynomial (n + 1) w (ms α))

def SupercuspidalApproximantCharpoly : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) (r : Rep (n + 1) (Ol p)),
  PrimeRankApproximant k p ι n P r → (∀ u ∈ ovP k p, cP u ≠ u ∧ AutomorphicRepresentationsGL.SC (P.loc u)) → ¬ MonomialRepresentationLines.IsMonomialRep k r → ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) α, w ∉ ovP k p → cP w ≠ w →
    HasIwahoriEigenvector (P.loc w) α → HasCharpolyAtPrime ι k v.P r (NormalizedHeckePolynomial (n + 1) w (ms α))

theorem polynomialAt_of_pol (hP : ApproximantIwahoriCharpoly) (ι : Ql p ≃+* ℂ) (a : (k →+* ℂ) → Fin (n + 1) → ℤ) {w : Pl k} (v : UnitarySimilitudeShimura.Over k w)
    {w₀ : Pl k} (hpr : (n + 1).Prime) (hod : Odd (n + 1)) (hnp : n + 1 ≠ p) (h0 : w₀ ∈ ovP k p) (hw : w ∉ ovP k p)
    (hcw : cP w ≠ w) : PolAt ι a v w₀ := by
  intro P r α hc hs sc iw hr hss hF
  have rc : P.IsRegularAlgebraicConjSelfDual := ⟨⟨_, hc.2.2⟩, hc.2.1⟩
  have fin : (ovP k p ∪ {x | ¬ (P.loc x).Sph}).Finite :=
    (AttachedGaloisRepresentation.finite_placesOver₄ (k := k) (p := p)).union (eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae P))
  have cof : ∀ᶠ u in cofinite, ∀ v' : UnitarySimilitudeShimura.Over k u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P r (NormalizedHeckePolynomial (n + 1) u (AutomorphicTensorProduct.sat (P.loc u))) := by
    refine eventually_cofinite.2 (fin.subset fun u hu => ?_)
    by_contra q
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at q
    exact hu fun v' => hF u v' q.1 q.2
  exact hP k p ι n P r ⟨hpr, hod, hnp, ⟨w₀, h0, sc⟩, rc, hr, hss, cof⟩ w v α hw hcw iw

theorem member (I : SpectralInputs) (hU : Up) (hG : WeakGaloisRepresentationsOfCuspForms) (ι : Ql p ≃+* ℂ) (hB : IsLargeCMField k (n + 1)) {E₀ : Fld}
    {l : AlgebraicWeight₂ (A0 k n)} (D : DefiniteUnitaryForms₂ l) {S₁ : Finset (Pl k)} (hSp : ∀ x ∈ ovP k p, x ∈ S₁) {w w₀ : Pl k} (v : UnitarySimilitudeShimura.Over k w)
    (hcw : cP w ≠ w) (h0c : cP w₀ ≠ w₀) (hE : PolAt ι l.a v w₀) {Y' : Submodule ℂ D.M.Y}
    {lam' : Pl k → Multiset ℂ} {α' : Fin (n + 1) → ℂ} {u' : ℕ → Ol p} (i1 : IsIrreducibleSubrepresentation D.M Y') (i2 : IsSphericalAtInertPlaces D.q D.M Y')
    (sc : ∃ ρ, IsSplitLocalComponent D.q D.M Y' w₀ ρ ∧ AutomorphicRepresentationsGL.SC ρ) (off : D.Off Y' (S₁ : Set (Pl k)) lam')
    (hloc : ∃ ρ', IsSplitLocalComponent D.q D.M Y' w ρ' ∧ HasIwahoriEigenvector ρ' α') (hu : ∀ i ≤ n + 1, ι (u' i) = refinementEigenvalue w α' (fundamentalCoweight (n + 1) i))
    (φ : G) (hφ : IsFrob k v.P φ) :
    ∃ σ : Rep (n + 1) (Ol p), IsRep (Gal k) σ ∧ Good φ (cPow (n + 1) (Ideal.absNorm w.asIdeal)) σ (trunc n u') ∧
      ∀ (u : Pl k) (v' : UnitarySimilitudeShimura.Over k u), u ∉ S₁ → UnitarySimilitudeShimura.SplitE E₀ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P σ (NormalizedHeckePolynomial (n + 1) u (lam' u)) := by
  obtain ⟨ρ₀, a₀, s₀⟩ := sc
  obtain ⟨Pi, hc', hs, hl⟩ := (hU k n hB l D Y' i1 i2).2 ⟨w₀, ρ₀, h0c, a₀, s₀⟩
  have rc : Pi.IsRegularAlgebraicConjSelfDual := ⟨⟨_, hc'.2.2⟩, hc'.2.1⟩
  obtain ⟨σ, h1, h2, -, h4⟩ := hG k p ι (n + 1) Pi (Nat.succ_pos n) rc
  have sat : ∀ u, u ∉ S₁ → cP u ≠ u → (Pi.loc u).Sph ∧ AutomorphicTensorProduct.sat (Pi.loc u) = lam' u := fun u hu hc' => by
    obtain ⟨ρ, a, b, e⟩ := off u (fun q => hu (Finset.mem_coe.1 q)) hc'
    obtain ⟨s', e'⟩ := AttachedGaloisRepresentation.sat_eq I a.1 (AttachedGaloisRepresentation.uniq I D i1 hc' a (hl u hc')) b
    exact ⟨s', e'.trans e⟩
  have sc0 : AutomorphicRepresentationsGL.SC (Pi.loc w₀) := AttachedGaloisRepresentation.sc_tr s₀ (AttachedGaloisRepresentation.uniq I D i1 h0c a₀ (hl w₀ h0c)) (hl w₀ h0c).1
  obtain ⟨ρ', lρ', iρ'⟩ := hloc
  have iw : HasIwahoriEigenvector (Pi.loc w) α' := EichlerShimuraIwahori.IwahoriEigenvalueRecursion.hasIwahoriEigenvector_of_iso (AttachedGaloisRepresentation.uniq I D i1 hcw lρ' (hl w hcw)) iρ'
  have es := hE Pi σ α' hc' hs sc0 iw h1 h2 h4
  have hb : ∀ i ≤ n + 1, ι (trunc n u' i) = refinementEigenvalue w α' (fundamentalCoweight (n + 1) i) := fun i hi => by
    rw [trunc, if_pos (by omega)]
    exact hu i hi
  refine ⟨σ, h1, (good_iff ι w α' iρ'.1 _ hb φ σ).1 (es φ hφ), fun u v' hu hsu => ?_⟩
  obtain ⟨s', e⟩ := sat u hu (split_ne hsu)
  rw [← e]
  exact h4 u v' (fun q => hu (hSp u q)) s'

end EichlerShimuraIwahori.ApproximantFrobeniusCharpoly
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
set_option linter.unusedSectionVars false
namespace EichlerShimuraIwahori
open IwahoriCharpolyStatements

def RefinementRootsAtIwahoriPlaces : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) wt
  (π : Cusp K (Fin m)) (r : Rep m (Ol l)) (B : Finset ℕ) (U : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl K) (P : Ideal Zb)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G), FramedDeformation.IwahoriSelfPatching.EichlerShimuraAllForms l m K ι → FramedDeformation.IwahoriSelfPatching.Ready K ι wt π r B U → P ∈ U → TameTaylorWilesSystems.Ov w P →
  TameTaylorWilesSystems.Unif ϖ → FramedDeformation.IwahoriSelfPatching.HasIwahoriEigenvector₂ ι π w ϖ u → φ ∈ loc K P → TameTaylorWilesSystems.rc w P φ⁻¹ = ϖ →
  (gen r φ⁻¹).val.charpoly = ∏ i : Fin m, (Polynomial.X - Polynomial.C (FramedDeformation.IwahoriSelfPatching.aU w u i))

theorem supercuspidalApproximantCharpoly_of (hE : EichlerShimuraIwahoriAnyRank) (hZ : RefinementRootsAtIwahoriPlaces) (hA : EichlerShimuraAllFields) (hB : SplitSupercuspidalBaseChange.SupercuspidalBaseChangeExists) (hI : ApproximantIrreducible)
    (hH : InducedCharpolyCompatibility.NotScalarOnOpenSubgroup) : ApproximantFrobeniusCharpoly.SupercuspidalApproximantCharpoly := by
  intro k _ _ p _ ι n P r hx hsc hm w v α hw hc hIw
  by_cases hs : IsStronglyIrreducible k r
  · obtain ⟨K, hK, wt, π, r', B, U, w', ϖ, u, hX, hR, hU, hOv, hUn, hEig, ⟨α', hms, ha0, hu⟩, hn, hsp, hrc⟩ :=
      hB k p ι n P r hx hs hsc w v α hw hc hIw
    obtain ⟨-, -, -, -, hRA, hRep, hSS, hFr⟩ := hx
    have hIn := (hE k p ι n P r hRA hRep hSS hFr w v α hw hc hIw).2
    have hroots : Finset.univ.val.map (fun i : Fin (n + 1) => ι (FramedDeformation.IwahoriSelfPatching.aU w' u i)) =
        (ms α).map (fun a => (SymplecticTransfer.qv w : ℂ) ^ ((((n + 1 : ℕ) : ℂ) - 1) / 2) * a) := by
      obtain ⟨y, -, -, hy⟩ := hEig
      have hu0 : ∀ j ≤ n + 1, u j ≠ 0 := fun j hj => (hy j hj).1
      rw [← hms]
      simp only [EichlerShimuraIwahori.ms, Multiset.map_map]
      refine Multiset.map_congr rfl fun i _ => ?_
      exact EichlerShimuraIwahori.IwahoriRootIdentification.refinementRoot_eq_residueCard_pow_mul ι w' w α' ha0 u hu0 hu hn i
    intro φ hφ
    obtain ⟨t, ht, hrc'⟩ := hrc φ hφ
    have hφD : φ ∈ Dec v.P := BaseChangeAndInduction.Ch.frob_dec hφ
    have htD : t ∈ Dec v.P := Ideal.inertia_le_stabilizer v.P ht.1
    have hK1 : t * φ⁻¹ ∈ Gal K :=
      hsp ⟨(Dec v.P).mul_mem htD ((Dec v.P).inv_mem hφD), (Gal k).mul_mem ht.2 ((Gal k).inv_mem hφ.1)⟩
    have hK2 : φ * t⁻¹ ∈ Gal K :=
      hsp ⟨(Dec v.P).mul_mem hφD ((Dec v.P).inv_mem htD), (Gal k).mul_mem hφ.1 ((Gal k).inv_mem ht.2)⟩
    have hch : (gen r φ⁻¹).val.charpoly = (gen r' (φ * t⁻¹)⁻¹).val.charpoly := by
      obtain ⟨X, hXg⟩ := hX
      rw [mul_inv_rev, inv_inv, hXg _ hK1, Units.val_mul, Units.val_mul, Matrix.charpoly_mul_comm, ← mul_assoc,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      exact (EichlerShimuraIwahori.InertiaMonoidCharpoly.charpoly_inertia_mul_eq r hRep.1 hIn (g := φ⁻¹) ⟨(Dec v.P).inv_mem hφD, (Gal k).inv_mem hφ.1⟩ ht).symm
    have hl : φ * t⁻¹ ∈ loc K v.P := ⟨(Dec v.P).mul_mem hφD ((Dec v.P).inv_mem htD), hK2⟩
    have hrc2 : TameTaylorWilesSystems.rc w' v.P (φ * t⁻¹)⁻¹ = ϖ := by rw [mul_inv_rev, inv_inv]; exact hrc'
    rw [hch, hZ p (n + 1) K ι wt π r' B U w' v.P ϖ u (φ * t⁻¹) (hA p (n + 1) K ι) hR hU hOv hUn hEig hl hrc2]
    exact HeckePolynomialOfRoots.hp_of_roots ι n w α _ hroots
  · exfalso
    rcases CliffordScalarOrMonomial.scal_or_mono k r hx.1 hx.2.2.2.2.2.1 (hI k p ι n P r hx) hs with h | h
    · exact hH k p ι n P r hx (hI k p ι n P r hx) h
    · exact hm h

theorem polOfM (hE : EichlerShimuraIwahoriAnyRank) (hZ : RefinementRootsAtIwahoriPlaces) (hA : EichlerShimuraAllFieldsOfIwahori) (hB : SplitSupercuspidalBaseChange.SupercuspidalBaseChangeExists) (hI : ApproximantIrreducible) (hH : InducedCharpolyCompatibility.NotScalarOnOpenSubgroup)
    (hR : ApproximantFrobeniusCharpoly.SupercuspidalApproximantCharpoly → CharpolyFrobeniusIwahori) : CharpolyFrobeniusIwahori :=
  hR (supercuspidalApproximantCharpoly_of hE hZ (hA hE) hB hI hH)

end EichlerShimuraIwahori
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.CharpolyAdicLimit
open EichlerShimuraIwahori.IwahoriCharpolyStatements EichlerShimuraIwahori.CharpolyOfTraceLimit EichlerShimuraIwahori.HeckeRootPowerCriterion EichlerShimuraIwahori.ApproximantFrobeniusCharpoly EichlerShimuraIwahori.FrobeniusTraceCongruence₂
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem ex_S1 (S : Set (Pl k)) (fS : S.Finite) (w : Pl k) : ∃ S₁ : Finset (Pl k), (∀ x ∈ S₁, cP x ∈ S₁) ∧
    (∀ x ∈ ovP k p, x ∈ S₁) ∧ (∀ x ∈ S, x ∈ S₁) ∧ w ∈ S₁ := by
  have cc : ∀ x : Pl k, cP (cP x) = x := AutomorphyLiftingStatement.cPl_cPl
  set B0 : Set (Pl k) := S ∪ ovP k p ∪ {w} with hB0'
  have fB0 : B0.Finite := (fS.union (AttachedGaloisRepresentation.finite_placesOver₄ (k := k) (p := p))).union (Set.finite_singleton w)
  have fA := fB0.union (fB0.image (conjPlace k))
  refine ⟨fA.toFinset, fun x q₀ => ?_, fun x q => ?_, fun x q => ?_, ?_⟩
  · rw [Set.Finite.mem_toFinset] at q₀ ⊢
    rcases q₀ with q | ⟨y, q, rfl⟩
    · exact .inr ⟨x, q, rfl⟩
    · refine .inl ?_
      rw [show cP (conjPlace k y) = y from cc y]
      exact q
  · rw [Set.Finite.mem_toFinset]; exact .inl (.inl (.inr q))
  · rw [Set.Finite.mem_toFinset]; exact .inl (.inl (.inl q))
  · rw [Set.Finite.mem_toFinset]; exact .inl (.inr rfl)

theorem lim_core (hFs : FsI) (hLim : TracePolynomialIdentityLimit) (ι : Ql p ≃+* ℂ) {E₀ : Fld} (hb : UnitarySimilitudeShimura.Base k E₀) (unr : UnitaryLift.Unr k)
    {l l' : AlgebraicWeight₂ (A0 k n)} (D : DefiniteUnitaryForms₂ l) (D' : DefiniteUnitaryForms₂ l') {Y : Submodule ℂ D.M.Y} {lam : Pl k → Multiset ℂ}
    {r : Rep (n + 1) (Ol p)} {w w₀ : Pl k} {ρ : Rp (GLv (Fin (n + 1)) w)} {α : Fin (n + 1) → ℂ}
    (hsp : ∀ u ∈ ovP k p, cP (E := k) u ≠ u) (irr : IsIrreducibleSubrepresentation D.M Y) (sph : IsSphericalAtInertPlaces D.q D.M Y)
    (hw : w ∉ ovP k p) (hcw : cP w ≠ w) (h0 : w₀ ∈ ovP k p) (lw : IsSplitLocalComponent D.q D.M Y w ρ) (sw : HasIwahoriEigenvector ρ α)
    (S₁ : Finset (Pl k)) (cS : ∀ x ∈ S₁, cP x ∈ S₁) (hSp : ∀ x ∈ ovP k p, x ∈ S₁) (hwS : w ∈ S₁)
    (off₁ : D.Off Y (S₁ : Set (Pl k)) lam) (hr : IsRep (Gal k) r)
    (hrS : ∀ (x : Pl k) (v' : UnitarySimilitudeShimura.Over k x), x ∉ S₁ → UnitarySimilitudeShimura.SplitE E₀ x → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P r (NormalizedHeckePolynomial (n + 1) x (lam x)))
    (Mem : Rep (n + 1) (Ol p) → (ℕ → Ol p) → Prop)
    (hmem : ∀ (Y' : Submodule ℂ D'.M.Y) (lam' : Pl k → Multiset ℂ) (α' : Fin (n + 1) → ℂ) (u' : ℕ → Ol p),
      IsIrreducibleSubrepresentation D'.M Y' → IsSphericalAtInertPlaces D'.q D'.M Y' → (∃ ρ, IsSplitLocalComponent D'.q D'.M Y' w₀ ρ ∧ AutomorphicRepresentationsGL.SC ρ) → D'.Off Y' (S₁ : Set (Pl k)) lam' →
      (∃ ρ', IsSplitLocalComponent D'.q D'.M Y' w ρ' ∧ HasIwahoriEigenvector ρ' α') → (∀ i ≤ n + 1, ι (u' i) = refinementEigenvalue w α' (fundamentalCoweight (n + 1) i)) →
      ∃ σ : Rep (n + 1) (Ol p), IsRep (Gal k) σ ∧ Mem σ (trunc n u') ∧
        ∀ (x : Pl k) (v' : UnitarySimilitudeShimura.Over k x), x ∉ S₁ → UnitarySimilitudeShimura.SplitE E₀ x → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P σ (NormalizedHeckePolynomial (n + 1) x (lam' x))) :
    ∃ u : ℕ → Ol p, (∀ i ≤ n + 1, ι (trunc n u i) = refinementEigenvalue w α (fundamentalCoweight (n + 1) i)) ∧
      ∀ Q : MvPolynomial (Gal k ⊕ ℕ) (Ol p),
        (∀ ρ b, IsRep (Gal k) ρ → Mem ρ b → MvPolynomial.eval (Sum.elim (fun g : Gal k => (ρ g).val.trace) b) Q = 0) →
        MvPolynomial.eval (Sum.elim (fun g : Gal k => (r g).val.trace) (trunc n u)) Q = 0 := by
  obtain ⟨a, u, ha, hu, hm⟩ := hFs k p ι n l l' D D' Y S₁ lam w₀ w ρ α unr (fun x hx => ⟨hsp x hx, hSp x hx⟩) h0
    cS hwS hw hcw irr sph off₁ lw sw
  have L := hLim p (n + 1) k r (trunc n u) hr Mem fun m => by
    obtain ⟨J, fJ, Y', lam', b, α', u', h1, h2⟩ := hm m
    have hj := fun j => hmem (Y' j) (lam' j) (α' j) (u' j) (h1 j).1 (h1 j).2.1 (h1 j).2.2.1
      (h1 j).2.2.2.1 (h1 j).2.2.2.2.2.1 (h1 j).2.2.2.2.2.2
    choose σ q1 q2 q3 using hj
    exact ⟨J, fJ, σ, fun j => trunc n (u' j), FrobeniusTraceCongruence.SplitInverseFrobeniusElements k E₀ (S₁ : Set (Pl k)), FrobeniusTraceCongruence.splitInverseFrobeniusElements_subset,
      FrobeniusTraceCongruence.splitInverseFrobeniusElements_dense hb S₁.finite_toSet, fun j => ⟨q1 j, q2 j⟩,
      fun Q hQ => FrobeniusTraceCongruence₂.cong ι ha hrS (fun j => (h1 j).2.2.2.2.1) q3 h2 Q hQ⟩
  refine ⟨u, fun i hi => ?_, L.1⟩
  rw [trunc, if_pos (by omega)]
  exact hu i hi

end EichlerShimuraIwahori.CharpolyAdicLimit
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.CharpolyWeightDeformation
open EichlerShimuraIwahori.IwahoriCharpolyStatements EichlerShimuraIwahori.CharpolyOfTraceLimit EichlerShimuraIwahori.HeckeRootPowerCriterion EichlerShimuraIwahori.ApproximantFrobeniusCharpoly EichlerShimuraIwahori.CharpolyAdicLimit EichlerShimuraIwahori.FrobeniusTraceCongruence₂
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem absNorm_place_ne_zero (w : Pl k) : Ideal.absNorm w.asIdeal ≠ 0 := by
  have hq : (SymplecticTransfer.qv w : ℂ) = (Ideal.absNorm w.asIdeal : ℂ) := by simp [SymplecticTransfer.qv]
  have : (Ideal.absNorm w.asIdeal : ℂ) ≠ 0 := by rw [← hq]; exact Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_ne_zero₄ w)
  exact_mod_cast this

theorem charpoly_weight_deformation (I : SpectralInputs) (hU : Up) (hG : WeakGaloisRepresentationsOfCuspForms) (hFs : FsI) (hLim : TracePolynomialIdentityLimit) (ι : Ql p ≃+* ℂ) {E₀ : Fld}
    {l l' : AlgebraicWeight₂ (A0 k n)} (D : DefiniteUnitaryForms₂ l) (D' : DefiniteUnitaryForms₂ l') {Y : Submodule ℂ D.M.Y} {S : Set (Pl k)} {lam : Pl k → Multiset ℂ}
    {r : Rep (n + 1) (Ol p)} {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) {w₀ : Pl k} {ρ : Rp (GLv (Fin (n + 1)) w)}
    {α : Fin (n + 1) → ℂ} (hb : UnitarySimilitudeShimura.Base k E₀) (hB : IsLargeCMField k (n + 1)) (hsp : ∀ u ∈ ovP k p, cP (E := k) u ≠ u)
    (irr : IsIrreducibleSubrepresentation D.M Y) (sph : IsSphericalAtInertPlaces D.q D.M Y) (fS : S.Finite) (off : D.Off Y S lam) (ats : AtS ι E₀ S lam r)
    (hw : w ∉ ovP k p) (hcw : cP w ≠ w) (h0 : w₀ ∈ ovP k p) (lw : IsSplitLocalComponent D.q D.M Y w ρ) (sw : HasIwahoriEigenvector ρ α)
    (hE : PolAt ι l'.a v w₀) : HasCharpolyAtPrime ι k v.P r (NormalizedHeckePolynomial (n + 1) w (ms α)) := by
  obtain ⟨S₁, cS, hSp, hS, hwS⟩ := ex_S1 (p := p) S fS w
  have unr : UnitaryLift.Unr k := hB.1.1
  have off₁ : D.Off Y (S₁ : Set (Pl k)) lam := fun x hx hc => off x (fun q => hx (Finset.mem_coe.2 (hS x q))) hc
  have hrS : ∀ (x : Pl k) (v' : UnitarySimilitudeShimura.Over k x), x ∉ S₁ → UnitarySimilitudeShimura.SplitE E₀ x → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P r (NormalizedHeckePolynomial (n + 1) x (lam x)) :=
    fun x v' hx hsx => ats.2.2 x v' (fun q => hx (hS x q)) hsx
  intro φ hφ
  obtain ⟨u, hu, L⟩ := lim_core hFs hLim ι hb unr D D' hsp irr sph hw hcw h0 lw sw S₁ cS hSp hwS off₁ ats.1 hrS
    (Good φ (cPow (n + 1) (Ideal.absNorm w.asIdeal)))
    fun Y' lam' α' u' i1 i2 sc off' loc hu' => member I hU hG ι hB D' hSp v hcw (hsp w₀ h0) hE i1 i2 sc off' loc hu' φ hφ
  have ha : ∀ i ≤ n + 1, trunc n u i ≠ 0 := fun i hi e =>
    EichlerShimuraIwahori.IwahoriPolynomialFrobeniusNilpotent.uEigenvalue_ne_zero₂ w α sw.1 (fundamentalCoweight (n + 1) i) (by rw [← hu i hi, e]; simp)
  have g := good_of_cl r (trunc n u) φ hφ.1 _ (cPow_ne_zero (absNorm_place_ne_zero w)) ha ats.1 L
  exact (good_iff ι w α sw.1 (trunc n u) hu φ r).2 g

end EichlerShimuraIwahori.CharpolyWeightDeformation
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.SupercuspidalApproximants
open EichlerShimuraIwahori.IwahoriCharpolyStatements EichlerShimuraIwahori.CharpolyOfTraceLimit EichlerShimuraIwahori.HeckeRootPowerCriterion EichlerShimuraIwahori.ApproximantFrobeniusCharpoly EichlerShimuraIwahori.FrobeniusTraceCongruence₂
open EichlerShimuraIwahori.FrobeniusTraceCongruence (split_ne)
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem approx_of₂ (ι : Ql p ≃+* ℂ) {P : Cusp k (Fin (n + 1))} {r : Rep (n + 1) (Ol p)} {a : (k →+* ℂ) → Fin (n + 1) → ℤ}
    {w₀ : Pl k} (hpr : (n + 1).Prime) (hod : Odd (n + 1)) (hnp : n + 1 ≠ p) (h0 : w₀ ∈ ovP k p) (hc : Coh a P)
    (sc : AutomorphicRepresentationsGL.SC (P.loc w₀)) (hr : IsRep (Gal k) r) (hss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r))
    (hF : ∀ (u : Pl k) (v' : UnitarySimilitudeShimura.Over k u), u ∉ ovP k p → (P.loc u).Sph →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P r (NormalizedHeckePolynomial (n + 1) u (AutomorphicTensorProduct.sat (P.loc u)))) : PrimeRankApproximant k p ι n P r := by
  have rc : P.IsRegularAlgebraicConjSelfDual := ⟨⟨_, hc.2.2⟩, hc.2.1⟩
  have fin : (ovP k p ∪ {x | ¬ (P.loc x).Sph}).Finite :=
    (AttachedGaloisRepresentation.finite_placesOver₄ (k := k) (p := p)).union (eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae P))
  have cof : ∀ᶠ u in cofinite, ∀ v' : UnitarySimilitudeShimura.Over k u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P r (NormalizedHeckePolynomial (n + 1) u (AutomorphicTensorProduct.sat (P.loc u))) := by
    refine eventually_cofinite.2 (fin.subset fun u hu => ?_)
    by_contra q
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at q
    exact hu fun v' => hF u v' q.1 q.2
  exact ⟨hpr, hod, hnp, ⟨w₀, h0, sc⟩, rc, hr, hss, cof⟩

theorem memberM (I : SpectralInputs) (hU : Up) (hG : WeakGaloisRepresentationsOfCuspForms) (hPM : SupercuspidalApproximantCharpoly) (hPLC : PlaceSplittingProperties) (ι : Ql p ≃+* ℂ) (hB : IsLargeCMField k (n + 1))
    {E₀ : Fld} {l : AlgebraicWeight₂ (A0 k n)} (D : DefiniteUnitaryForms₂ l) {S₁ : Finset (Pl k)} (hSp : ∀ x ∈ ovP k p, x ∈ S₁) (B : Finset ℕ)
    (hBS : ∀ (x : Pl k) (v' : UnitarySimilitudeShimura.Over k x), Off B v'.P → x ∉ S₁) {w w₀ : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∉ ovP k p)
    (hcw : cP w ≠ w) (h0 : w₀ ∈ ovP k p) (hsp : ∀ u ∈ ovP k p, cP (E := k) u ≠ u) (hpr : (n + 1).Prime) (hod : Odd (n + 1))
    (hnp : n + 1 ≠ p) {Y' : Submodule ℂ D.M.Y}
    {lam' : Pl k → Multiset ℂ} {α' : Fin (n + 1) → ℂ} {u' : ℕ → Ol p} (i1 : IsIrreducibleSubrepresentation D.M Y') (i2 : IsSphericalAtInertPlaces D.q D.M Y')
    (scA : ∀ u ∈ ovP k p, ∃ ρ, IsSplitLocalComponent D.q D.M Y' u ρ ∧ AutomorphicRepresentationsGL.SC ρ) (off : D.Off Y' (S₁ : Set (Pl k)) lam')
    (hloc : ∃ ρ', IsSplitLocalComponent D.q D.M Y' w ρ' ∧ HasIwahoriEigenvector ρ' α') (hu : ∀ i ≤ n + 1, ι (u' i) = refinementEigenvalue w α' (fundamentalCoweight (n + 1) i))
    (φ : G) (hφ : IsFrob k v.P φ) :
    ∃ σ : Rep (n + 1) (Ol p), IsRep (Gal k) σ ∧ (Good φ (cPow (n + 1) (Ideal.absNorm w.asIdeal)) σ (trunc n u') ∨
      ((∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram k P σ) ∧ MonomialRepresentationLines.IsMonomialRep k σ)) ∧
      ∀ (u : Pl k) (v' : UnitarySimilitudeShimura.Over k u), u ∉ S₁ → UnitarySimilitudeShimura.SplitE E₀ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P σ (NormalizedHeckePolynomial (n + 1) u (lam' u)) := by
  have h0c := hsp w₀ h0
  obtain ⟨ρ₀, a₀, s₀⟩ := scA w₀ h0
  obtain ⟨Pi, hc', hs, hl⟩ := (hU k n hB l D Y' i1 i2).2 ⟨w₀, ρ₀, h0c, a₀, s₀⟩
  have rc : Pi.IsRegularAlgebraicConjSelfDual := ⟨⟨_, hc'.2.2⟩, hc'.2.1⟩
  obtain ⟨σ, h1, h2, -, h4⟩ := hG k p ι (n + 1) Pi (Nat.succ_pos n) rc
  have sat : ∀ u, u ∉ S₁ → cP u ≠ u → (Pi.loc u).Sph ∧ AutomorphicTensorProduct.sat (Pi.loc u) = lam' u := fun u hu hc' => by
    obtain ⟨ρ, a, b, e⟩ := off u (fun q => hu (Finset.mem_coe.1 q)) hc'
    obtain ⟨s', e'⟩ := AttachedGaloisRepresentation.sat_eq I a.1 (AttachedGaloisRepresentation.uniq I D i1 hc' a (hl u hc')) b
    exact ⟨s', e'.trans e⟩
  have sc0 : AutomorphicRepresentationsGL.SC (Pi.loc w₀) := AttachedGaloisRepresentation.sc_tr s₀ (AttachedGaloisRepresentation.uniq I D i1 h0c a₀ (hl w₀ h0c)) (hl w₀ h0c).1
  obtain ⟨ρ', lρ', iρ'⟩ := hloc
  have iw : HasIwahoriEigenvector (Pi.loc w) α' := EichlerShimuraIwahori.IwahoriEigenvalueRecursion.hasIwahoriEigenvector_of_iso (AttachedGaloisRepresentation.uniq I D i1 hcw lρ' (hl w hcw)) iρ'
  have hb : ∀ i ≤ n + 1, ι (trunc n u' i) = refinementEigenvalue w α' (fundamentalCoweight (n + 1) i) := fun i hi => by
    rw [trunc, if_pos (by omega)]
    exact hu i hi
  refine ⟨σ, h1, ?_, fun u v' hu hsu => ?_⟩
  · by_cases hm : MonomialRepresentationLines.IsMonomialRep k σ
    · refine .inr ⟨fun P hP hoff => ?_, hm⟩
      obtain ⟨x, v', rfl⟩ := (hPLC.2.2.1 k).1 P hP
      have hx := hBS x v' hoff
      have hsx : (Pi.loc x).Sph := by
        by_cases cx : cP x = x
        · exact hs x cx
        · exact (sat x hx cx).1
      exact (h4 x v' (fun q => hx (hSp x q)) hsx).1
    · have ax := approx_of₂ ι hpr hod hnp h0 hc' sc0 h1 h2 h4
      have scP : ∀ u ∈ ovP k p, cP u ≠ u ∧ AutomorphicRepresentationsGL.SC (Pi.loc u) := fun u hu => by
        obtain ⟨ρu, au, su⟩ := scA u hu
        exact ⟨hsp u hu, AttachedGaloisRepresentation.sc_tr su (AttachedGaloisRepresentation.uniq I D i1 (hsp u hu) au (hl u (hsp u hu))) (hl u (hsp u hu)).1⟩
      exact .inl ((good_iff ι w α' iρ'.1 _ hb φ σ).1 (hPM k p ι n Pi σ ax scP hm w v α' hw hcw iw φ hφ))
  · obtain ⟨s', e⟩ := sat u hu (split_ne hsu)
    rw [← e]
    exact h4 u v' (fun q => hu (hSp u q)) s'

end EichlerShimuraIwahori.SupercuspidalApproximants
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.CharpolyAdicLimitRefined
open EichlerShimuraIwahori.IwahoriCharpolyStatements EichlerShimuraIwahori.FrobeniusTraceCongruence₂
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem lim_core2 (hLim : TracePolynomialIdentityLimit) (ι : Ql p ≃+* ℂ) {E₀ : Fld} (hb : UnitarySimilitudeShimura.Base k E₀)
    {l' : AlgebraicWeight₂ (A0 k n)} (D' : DefiniteUnitaryForms₂ l') {lam : Pl k → Multiset ℂ}
    {r : Rep (n + 1) (Ol p)} {w : Pl k} {α : Fin (n + 1) → ℂ}
    (S₁ : Finset (Pl k)) (hr : IsRep (Gal k) r)
    (hrS : ∀ (x : Pl k) (v' : UnitarySimilitudeShimura.Over k x), x ∉ S₁ → UnitarySimilitudeShimura.SplitE E₀ x → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P r (NormalizedHeckePolynomial (n + 1) x (lam x)))
    (hout : ∃ (a : Ix (n + 1) S₁ → Ol p) (u : ℕ → Ol p), IsEv ι lam a ∧
      (∀ j ≤ n + 1, ι (u j) = refinementEigenvalue w α (fundamentalCoweight (n + 1) j)) ∧
      ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (Y' : J → Submodule ℂ D'.M.Y) (lam' : J → Pl k → Multiset ℂ)
        (b : J → Ix (n + 1) S₁ → Ol p) (α' : J → Fin (n + 1) → ℂ) (u' : J → ℕ → Ol p),
        (∀ j, IsIrreducibleSubrepresentation D'.M (Y' j) ∧ IsSphericalAtInertPlaces D'.q D'.M (Y' j) ∧ (∀ v ∈ ovP k p, ∃ ρ, IsSplitLocalComponent D'.q D'.M (Y' j) v ρ ∧ AutomorphicRepresentationsGL.SC ρ) ∧
          D'.Off (Y' j) S₁ (lam' j) ∧ IsEv ι (lam' j) (b j) ∧ (∃ ρ', IsSplitLocalComponent D'.q D'.M (Y' j) w ρ' ∧ HasIwahoriEigenvector ρ' (α' j)) ∧
          ∀ i ≤ n + 1, ι (u' j i) = refinementEigenvalue w (α' j) (fundamentalCoweight (n + 1) i)) ∧
        ∀ Q : MvPolynomial (Ix (n + 1) S₁ ⊕ Fin (n + 2)) (Ol p),
          (∀ j, MvPolynomial.eval (Sum.elim (b j) fun i : Fin (n + 2) => u' j i) Q = 0) →
          (p : Ol p) ^ m ∣ MvPolynomial.eval (Sum.elim a fun i : Fin (n + 2) => u i) Q)
    (Mem : Rep (n + 1) (Ol p) → (ℕ → Ol p) → Prop)
    (hmem : ∀ (Y' : Submodule ℂ D'.M.Y) (lam' : Pl k → Multiset ℂ) (α' : Fin (n + 1) → ℂ) (u' : ℕ → Ol p),
      IsIrreducibleSubrepresentation D'.M Y' → IsSphericalAtInertPlaces D'.q D'.M Y' → (∀ v ∈ ovP k p, ∃ ρ, IsSplitLocalComponent D'.q D'.M Y' v ρ ∧ AutomorphicRepresentationsGL.SC ρ) →
      D'.Off Y' (S₁ : Set (Pl k)) lam' →
      (∃ ρ', IsSplitLocalComponent D'.q D'.M Y' w ρ' ∧ HasIwahoriEigenvector ρ' α') → (∀ i ≤ n + 1, ι (u' i) = refinementEigenvalue w α' (fundamentalCoweight (n + 1) i)) →
      ∃ σ : Rep (n + 1) (Ol p), IsRep (Gal k) σ ∧ Mem σ (trunc n u') ∧
        ∀ (x : Pl k) (v' : UnitarySimilitudeShimura.Over k x), x ∉ S₁ → UnitarySimilitudeShimura.SplitE E₀ x → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P σ (NormalizedHeckePolynomial (n + 1) x (lam' x))) :
    ∃ u : ℕ → Ol p, (∀ i ≤ n + 1, ι (trunc n u i) = refinementEigenvalue w α (fundamentalCoweight (n + 1) i)) ∧
      ∀ Q : MvPolynomial (Gal k ⊕ ℕ) (Ol p),
        (∀ ρ b, IsRep (Gal k) ρ → Mem ρ b → MvPolynomial.eval (Sum.elim (fun g : Gal k => (ρ g).val.trace) b) Q = 0) →
        MvPolynomial.eval (Sum.elim (fun g : Gal k => (r g).val.trace) (trunc n u)) Q = 0 := by
  obtain ⟨a, u, ha, hu, hm⟩ := hout
  have L := hLim p (n + 1) k r (trunc n u) hr Mem fun m => by
    obtain ⟨J, fJ, Y', lam', b, α', u', h1, h2⟩ := hm m
    have hj := fun j => hmem (Y' j) (lam' j) (α' j) (u' j) (h1 j).1 (h1 j).2.1 (h1 j).2.2.1
      (h1 j).2.2.2.1 (h1 j).2.2.2.2.2.1 (h1 j).2.2.2.2.2.2
    choose σ q1 q2 q3 using hj
    exact ⟨J, fJ, σ, fun j => trunc n (u' j), FrobeniusTraceCongruence.SplitInverseFrobeniusElements k E₀ (S₁ : Set (Pl k)), FrobeniusTraceCongruence.splitInverseFrobeniusElements_subset,
      FrobeniusTraceCongruence.splitInverseFrobeniusElements_dense hb S₁.finite_toSet, fun j => ⟨q1 j, q2 j⟩,
      fun Q hQ => FrobeniusTraceCongruence₂.cong ι ha hrS (fun j => (h1 j).2.2.2.2.1) q3 h2 Q hQ⟩
  refine ⟨u, fun i hi => ?_, L.1⟩
  rw [trunc, if_pos (by omega)]
  exact hu i hi

end EichlerShimuraIwahori.CharpolyAdicLimitRefined
end
end
