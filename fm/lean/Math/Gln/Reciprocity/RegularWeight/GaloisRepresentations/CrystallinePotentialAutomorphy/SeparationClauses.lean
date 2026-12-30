import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.SymmetricPowerTensor
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.WeightChangeLifting
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Comparison.Definitions
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace SeparationClauses

def C1 : Prop := JointDensityDichotomy → JointDensityByDimension → ∀ (p : ℕ) [Fact p.Prime] (K : Fld), FiniteDimensional ℚ K →
  ∀ (A A' : Rep 2 (Ol p)) (P : Ideal Zb), IsRep (Gal K) A → IsRep (Gal K) A' → HasBigAdjointImage K A → HasBigAdjointImage K A' → P.IsMaximal →
    (p : Zb) ∉ P → InertiaImageInfinite K P A → ¬ InertiaImageInfinite K P A' → Sep K A A' ∧ Sep K A' A
def C2 : Prop := JointDensityDichotomy → JointDensityByDimension → ∀ (p : ℕ) [Fact p.Prime] (K : Fld), FiniteDimensional ℚ K →
  ∀ A A' : Rep 2 (Ol p), IsRep (Gal K) A → IsRep (Gal K) A' → HasBigAdjointImage K A → HasBigAdjointImage K A' → Dens K A A' →
    Sep K A A' ∧ Sep K A' A
def C3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld), FiniteDimensional ℚ K →
  ∀ (m d : ℕ) (A : Rep m (Ol p)) (ρ : Rep d (Ol p)) (N : Fld), IsRep (Gal K) A → IsRep (Gal K) ρ → K ≤ N →
    FiniteDimensional ℚ N → Dens K A ρ → Dens N A ρ
def C4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld), FiniteDimensional ℚ K →
  ∀ (J : Type) [Fintype J] (d : J → ℕ) (ρ : ∀ j, Rep (d j) (Ol p)), (∀ j, IsRep (Gal K) (ρ j) ∧ AutomorphyLifting.UnrAe K (ρ j)) →
    ∃ (D : ℕ) (ρ₀ : Rep D (Ol p)), IsRep (Gal K) ρ₀ ∧ AutomorphyLifting.UnrAe K ρ₀ ∧
      ∀ (N : Fld) (m : ℕ) (A : Rep m (Ol p)), Dens N A ρ₀ → ∀ j, Dens N A (ρ j)
def C5 : Prop := JointDensityDichotomy → JointDensityByDimension → SymmetricPowerBlockAlgebra → ∀ (p : ℕ) [Fact p.Prime] (K : Fld), FiniteDimensional ℚ K →
  ∀ (d k : ℕ) (Y : Rep 2 (Ol p)) (S : Rep (k + 1) (Ol p)) (σ : Rep d (Ol p)), IsRep (Gal K) Y → IsRep (Gal K) σ →
    IsSym k (Gal K) Y S → Dens K Y σ → TensorPreservesIrreducible K S σ ∧ IsStronglyCyclotomicIrreducible K S

theorem separation_of_five_clauses (h1 : C1) (h2 : C2) (h3 : C3) (h4 : C4) (h5 : C5) : SeparationAndDensity := by
  intro j0 j1 sa p _ K hK
  exact ⟨h1 j0 j1 p K hK, h2 j0 j1 p K hK, h3 p K hK, h4 p K hK, h5 j0 j1 sa p K hK⟩

end SeparationClauses
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace SeparationElementChoice
variable {p : ℕ} [Fact p.Prime]

theorem gal_anti {K N : Fld} (h : K ≤ N) : Gal N ≤ Gal K :=
  IntermediateField.fixingSubgroup_antitone h

theorem one_mem_cyclotomicTowerGroup (K : Fld) : (1 : G) ∈ CyclotomicTowerGalois p K := by
  refine ⟨one_mem _, ?_⟩
  have e : AlgEquiv.toRingEquiv (1 : G) = 1 := rfl
  simp [eps, e]

theorem rep_one {m : ℕ} {H : Subgroup G} {r : Rep m (Ol p)} (hr : IsRep H r) : r 1 = 1 := by
  have e := hr.1 1 H.one_mem 1 H.one_mem
  rw [mul_one] at e
  exact mul_left_cancel (a := r 1) (by rw [mul_one, ← e])

theorem rep_inv {m : ℕ} {H : Subgroup G} {r : Rep m (Ol p)} (hr : IsRep H r) {h : G} (hh : h ∈ H) :
    r h⁻¹ = (r h)⁻¹ := by
  have e := hr.1 h hh h⁻¹ (H.inv_mem hh)
  rw [mul_inv_cancel, rep_one hr] at e
  exact (inv_eq_of_mul_eq_one_right e.symm).symm

theorem gen_inv {m : ℕ} {H : Subgroup G} {r : Rep m (Ol p)} (hr : IsRep H r) {h : G} (hh : h ∈ H) :
    gen r h⁻¹ = (gen r h)⁻¹ := by
  simp only [gen, rep_inv hr hh, map_inv]

theorem det_ne {m : ℕ} (a : GL (Fin m) (Ql p)) : a.val.det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse a.inv_mul

theorem trace_inv (a : GL (Fin 2) (Ql p)) : (a⁻¹).val.trace * a.val.det = a.val.trace := by
  have hd := det_ne a
  have e : (a⁻¹).val = a.val⁻¹ := Matrix.coe_units_inv a
  rw [e, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.trace_smul, Matrix.adjugate_fin_two, Matrix.trace_fin_two,
    Matrix.trace_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, smul_eq_mul]
  field_simp
  ring

theorem tau_mul {K : Fld} {A : Rep 2 (Ol p)} (hA : IsRep (Gal K) A) {h : G} (hh : h ∈ Gal K) :
    tau A h * (gen A h).val.det = (gen A h).val.trace ^ 2 := by
  unfold tau
  rw [gen_inv hA hh, mul_assoc, trace_inv]
  ring

theorem ex_s (a : Matrix (Fin 2) (Fin 2) (Ql p)) (ha : a.det ≠ 0) (t : Ql p) :
    ∃ s : Matrix (Fin 2) (Fin 2) (Ql p), s.det = 1 ∧ (a * s).trace = t := by
  refine ⟨a⁻¹ * !![t, -a.det; 1, 0], ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_fin_two_of, Ring.inverse_eq_inv']
    field_simp
    ring
  · rw [← mul_assoc, Matrix.mul_nonsing_inv a (isUnit_iff_ne_zero.mpr ha), one_mul, Matrix.trace_fin_two_of]
    ring

theorem pick (u v : Ql p) : ∃ t : Ql p, t ^ 2 ≠ u ∧ t ^ 2 ≠ v := by
  by_contra H
  push_neg at H
  have h0 := H 0
  have h1 := H 1
  have h2 := H 2
  norm_num at h0 h1 h2
  by_cases hu : u = 0
  · subst hu
    have a1 := h1 (by norm_num)
    have a2 := h2 (by norm_num)
    rw [← a1] at a2
    norm_num at a2
  · have a0 := h0 (Ne.symm hu)
    by_cases hu1 : (1 : Ql p) = u
    · subst hu1
      have a2 := h2 (by norm_num)
      rw [← a0] at a2
      norm_num at a2
    · have a1 := h1 hu1
      rw [← a0] at a1
      norm_num at a1

end SeparationElementChoice
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open SeparationElementChoice

namespace SeparationPolynomial
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def leftEntryVar {n : ℕ} (i j : Fin 2) : MvPolynomial ((Fin 2 × Fin 2) ⊕ (Fin n × Fin n)) (Ql p) :=
  MvPolynomial.X (Sum.inl (i, j))
variable (p) in
def rightEntryVar (i j : Fin 2) : MvPolynomial ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) (Ql p) :=
  MvPolynomial.X (Sum.inr (i, j))
variable (p) in
def leftBlockTrace {n : ℕ} : MvPolynomial ((Fin 2 × Fin 2) ⊕ (Fin n × Fin n)) (Ql p) := leftEntryVar p 0 0 + leftEntryVar p 1 1
variable (p) in
def leftDetPolynomial {n : ℕ} : MvPolynomial ((Fin 2 × Fin 2) ⊕ (Fin n × Fin n)) (Ql p) :=
  leftEntryVar p 0 0 * leftEntryVar p 1 1 - leftEntryVar p 0 1 * leftEntryVar p 1 0
variable (p) in
def traceRightVars : MvPolynomial ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) (Ql p) := rightEntryVar p 0 0 + rightEntryVar p 1 1
variable (p) in
def rightDetPolynomial : MvPolynomial ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) (Ql p) :=
  rightEntryVar p 0 0 * rightEntryVar p 1 1 - rightEntryVar p 0 1 * rightEntryVar p 1 0

theorem eval_trcL_eq_trace {n : ℕ} (x : Matrix (Fin 2) (Fin 2) (Ql p)) (y : Matrix (Fin n) (Fin n) (Ql p)) :
    MvPolynomial.eval (co2 x y) (leftBlockTrace p) = x.trace := by
  simp [leftBlockTrace, leftEntryVar, co2, Matrix.trace_fin_two]
theorem eval_leftDetPolynomial {n : ℕ} (x : Matrix (Fin 2) (Fin 2) (Ql p)) (y : Matrix (Fin n) (Fin n) (Ql p)) :
    MvPolynomial.eval (co2 x y) (leftDetPolynomial p) = x.det := by
  simp [leftDetPolynomial, leftEntryVar, co2, Matrix.det_fin_two]
theorem ev_traceRightVars (x y : Matrix (Fin 2) (Fin 2) (Ql p)) :
    MvPolynomial.eval (co2 x y) (traceRightVars p) = y.trace := by
  simp [traceRightVars, rightEntryVar, co2, Matrix.trace_fin_two]
theorem eval_rightDetPolynomial (x y : Matrix (Fin 2) (Fin 2) (Ql p)) :
    MvPolynomial.eval (co2 x y) (rightDetPolynomial p) = y.det := by
  simp [rightDetPolynomial, rightEntryVar, co2, Matrix.det_fin_two]

def rankZeroRep (p : ℕ) [Fact p.Prime] : Rep 0 (Ol p) := fun _ => 1

theorem isRep_rankZeroRep (H : Subgroup G) : IsRep H (rankZeroRep p) :=
  ⟨fun _ _ _ _ => by simp [rankZeroRep],
    (continuous_of_const (fun _ _ => Subsingleton.elim _ _)).continuousOn⟩

theorem sep_fst {K : Fld} {A A' : Rep 2 (Ol p)} (hA : IsRep (Gal K) A) (hA' : IsRep (Gal K) A')
    (hD : Dens K A A') : Sep K A A' := by
  intro N hN
  by_contra H
  push_neg at H
  let f : MvPolynomial ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) (Ql p) :=
    (leftBlockTrace p ^ 2 - 4 * leftDetPolynomial p) * (leftBlockTrace p ^ 2 * rightDetPolynomial p - traceRightVars p ^ 2 * leftDetPolynomial p)
  have hf : ∀ g ∈ CyclotomicTowerGalois p (K ⊔ N), MvPolynomial.eval (co2 (gen A (1 * g)).val (gen A' (1 * g)).val) f = 0 := by
    intro g hg
    have hgK : g ∈ Gal K := gal_anti le_sup_left hg.1
    rw [one_mul]
    simp only [f, map_mul, map_sub, map_pow, eval_trcL_eq_trace, eval_leftDetPolynomial, ev_traceRightVars, eval_rightDetPolynomial, map_ofNat]
    rw [← tau_mul hA hgK, ← tau_mul hA' hgK]
    by_cases h4 : tau A g = 4
    · rw [h4]; ring
    · rw [H g hg.1 h4]; ring
  have d1 := det_ne (gen A 1)
  have d2 := det_ne (gen A' 1)
  obtain ⟨t, ht1, ht2⟩ := pick (4 * (gen A 1).val.det) ((gen A' 1).val.trace ^ 2 * (gen A 1).val.det / (gen A' 1).val.det)
  obtain ⟨s, hs, hst⟩ := ex_s (gen A 1).val d1 t
  have e := hD N hN 1 (one_mem _) f hf 1 (one_mem_cyclotomicTowerGroup _) s hs
  simp only [f, one_mul, map_mul, map_sub, map_pow, eval_trcL_eq_trace, eval_leftDetPolynomial, ev_traceRightVars, eval_rightDetPolynomial, map_ofNat, hst,
    Matrix.det_mul, hs, mul_one] at e
  rcases mul_eq_zero.1 e with e | e
  · exact ht1 (sub_eq_zero.1 e)
  · apply ht2
    rw [eq_div_iff d2]
    exact sub_eq_zero.1 e

theorem sep_snd (j0 : JointDensityDichotomy) (j1 : JointDensityByDimension) {K : Fld} (hK : FiniteDimensional ℚ K) {A A' : Rep 2 (Ol p)}
    (hA : IsRep (Gal K) A) (hA' : IsRep (Gal K) A') (hB' : HasBigAdjointImage K A') (hD : Dens K A A') : Sep K A' A := by
  intro N hN
  by_contra H
  push_neg at H
  let f : MvPolynomial ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) (Ql p) :=
    (traceRightVars p ^ 2 - 4 * rightDetPolynomial p) * (traceRightVars p ^ 2 * leftDetPolynomial p - leftBlockTrace p ^ 2 * rightDetPolynomial p)
  have hf : ∀ g ∈ CyclotomicTowerGalois p (K ⊔ N), MvPolynomial.eval (co2 (gen A (1 * g)).val (gen A' (1 * g)).val) f = 0 := by
    intro g hg
    have hgK : g ∈ Gal K := gal_anti le_sup_left hg.1
    rw [one_mul]
    simp only [f, map_mul, map_sub, map_pow, eval_trcL_eq_trace, eval_leftDetPolynomial, ev_traceRightVars, eval_rightDetPolynomial, map_ofNat]
    rw [← tau_mul hA hgK, ← tau_mul hA' hgK]
    by_cases h4 : tau A' g = 4
    · rw [h4]; ring
    · rw [H g hg.1 h4]; ring
  have h4 : ∀ g ∈ CyclotomicTowerGalois p (K ⊔ N),
      (gen A' (1 * g)).val.trace ^ 2 - 4 * (gen A' (1 * g)).val.det = 0 := by
    intro g hg
    have d2 := det_ne (gen A' g)
    obtain ⟨t, -, ht⟩ := pick 0 ((gen A' g).val.trace ^ 2 * (gen A g).val.det / (gen A' g).val.det)
    obtain ⟨s, hs, hst⟩ := ex_s (gen A g).val (det_ne _) t
    have e := hD N hN 1 (one_mem _) f hf g hg s hs
    simp only [f, one_mul, map_mul, map_sub, map_pow, eval_trcL_eq_trace, eval_leftDetPolynomial, ev_traceRightVars, eval_rightDetPolynomial, map_ofNat, hst,
      Matrix.det_mul, hs, mul_one] at e
    rw [one_mul]
    rcases mul_eq_zero.1 e with e | e
    · exact e
    · exfalso
      apply ht
      rw [eq_div_iff d2]
      exact (sub_eq_zero.1 e).symm
  have hD0 : Dens K A' (rankZeroRep p) := (j1 j0 p 2 0 K A' (rankZeroRep p) hK hA' (isRep_rankZeroRep _) hB').1 (by norm_num)
  let f0 : MvPolynomial ((Fin 2 × Fin 2) ⊕ (Fin 0 × Fin 0)) (Ql p) := leftBlockTrace p ^ 2 - 4 * leftDetPolynomial p
  have hf0 : ∀ g ∈ CyclotomicTowerGalois p (K ⊔ N),
      MvPolynomial.eval (co2 (gen A' (1 * g)).val (gen (rankZeroRep p) (1 * g)).val) f0 = 0 := by
    intro g hg
    simp only [f0, map_sub, map_pow, map_mul, eval_trcL_eq_trace, eval_leftDetPolynomial, map_ofNat]
    exact h4 g hg
  obtain ⟨s, hs, hst⟩ := ex_s (gen A' 1).val (det_ne _) 0
  have e := hD0 N hN 1 (one_mem _) f0 hf0 1 (one_mem_cyclotomicTowerGroup _) s hs
  simp only [f0, one_mul, map_sub, map_pow, map_mul, eval_trcL_eq_trace, eval_leftDetPolynomial, map_ofNat, hst, Matrix.det_mul, hs,
    mul_one] at e
  apply det_ne (gen A' 1)
  linear_combination (-1 / 4 : Ql p) * e

theorem c2_holds : SeparationClauses.C2 := by
  intro j0 j1 p _ K hK A A' hA hA' _ hB' hD
  exact ⟨sep_fst hA hA' hD, sep_snd j0 j1 hK hA hA' hB' hD⟩

end SeparationPolynomial
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N.InducedRepProperties
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
variable {p n : ℕ} [Fact p.Prime]

def ForallInducedData (Q : ∀ (p N d : ℕ) [Fact p.Prime] (L M : Fld) (I : Type) [Fintype I] (σ : I → G) (B₀ : Finset ℕ)
    (e : Fin N ≃ I × Fin d) (Z : Rep d (Ol p)) (B : Rep N (Ol p)), Prop) : Prop :=
  RegularReciprocity.Basic → RegularReciprocity.Hodge → BrG → PotentiallyCrystallineLaws → ∀ (p N d : ℕ) [Fact p.Prime] (L M : Fld) (I : Type) [Fintype I]
  (σ : I → G) (B₀ : Finset ℕ) (e : Fin N ≃ I × Fin d) (Z : Rep d (Ol p)) (B : Rep N (Ol p)), SplitFieldPair p L M σ B₀ →
  IsRep (Gal M) Z → IsInducedInBasis L M σ e Z B → IsRep (Gal L) B → Q p N d L M I σ B₀ e Z B
def InducedRepExists : Prop := RegularReciprocity.Basic → RegularReciprocity.Hodge → BrG → PotentiallyCrystallineLaws → ∀ (p N d : ℕ) [Fact p.Prime] (L M : Fld) (I : Type) [Fintype I]
  (σ : I → G) (B₀ : Finset ℕ) (e : Fin N ≃ I × Fin d) (Z : Rep d (Ol p)), SplitFieldPair p L M σ B₀ → IsRep (Gal M) Z →
  ∃ B : Rep N (Ol p), IsInducedInBasis L M σ e Z B ∧ IsRep (Gal L) B
def InducedUnramifiedAe : Prop := ForallInducedData fun p N d _ L M _ _ _ _ _ Z B => AutomorphyLifting.UnrAe M Z → AutomorphyLifting.UnrAe L B
def InducedPotCrystallineWeights : Prop := ForallInducedData fun p N d _ L M I _ σ _ _ Z B => ∀ ν, IsPotCrystallineWithWeights M ν Z → IsPotCrystallineWithWeights L (inducedWeights σ ν) B
def InducedIrreducibleOnCyclotomic : Prop := ForallInducedData fun p N d _ L M I _ σ _ _ Z B =>
  ∀ ν, 0 < d → AutomorphyLifting.UnrAe M Z → IsPotCrystallineWithWeights M ν Z → DworkFamily.IsRegularHodgeTate d ν → (∀ j, (inducedWeights σ ν j).Nodup) → IsIrreducibleOnCyclotomicTower M Z → IsIrreducibleOnCyclotomicTower L B
def InducedTensorProjection₂ : Prop := ForallInducedData fun p N d _ L M I _ σ _ _ Z B =>
  ∀ (m : ℕ) (A : Rep m (Ol p)), IsRep (Gal L) A → RegularReciprocity.IsInd L M σ (gen (tn Z A)) (gen (tn B A))
def InducedCongruence : Prop := ForallInducedData fun p N d _ L M I _ σ _ e Z B =>
  ∀ (L' : Fld) (σ' : I → G) (Z' : Rep d (Ol p)) (B' : Rep N (Ol p)), L ≤ L' → IsCosetRepresentativeSystem L' (M ⊔ L') σ' →
    (∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) → (∀ g ∈ Gal (M ⊔ L'), red Z' g = red Z g) → IsInducedInBasis L' (M ⊔ L') σ' e Z' B' → Cong L' B' B

def SymPowerRepExists : Prop := PotentiallyCrystallineLaws → ∀ (p : ℕ) [Fact p.Prime] (M : Fld), Fd M → ∀ (k : ℕ) (Y : Rep 2 (Ol p)), IsRep (Gal M) Y →
  ∃ S : Rep (k + 1) (Ol p), IsSym k (Gal M) Y S ∧ IsRep (Gal M) S
def SymPowerRepWeights : Prop := PotentiallyCrystallineLaws → ∀ (p : ℕ) [Fact p.Prime] (M : Fld), Fd M → ∀ (k : ℕ) (a b : ℤ) (Y : Rep 2 (Ol p)),
  IsRep (Gal M) Y → ∀ S : Rep (k + 1) (Ol p), IsSym k (Gal M) Y S → IsRep (Gal M) S → IsPotCrystallineWithWeights M (fun _ => {a, b}) Y → a ≠ b →
    IsPotCrystallineWithWeights M (fun _ => symPowerWeights k a b) S
def TwQ (Q : ∀ (p : ℕ) [Fact p.Prime] (M : Fld) (m : ℕ) (r : Rep m (Ol p)) (θ : G → (Ol p)ˣ), Prop) : Prop :=
  PotentiallyCrystallineLaws → ∀ (p : ℕ) [Fact p.Prime] (M : Fld), Fd M → ∀ (m : ℕ) (r : Rep m (Ol p)) (θ : G → (Ol p)ˣ),
    IsRep (Gal M) r → IsRep (Gal M) (c1 θ) → Q p M m r θ
def TwistIsRepresentation : Prop := TwQ fun _ _ M _ r θ => IsRep (Gal M) (TensorProductLifting.tw r θ)
def TwU : Prop := TwQ fun _ _ M _ r θ => AutomorphyLifting.UnrAe M r → AutomorphyLifting.UnrAe M (c1 θ) → AutomorphyLifting.UnrAe M (TensorProductLifting.tw r θ)
def TwP : Prop := TwQ fun p _ M _ r θ => ∀ (μ : HodgeTateWeightFamily p) (a : (Qb →+* Ql p) → ℤ),
  IsPotCrystallineWithWeights M μ r → IsPotCrystallineWithWeights M (fun j => {a j}) (c1 θ) → IsPotCrystallineWithWeights M (fun j => (μ j).map (· + a j)) (TensorProductLifting.tw r θ)
def TwI : Prop := TwQ fun _ _ M _ r θ => ∀ N, M ≤ N → (IsIrreducibleOnCyclotomicTower N (TensorProductLifting.tw r θ) ↔ IsIrreducibleOnCyclotomicTower N r)
def TwF : Prop := TwQ fun p _ M _ r θ => ∀ (d : ℕ) (σ : Rep d (Ol p)),
  (∀ g, tn σ (TensorProductLifting.tw r θ) g = TensorProductLifting.tw (tn σ r) θ g) ∧ TensorPreservesIrreducible M r σ → TensorPreservesIrreducible M (TensorProductLifting.tw r θ) σ
def ProductWeights : Prop := PotentiallyCrystallineLaws → ∀ (p : ℕ) [Fact p.Prime] (M : Fld), Fd M →
  ∀ (s D : ℕ) (θ : G → (Ol p)ˣ) (Y : Fin s → Rep 2 (Ol p)) (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) (Z : Rep D (Ol p))
    (a b : Fin s → ℤ) (aθ : (Qb →+* Ql p) → ℤ), IsRep (Gal M) (c1 θ) → (∀ t, IsRep (Gal M) (Y t)) → IsRep (Gal M) Z →
    IsPrd (Gal M) θ Y k e Z → IsPotCrystallineWithWeights M (fun j => {aθ j}) (c1 θ) → (∀ t, IsPotCrystallineWithWeights M (fun _ => {a t, b t}) (Y t) ∧ a t ≠ b t) →
    IsPotCrystallineWithWeights M (symPowerProductWeights₂ aθ (fun t _ => a t) (fun t _ => b t) k) Z

theorem inducedRepProperties_of_clauses (hE : InducedRepExists) (hU : InducedUnramifiedAe) (hP : InducedPotCrystallineWeights) (hI : InducedIrreducibleOnCyclotomic) (hT : InducedTensorProjection₂) (hC : InducedCongruence) : InducedRepresentationProperties₂ :=
  fun h1 h2 h3 h4 p N d _ L M I _ σ B₀ e Z hF hZ => ⟨hE h1 h2 h3 h4 p N d L M I σ B₀ e Z hF hZ, fun B hB hB' =>
    ⟨hU h1 h2 h3 h4 p N d L M I σ B₀ e Z B hF hZ hB hB', hP h1 h2 h3 h4 p N d L M I σ B₀ e Z B hF hZ hB hB',
     hI h1 h2 h3 h4 p N d L M I σ B₀ e Z B hF hZ hB hB', hT h1 h2 h3 h4 p N d L M I σ B₀ e Z B hF hZ hB hB',
     hC h1 h2 h3 h4 p N d L M I σ B₀ e Z B hF hZ hB hB'⟩⟩

theorem weightsSymmetricTwistProductHyp_of (hE : SymPowerRepExists) (hS : SymPowerRepWeights) (hR : TwistIsRepresentation) (hU : TwU) (hP : TwP) (hI : TwI) (hF : TwF) (hD : ProductWeights) : WeightsSymmetricTwistProduct :=
  fun h p _ M hM => ⟨fun k a b Y hY => ⟨hE h p M hM k Y hY, fun S h1 h2 => hS h p M hM k a b Y hY S h1 h2⟩,
    fun m r θ μ a hr hθ => ⟨hR h p M hM m r θ hr hθ, hU h p M hM m r θ hr hθ, hP h p M hM m r θ hr hθ μ a,
      hI h p M hM m r θ hr hθ, hF h p M hM m r θ hr hθ⟩, hD h p M hM⟩

end DeRhamReciprocity.N.InducedRepProperties
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N.InducedRepProperties
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace InducedLocalBlocks
variable {p N d : ℕ} [Fact p.Prime] {I : Type}

def fb (e : Fin N ≃ I × Fin d) : Fin N ≃ Σ _ : I, Fin d := e.trans (Equiv.sigmaEquivProd I (Fin d)).symm

def conjugateRep₂ (s : G) (Z : Rep d (Ol p)) : Rep d (Ol p) := fun g => Z (s⁻¹ * g * s)

theorem off_diag (L M : Fld) (σ : I → G) (hR : IsCosetRepresentativeSystem L M σ) (g : G) (s t : I)
    (hs : (σ s)⁻¹ * g * σ s ∈ Gal M) (ht : (σ s)⁻¹ * g * σ t ∈ Gal M) : s = t := by
  have h1 : (σ s)⁻¹ * σ t ∈ Gal M := by
    have := mul_mem (inv_mem hs) ht
    simpa [mul_assoc] using this
  obtain ⟨i, -, hu⟩ := hR.2 (σ t) (hR.1 t)
  exact (hu s h1).trans (hu t (by simp)).symm

theorem blk (L M : Fld) (σ : I → G) (e : Fin N ≃ I × Fin d) (Z : Rep d (Ol p)) (B : Rep N (Ol p))
    (hR : IsCosetRepresentativeSystem L M σ) (hB : IsInducedInBasis L M σ e Z B) (g : G) (hg : g ∈ Gal L) (hd : ∀ i, (σ i)⁻¹ * g * σ i ∈ Gal M) :
    (gen B g).val = RegularReciprocity.BlockDiagonalGeometric.bd (fb e) (fun i => (gen (conjugateRep₂ (σ i) Z) g).val) := by
  ext s t
  have hs := hB g hg s t
  obtain ⟨⟨a, b⟩, hes⟩ : ∃ x, e s = x := ⟨_, rfl⟩
  obtain ⟨⟨a', b'⟩, het⟩ : ∃ x, e t = x := ⟨_, rfl⟩
  rw [hes, het] at hs
  simp only [RegularReciprocity.BlockDiagonalGeometric.bd, Matrix.submatrix_apply, fb, Equiv.trans_apply, hes, het,
    Equiv.sigmaEquivProd_symm_apply, Matrix.blockDiagonal'_apply]
  by_cases h : a = a'
  · subst h
    rw [if_pos (hd a)] at hs
    simp [gen, conjugateRep₂, hs]
  · rw [dif_neg h]
    have hn : (σ a)⁻¹ * g * σ a' ∉ Gal M := fun h' => h (off_diag L M σ hR g a a' (hd a) h')
    rw [if_neg hn] at hs
    simp [gen, hs]

end InducedLocalBlocks
end DeRhamReciprocity.N.InducedRepProperties
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N.InducedRepProperties
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace InducedDeRham
variable {p N d : ℕ} [Fact p.Prime] {I : Type} [Fintype I]

theorem dec_conj (s g : G) (Q : Ideal Zb) (h : g ∈ Dec (s • Q)) : s⁻¹ * g * s ∈ Dec Q := by
  have h' : g • s • Q = s • Q := MulAction.mem_stabilizer_iff.1 h
  refine MulAction.mem_stabilizer_iff.2 ?_
  rw [mul_smul, mul_smul, h', inv_smul_smul]

theorem inv_smul_isMaximal_and_mem (P : Ideal Zb) (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) (s : G) :
    (s⁻¹ • P).IsMaximal ∧ (p : Zb) ∈ s⁻¹ • P := by
  obtain ⟨j, hj⟩ := LarsenPink.exists_ind (p := p) hP hp
  have := LarsenPink.Ind.comp hj s
  exact ⟨this.max, LarsenPink.Ind.mem this⟩

theorem diag (L M : Fld) (σ : I → G) (hR : IsCosetRepresentativeSystem L M σ)
    (hspl : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → loc L Q ≤ Gal M)
    (P : Ideal Zb) (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) (g : G) (hg : g ∈ loc L P) (i : I) :
    (σ i)⁻¹ * g * σ i ∈ Gal M := by
  obtain ⟨h1, h2⟩ := inv_smul_isMaximal_and_mem P hP hp (σ i)
  apply hspl _ h1 h2
  have hg1 := (Subgroup.mem_inf.1 hg).1
  have hg2 := (Subgroup.mem_inf.1 hg).2
  refine Subgroup.mem_inf.2 ⟨dec_conj (σ i) g _ (by rw [smul_inv_smul]; exact hg1), ?_⟩
  exact mul_mem (mul_mem (inv_mem (hR.1 i)) hg2) (hR.1 i)

theorem deRham_induced (L M : Fld) (σ : I → G) (e : Fin N ≃ I × Fin d) (Z : Rep d (Ol p)) (B : Rep N (Ol p))
    (hR : IsCosetRepresentativeSystem L M σ) (hB : IsInducedInBasis L M σ e Z B)
    (hspl : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → loc L Q ≤ Gal M) (ν : HodgeTateWeightFamily p)
    (hZ : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → _root_.PadicHodge.deRhamWithHodgeTateWeights d p M Q Z ν)
    (P : Ideal Zb) (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) (hfd : FiniteDimensional ℚ L) :
    _root_.PadicHodge.deRhamWithHodgeTateWeights N p L P B (inducedWeights σ ν) := by
  have hL := _root_.PadicHodge.local_admissibility_laws p
  have hmv : ∀ i, _root_.PadicHodge.deRhamWithHodgeTateWeights d p L P (InducedLocalBlocks.conjugateRep₂ (σ i) Z) (fun j => ν (j.comp (σ i : Qb →+* Qb))) := by
    intro i
    obtain ⟨h1, h2⟩ := inv_smul_isMaximal_and_mem P hP hp (σ i)
    have hPQ : σ i • (σ i)⁻¹ • P = P := smul_inv_smul _ _
    have hAt : LocalLiftingRing.At p L (σ i • (σ i)⁻¹ • P) := by rw [hPQ]; exact ⟨hfd, hP, hp⟩
    have hle : ∀ g ∈ loc L (σ i • (σ i)⁻¹ • P), (σ i)⁻¹ * g * σ i ∈ loc M ((σ i)⁻¹ • P) := by
      intro g hg
      exact Subgroup.mem_inf.2 ⟨dec_conj _ _ _ (Subgroup.mem_inf.1 hg).1, diag L M σ hR hspl P hP hp g (by rwa [hPQ] at hg) i⟩
    have := (_root_.PadicHodge.move hL hAt hle Z).2 ν (hZ _ h1 h2)
    rw [hPQ] at this
    exact this
  refine _root_.PadicHodge.dR_of_forall_deR_hasHT ⟨hfd, hP, hp⟩ fun j hj => ?_
  have o := LarsenPink.isOpen_localGaloisSubgroup hj L
  have hD : ∀ γ ∈ _root_.PadicHodge.localGaloisComap j L P, ((_root_.PadicHodge.localPullbackRep j B) γ).val =
      RegularReciprocity.BlockDiagonalGeometric.bd (InducedLocalBlocks.fb e) fun i => ((_root_.PadicHodge.localPullbackRep j (InducedLocalBlocks.conjugateRep₂ (σ i) Z)) γ).val := by
    intro γ hγ
    have hg : _root_.PadicHodge.res j γ ∈ loc L P := hγ
    exact InducedLocalBlocks.blk L M σ e Z B hR hB _ (Subgroup.mem_inf.1 hg).2 (fun i => diag L M σ hR hspl P hP hp _ hg i)
  have dD := (RegularReciprocity.BlockDiagonalGeometric.loc_bd o (InducedLocalBlocks.fb e) hD).2.2 fun i => ((hmv i).2 j hj).1
  have htl := hL.hodgeTateOfDeRham _ _ _ dD
  refine ⟨dD, ?_⟩
  exact RegularReciprocity.BlockDiagonalGeometric.ht_sum (InducedLocalBlocks.fb e) hD (fun i => ((hmv i).2 j hj).2)
    (fun i => ((hmv i).2 j hj).2.card (hL.hodgeTateOfDeRham _ _ _ ((hmv i).2 j hj).1)) (htl.2 1)

end InducedDeRham
end DeRhamReciprocity.N.InducedRepProperties
end
end
