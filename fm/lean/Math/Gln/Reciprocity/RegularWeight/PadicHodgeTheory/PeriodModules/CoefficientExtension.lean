import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.DualNumberPeriods
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.KernelsAndMinors
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.BasePoint
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.FirstBlockPeriods
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodRingInjectivity
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.DeRhamEigenbasis
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LocalStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.FirstOrderDeformations
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.ClosedAndOpen
section

open scoped TensorProduct
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace PeriodRingLinearExtension
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section basic
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem frobenius_coefficientMap (a : A) : BreuilKisin.fB (p := p) A (BreuilKisin.aB (p := p) A a) = BreuilKisin.aB (p := p) A a := by
  simp only [BreuilKisin.fB, BreuilKisin.aB, RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_coeff]; rfl

theorem galoisAction_coefficientMap₂ (g : Γ p) (a : A) : BreuilKisin.gB (p := p) A g (BreuilKisin.aB (p := p) A a) = BreuilKisin.aB (p := p) A a := by
  simp only [BreuilKisin.gB, BreuilKisin.aB, RingHom.comp_apply]
  exact W.σ_a g a

theorem frobenius_basePeriodInclusion (c : BmaxPlusWithCoefficients p ℤ_[p]) : BreuilKisin.fB (p := p) A (DualNumberPeriodSplitting.basePeriodInclusion A c) = DualNumberPeriodSplitting.basePeriodInclusion A (BreuilKisin.fB (p := p) ℤ_[p] c) :=
  (coeffMap_frobenius_comm _ c).symm

theorem galoisAction_basePeriodInclusion (g : Γ p) (c : BmaxPlusWithCoefficients p ℤ_[p]) : BreuilKisin.gB (p := p) A g (DualNumberPeriodSplitting.basePeriodInclusion A c) = DualNumberPeriodSplitting.basePeriodInclusion A (BreuilKisin.gB (p := p) ℤ_[p] g c) :=
  (coeffMap_galois_comm _ g c).symm

theorem jB_apply_aB (r : ℤ_[p]) : DualNumberPeriodSplitting.basePeriodInclusion A (BreuilKisin.aB (p := p) ℤ_[p] r) = BreuilKisin.aB (p := p) A (algebraMap ℤ_[p] A r) :=
  DualNumberPeriodSplitting.periodRingMap_coeff _ r

theorem zB_eq_jB_zB (c : ℤ_[p]) : W.zB p A c = DualNumberPeriodSplitting.basePeriodInclusion A (W.zB p ℤ_[p] c) := by
  simp only [W.zB, RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_ainf]; rfl

theorem map_basePeriodInclusion {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (x : A →ₐ[ℤ_[p]] A') (c : BmaxPlusWithCoefficients p ℤ_[p]) :
    (mx x).B (DualNumberPeriodSplitting.basePeriodInclusion A c) = DualNumberPeriodSplitting.basePeriodInclusion A' c := by
  rw [mx_B_mx_B_eq_comp, show x.comp (Algebra.ofId ℤ_[p] A) = Algebra.ofId ℤ_[p] A' from AlgHom.ext fun r => x.commutes r]
end basic

section coord
variable {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']
  (hA' : BreuilKisin.FF p A') {d : ℕ} (b : Module.Basis (Fin d) ℤ_[p] A')

def basisCombination (c : Fin d → BmaxPlusWithCoefficients p ℤ_[p]) : BmaxPlusWithCoefficients p A' := ∑ m, BreuilKisin.aB (p := p) A' (b m) * DualNumberPeriodSplitting.basePeriodInclusion A' (c m)

include hA' in
theorem basisCombination_bijective : Function.Bijective (basisCombination b) := ((BreuilKisin.fn p A' hA').2 _ b).B

def coord (u : BmaxPlusWithCoefficients p A') : Fin d → BmaxPlusWithCoefficients p ℤ_[p] := (Equiv.ofBijective _ (basisCombination_bijective hA' b)).symm u

theorem basisCombination_coord (u : BmaxPlusWithCoefficients p A') : basisCombination b (coord hA' b u) = u :=
  (Equiv.ofBijective _ (basisCombination_bijective hA' b)).apply_symm_apply u

theorem coord_basisCombination (c : Fin d → BmaxPlusWithCoefficients p ℤ_[p]) : coord hA' b (basisCombination b c) = c :=
  (Equiv.ofBijective _ (basisCombination_bijective hA' b)).symm_apply_apply c

theorem basisCombination_add (c c' : Fin d → BmaxPlusWithCoefficients p ℤ_[p]) : basisCombination b (c + c') = basisCombination b c + basisCombination b c' := by
  simp only [basisCombination, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

theorem jB_mul_sumB (c0 : BmaxPlusWithCoefficients p ℤ_[p]) (c : Fin d → BmaxPlusWithCoefficients p ℤ_[p]) :
    DualNumberPeriodSplitting.basePeriodInclusion A' c0 * basisCombination b c = basisCombination b (fun m => c0 * c m) := by
  simp only [basisCombination, Finset.mul_sum, map_mul]
  exact Finset.sum_congr rfl fun m _ => by ring

theorem fB_apply_sumB (c : Fin d → BmaxPlusWithCoefficients p ℤ_[p]) :
    BreuilKisin.fB (p := p) A' (basisCombination b c) = basisCombination b (fun m => BreuilKisin.fB (p := p) ℤ_[p] (c m)) := by
  simp only [basisCombination, map_sum, map_mul, frobenius_coefficientMap, frobenius_basePeriodInclusion]

theorem gB_apply_sumB (g : Γ p) (c : Fin d → BmaxPlusWithCoefficients p ℤ_[p]) :
    BreuilKisin.gB (p := p) A' g (basisCombination b c) = basisCombination b (fun m => BreuilKisin.gB (p := p) ℤ_[p] g (c m)) := by
  simp only [basisCombination, map_sum, map_mul, galoisAction_coefficientMap₂, galoisAction_basePeriodInclusion]

theorem aB_sumB (w : A') (c0 : BmaxPlusWithCoefficients p ℤ_[p]) :
    BreuilKisin.aB (p := p) A' w * DualNumberPeriodSplitting.basePeriodInclusion A' c0 = basisCombination b (fun m => BreuilKisin.aB (p := p) ℤ_[p] (b.repr w m) * c0) := by
  conv_lhs => rw [← b.sum_repr w]
  simp only [basisCombination, map_sum, Finset.sum_mul, map_mul, jB_apply_aB, Algebra.smul_def]
  exact Finset.sum_congr rfl fun m _ => by ring

def coordinatewiseExtension (l : A' →ₗ[ℤ_[p]] A) : BmaxPlusWithCoefficients p A' →+ BmaxPlusWithCoefficients p A where
  toFun u := ∑ m, BreuilKisin.aB (p := p) A (l (b m)) * DualNumberPeriodSplitting.basePeriodInclusion A (coord hA' b u m)
  map_zero' := by
    have h0 : basisCombination b (0 : Fin d → BmaxPlusWithCoefficients p ℤ_[p]) = 0 := by simp [basisCombination]
    have : coord hA' b 0 = 0 := by rw [← h0, coord_basisCombination]
    simp [this]
  map_add' u v := by
    have : coord hA' b (u + v) = coord hA' b u + coord hA' b v := by
      rw [← basisCombination_coord hA' b u, ← basisCombination_coord hA' b v, ← basisCombination_add, coord_basisCombination, coord_basisCombination, coord_basisCombination]
    show ∑ m, _ * _ = ∑ m, _ * _ + ∑ m, _ * _
    rw [this]
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

theorem coordinatewiseExtension_basisCombination (l : A' →ₗ[ℤ_[p]] A) (c : Fin d → BmaxPlusWithCoefficients p ℤ_[p]) :
    coordinatewiseExtension hA' b l (basisCombination b c) = ∑ m, BreuilKisin.aB (p := p) A (l (b m)) * DualNumberPeriodSplitting.basePeriodInclusion A (c m) := by
  simp only [coordinatewiseExtension, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coord_basisCombination]

theorem coordinatewiseExtension_period_mul (l : A' →ₗ[ℤ_[p]] A) (c0 : BmaxPlusWithCoefficients p ℤ_[p]) (u : BmaxPlusWithCoefficients p A') :
    coordinatewiseExtension hA' b l (DualNumberPeriodSplitting.basePeriodInclusion A' c0 * u) = DualNumberPeriodSplitting.basePeriodInclusion A c0 * coordinatewiseExtension hA' b l u := by
  rw [← basisCombination_coord hA' b u, jB_mul_sumB, coordinatewiseExtension_basisCombination, coordinatewiseExtension_basisCombination, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [map_mul]; ring

theorem coordinatewiseExtension_frobenius (l : A' →ₗ[ℤ_[p]] A) (u : BmaxPlusWithCoefficients p A') :
    coordinatewiseExtension hA' b l (BreuilKisin.fB (p := p) A' u) = BreuilKisin.fB (p := p) A (coordinatewiseExtension hA' b l u) := by
  rw [← basisCombination_coord hA' b u, fB_apply_sumB, coordinatewiseExtension_basisCombination, coordinatewiseExtension_basisCombination, map_sum]
  simp only [map_mul, frobenius_coefficientMap, frobenius_basePeriodInclusion]

theorem coordinatewiseExtension_galois (l : A' →ₗ[ℤ_[p]] A) (g : Γ p) (u : BmaxPlusWithCoefficients p A') :
    coordinatewiseExtension hA' b l (BreuilKisin.gB (p := p) A' g u) = BreuilKisin.gB (p := p) A g (coordinatewiseExtension hA' b l u) := by
  rw [← basisCombination_coord hA' b u, gB_apply_sumB, coordinatewiseExtension_basisCombination, coordinatewiseExtension_basisCombination, map_sum]
  simp only [map_mul, galoisAction_coefficientMap₂, galoisAction_basePeriodInclusion]

theorem coordinatewiseExtension_coefficient (l : A' →ₗ[ℤ_[p]] A) (w : A') (c0 : BmaxPlusWithCoefficients p ℤ_[p]) :
    coordinatewiseExtension hA' b l (BreuilKisin.aB (p := p) A' w * DualNumberPeriodSplitting.basePeriodInclusion A' c0) = BreuilKisin.aB (p := p) A (l w) * DualNumberPeriodSplitting.basePeriodInclusion A c0 := by
  rw [aB_sumB, coordinatewiseExtension_basisCombination]
  conv_rhs => rw [← b.sum_repr w, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, Algebra.smul_def, map_mul, map_mul, ← jB_apply_aB]
  ring

theorem coordinatewiseExtension_scalar_mul (ι : A →ₐ[ℤ_[p]] A') (l : A' →ₗ[ℤ_[p]] A) (hl : ∀ a w, l (ι a * w) = a * l w) (a : A)
    (u : BmaxPlusWithCoefficients p A') : coordinatewiseExtension hA' b l (BreuilKisin.aB (p := p) A' (ι a) * u) = BreuilKisin.aB (p := p) A a * coordinatewiseExtension hA' b l u := by
  rw [← basisCombination_coord hA' b u, coordinatewiseExtension_basisCombination]
  simp only [basisCombination, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← mul_assoc, ← map_mul, coordinatewiseExtension_coefficient, hl, map_mul, mul_assoc]

theorem p_pow_mul_eq_sum_coordinatewiseExtension (ι : A →ₐ[ℤ_[p]] A') {D K : ℕ} (l : Fin D → A' →ₗ[ℤ_[p]] A) (F : Fin D → A')
    (hr : ∀ w, ∑ j, ι (l j w) * F j = (p : A') ^ K * w) (u : BmaxPlusWithCoefficients p A') :
    (p : BmaxPlusWithCoefficients p A') ^ K * u = ∑ j, BreuilKisin.aB (p := p) A' (F j) * (mx ι).B (coordinatewiseExtension hA' b (l j) u) := by
  rw [← basisCombination_coord hA' b u]
  simp only [coordinatewiseExtension_basisCombination, map_sum, map_mul, DualNumberPeriodSplitting.periodRingMap_coeff, map_basePeriodInclusion, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [basisCombination, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e := congrArg (BreuilKisin.aB (p := p) A') (hr (b m))
  simp only [map_sum, map_mul, map_pow, map_natCast] at e
  rw [← mul_assoc, ← e, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem eq_zero_of_coordinatewiseExtension_eq_zero (ι : A →ₐ[ℤ_[p]] A') {D K : ℕ} (l : Fin D → A' →ₗ[ℤ_[p]] A) (F : Fin D → A')
    (hr : ∀ w, ∑ j, ι (l j w) * F j = (p : A') ^ K * w) (u : BmaxPlusWithCoefficients p A') (h : ∀ j, coordinatewiseExtension hA' b (l j) u = 0) :
    u = 0 := by
  have := p_pow_mul_eq_sum_coordinatewiseExtension hA' b ι l F hr u
  simp only [h, map_zero, mul_zero, Finset.sum_const_zero] at this
  exact ((isUnit_p_bmaxPlus (p := p) (A := A')).pow K).mul_right_eq_zero.1 this
end coord

end
end PeriodRingLinearExtension
end PeriodModule
end
section

open PadicHodge PadicHodge.W

namespace PeriodModule
namespace CoefficientRingSplitting
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_prime_lt_one₁₂ : ‖(p : Qp p)‖ < 1 := by rw [npQ]; exact norm_p_lt

theorem exists_norm_p_pow_mul_le_one (x : Qp p) : ∃ n : ℕ, ‖(p : Qp p) ^ n * x‖ ≤ 1 := by
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
    (norm_prime_lt_one₁₂ (p := p))).const_mul ‖x‖).eventually (ge_mem_nhds (by simp : _ < (1 : ℝ))) |>.exists
  exact ⟨n, by rw [norm_mul, norm_pow, mul_comm]; exact hn⟩

theorem norm_p_pow_mul_le_one_of_le (x : Qp p) {n k : ℕ} (h : ‖(p : Qp p) ^ n * x‖ ≤ 1) (hk : n ≤ k) :
    ‖(p : Qp p) ^ k * x‖ ≤ 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, mul_comm ((p : Qp p) ^ n), mul_assoc, norm_mul, norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (norm_prime_lt_one₁₂ (p := p)).le) (norm_nonneg _) h

theorem exists_forall_norm_p_pow_mul_le_one {ι : Type} [Fintype ι] (x : ι → Qp p) : ∃ N : ℕ, ∀ i, ‖(p : Qp p) ^ N * x i‖ ≤ 1 := by
  choose n hn using fun i => exists_norm_p_pow_mul_le_one (x i)
  exact ⟨Finset.univ.sup n, fun i => norm_p_pow_mul_le_one_of_le _ (hn i) (Finset.le_sup (Finset.mem_univ i))⟩

section split
variable {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E'] (h : E ≤ E')

def cfE (w : OE E') : E' := ⟨w, w.2.1⟩

theorem cfE_sum (w : OE E') : cfE w = ∑ m, algebraMap ℤ_[p] ℚ_[p] ((DualNumberPeriodSplitting.bO E').repr w m) • cfE (DualNumberPeriodSplitting.bO E' m) := by
  apply Subtype.ext
  conv_lhs => rw [cfE, ← (DualNumberPeriodSplitting.bO E').sum_repr w]
  simp only [cfE, Algebra.smul_def, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
    IntermediateField.coe_mul, IntermediateField.coe_algebraMap_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]

theorem split_ex : ∃ (D K : ℕ) (l : Fin D → OE E' →ₗ[ℤ_[p]] OE E) (F : Fin D → OE E'),
    (∀ j a w, l j (inc h a * w) = a * l j w) ∧ ∀ w, ∑ j, inc h (l j w) * F j = (p : OE E') ^ K * w := by
  let _ := TowerBasisCoordinates.algE h
  have := TowerBasisCoordinates.isScalarTower_padic_fieldExtension h
  have : FiniteDimensional E E' := Module.Finite.of_restrictScalars_finite ℚ_[p] E E'
  have : Module.Free E E' := Module.Free.of_divisionRing E E'
  let G := Module.finBasis E E'
  let b' := DualNumberPeriodSplitting.bO E'
  let γ : Fin (Module.finrank E E') → OE E' → Qp p := fun j w => ((G.repr (cfE w) j : E) : Qp p)
  have hγ : ∀ j w, γ j w = ∑ m, algebraMap ℤ_[p] (Qp p) (b'.repr w m) * γ j (b' m) := by
    intro j w
    simp only [γ]
    rw [cfE_sum w, map_sum]
    simp only [← algebraMap_smul (↥E) (algebraMap ℤ_[p] ℚ_[p] _), map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul, AddSubmonoidClass.coe_finsetSum, IntermediateField.coe_mul,
      IntermediateField.coe_algebraMap_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]
  have hγa : ∀ j (a : OE E) w, γ j (inc h a * w) = a * γ j w := by
    intro j a w
    have e : cfE (inc h a * w) = algebraMap E E' ⟨a, a.2.1⟩ * cfE w := Subtype.ext rfl
    simp only [γ]
    rw [e, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, IntermediateField.coe_mul]
  have hγadd : ∀ j w w', γ j (w + w') = γ j w + γ j w' := by
    intro j w w'
    have e : cfE (w + w') = cfE w + cfE w' := Subtype.ext rfl
    simp only [γ, e, map_add, Finsupp.add_apply, IntermediateField.coe_add]
  have hγsumB : ∀ j (r : ℤ_[p]) w, γ j (r • w) = algebraMap ℤ_[p] (Qp p) r * γ j w := by
    intro j r w
    have e : cfE (r • w) = algebraMap ℤ_[p] ℚ_[p] r • cfE w := Subtype.ext (by
      simp [cfE, Algebra.smul_def, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)])
    simp only [γ, e, ← algebraMap_smul (↥E) (algebraMap ℤ_[p] ℚ_[p] r), map_smul, Finsupp.smul_apply, smul_eq_mul,
      IntermediateField.coe_mul, IntermediateField.coe_algebraMap_apply]
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]
  have hrec : ∀ w : OE E', ∑ j, γ j w * ((G j : E') : Qp p) = w := by
    intro w
    have := congrArg (fun x : E' => (x : Qp p)) (G.sum_repr (cfE w))
    have e : ∀ y : E, (((algebraMap E E') y : E') : Qp p) = (y : Qp p) := fun _ => rfl
    simpa [Algebra.smul_def, cfE, γ, e] using this
  obtain ⟨N, hN⟩ := exists_forall_norm_p_pow_mul_le_one (fun jm : Fin (Module.finrank E E') × Fin (Module.finrank ℤ_[p] (OE E')) =>
    γ jm.1 (b' jm.2))
  obtain ⟨M, hM⟩ := exists_forall_norm_p_pow_mul_le_one (fun j => ((G j : E') : Qp p))
  have hmem : ∀ j w, (p : Qp p) ^ N * γ j w ∈ OE E := by
    intro j w
    rw [hγ, Finset.mul_sum]
    refine Subalgebra.sum_mem _ fun m _ => ?_
    rw [mul_left_comm]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      ⟨mul_mem (pow_mem (natCast_mem E p) N) (G.repr _ j).2, hN (j, m)⟩
  refine ⟨Module.finrank E E', N + M, fun j =>
    { toFun := fun w => ⟨_, hmem j w⟩
      map_add' := fun w w' => Subtype.ext (by
        change (p : Qp p) ^ N * γ j (w + w') = (p : Qp p) ^ N * γ j w + (p : Qp p) ^ N * γ j w'
        rw [hγadd, mul_add])
      map_smul' := fun r w => Subtype.ext (by
        change (p : Qp p) ^ N * γ j (r • w) = ((r • (⟨_, hmem j w⟩ : OE E) : OE E) : Qp p)
        rw [hγsumB, SetLike.val_smul, Algebra.smul_def]
        change _ = _ * ((p : Qp p) ^ N * γ j w)
        ring) },
    fun j => ⟨(p : Qp p) ^ M * ((G j : E') : Qp p), mul_mem (pow_mem (natCast_mem E' p) M) (G j).2, hM j⟩,
    fun j a w => Subtype.ext ?_, fun w => Subtype.ext ?_⟩
  · change (p : Qp p) ^ N * γ j (inc h a * w) = (a : Qp p) * ((p : Qp p) ^ N * γ j w)
    rw [hγa]; ring
  · rw [AddSubmonoidClass.coe_finsetSum]
    change ∑ j, (p : Qp p) ^ N * γ j w * ((p : Qp p) ^ M * ((G j : E') : Qp p)) = (p : Qp p) ^ (N + M) * w
    rw [pow_add, ← hrec w, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
end split

end
end CoefficientRingSplitting
end PeriodModule
end
section

open scoped Matrix
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace PeriodVanishingAscent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem aB_unit {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (a : OE E) (ha : a ≠ 0) : IsUnit (BreuilKisin.aB (p := p) (OE E) a) := by
  have ha' : (a : Qp p) ≠ 0 := fun e => ha (Subtype.ext e)
  obtain ⟨n, hn⟩ := CoefficientRingSplitting.exists_norm_p_pow_mul_le_one ((a : Qp p)⁻¹)
  let b : OE E := ⟨(p : Qp p) ^ n * (a : Qp p)⁻¹, mul_mem (pow_mem (natCast_mem E p) n) (inv_mem a.2.1), hn⟩
  have e : a * b = (p : OE E) ^ n := Subtype.ext (by
    change (a : Qp p) * ((p : Qp p) ^ n * (a : Qp p)⁻¹) = ((p : OE E) : Qp p) ^ n
    rw [mul_left_comm, mul_inv_cancel₀ ha', mul_one]; rfl)
  have hu : IsUnit (BreuilKisin.aB (p := p) (OE E) a * BreuilKisin.aB (p := p) (OE E) b) := by
    rw [← map_mul, e, map_pow, map_natCast]
    exact (isUnit_p_bmaxPlus (p := p) (A := OE E)).pow n
  exact isUnit_of_mul_isUnit_left hu

section tr
variable {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E'] (hE : E ≤ E')
  (l : OE E' →ₗ[ℤ_[p]] OE E) (hl : ∀ a w, l (inc hE a * w) = a * l w)

abbrev cLam : BmaxPlusWithCoefficients p (OE E') →+ BmaxPlusWithCoefficients p (OE E) := PeriodRingLinearExtension.coordinatewiseExtension (DualNumberPeriodSplitting.ff_ringOfIntegers (E := E')) (DualNumberPeriodSplitting.bO E') l

theorem cLam_p (g : ℕ) (u : BmaxPlusWithCoefficients p (OE E')) : cLam l ((p : BmaxPlusWithCoefficients p (OE E')) ^ g * u) = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * cLam l u := by
  have := PeriodRingLinearExtension.coordinatewiseExtension_period_mul DualNumberPeriodSplitting.ff_ringOfIntegers (DualNumberPeriodSplitting.bO E') l ((p : BmaxPlusWithCoefficients p ℤ_[p]) ^ g) u
  simpa only [map_pow, map_natCast] using this

theorem cLam_padicInt_mul (c : ℤ_[p]) (u : BmaxPlusWithCoefficients p (OE E')) :
    cLam l (W.zB p (OE E') c * u) = W.zB p (OE E) c * cLam l u := by
  rw [PeriodRingLinearExtension.zB_eq_jB_zB (A := OE E') c, PeriodRingLinearExtension.zB_eq_jB_zB (A := OE E) c]
  exact PeriodRingLinearExtension.coordinatewiseExtension_period_mul DualNumberPeriodSplitting.ff_ringOfIntegers (DualNumberPeriodSplitting.bO E') l _ u

include hl in
theorem gal_tr {ι : Type} [Fintype ι] {H : Subgroup (Γ p)} {V : Γ p → Matrix ι ι (OE E)}
    {V' : Γ p → Matrix ι ι (OE E')} (hV : ∀ h ∈ H, V' h = (V h).map (inc hE)) {g : ℕ} {z : ι → BmaxPlusWithCoefficients p (OE E')}
    (hz : ∀ h ∈ H, (V' h).map (BreuilKisin.aB (OE E')) *ᵥ (fun i => BreuilKisin.gB (OE E') h (z i)) = (W.zB p (OE E') (chi h) ^ g) • z) :
    ∀ h ∈ H, (V h).map (BreuilKisin.aB (OE E)) *ᵥ (fun i => BreuilKisin.gB (OE E) h (cLam l (z i))) =
      (W.zB p (OE E) (chi h) ^ g) • fun i => cLam l (z i) := by
  intro γ hγ
  funext i
  have := congrArg (cLam l) (congrFun (hz γ hγ) i)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, map_sum, hV γ hγ] at this ⊢
  rw [← map_pow, cLam_padicInt_mul] at this
  rw [← map_pow, ← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PeriodRingLinearExtension.coordinatewiseExtension_scalar_mul DualNumberPeriodSplitting.ff_ringOfIntegers (DualNumberPeriodSplitting.bO E') (inc hE) l hl, PeriodRingLinearExtension.coordinatewiseExtension_galois]

theorem phi_tr {ι : Type} {g : ℕ} {z : ι → BmaxPlusWithCoefficients p (OE E')} (hz : ∀ i, BreuilKisin.fB (OE E') (z i) = (p : BmaxPlusWithCoefficients p (OE E')) ^ g * z i) :
    ∀ i, BreuilKisin.fB (OE E) (cLam l (z i)) = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * cLam l (z i) := fun i => by
  rw [← PeriodRingLinearExtension.coordinatewiseExtension_frobenius, hz i, cLam_p]

include hl in
theorem per_tr {ι : Type} [Fintype ι] {H : Subgroup (Γ p)} {V : Γ p → Matrix ι ι (OE E)}
    {V' : Γ p → Matrix ι ι (OE E')} (hV : ∀ h ∈ H, V' h = (V h).map (inc hE)) {g : ℕ} {z : ι → BmaxPlusWithCoefficients p (OE E')}
    [FiniteDimensional ℚ_[p] E] (hz : Per H V' (AlgHom.id ℤ_[p] (OE E')) g 0 z) :
    Per H V (AlgHom.id ℤ_[p] (OE E)) g 0 (fun i => cLam l (z i)) :=
  ⟨phi_tr l hz.1, gal_tr hE l hl hV hz.2.1, fun σ i => by simp⟩

include hl in
theorem isFrobeniusJordanBlock_descend {ι : Type} [Fintype ι] [DecidableEq ι] {H : Subgroup (Γ p)} {V : Γ p → Matrix ι ι (OE E)}
    {V' : Γ p → Matrix ι ι (OE E')} (hV : ∀ h ∈ H, V' h = (V h).map (inc hE)) {g : ℕ} {x y : ι → BmaxPlusWithCoefficients p (OE E')}
    (hx : ∀ i, BreuilKisin.fB (OE E') (x i) = (p : BmaxPlusWithCoefficients p (OE E')) ^ g * x i)
    (hy : ∀ i, BreuilKisin.fB (OE E') (y i) = (p : BmaxPlusWithCoefficients p (OE E')) ^ g * (y i + x i))
    (hgx : ∀ h ∈ H, (V' h).map (BreuilKisin.aB (OE E')) *ᵥ (fun i => BreuilKisin.gB (OE E') h (x i)) = (W.zB p (OE E') (chi h) ^ g) • x)
    (hgy : ∀ h ∈ H, (V' h).map (BreuilKisin.aB (OE E')) *ᵥ (fun i => BreuilKisin.gB (OE E') h (y i)) = (W.zB p (OE E') (chi h) ^ g) • y)
    (h0 : (fun i => cLam l (x i)) ≠ 0) : IsFrobeniusJordanBlock H V g :=
  ⟨_, _, h0, phi_tr l hx, fun i => by rw [← PeriodRingLinearExtension.coordinatewiseExtension_frobenius, hy i, cLam_p, map_add], gal_tr hE l hl hV hgx,
    gal_tr hE l hl hV hgy⟩

end tr

section ex
variable {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E'] (hE : E ≤ E')

theorem ex_nz {ι : Type} (z : ι → BmaxPlusWithCoefficients p (OE E')) (hz : z ≠ 0) : ∃ l : OE E' →ₗ[ℤ_[p]] OE E,
    (∀ a w, l (inc hE a * w) = a * l w) ∧ (fun i => cLam l (z i)) ≠ 0 := by
  obtain ⟨D, K, l, F, hl, hr⟩ := CoefficientRingSplitting.split_ex hE
  by_contra hc
  simp only [not_exists, not_and, not_not] at hc
  refine hz (funext fun i => PeriodRingLinearExtension.eq_zero_of_coordinatewiseExtension_eq_zero DualNumberPeriodSplitting.ff_ringOfIntegers (DualNumberPeriodSplitting.bO E') (inc hE) l F hr (z i) fun j => ?_)
  exact congrFun (hc (l j) (hl j)) i

theorem not_hasPeriod_extend_coefficients {ι : Type} [Fintype ι] {H : Subgroup (Γ p)} {V : Γ p → Matrix ι ι (OE E)}
    {V' : Γ p → Matrix ι ι (OE E')} (hV : ∀ h ∈ H, V' h = (V h).map (inc hE)) {g : ℕ}
    (hno : ¬ HasPer H V (AlgHom.id ℤ_[p] (OE E)) g 0) : ¬ HasPer H V' (AlgHom.id ℤ_[p] (OE E')) g 0 := by
  rintro ⟨z, hz, hz0⟩
  obtain ⟨l, hl, h0⟩ := ex_nz hE z hz0
  exact hno ⟨_, per_tr hE l hl hV hz, h0⟩

theorem not_isFrobeniusJordanBlock_extend_coefficients {ι : Type} [Fintype ι] [DecidableEq ι] {H : Subgroup (Γ p)} {V : Γ p → Matrix ι ι (OE E)}
    {V' : Γ p → Matrix ι ι (OE E')} (hV : ∀ h ∈ H, V' h = (V h).map (inc hE)) {g : ℕ}
    (hno : ¬ IsFrobeniusJordanBlock H V g) : ¬ IsFrobeniusJordanBlock H V' g := by
  rintro ⟨x, y, hx0, hx, hy, hgx, hgy⟩
  obtain ⟨l, hl, h0⟩ := ex_nz hE x hx0
  exact hno (isFrobeniusJordanBlock_descend hE l hl hV hx hy hgx hgy h0)

end ex

end
end PeriodVanishingAscent
end PeriodModule
end
section

open scoped Matrix
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace PeriodLineAscent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section line
variable {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E'] (hE : E ≤ E')
  {ι : Type} [Fintype ι] {H : Subgroup (Γ p)} {V : Γ p → Matrix ι ι (OE E)} {V' : Γ p → Matrix ι ι (OE E')}
  (hV : ∀ h ∈ H, V' h = (V h).map (inc hE)) {g : ℕ} {x : ι → BmaxPlusWithCoefficients p (OE E)}
  (hx : Per H V (AlgHom.id ℤ_[p] (OE E)) g 0 x) (hx0 : x ≠ 0)
  (hline : ∀ y y', Per H V (AlgHom.id ℤ_[p] (OE E)) g 0 y → Per H V (AlgHom.id ℤ_[p] (OE E)) g 0 y' →
    ∃ a b : OE E, (a ≠ 0 ∨ b ≠ 0) ∧ (fun l => BreuilKisin.aB _ a * y l) = fun l => BreuilKisin.aB _ b * y' l)

theorem p_ne (F : PadicCoeffField p) : (p : OE F) ≠ 0 := fun e => by
  have := congrArg Subtype.val e
  simp only [ZeroMemClass.coe_zero] at this
  exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast this)

include hV hx hx0 hline in
theorem rep (z : ι → BmaxPlusWithCoefficients p (OE E')) (hz : Per H V' (AlgHom.id ℤ_[p] (OE E')) g 0 z) :
    ∃ A C : OE E', A ≠ 0 ∧ ∀ i, BreuilKisin.aB _ A * z i = BreuilKisin.aB _ C * baseChangePeriodVector (inc hE) x i := by
  obtain ⟨D, K, l, F, hl, hr⟩ := CoefficientRingSplitting.split_ex hE
  have hj : ∀ j, ∃ a b : OE E, a ≠ 0 ∧ ∀ i, BreuilKisin.aB _ a * PeriodVanishingAscent.cLam (l j) (z i) = BreuilKisin.aB _ b * x i := by
    intro j
    obtain ⟨a, b, hab, he⟩ := hline _ x (PeriodVanishingAscent.per_tr hE (l j) (hl j) hV hz) hx
    refine ⟨a, b, fun ha => ?_, fun i => congrFun he i⟩
    subst ha
    have hb : b ≠ 0 := hab.resolve_left (not_not.2 rfl)
    apply hx0
    funext i
    have := congrFun he i
    simp only [map_zero, zero_mul] at this
    exact (PeriodVanishingAscent.aB_unit b hb).mul_right_eq_zero.1 this.symm
  choose a c ha hac using hj
  refine ⟨inc hE (∏ j, a j) * (p : OE E') ^ K,
    ∑ j, F j * inc hE (c j * ∏ k ∈ Finset.univ.erase j, a k), ?_, fun i => ?_⟩
  · exact mul_ne_zero ((map_ne_zero_iff _ (CoefficientInclusion.inc_inj hE)).2 (Finset.prod_ne_zero_iff.2 fun j _ => ha j))
      (pow_ne_zero _ (p_ne E'))
  · have hrec := PeriodRingLinearExtension.p_pow_mul_eq_sum_coordinatewiseExtension DualNumberPeriodSplitting.ff_ringOfIntegers (DualNumberPeriodSplitting.bO E') (inc hE) l F hr (z i)
    rw [map_mul, map_pow, map_natCast, mul_assoc, hrec, Finset.mul_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : ∏ k, a k = a j * ∏ k ∈ Finset.univ.erase j, a k :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    have e2 := hac j i
    have e3 : BreuilKisin.aB (p := p) (OE E) (∏ k, a k) * PeriodVanishingAscent.cLam (l j) (z i) =
        BreuilKisin.aB (OE E) (c j * ∏ k ∈ Finset.univ.erase j, a k) * x i := by
      rw [e1, map_mul, mul_comm (BreuilKisin.aB (OE E) (a j)), mul_assoc, e2, map_mul]; ring
    have e4 := congrArg (mx (inc hE)).B e3
    simp only [map_mul, DualNumberPeriodSplitting.periodRingMap_coeff] at e4
    simp only [baseChangePeriodVector, map_mul]
    linear_combination (BreuilKisin.aB (p := p) (OE E') (F j)) * e4
include hV hx hx0 hline in
theorem line_asc (z z' : ι → BmaxPlusWithCoefficients p (OE E')) (hz : Per H V' (AlgHom.id ℤ_[p] (OE E')) g 0 z)
    (hz' : Per H V' (AlgHom.id ℤ_[p] (OE E')) g 0 z') :
    ∃ a b : OE E', (a ≠ 0 ∨ b ≠ 0) ∧ (fun i => BreuilKisin.aB _ a * z i) = fun i => BreuilKisin.aB _ b * z' i := by
  obtain ⟨A, C, hA, hAC⟩ := rep hE hV hx hx0 hline z hz
  obtain ⟨A', C', hA', hAC'⟩ := rep hE hV hx hx0 hline z' hz'
  by_cases h0 : C' * A ≠ 0 ∨ C * A' ≠ 0
  · refine ⟨C' * A, C * A', h0, funext fun i => ?_⟩
    rw [map_mul, map_mul, mul_assoc, mul_assoc, hAC i, hAC' i]
    ring
  · simp only [ne_eq, not_or, not_not] at h0
    have hC : C = 0 := (mul_eq_zero.1 h0.2).resolve_right hA'
    have hz0 : z = 0 := funext fun i => by
      have := hAC i
      rw [hC, map_zero, zero_mul] at this
      exact (PeriodVanishingAscent.aB_unit A hA).mul_right_eq_zero.1 this
    exact ⟨1, 0, Or.inl one_ne_zero, funext fun i => by simp [hz0]⟩
end line

end
end PeriodLineAscent
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace ExactOrderAscent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem iota_mul {A : Type} [CommRing A] [Algebra ℤ_[p] A] (a b : BmaxPlusWithCoefficients p A) :
    iota p A (a * b) = iota p A a * iota p A b := by
  unfold iota
  split_ifs with h
  · simp [map_mul]
  · simp

theorem exists_mul_eq_p_pow_of_ne_zero {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (a : OE E) (ha : a ≠ 0) :
    ∃ (c : OE E) (n : ℕ), a * c = (p : OE E) ^ n := by
  have ha' : (a : Qp p) ≠ 0 := fun e => ha (Subtype.ext e)
  obtain ⟨n, hn⟩ := CoefficientRingSplitting.exists_norm_p_pow_mul_le_one ((a : Qp p)⁻¹)
  refine ⟨⟨(p : Qp p) ^ n * (a : Qp p)⁻¹, mul_mem (pow_mem (natCast_mem E p) n) (inv_mem a.2.1), hn⟩, n,
    Subtype.ext ?_⟩
  change (a : Qp p) * ((p : Qp p) ^ n * (a : Qp p)⁻¹) = ((p : OE E) : Qp p) ^ n
  rw [mul_left_comm, mul_inv_cancel₀ ha', mul_one]; rfl

theorem coef_integerRing (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : Coef p (OE E) := (BreuilKisin.fn p _ DualNumberPeriodSplitting.ff_ringOfIntegers).1

theorem ord_desc {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E'] (hE : E ≤ E')
    (σ' : Sg E') (K : ℕ) (y : BmaxPlusWithCoefficients p (OE E))
    (h : xiD p (OE E') ^ K ∣ eS E' σ' * iota p (OE E') ((mx (inc hE)).B y)) :
    xiD p (OE E) ^ K ∣ eS E (BaseCoefficientField.rs hE σ') * iota p (OE E) y := by
  have e : iota p (OE E') ((mx (inc hE)).B y) = xD (inc hE) (iota p (OE E) y) :=
    (PadicHodge.nat (p := p)).iota_x _ _ (inc hE) (coef_integerRing E) (coef_integerRing E') y
  rw [e] at h
  have h2 := PeriodDivisibilityCriterion.pow_dvd_projection_of_dvd_idempotent_mul σ' K _ h
  rw [G.deRhamProj_coeffInclusion] at h2
  exact EmbeddingwiseDivisibility.xiD_pow_dvd_eS_mul_of_dvd _ K _ h2

section ex
variable {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E'] (hE : E ≤ E')

theorem period_order_zero {ι : Type} [Fintype ι] {F : PadicCoeffField p} [FiniteDimensional ℚ_[p] F] {H : Subgroup (Γ p)}
    {V : Γ p → Matrix ι ι (OE F)} {g : ℕ} {k : Sg F → ℕ} {w : ι → BmaxPlusWithCoefficients p (OE F)}
    (hw : Per H V (AlgHom.id ℤ_[p] (OE F)) g k w) : Per H V (AlgHom.id ℤ_[p] (OE F)) g 0 w :=
  ⟨hw.1, hw.2.1, fun σ i => by simp⟩

theorem per_up {ι : Type} [Fintype ι] {H : Subgroup (Γ p)} {V : Γ p → Matrix ι ι (OE E)}
    {V' : Γ p → Matrix ι ι (OE E')} (hV : ∀ h ∈ H, V' h = (V h).map (inc hE)) {g : ℕ} {k : Sg E → ℕ}
    {x : ι → BmaxPlusWithCoefficients p (OE E)} (hx : Per H V (AlgHom.id ℤ_[p] (OE E)) g k x) :
    Per H V' (AlgHom.id ℤ_[p] (OE E')) g (fun τ => k (BaseCoefficientField.rs hE τ)) (baseChangePeriodVector (inc hE) x) := by
  have h1 := WedgePeriodBaseChange.per_map (coef_integerRing E) (coef_integerRing E') (inc hE) (fun h hh => (hV h hh).symm) hx
  rw [AlgHom.comp_id] at h1
  exact BaseCoefficientField.per_fine hE k _ (fun _ => rfl) h1

theorem exact_asc {ι : Type} [Fintype ι] {H : Subgroup (Γ p)} {V : Γ p → Matrix ι ι (OE E)}
    {V' : Γ p → Matrix ι ι (OE E')} (hV : ∀ h ∈ H, V' h = (V h).map (inc hE)) {g : ℕ} {k : Sg E → ℕ}
    {x : ι → BmaxPlusWithCoefficients p (OE E)} (hx : Per H V (AlgHom.id ℤ_[p] (OE E)) g k x) (hx0 : x ≠ 0)
    (hline : ∀ z z', Per H V' (AlgHom.id ℤ_[p] (OE E')) g 0 z → Per H V' (AlgHom.id ℤ_[p] (OE E')) g 0 z' →
      ∃ a b : OE E', (a ≠ 0 ∨ b ≠ 0) ∧ (fun i => BreuilKisin.aB _ a * z i) = fun i => BreuilKisin.aB _ b * z' i)
    (σ' : Sg E') (hno : ¬ HasPer H V (AlgHom.id ℤ_[p] (OE E)) g
      (Function.update k (BaseCoefficientField.rs hE σ') (k (BaseCoefficientField.rs hE σ') + 1))) :
    ¬ HasPer H V' (AlgHom.id ℤ_[p] (OE E')) g
      (Function.update (fun τ => k (BaseCoefficientField.rs hE τ)) σ' (k (BaseCoefficientField.rs hE σ') + 1)) := by
  rintro ⟨z, hz, hz0⟩
  obtain ⟨a, b, hab, he⟩ := hline z _ (period_order_zero hz) (period_order_zero (per_up hE hV hx))
  have hb : b ≠ 0 := by
    rintro rfl
    have ha := hab.resolve_right (not_not.2 rfl)
    apply hz0
    funext i
    have := congrFun he i
    simp only [map_zero, zero_mul] at this
    exact (PeriodVanishingAscent.aB_unit a ha).mul_right_eq_zero.1 this
  obtain ⟨c, n, hc⟩ := exists_mul_eq_p_pow_of_ne_zero b hb
  apply hno
  refine ⟨x, ⟨hx.1, hx.2.1, fun τ i => ?_⟩, hx0⟩
  by_cases hτ : τ = BaseCoefficientField.rs hE σ'
  · subst hτ
    rw [Function.update_self, xD_id_apply]
    have h1 := hz.2.2 σ' i
    rw [Function.update_self, xD_id_apply] at h1
    have e1 : BreuilKisin.aB _ (c * a) * z i = (p : BmaxPlusWithCoefficients p (OE E')) ^ n * baseChangePeriodVector (inc hE) x i := by
      have : BreuilKisin.aB _ a * z i = BreuilKisin.aB _ b * baseChangePeriodVector (inc hE) x i := congrFun he i
      rw [map_mul, mul_assoc, this, ← mul_assoc, ← map_mul, mul_comm c b, hc, map_pow, map_natCast]
    have h2 : xiD p (OE E') ^ (k (BaseCoefficientField.rs hE σ') + 1) ∣
        eS E' σ' * iota p (OE E') ((p : BmaxPlusWithCoefficients p (OE E')) ^ n * baseChangePeriodVector (inc hE) x i) := by
      rw [← e1, iota_mul, mul_left_comm]
      exact Dvd.dvd.mul_left h1 _
    rw [PeriodModuleCoordinates.iota_pow, mul_left_comm, ((PadicHodge.isUnit_p_bdRPlusWithCoefficients (p := p) (A := OE E')).pow n).dvd_mul_left] at h2
    exact ord_desc hE σ' _ (x i) h2
  · rw [Function.update_of_ne hτ]
    exact hx.2.2 τ i
end ex

end
end ExactOrderAscent
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
noncomputable section

theorem baseAsc_of (p : ℕ) [Fact p.Prime] (h1 : ClPer p) : BaseAsc p := by
  intro E E' _ _ hE H m g IsB kB IsA lo hi ρ ρ' η η' wt ew hB hR hη hρ' hη' hOK
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ := hOK
  have hop := hR.op
  have hL := CoefficientInclusion.toQpBarRep_eq_of_map_inclusion hE ρ ρ' hρ'
  have hC : ∀ i, ∀ γ ∈ H, chL (η i) γ = chL (η' i) γ := fun i => CoefficientInclusion.qpBarCharacter_eq_of_inclusion hE (η i) (η' i) (hη' i)
  have hW : ∀ i, ∀ γ ∈ H, twistedExteriorPower₂ i (fun h => (ρ' h).val) (η' i) γ =
      (twistedExteriorPower₂ i (fun h => (ρ h).val) (η i) γ).map (inc hE) := fun i γ hγ =>
    (WedgePeriodBaseChange.wdg_map_inc_eq hE i ρ ρ' (η i) (η' i) hρ' (hη' i) γ hγ).symm
  have hT : ∀ γ ∈ H, cyclotomicTwist₂ 1 (adR ρ') γ = (cyclotomicTwist₂ 1 (adR ρ) γ).map (inc hE) := fun γ hγ =>
    (WedgePeriodBaseChange.cyclotomicTwist_adjoint_map_inclusion hE ρ ρ' hρ' γ hγ).symm
  have hcmp : ∀ δ (σ' : Sg E'), Cmp δ σ' → Cmp δ (BaseCoefficientField.rs hE σ') := fun δ σ' hc a =>
    hc (IntermediateField.inclusion hE a)
  have hline : ∀ i, 1 ≤ i → i ≤ m → ∀ z z', Per H (twistedExteriorPower₂ i (fun h => (ρ' h).val) (η' i)) (AlgHom.id ℤ_[p] (OE E')) g 0 z →
      Per H (twistedExteriorPower₂ i (fun h => (ρ' h).val) (η' i)) (AlgHom.id ℤ_[p] (OE E')) g 0 z' →
      ∃ a b : OE E', (a ≠ 0 ∨ b ≠ 0) ∧ (fun l => BreuilKisin.aB _ a * z l) = fun l => BreuilKisin.aB _ b * z' l := by
    intro i i1 i2 z z' hz hz'
    obtain ⟨x, hx, hx0⟩ := c11 i i1 i2
    exact PeriodLineAscent.line_asc hE (hW i) (ExactOrderAscent.period_order_zero hx) hx0 (c14 i i1 i2) z z' hz hz'
  refine ⟨CoefficientInclusion.deRham_congr₃ hL c1, fun γ hγ a b => ?_, c3, fun δ => CoefficientInclusion.deRhamBasis_congr_of_isOpen hop hL (c4 δ),
    fun i δ => CoefficientInclusion.deRhamBasis_congr_of_isOpen hop (hC i) (c5 i δ), fun δ σ' hc => c6 δ _ (hcmp δ σ' hc),
    fun δ σ' hc => c7 δ _ (hcmp δ σ' hc), fun δ hA => ?_, fun i σ' hb => c9 i _ hb,
    fun i δ σ' i1 i2 hc hb => c10 i δ _ i1 i2 (hcmp δ σ' hc) hb, fun i i1 i2 => ?_,
    fun i σ' i1 i2 hb => ?_, fun i i1 i2 => PeriodVanishingAscent.not_isFrobeniusJordanBlock_extend_coefficients hE (hW i) (c13 i i1 i2), hline,
    fun g' => PeriodVanishingAscent.not_hasPeriod_extend_coefficients hE hT (c15 g')⟩
  · have e : ((ρ' γ).val - 1) a b = inc hE (((ρ γ).val - 1) a b) := by
      rw [hρ' γ hγ]
      simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply, map_sub]
      split_ifs <;> simp
    rw [e]
    have := map_dvd (inc hE) (c2 γ hγ a b)
    rwa [map_natCast] at this
  · obtain ⟨hR', w, hw, hd⟩ := c8 δ hA
    exact ⟨DeRhamBoxCongruence.isRepL_congr H hL hR', w, hw, CoefficientInclusion.deRhamBasis_congr_of_isOpen hop hL hd⟩
  · obtain ⟨x, hx, hx0⟩ := c11 i i1 i2
    refine ⟨baseChangePeriodVector (inc hE) x, ExactOrderAscent.per_up hE (hW i) hx, fun h0 => hx0 (funext fun l => ?_)⟩
    exact SemistableCompatibility.PeriodRingInclusion.periodRing_inclusion_injective hE ((congrFun h0 l).trans (map_zero _).symm)
  · obtain ⟨x, hx, hx0⟩ := c11 i i1 i2
    exact ExactOrderAscent.exact_asc hE (hW i) hx hx0 (hline i i1 i2) σ' (c12 i _ i1 i2 hb)

end
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge

namespace PeriodModule
namespace WedgeCrystallineVector
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
open SemistableToCrystallineMap

theorem inCris_galois (g : Γ p) (y : EichlerShimuraIwahori.BQ p) : inCris (algClosureTensorMap (σB g) y) = algClosureTensorMap (σS g) (inCris y) :=
  PadicHodge.W.cmap_tmap_eq_tmap_cmap (fun x => (PadicHodge.W.galois_bst_C g x).symm) y

theorem inCris_frobenius (y : EichlerShimuraIwahori.BQ p) : inCris (coeffTensorMap (Qp p) (φB (p := p)) y) = algClosureTensorMap φS (inCris y) :=
  PadicHodge.W.cmap_tmap_eq_tmap_cmap (a := φB) (fun x => (PadicHodge.W.φS_C x).symm) y

theorem inCris_frobenius_iterate (k : ℕ) (y : EichlerShimuraIwahori.BQ p) : inCris ((coeffTensorMap (Qp p) (φB (p := p)) ^ k) y) = (algClosureTensorMap φS ^ k) (inCris y) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => rw [pow_succ, AlgHom.mul_apply, ih, inCris_frobenius, pow_succ, AlgHom.mul_apply]

theorem inCris_mulVec_galois {ι : Type} [Fintype ι] (g : Γ p) (M : Matrix ι ι (Qp p)) (z : ι → EichlerShimuraIwahori.BQ p) :
    (fun s => inCris ((M.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) *ᵥ fun t => algClosureTensorMap (σB g) (z t)) s)) =
      M.map (algebraMap (Qp p) (BstTensorQpBar p)) *ᵥ fun t => algClosureTensorMap (σS g) (inCris (z t)) := by
  funext s
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, AlgHom.commutes, inCris_galois]

abbrev VqW {E : PadicCoeffField p} (i : ℕ) (ρ : Γ p → GL (Fin m) (OE E)) (η : Γ p → (OE E)ˣ) (g : Γ p) :
    Matrix (Sub m i) (Sub m i) (Qp p) :=
  twistedExteriorPower₂ i (fun h => (toL ρ h).val) (fun h => Units.map (OE E).val.toMonoidHom (η h)) g

theorem twisted_matrix_action_tmap_eq {ι : Type} [Fintype ι] (g : Γ p) (c : (Qp p)ˣ) (M : Matrix ι ι (Qp p)) (z : ι → EichlerShimuraIwahori.BQ p)
    (e' : EichlerShimuraIwahori.BQ p) :
    (((c⁻¹ : (Qp p)ˣ) : Qp p) • M).map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) *ᵥ (fun s => algClosureTensorMap (σB g) (z s * e')) =
      fun s => (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) ((c⁻¹ : (Qp p)ˣ) : Qp p) * algClosureTensorMap (σB g) e') *
        (M.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) *ᵥ fun s => algClosureTensorMap (σB g) (z s)) s := by
  funext s
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem crV {E : PadicCoeffField p} {H : Subgroup (Γ p)} {f : ℕ} (i : Fin (m + 1)) {ρ : Γ p → GL (Fin m) (OE E)}
    {η : Γ p → (OE E)ˣ} {a : Fin (m + 1) → Qp p} {ew : Γ p → ℤ} {r : Γ p → Matrix (Fin m) (Fin m) (Qp p)}
    {N : Matrix (Fin m) (Fin m) (Qp p)}
    (hW : IsWeilDeligneRepOf H (toL ρ) r N) (hF : SemistableCompatibility.IsSemistableWithWeilDeligneFlag H f (toL ρ) a) (ha : a 0 = 1) (hη : Classicality.IsCrystallineCharacter H f η (a i) ew) :
    ∃ (H' : Subgroup (Γ p)) (v : Sub m i.val → EichlerShimuraIwahori.BQ p), IsOpen (H' : Set (Γ p)) ∧ H' ≤ H ∧ v ≠ 0 ∧
      (∀ g, (g ∈ H' ∨ (g ∈ H ∧ Deg g 0 0)) →
        (VqW i.val ρ η g).map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) *ᵥ (fun s => algClosureTensorMap (σB g) (v s)) = v) ∧
      (∀ g ∈ H, Deg g 0 f → (fun s => (coeffTensorMap (Qp p) (φB (p := p)) ^ f)
        (((VqW i.val ρ η g).map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) *ᵥ fun s => algClosureTensorMap (σB g) (v s)) s)) = v) := by
  obtain ⟨H', ω, hH'o, hle, hω0, hN, hinv, hfr⟩ := SemistablePeriodColumn.exists_semistable_eigencolumn hW hF ha i
  obtain ⟨e, e', he, hηg, hηφ⟩ := InitialSegmentCompound.exists_character_period H f η (a i) hη.2.2.1
  set z : Sub m i.val → EichlerShimuraIwahori.BQ p := fun s => bstToBcris (ω s)
  have hz : ∀ s, ω s = inCris (z s) := fun s => eq_inCris_of_monodromy_eq_zero (hN s)
  have zinv : ∀ g, (g ∈ H' ∨ (g ∈ H ∧ Deg g 0 0)) → (cmp i.val (toL ρ g).val).map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) *ᵥ
      (fun s => algClosureTensorMap (σB g) (z s)) = z := fun g hg => by
    funext s
    apply inCris_injective
    rw [congrFun (inCris_mulVec_galois g _ z) s]
    simp only [← hz]
    exact congrFun (hinv g hg) s
  have zfr : ∀ g ∈ H, Deg g 0 f → ∀ s, (coeffTensorMap (Qp p) (φB (p := p)) ^ f)
      (((cmp i.val (toL ρ g).val).map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) *ᵥ fun s => algClosureTensorMap (σB g) (z s)) s) =
        z s * algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (a i) := fun g hg hd s => by
    apply inCris_injective
    rw [inCris_frobenius_iterate, congrFun (inCris_mulVec_galois g _ z) s, map_mul, AlgHom.commutes]
    simp only [← hz]
    exact congrFun (hfr g hg hd) s
  have he'φ : algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (a i) * (coeffTensorMap (Qp p) (φB (p := p)) ^ f) e' = e' := by
    have h1 : InitialSegmentCompound.frobeniusPowAlgHom f e * InitialSegmentCompound.frobeniusPowAlgHom f e' = 1 := by rw [← map_mul, he, map_one]
    rw [hηφ] at h1
    calc algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (a i) * (coeffTensorMap (Qp p) (φB (p := p)) ^ f) e'
        = algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (a i) * InitialSegmentCompound.frobeniusPowAlgHom f e' * (e * e') := by rw [he, mul_one]
      _ = (e * algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (a i) * InitialSegmentCompound.frobeniusPowAlgHom f e') * e' := by ring
      _ = e' := by rw [h1, one_mul]
  have hr : ∀ g ∈ H, algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (((Units.map (OE E).val.toMonoidHom (η g))⁻¹ : (Qp p)ˣ) : Qp p) *
      algClosureTensorMap (σB g) e' = e' := fun g hg => by
    set a0 := algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)
    set σ : EichlerShimuraIwahori.BQ p →ₐ[Qp p] EichlerShimuraIwahori.BQ p := algClosureTensorMap (σB g)
    set c : (Qp p)ˣ := Units.map (OE E).val.toMonoidHom (η g)
    have h1 : σ e * σ e' = 1 := by rw [← map_mul, he, map_one]
    have h2 : a0 ((c⁻¹ : (Qp p)ˣ) : Qp p) * a0 (c : Qp p) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    have h3 := hηg g hg
    calc a0 ((c⁻¹ : (Qp p)ˣ) : Qp p) * σ e' = a0 ((c⁻¹ : (Qp p)ˣ) : Qp p) * σ e' * (e * e') := by rw [he, mul_one]
      _ = a0 ((c⁻¹ : (Qp p)ˣ) : Qp p) * σ e' * ((a0 (c : Qp p) * σ e) * e') := by rw [h3]
      _ = (a0 ((c⁻¹ : (Qp p)ˣ) : Qp p) * a0 (c : Qp p)) * (σ e * σ e') * e' := by ring
      _ = e' := by rw [h1, h2, one_mul, one_mul]
  refine ⟨H', fun s => z s * e', hH'o, hle, fun h0 => hω0 (funext fun s => ?_), fun g hg => ?_, fun g hg hd => ?_⟩
  · have := congrFun h0 s
    simp only [Pi.zero_apply] at this ⊢
    rw [hz s, show z s = z s * e' * e by rw [mul_assoc, mul_comm e' e, he, mul_one], this, zero_mul, map_zero]
  · have gH : g ∈ H := hg.elim (fun h => hle h) (fun h => h.1)
    rw [VqW, twistedExteriorPower₂, twisted_matrix_action_tmap_eq, hr g gH, zinv g hg]
    funext s; exact mul_comm _ _
  · rw [VqW, twistedExteriorPower₂, twisted_matrix_action_tmap_eq, hr g hg]
    funext s
    rw [map_mul, zfr g hg hd s]
    calc (coeffTensorMap (Qp p) (φB (p := p)) ^ f) e' * (z s * algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (a i))
        = (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (a i) * (coeffTensorMap (Qp p) (φB (p := p)) ^ f) e') * z s := by ring
      _ = z s * e' := by rw [he'φ, mul_comm]

end
end WedgeCrystallineVector
end PeriodModule
end
section

open scoped Matrix TensorProduct
open PadicHodge Matrix BreuilKisin PeriodModule.SemistableToCrystallineMap PeriodModule.WedgeCrystallineVector

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace EigenperiodVector
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem period_vector_eigen (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] {H' : Subgroup (Γ p)} {N i g : ℕ} {kσ : Sg E → ℕ}
    (ρ : Γ p → GL (Fin N) (OE E)) (η₀ : Γ p → (OE E)ˣ) (x : Sub N i → BmaxPlusWithCoefficients p (OE E))
    (hper : Per H' (twistedExteriorPower₂ i (fun h => (ρ h).val) η₀) (AlgHom.id ℤ_[p] (OE E)) g kσ x) (hx : x ≠ 0) :
    ∃ (v : Sub N i → BstTensorQpBar p) (τ : BstTensorQpBar p) (κ : Γ p → BstTensorQpBar p), v ≠ 0 ∧ (∀ s, v s ≠ 0 → x s ≠ 0) ∧ IsUnit τ ∧
      (∀ h, algClosureTensorMap (σS h) τ = κ h * τ) ∧ (∀ F, (algClosureTensorMap φS ^ F) τ = (p : BstTensorQpBar p) ^ F * τ) ∧
      (∀ F s, (algClosureTensorMap φS ^ F) (v s) = (p : BstTensorQpBar p) ^ (F * g) * v s) ∧
      ∀ h ∈ H', ∀ s, ((cmp i (toL ρ h).val).map (algebraMap (Qp p) (BstTensorQpBar p)) *ᵥ fun t => algClosureTensorMap (σS h) (v t)) s =
        algebraMap (Qp p) (BstTensorQpBar p) ((η₀ h : OE E) : Qp p) * κ h ^ g * v s := by
  obtain ⟨G, a1, a2, a3, a4, ginj⟩ := IntegralDualBasis.ex_G E
  set Φ : BmaxPlusWithCoefficients p (OE E) →+* BstTensorQpBar p := (inCris (p := p) : EichlerShimuraIwahori.BQ p →+* BstTensorQpBar p).comp G with hΦ
  have Φinj : Function.Injective Φ := inCris_injective.comp ginj
  have Φσ : ∀ h z, Φ ((mσ _ h).B z) = algClosureTensorMap (σS h) (Φ z) := fun h z => by
    simp only [hΦ, RingHom.comp_apply, a3]
    exact inCris_galois h (G z)
  have Φφ : ∀ z, Φ ((mφ p _).B z) = algClosureTensorMap φS (Φ z) := fun z => by
    simp only [hΦ, RingHom.comp_apply, a4]
    exact inCris_frobenius (G z)
  have Φa : ∀ a : OE E, Φ (aB (OE E) a) = algebraMap (Qp p) (BstTensorQpBar p) (a : Qp p) := fun a => by
    simp only [hΦ, RingHom.comp_apply]
    change inCris (G (rB p _ (aR p _ a))) = _
    rw [a1, AlgHom.commutes]
  have it : ∀ (y : BstTensorQpBar p) (k : ℕ), algClosureTensorMap φS y = (p : BstTensorQpBar p) ^ k * y → ∀ F,
      (algClosureTensorMap φS ^ F) y = (p : BstTensorQpBar p) ^ (F * k) * y := by
    intro y k hy F
    induction F with
    | zero => simp
    | succ F ih => rw [pow_succ', AlgHom.mul_apply, ih, map_mul, map_pow, map_natCast, hy]; ring
  refine ⟨fun s => Φ (x s), Φ (tB p _), fun h => Φ (W.zB p _ (chi h)), fun hv => hx (funext fun s =>
    Φinj (by rw [Pi.zero_apply, map_zero]; exact congrFun hv s)), fun s hs h0 => hs (by show Φ (x s) = 0; rw [h0, map_zero]),
    a2.map inCris, fun h => ?_, fun F => ?_, fun F s => ?_, fun h hh s => ?_⟩
  · rw [← Φσ, W.σ_t, map_mul]
  · have := it (Φ (tB p _)) 1 (by rw [← Φφ, t_phi, map_mul, map_natCast, pow_one])
    rw [this, mul_one]
  · exact it _ g (by rw [← Φφ]; change Φ (fB (OE E) (x s)) = _; rw [hper.1 s, map_mul, map_pow, map_natCast]) F
  · have e := congrArg Φ (congrFun (hper.2.1 h hh) s)
    have ecmp : ∀ s t, (((cmp i (ρ h).val s t : OE E)) : Qp p) = cmp i (toL ρ h).val s t := fun s t => by
      have := CompoundMinorVanishing.cmp_map (i := i) (OE E).val.toRingHom (ρ h).val
      exact (congrFun (congrFun this s) t).symm
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      map_pow, twistedExteriorPower₂, Matrix.smul_apply, Φa, ecmp] at e
    have hu : algebraMap (Qp p) (BstTensorQpBar p) ((η₀ h : OE E) : Qp p) *
        algebraMap (Qp p) (BstTensorQpBar p) ((((η₀ h)⁻¹ : (OE E)ˣ) : OE E) : Qp p) = 1 := by
      rw [← map_mul, ← map_one (algebraMap (Qp p) (BstTensorQpBar p))]
      congr 1
      exact congrArg (fun z : OE E => (z : Qp p)) (Units.mul_inv (η₀ h))
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ← Φσ]
    rw [mul_assoc, ← e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    change _ = _ * (_ * _ * Φ (gB (OE E) h (x t)))
    rw [← mul_assoc, ← mul_assoc, hu, one_mul]

end
end EigenperiodVector
end PeriodModule
end
