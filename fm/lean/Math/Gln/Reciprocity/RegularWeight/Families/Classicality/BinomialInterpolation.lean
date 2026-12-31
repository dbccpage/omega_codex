import Gln.Reciprocity.RegularWeight.Families.Classicality.Lemmas
import Gln.Reciprocity.RegularWeight.Analysis.BinomialWeights.BinomialSeries
import Mathlib.RingTheory.PowerSeries.Substitution
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.BruhatDecomposition
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedCohomology.DiagonalUnitDecomposition
import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.FibreVanishing
import Gln.Reciprocity.RegularWeight.Families.Classicality.AlgebraicRepresentationLattice
import Gln.Reciprocity.RegularWeight.Families.Classicality.ProExactSequences
import Gln.Reciprocity.RegularWeight.Families.Classicality.Duality
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.VandermondeInterpolationDigits
import Gln.Reciprocity.RegularWeight.Families.Classicality.CentralElements
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.IdentityTheorem
import Gln.Reciprocity.RegularWeight.Analysis.PowerSeries.DecayInterpolation
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.UnipotentRadical
section

noncomputable section
namespace IntegralDuality.BinomialSeriesDivisibility
open ChangeOfWeight ChangeOfWeight.BinomialWeightLine Polynomial Finset


variable {O : Type} [CommRing O] {ϖ : O}

theorem quot_dvd [IsDomain O] (hϖ : ϖ ≠ 0) {c K : ℕ} {z : O} (h : ϖ ^ (c + K) ∣ z) : ϖ ^ K ∣ quotOf c ϖ z := by
  obtain ⟨t, rfl⟩ := h
  have hq := quotOf_spec c ϖ _ (Dvd.intro (ϖ ^ K * t) (by rw [← mul_assoc, ← pow_add]))
  have h2 : ϖ ^ c * (ϖ ^ K * t) = ϖ ^ c * quotOf c ϖ (ϖ ^ (c + K) * t) := by
    rw [← mul_assoc, ← pow_add]; exact hq
  exact ⟨t, (mul_left_cancel₀ (pow_ne_zero c hϖ) h2).symm⟩

theorem coef_dvd [IsDomain O] (hϖ : ϖ ≠ 0) {p e c1 d K : ℕ} {u z : O} (h : ϖ ^ (c1 + 1 + d + K) ∣ z) (k : ℕ) (hk : 1 ≤ k) :
    ϖ ^ K ∣ coef p e c1 d ϖ u z k := by
  have hw := quot_dvd hϖ h
  have hwk : ϖ ^ K ∣ quotOf (c1 + 1 + d) ϖ z ^ k := hw.trans (dvd_pow_self _ (by omega))
  rw [coef, binCoef]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hwk _) _

theorem coef_zero {p e c1 d : ℕ} {u z : O} : coef p e c1 d ϖ u z 0 = 1 := by
  simp [coef, binCoef]

theorem trunc_sub_one {q : O} {b : ℕ → O} {K : ℕ} (hb0 : b 0 = 1) (hb : ∀ k, 1 ≤ k → ϖ ^ K ∣ b k) (N n : ℕ) :
    ϖ ^ K ∣ (trunc q b (N + 1)).coeff n - (1 : O[X]).coeff n := by
  have hs : trunc q b (N + 1) - 1 = ∑ k ∈ range N, C (b (k + 1)) * fall q (k + 1) := by
    rw [trunc, sum_range_succ', hb0]
    simp [fall]
  rw [← coeff_sub, hs, finsetSum_coeff]
  refine Finset.dvd_sum fun k _ => ?_
  rw [coeff_C_mul]
  exact dvd_mul_of_dvd_left (hb _ (by omega)) _

theorem pow_sub_one [IsDomain O] (hϖ : ϖ ≠ 0) {p e c1 d K : ℕ} {u z : O} (hS : BinSetting p e ϖ u)
    (h : ϖ ^ (c1 + 1 + d + K) ∣ z) : ∀ n, ϖ ^ K ∣ PowerSeries.coeff n (pow p e c1 d ϖ u z - 1) := by
  intro n
  have h1 := pow_coeff_congr p e c1 d ϖ u z hS n (K + 1)
  have h2 := trunc_sub_one (q := ϖ ^ c1) coef_zero (fun k hk => coef_dvd hϖ (p := p) (e := e) (u := u) h k hk) K n
  have h3 := dvd_sub h2 ((pow_dvd_pow ϖ (Nat.le_succ K)).trans h1)
  rw [sub_sub_sub_cancel_left, Polynomial.coeff_one] at h3
  rwa [map_sub, PowerSeries.coeff_one]




section
variable {O : Type} [CommRing O]

theorem evConst (ev : PowerSeries O →ₐ[O] O) (a : O) : ev (PowerSeries.C a) = a := by
  have := ev.commutes a
  rwa [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at this

theorem evApprox (ev : PowerSeries O →ₐ[O] O) (f : PowerSeries O) (N : ℕ) :
    ev PowerSeries.X ^ N ∣ ev f - ∑ n ∈ range N, PowerSeries.coeff n f * ev PowerSeries.X ^ n := by
  classical
  set P : PowerSeries O := ∑ n ∈ range N, PowerSeries.C (PowerSeries.coeff n f) * PowerSeries.X ^ n with hPdef
  have hP : ev P = ∑ n ∈ range N, PowerSeries.coeff n f * ev PowerSeries.X ^ n := by
    simp only [hPdef, map_sum, map_mul, map_pow, evConst]
  have hd : PowerSeries.X ^ N ∣ f - P := by
    refine PowerSeries.X_pow_dvd_iff.2 fun m hm => ?_
    rw [map_sub, hPdef, map_sum]
    simp [Finset.sum_ite_eq, hm]
  obtain ⟨g, hg⟩ := hd
  rw [← hP, ← map_sub, hg, map_mul, map_pow]
  exact dvd_mul_right _ _

theorem evEq {ϖ : O} (hC : AdicCompl ϖ) (ev : PowerSeries O →ₐ[O] O) (y : O) (hy : ev PowerSeries.X = ϖ * y)
    (f : PowerSeries O) : ev f = evalAt ϖ f y := by
  refine sub_eq_zero.1 (hC.2 _ fun N => ?_)
  have h1 := evApprox ev f N
  rw [hy, mul_pow] at h1
  have h2 := evalAt_spec ϖ hC f y N
  have h3 := dvd_add ((dvd_mul_right _ _).trans h1) h2
  rwa [sub_add_sub_cancel] at h3

theorem evRes_apply (ev : PowerSeries O →ₐ[O] O) (a : O) (f : PowerSeries O) :
    (ev.comp (PowerSeries.rescaleAlgHom a)) f = ev (PowerSeries.rescale a f) := by
  rw [AlgHom.comp_apply]
  exact congrArg ev (RingHom.congr_fun (PowerSeries.coe_rescaleAlgHom a) f)

theorem evRes (ev : PowerSeries O →ₐ[O] O) (a : O) :
    (ev.comp (PowerSeries.rescaleAlgHom a)) PowerSeries.X = a * ev PowerSeries.X := by
  rw [evRes_apply, PowerSeries.rescale_X, map_mul, evConst]
end

variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E]
  [Algebra O E] [Algebra ℚ_[p] E] [Algebra ℤ_[p] O] {ϖ : O}

theorem exists_binomialSetting (hO : Classicality.CoefficientRingConditions p O E ϖ) : ∃ (e : ℕ) (u : O), BinSetting p e ϖ u := by
  have hp : ((p : ℕ) : O) ≠ 0 := by
    intro h
    have h1 := hO.cmp (p : ℤ_[p])
    rw [map_natCast (algebraMap ℤ_[p] O), h, map_zero, PadicInt.coe_natCast] at h1
    exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) ((map_eq_zero _).1 h1.symm)
  obtain ⟨n, w, hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp hO.irr
  refine ⟨n, w, Fact.out, by rw [hw, mul_comm], w.isUnit, fun m hm => ?_, ?_⟩
  · have hu : IsUnit ((m : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.2
      (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hm))
    have := hu.map (algebraMap ℤ_[p] O)
    rwa [map_natCast] at this
  · have hc := hO.cpl
    rw [hO.irr.maximalIdeal_eq] at hc
    exact adicCompl_of_isAdicComplete ϖ



theorem psDvd {O : Type} [CommRing O] {a : O} {f : PowerSeries O} (h : ∀ n, a ∣ PowerSeries.coeff n f) :
    PowerSeries.C a ∣ f := by
  classical
  refine ⟨PowerSeries.mk fun n => (h n).choose, ?_⟩
  ext n
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  exact (h n).choose_spec

end IntegralDuality.BinomialSeriesDivisibility

namespace Classicality

theorem interpolatingSeriesCloseToOne_holds : Classicality.T.InterpolatingSeriesCloseToOne := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO hP
  obtain ⟨e, u, hS⟩ := IntegralDuality.BinomialSeriesDivisibility.exists_binomialSetting hO
  have hϖ : ϖ ≠ 0 := hO.irr.ne_zero
  refine ⟨1 + 1 + e, fun k κ A Z hA hZ hI => ?_⟩
  have hZ' : ϖ ^ (1 + 1 + e + k) ∣ Z - 1 := by rwa [Nat.add_comm k] at hZ
  have hZc : ϖ ^ (1 + 1 + e) ∣ Z - 1 := (pow_dvd_pow ϖ (by omega)).trans hZ
  have hd : e ≤ e * (p - 1) := Nat.le_mul_of_pos_right _ (by have := (Fact.out : p.Prime).two_le; omega)
  set F := ChangeOfWeight.BinomialWeightLine.pow p e 1 e ϖ u (Z - 1) with hF
  have hκ : κ = PowerSeries.C A * PowerSeries.rescale ϖ F := by
    refine sub_eq_zero.1 (hP p O E ϖ L hO Empty (fun _ => κ - PowerSeries.C A * PowerSeries.rescale ϖ F)
      (fun R => Set.toFinite _) ?_ 0)
    intro y ev r hev R
    refine ⟨{0}, fun S hS0 => ?_⟩
    have hS1 : S = {0} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hS0 (Finset.mem_singleton_self _), fun x _ => Subsingleton.elim _ _⟩
    subst hS1
    rw [Finset.sum_singleton]
    have hg : ev (PowerSeries.C A * PowerSeries.rescale ϖ F) = A * Z ^ (p * r) := by
      rw [map_mul, IntegralDuality.BinomialSeriesDivisibility.evConst, ← IntegralDuality.BinomialSeriesDivisibility.evRes_apply,
        IntegralDuality.BinomialSeriesDivisibility.evEq hS.2.2.2.2 _ ((p : O) * r) (by rw [IntegralDuality.BinomialSeriesDivisibility.evRes, hev])]
      have := ChangeOfWeight.BinomialWeightLine.evalAt_pow_nat p e 1 e ϖ u (Z - 1) hS hd le_rfl hZc (p * r)
      simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_mul, add_sub_cancel] at this
      rw [this]
    rw [map_sub, hI ev r hev, hg, sub_self, zero_mul]
    exact dvd_zero _
  rw [hκ]
  have hG : PowerSeries.C ϖ ^ k ∣ PowerSeries.rescale ϖ F - 1 := by
    rw [← map_pow, ← map_one (PowerSeries.rescale ϖ), ← map_sub]
    refine IntegralDuality.BinomialSeriesDivisibility.psDvd fun n => ?_
    rw [PowerSeries.coeff_rescale]
    exact dvd_mul_of_dvd_right (IntegralDuality.BinomialSeriesDivisibility.pow_sub_one hϖ hS hZ' n) _
  have hA' : PowerSeries.C ϖ ^ k ∣ PowerSeries.C (A - 1) := by
    rw [← map_pow]
    exact map_dvd _ ((pow_dvd_pow ϖ (by omega)).trans hA)
  have he : PowerSeries.C A * PowerSeries.rescale ϖ F - 1
      = PowerSeries.C A * (PowerSeries.rescale ϖ F - 1) + PowerSeries.C (A - 1) := by
    rw [map_sub, map_one]; ring
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_right hG _) hA'

end Classicality

end

end
section

namespace Classicality

theorem weightPieceLimits_holds : T.WeightPieceLimits := WeightPieceLimitAssembly.weightPieceLimits_of diagonalUnitsOnMonomials_holds interpolatingSeriesCloseToOne_holds

theorem concreteClassicalityData_of_hypotheses (hMk : T.MkP) (hPI : T.PtsId) (hLI : T.LocalIwahoriFactorisation) (hUn : T.CellUnipotentRadicals) : T.ConcreteClassicalityData :=
  CellWeightAssembly.concreteClassicalityData_of_cell_weights hMk hPI hLI bruhatCellCover_holds (bruhatCellsDisjoint_holds hLI) (cellPositionSumDecreasesOrStays_holds hLI) (cellStabilityCriterion_holds hLI) (cellIwahoriFactorisation_holds hLI)
    blockProjectionSectionExist_holds blockSectionMapsIwahori_holds (blockProjectionMainCell_holds hLI) hUn (cellWeightDecomposition_holds (cellStabilityCriterion_holds hLI)) mainCellWeightZeroRestriction_holds weightPieceLimits_holds

end Classicality

end
section

open Matrix Finset ChangeOfWeight.PolynomialMatrixFunction

namespace Classicality
namespace GeneralLinearTranspose

variable {m : ℕ}

theorem eqz {f q : Matrix (Fin m) (Fin m) ℂ → ℂ} (hf : IsPoly f) (hq : IsPoly q)
    (h : ∀ x, f x * q x = 0) (x0 : Matrix (Fin m) (Fin m) ℂ) (h1 : q x0 ≠ 0) : ∀ x, f x = 0 := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hq
  have hPQ : P * Q = 0 := MvPolynomial.funext fun x => by
    have e := h (Matrix.of fun i j => x (i, j))
    rw [hP, hQ] at e
    simpa using e
  have hQ0 : Q ≠ 0 := fun e => h1 (by rw [hQ, e, map_zero])
  have hP0 : P = 0 := (mul_eq_zero.1 hPQ).resolve_right hQ0
  intro x
  rw [hP, hP0, map_zero]

theorem exists_mul_ne {q1 q2 : Matrix (Fin m) (Fin m) ℂ → ℂ} (h1 : IsPoly q1) (h2 : IsPoly q2)
    (x1 x2 : Matrix (Fin m) (Fin m) ℂ) (n1 : q1 x1 ≠ 0) (n2 : q2 x2 ≠ 0) : ∃ x, q1 x * q2 x ≠ 0 := by
  by_contra hc0
  have hc : ∀ x, q1 x * q2 x = 0 := fun x => by_contra fun h => hc0 ⟨x, h⟩
  obtain ⟨P1, hP1⟩ := h1
  obtain ⟨P2, hP2⟩ := h2
  have hP : P1 * P2 = 0 := MvPolynomial.funext fun x => by
    have e := hc (Matrix.of fun i j => x (i, j))
    rw [hP1, hP2] at e
    simpa using e
  rcases mul_eq_zero.1 hP with e | e
  · exact n1 (by rw [hP1, e, map_zero])
  · exact n2 (by rw [hP2, e, map_zero])

theorem isPoly_left {f : Matrix (Fin m) (Fin m) ℂ → ℂ} (hf : IsPoly f) (A : Matrix (Fin m) (Fin m) ℂ) :
    IsPoly (fun x => f (A * x)) := by
  obtain ⟨P, hP⟩ := hf
  refine ⟨MvPolynomial.bind₁ (fun p : Fin m × Fin m =>
    ∑ k, MvPolynomial.C (A p.1 k) * MvPolynomial.X (k, p.2)) P, fun x => ?_⟩
  show f (A * x) = _
  rw [hP]
  change _ = MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun p : Fin m × Fin m => x p.1 p.2)
    (MvPolynomial.bind₁ _ P)
  rw [MvPolynomial.eval₂Hom_bind₁]
  change _ = MvPolynomial.eval _ P
  congr 2
  funext p
  simp [Matrix.mul_apply, map_sum]

def tG (g : GL (Fin m) ℂ) : GL (Fin m) ℂ :=
  ⟨g.valᵀ, (g⁻¹ : GL (Fin m) ℂ).valᵀ, by rw [← transpose_mul, Units.inv_mul, transpose_one],
    by rw [← transpose_mul, Units.mul_inv, transpose_one]⟩

theorem transposeGL_val (g : GL (Fin m) ℂ) : (tG g).val = g.valᵀ := rfl

theorem transposeGL_transposeGL (g : GL (Fin m) ℂ) : tG (tG g) = g := Units.ext (transpose_transpose _)

end GeneralLinearTranspose
end Classicality
end
section

open Matrix Finset ChangeOfWeight.PolynomialMatrixFunction ChangeOfWeight.MinorMonomialLattice

namespace Classicality
namespace WeightModuleBasis

variable {m : ℕ}

theorem key (lam : Fin m → ℤ) {D : ℕ} (β : Module.Basis (Fin D) ℂ (MinorMonomialSpan (F := ℂ) ℂ (wMult lam)))
    (ξ₀ : GL (Fin m) ℂ →* WeilDeligneTheory.Mat D ℂ)
    (hform : ∀ (γ : GL (Fin m) ℂ) (f : MinorMonomialSpan (F := ℂ) ℂ (wMult lam)) (n n' : UpperUnitriangularMatrix m ℂ)
        (b : Matrix (Fin m) (Fin m) ℂ), b.IsLowerTriangular → (γ.val)ᵀ * n.1 = n'.1 * b →
        (β.equivFun.symm (ξ₀ γ *ᵥ β.equivFun f) : UpperUnitriangularMatrix m ℂ → ℂ) n =
          (∏ i, b i i ^ lam i.rev) * (f : UpperUnitriangularMatrix m ℂ → ℂ) n')
    {d : ℕ} (q : Fin d → MinorMonomialSpan (F := ℂ) ℂ (wMult lam)) (ξ : GL (Fin m) ℂ →* WeilDeligneTheory.Mat d ℂ)
    (hyp : ∀ (g : GL (Fin m) ℂ) (n n' : UpperUnitriangularMatrix m ℂ) (b : Matrix (Fin m) (Fin m) ℂ), b.IsLowerTriangular →
      (∀ i, b i i ≠ 0) → g.val * n.1 = n'.1 * b → ∀ c, (∏ i, b i i ^ lam i.rev) * (q c : UpperUnitriangularMatrix m ℂ → ℂ) n' =
        ∑ c', ξ g c c' * (q c' : UpperUnitriangularMatrix m ℂ → ℂ) n) (g : GL (Fin m) ℂ) (c : Fin d) :
    β.equivFun.symm (ξ₀ (GeneralLinearTranspose.tG g) *ᵥ β.equivFun (q c)) = ∑ c', ξ g c c' • q c' := by
  set f : MinorMonomialSpan (F := ℂ) ℂ (wMult lam) := β.equivFun.symm (ξ₀ (GeneralLinearTranspose.tG g) *ᵥ β.equivFun (q c)) -
    ∑ c', ξ g c c' • q c' with hf
  suffices h : f = 0 from sub_eq_zero.1 h
  set F : Wsp (wMult lam) := (eqV (wMult lam)).symm f with hFd
  have hF : ∀ n : UpperUnitriangularMatrix m ℂ, (F : Matrix (Fin m) (Fin m) ℂ → ℂ) n.1 = (f : UpperUnitriangularMatrix m ℂ → ℂ) n := fun n => by
    rw [← eqV_apply, hFd, LinearEquiv.apply_symm_apply]
  have hg0 := det_ne_zero_GL g
  have hmain : ∀ x, (F : Matrix (Fin m) (Fin m) ℂ → ℂ) x *
      ((x.det * adjugateMinorProd x) * adjugateMinorProd (g.val * x)) = 0 := fun x => by
    by_cases hd : x.det = 0
    · simp [hd]
    by_cases hq : adjugateMinorProd x = 0
    · simp [hq]
    by_cases hq' : adjugateMinorProd (g.val * x) = 0
    · simp [hq']
    have hd' : (g.val * x).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hg0 hd
    obtain ⟨hu, hl, hl0, hx⟩ := eq_inv_up_inv_mul_inv_low_inv (isUnit_iff_ne_zero.2 hd) (leadingMinorsNeZero_inv x hd hq)
    obtain ⟨hu', hl', hl0', hgx⟩ := eq_inv_up_inv_mul_inv_low_inv (isUnit_iff_ne_zero.2 hd') (leadingMinorsNeZero_inv _ hd' hq')
    set N := (ChangeOfWeight.IwahoriLUDecomposition.up x⁻¹)⁻¹
    set L := (ChangeOfWeight.IwahoriLUDecomposition.low x⁻¹)⁻¹
    set N' := (ChangeOfWeight.IwahoriLUDecomposition.up (g.val * x)⁻¹)⁻¹
    set L' := (ChangeOfWeight.IwahoriLUDecomposition.low (g.val * x)⁻¹)⁻¹
    obtain ⟨hli, hli0⟩ := inv_lower hl hl0
    have hLd : IsUnit L.det := by
      rw [det_of_isLowerTriangular _ hl]
      exact isUnit_iff_ne_zero.2 (prod_ne_zero_iff.2 fun i _ => hl0 i)
    have hb : (L' * L⁻¹).IsLowerTriangular := BlockTriangular.mul hl' hli
    have hNe : g.val * N = N' * (L' * L⁻¹) := by
      rw [← Matrix.mul_assoc, ← hgx, hx, Matrix.mul_assoc g.val, Matrix.mul_assoc,
        mul_nonsing_inv L hLd, Matrix.mul_one]
    have hb0 : ∀ i, (L' * L⁻¹) i i ≠ 0 := by
      have hdb : (L' * L⁻¹).det ≠ 0 := by
        rw [det_mul, det_of_isLowerTriangular _ hl', det_of_isLowerTriangular _ hli]
        exact mul_ne_zero (prod_ne_zero_iff.2 fun i _ => hl0' i) (prod_ne_zero_iff.2 fun i _ => hli0 i)
      rw [det_of_isLowerTriangular _ hb] at hdb
      exact fun i => (prod_ne_zero_iff.1 hdb) i (mem_univ i)
    have h1 := hyp g ⟨N, hu⟩ ⟨N', hu'⟩ _ hb hb0 hNe c
    have h2 := hform (GeneralLinearTranspose.tG g) (q c) ⟨N, hu⟩ ⟨N', hu'⟩ _ hb
      (by rw [GeneralLinearTranspose.transposeGL_val, transpose_transpose]; exact hNe)
    have hFx : (F : Matrix (Fin m) (Fin m) ℂ → ℂ) x = 0 := by
      rw [hx, mem_mul_low F.2 N hl, hF ⟨N, hu⟩, hf]
      simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, Pi.sub_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [h2, h1, sub_self, mul_zero]
    rw [hFx, zero_mul]
  have hpoly : IsPoly (fun x : Matrix (Fin m) (Fin m) ℂ => (x.det * adjugateMinorProd x) * adjugateMinorProd (g.val * x)) :=
    (isPoly_det_self.mul isPoly_adjugateMinorProd).mul (GeneralLinearTranspose.isPoly_left isPoly_adjugateMinorProd g.val)
  obtain ⟨x0, hx0⟩ := GeneralLinearTranspose.exists_mul_ne (isPoly_det_self.mul isPoly_adjugateMinorProd)
    (GeneralLinearTranspose.isPoly_left isPoly_adjugateMinorProd g.val) 1 (g.val)⁻¹ (by simp [adjugateMinorProd_one])
    (by rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg0), adjugateMinorProd_one]; exact one_ne_zero)
  have hz := GeneralLinearTranspose.eqz (isPoly_of_mem F.2) hpoly hmain x0 hx0
  have hF0 : F = 0 := Subtype.ext (funext hz)
  rw [hFd] at hF0
  exact (eqV (wMult lam)).symm.injective (by rw [hF0, map_zero])

end WeightModuleBasis
end Classicality
end
section

open Matrix Finset

namespace Classicality
namespace TransposeIntertwiningEntries

variable {m D d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem hcomm (β : Module.Basis (Fin D) ℂ V) (Bq : Module.Basis (Fin d) ℂ V)
    (ξ₀ : GL (Fin m) ℂ →* WeilDeligneTheory.Mat D ℂ) (ξ : GL (Fin m) ℂ →* WeilDeligneTheory.Mat d ℂ)
    (hkey : ∀ g c, β.equivFun.symm (ξ₀ (GeneralLinearTranspose.tG g) *ᵥ β.equivFun (Bq c)) = ∑ c', ξ g c c' • Bq c')
    (g : GL (Fin m) ℂ) (v : Fin d → ℂ) :
    (β.equivFun.symm.trans Bq.equivFun) (ξ₀ (GeneralLinearTranspose.tG g) *ᵥ (β.equivFun.symm.trans Bq.equivFun).symm v) =
      vecMul v (ξ g) := by
  set e := β.equivFun.symm.trans Bq.equivFun with he
  have hb : ∀ c, e.symm (Pi.single c 1) = β.equivFun (Bq c) := fun c => by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    funext j
    simp [Pi.single_apply, eq_comm]
  have := (Pi.basisFun ℂ (Fin d)).ext (f₁ := e.toLinearMap ∘ₗ (ξ₀ (GeneralLinearTranspose.tG g)).mulVecLin ∘ₗ
    e.symm.toLinearMap) (f₂ := (ξ g).vecMulLinear) (fun c => by
      simp only [Pi.basisFun_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        Matrix.mulVecLin_apply, Matrix.vecMulLinear_apply]
      rw [hb, he, LinearEquiv.trans_apply, hkey, map_sum]
      funext c'
      simp [vecMul, dotProduct, Pi.single_apply, Finsupp.single_apply])
  exact LinearMap.congr_fun this v

theorem entry (β : Module.Basis (Fin D) ℂ V) (Bq : Module.Basis (Fin d) ℂ V)
    (ξ₀ : GL (Fin m) ℂ →* WeilDeligneTheory.Mat D ℂ) (ξ : GL (Fin m) ℂ →* WeilDeligneTheory.Mat d ℂ)
    (hkey : ∀ g c, β.equivFun.symm (ξ₀ (GeneralLinearTranspose.tG g) *ᵥ β.equivFun (Bq c)) = ∑ c', ξ g c c' • Bq c')
    (g : GL (Fin m) ℂ) (c c' : Fin d) :
    ξ g c c' = ∑ k, ∑ l, LinearMap.toMatrix' (β.equivFun.symm.trans Bq.equivFun).toLinearMap c' k *
      (ξ₀ (GeneralLinearTranspose.tG g) k l * LinearMap.toMatrix' (β.equivFun.symm.trans Bq.equivFun).symm.toLinearMap l c) := by
  have h := congrFun (hcomm β Bq ξ₀ ξ hkey g (Pi.single c 1)) c'
  set e := β.equivFun.symm.trans Bq.equivFun
  have hM : ∀ (f : (Fin D → ℂ) →ₗ[ℂ] (Fin d → ℂ)) w, f w = LinearMap.toMatrix' f *ᵥ w := fun f w => by
    rw [LinearMap.toMatrix'_mulVec]
  have hM' : ∀ (f : (Fin d → ℂ) →ₗ[ℂ] (Fin D → ℂ)) w, f w = LinearMap.toMatrix' f *ᵥ w := fun f w => by
    rw [LinearMap.toMatrix'_mulVec]
  rw [show e (ξ₀ (GeneralLinearTranspose.tG g) *ᵥ e.symm (Pi.single c 1)) = e.toLinearMap (ξ₀ (GeneralLinearTranspose.tG g) *ᵥ
    e.symm.toLinearMap (Pi.single c 1)) from rfl, hM, hM'] at h
  rw [show ξ g c c' = vecMul (Pi.single c 1) (ξ g) c' by simp [vecMul, dotProduct, Pi.single_apply], ← h]
  simp [mulVec, dotProduct, Finset.mul_sum, Pi.single_apply]

end TransposeIntertwiningEntries
end Classicality
end
section

open Matrix Finset

namespace Classicality
namespace PolynomialRepIrreducible

variable {m D d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem poly (β : Module.Basis (Fin D) ℂ V) (Bq : Module.Basis (Fin d) ℂ V)
    (ξ₀ : GL (Fin m) ℂ →* WeilDeligneTheory.Mat D ℂ) (ξ : GL (Fin m) ℂ →* WeilDeligneTheory.Mat d ℂ)
    (hkey : ∀ g c, β.equivFun.symm (ξ₀ (GeneralLinearTranspose.tG g) *ᵥ β.equivFun (Bq c)) = ∑ c', ξ g c c' • Bq c')
    (hp : ∃ (N : ℕ) (P : Fin D → Fin D → MvPolynomial (Fin m × Fin m) ℂ), ∀ g i j,
      ξ₀ g i j * g.val.det ^ N = MvPolynomial.eval (fun p => g.val p.1 p.2) (P i j)) :
    ∃ (N : ℕ) (P : Fin d → Fin d → MvPolynomial (Fin m × Fin m) ℂ), ∀ g i j,
      ξ g i j * g.val.det ^ N = MvPolynomial.eval (fun p => g.val p.1 p.2) (P i j) := by
  obtain ⟨N, P, hP⟩ := hp
  set M := LinearMap.toMatrix' (β.equivFun.symm.trans Bq.equivFun).toLinearMap
  set M' := LinearMap.toMatrix' (β.equivFun.symm.trans Bq.equivFun).symm.toLinearMap
  refine ⟨N, fun c c' => ∑ k, ∑ l, MvPolynomial.C (M c' k * M' l c) *
    MvPolynomial.rename Prod.swap (P k l), fun g c c' => ?_⟩
  rw [TransposeIntertwiningEntries.entry β Bq ξ₀ ξ hkey g c c']
  have hdet : g.val.det = (GeneralLinearTranspose.tG g).val.det := by rw [GeneralLinearTranspose.transposeGL_val, det_transpose]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_rename, Finset.sum_mul]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  have h := hP (GeneralLinearTranspose.tG g) k l
  rw [hdet]
  rw [show ((fun p : Fin m × Fin m => g.val p.1 p.2) ∘ Prod.swap) =
    fun p => (GeneralLinearTranspose.tG g).val p.1 p.2 from rfl, ← h]
  ring

theorem irred (β : Module.Basis (Fin D) ℂ V) (Bq : Module.Basis (Fin d) ℂ V)
    (ξ₀ : GL (Fin m) ℂ →* WeilDeligneTheory.Mat D ℂ) (ξ : GL (Fin m) ℂ →* WeilDeligneTheory.Mat d ℂ)
    (hkey : ∀ g c, β.equivFun.symm (ξ₀ (GeneralLinearTranspose.tG g) *ᵥ β.equivFun (Bq c)) = ∑ c', ξ g c c' • Bq c')
    (hirr : WeilDeligneTheory.Irred ξ₀) : WeilDeligneTheory.Irred ξ := by
  obtain ⟨hD, hirr⟩ := hirr
  set e := β.equivFun.symm.trans Bq.equivFun with he
  constructor
  · have := e.finrank_eq
    simp only [Module.finrank_fin_fun] at this
    omega
  intro U hU
  let W0 : Submodule ℂ (Fin D → ℂ) :=
    { carrier := {w | ∀ u ∈ U, e w ⬝ᵥ u = 0}
      add_mem' := fun {a b} ha hb u hu => by rw [map_add, add_dotProduct, ha u hu, hb u hu, add_zero]
      zero_mem' := fun u _ => by rw [map_zero, zero_dotProduct]
      smul_mem' := fun r w hw u hu => by rw [map_smul, smul_dotProduct, hw u hu, smul_zero] }
  have hinv : ∀ γ, ∀ w ∈ W0, ξ₀ γ *ᵥ w ∈ W0 := by
    intro γ w hw u hu
    have h := TransposeIntertwiningEntries.hcomm β Bq ξ₀ ξ hkey (GeneralLinearTranspose.tG γ) (e w)
    rw [GeneralLinearTranspose.transposeGL_transposeGL, ← he, LinearEquiv.symm_apply_apply] at h
    show e (ξ₀ γ *ᵥ w) ⬝ᵥ u = 0
    rw [h, ← dotProduct_mulVec]
    exact hw _ (hU _ u hu)
  rcases hirr W0 hinv with h | h
  · right
    by_contra hne
    obtain ⟨φ, hφ0, hle⟩ := Submodule.exists_le_ker_of_lt_top U (lt_top_iff_ne_top.2 hne)
    set a : Fin d → ℂ := fun c => φ (Pi.single c 1) with ha
    have hφ : ∀ u, φ u = a ⬝ᵥ u := fun u => by
      conv_lhs => rw [← Finset.univ_sum_single u]
      rw [map_sum]
      simp only [dotProduct]
      refine sum_congr rfl fun c _ => ?_
      rw [show Pi.single c (u c) = u c • Pi.single c (1 : ℂ) by ext j; simp [Pi.single_apply],
        map_smul, smul_eq_mul, mul_comm]
    have hw : e.symm a ∈ W0 := fun u hu => by
      show e (e.symm a) ⬝ᵥ u = 0
      rw [LinearEquiv.apply_symm_apply, ← hφ]
      exact LinearMap.mem_ker.1 (hle hu)
    rw [h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hw
    exact hφ0 (LinearMap.ext fun u => by rw [hφ, hw, zero_dotProduct]; rfl)
  · left
    rw [eq_bot_iff]
    intro u hu
    rw [Submodule.mem_bot]
    funext c0
    have hw : e.symm (Pi.single c0 1) ∈ W0 := h ▸ Submodule.mem_top
    have h2 := hw u hu
    rw [LinearEquiv.apply_symm_apply] at h2
    simpa [dotProduct, Pi.single_apply] using h2

end PolynomialRepIrreducible
end Classicality
end
section

open Matrix Finset ChangeOfWeight.PolynomialMatrixFunction ChangeOfWeight.MinorMonomialLattice

namespace Classicality
namespace ReversalMatrix

variable {m : ℕ}

def antidiagonalMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => if j = i.rev then 1 else 0

theorem antidiagonalMatrix_mul_apply (A : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) : (antidiagonalMatrix m * A) i j = A i.rev j := by
  simp [antidiagonalMatrix, mul_apply]

theorem mul_antidiagonalMatrix_apply (A : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) : (A * antidiagonalMatrix m) i j = A i j.rev := by
  have e : ∀ k : Fin m, (j = k.rev) ↔ (k = j.rev) := fun k =>
    ⟨fun h => by rw [h, Fin.rev_rev], fun h => by rw [h, Fin.rev_rev]⟩
  simp only [antidiagonalMatrix, mul_apply, of_apply, e]
  simp

theorem antidiagonalMatrix_mul_self : antidiagonalMatrix m * antidiagonalMatrix m = 1 := by
  ext i j
  rw [antidiagonalMatrix_mul_apply, antidiagonalMatrix, of_apply, one_apply, Fin.rev_rev]
  simp [eq_comm]

def antidiagonalGL (m : ℕ) : GL (Fin m) ℂ := ⟨antidiagonalMatrix m, antidiagonalMatrix m, antidiagonalMatrix_mul_self, antidiagonalMatrix_mul_self⟩

theorem antidiagonalGL_mul_self : antidiagonalGL m * antidiagonalGL m = 1 := Units.ext antidiagonalMatrix_mul_self

theorem one_uni : ChangeOfWeight.IwahoriLUDecomposition.IsUni (1 : Matrix (Fin m) (Fin m) ℂ) := ⟨blockTriangular_one, fun i => one_apply_eq i⟩

theorem v_ne (lam : Fin m → ℤ) {d : ℕ} (Q : Fin d → (UpperUnitriangularMatrix m ℂ → ℂ))
    (hspan : Submodule.span ℂ (Set.range Q) = MinorMonomialSpan (F := ℂ) ℂ (wMult lam)) :
    (fun c => Q c ⟨1, one_uni⟩) ≠ 0 := by
  intro h
  have hle : Submodule.span ℂ (Set.range Q) ≤
      LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : UpperUnitriangularMatrix m ℂ => ℂ) ⟨1, one_uni⟩) := by
    rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    exact congrFun h c
  have hm := hle (by rw [hspan]; exact (eqV (wMult lam) (eW (wMult lam))).2)
  rw [LinearMap.mem_ker, LinearMap.proj_apply, eqV_apply] at hm
  rw [show ((eW (wMult lam) : Wsp (wMult lam)) : Matrix (Fin m) (Fin m) ℂ → ℂ) =
    complexMinorMonomial (wMult lam) (cLast (wMult lam)) from rfl, complexMinorMonomial_one, if_pos rfl] at hm
  exact one_ne_zero hm

end ReversalMatrix
end Classicality
end
section

open Matrix Finset ChangeOfWeight.PolynomialMatrixFunction ChangeOfWeight.MinorMonomialLattice

namespace Classicality
namespace HighestWeightVector

variable {m : ℕ}

theorem hwv (lam : Fin m → ℤ) {d : ℕ} (Q : Fin d → (UpperUnitriangularMatrix m ℂ → ℂ)) (ξ : GL (Fin m) ℂ →* WeilDeligneTheory.Mat d ℂ)
    (hspan : Submodule.span ℂ (Set.range Q) = MinorMonomialSpan (F := ℂ) ℂ (wMult lam))
    (hyp : ∀ (g : GL (Fin m) ℂ) (n n' : UpperUnitriangularMatrix m ℂ) (b : Matrix (Fin m) (Fin m) ℂ), b.IsLowerTriangular →
      (∀ i, b i i ≠ 0) → g.val * n.1 = n'.1 * b → ∀ c, (∏ i, b i i ^ lam i.rev) * Q c n' =
        ∑ c', ξ g c c' * Q c' n) :
    ∃ v ≠ 0, ∀ b : GL (Fin m) ℂ, b.val.BlockTriangular id → ξ b *ᵥ v = (∏ i, b.val i i ^ lam i) • v := by
  set v0 : Fin d → ℂ := fun c => Q c ⟨1, ReversalMatrix.one_uni⟩ with hv0
  have hlow : ∀ l : GL (Fin m) ℂ, l.val.IsLowerTriangular →
      ξ l *ᵥ v0 = (∏ i, l.val i i ^ lam i.rev) • v0 := fun l hl => by
    have hl0 : ∀ i, l.val i i ≠ 0 := by
      have := det_ne_zero_GL l
      rw [det_of_isLowerTriangular _ hl] at this
      exact fun i => (prod_ne_zero_iff.1 this) i (mem_univ i)
    funext c
    have := hyp l ⟨1, ReversalMatrix.one_uni⟩ ⟨1, ReversalMatrix.one_uni⟩ l.val hl hl0
      (by rw [Matrix.mul_one, Matrix.one_mul]) c
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hv0]
    exact this.symm
  refine ⟨ξ (ReversalMatrix.antidiagonalGL m) *ᵥ v0, fun h0 => ReversalMatrix.v_ne lam Q hspan ?_, fun b hb => ?_⟩
  · have : v0 = ξ (ReversalMatrix.antidiagonalGL m) *ᵥ (ξ (ReversalMatrix.antidiagonalGL m) *ᵥ v0) := by
      rw [mulVec_mulVec, ← map_mul, ReversalMatrix.antidiagonalGL_mul_self, map_one, one_mulVec]
    rw [← hv0, this, h0, mulVec_zero]
  set l := ReversalMatrix.antidiagonalGL m * b * ReversalMatrix.antidiagonalGL m with hl
  have hlv : ∀ i j, l.val i j = b.val i.rev j.rev := fun i j => by
    show (ReversalMatrix.antidiagonalMatrix m * b.val * ReversalMatrix.antidiagonalMatrix m) i j = _
    rw [ReversalMatrix.mul_antidiagonalMatrix_apply, ReversalMatrix.antidiagonalMatrix_mul_apply]
  have hlL : l.val.IsLowerTriangular := fun i j hij => by
    rw [hlv]
    exact hb (Fin.rev_lt_rev.2 (OrderDual.toDual_lt_toDual.1 hij))
  have hbJ : b * ReversalMatrix.antidiagonalGL m = ReversalMatrix.antidiagonalGL m * l := by
    rw [hl, ← mul_assoc, ← mul_assoc, ReversalMatrix.antidiagonalGL_mul_self, one_mul]
  rw [mulVec_mulVec, ← map_mul, hbJ, map_mul, ← mulVec_mulVec, hlow l hlL, mulVec_smul]
  congr 1
  simp only [hlv]
  exact Fintype.prod_equiv Fin.revPerm _ _ (fun i => by simp)

end HighestWeightVector
end Classicality
end
section

open Matrix ChangeOfWeight.MinorMonomialLattice

namespace Classicality
namespace PolynomialActionHighestWeight

theorem minorModelIrreducible_holds : MinorModelIrreducible := by
  intro n d lam Q ξ hlam hli hspan hyp
  obtain ⟨D, β, ξ₀, ⟨hp, hirr, -⟩, hform⟩ := ChangeOfWeight.PolynomialMatrixFunction.minorModel_highest_weight lam hlam
  have hQ : ∀ c, Q c ∈ MinorMonomialSpan (F := ℂ) ℂ (wMult lam) := fun c => hspan ▸ Submodule.subset_span ⟨c, rfl⟩
  set q : Fin d → MinorMonomialSpan (F := ℂ) ℂ (wMult lam) := fun c => ⟨Q c, hQ c⟩ with hq
  have hqli : LinearIndependent ℂ q := LinearIndependent.of_comp (Submodule.subtype _) hli
  have hqsp : ⊤ ≤ Submodule.span ℂ (Set.range q) := by
    intro f _
    have hf : (f : UpperUnitriangularMatrix n ℂ → ℂ) ∈ Submodule.span ℂ (Set.range Q) := by
      rw [hspan]; exact f.2
    rw [show Set.range Q = (MinorMonomialSpan (F := ℂ) ℂ (wMult lam)).subtype '' Set.range q by
      rw [← Set.range_comp]; rfl, ← Submodule.map_span] at hf
    obtain ⟨y, hy, hyf⟩ := hf
    rwa [Subtype.ext hyf] at hy
  set Bq := Module.Basis.mk hqli hqsp with hBqd
  have hBq : ∀ c, Bq c = q c := fun c => Module.Basis.mk_apply hqli hqsp c
  have hkey : ∀ g c, β.equivFun.symm (ξ₀ (GeneralLinearTranspose.tG g) *ᵥ β.equivFun (Bq c)) = ∑ c', ξ g c c' • Bq c' := by
    intro g c
    simp only [hBq]
    exact WeightModuleBasis.key lam β ξ₀ hform q ξ (fun g n n' b hb hb0 he c => hyp g n n' b hb hb0 he c) g c
  exact ⟨PolynomialRepIrreducible.poly β Bq ξ₀ ξ hkey hp, PolynomialRepIrreducible.irred β Bq ξ₀ ξ hkey hirr, HighestWeightVector.hwv lam Q ξ hspan hyp⟩

end PolynomialActionHighestWeight
end Classicality

end
section

namespace Classicality
namespace IwahoriTowerComparison
theorem dualC_holds₂ : Classicality.T.DualC := duality_of_conjugation locIw_holds ptsId_holds DeepTriangularDecomposition.conj_holds
theorem outerAutomorphismModules_holds : Classicality.T.OuterAutomorphismModules := outAOf_holds dualC_holds₂ locIw_holds ptsId_holds monoA_holds
theorem concreteClassicalityData_of_cellUnipotentRadicals (hUn : Classicality.T.CellUnipotentRadicals) : Classicality.T.ConcreteClassicalityData := concreteClassicalityData_of_hypotheses datum_of_iwahoriFactorization ptsId_holds locIw_holds hUn
theorem ceb (hUn : Classicality.T.CellUnipotentRadicals) : Classicality.T.ConcreteClassicalityStatement := concreteClassicalityOfInputs_holds CentralKillingStatements.mainCellAnnihilation_holds cea (concreteClassicalityData_of_cellUnipotentRadicals hUn) finIw monoA_holds twLaw_holds
theorem clS (hA : MinorLattice.ActLat) : Classicality.T.ClS :=
  classicality_at_place₂ (PolynomialActionHighestWeight.rep_holds (MinorRepresentationAssembly.minRepD_of_open hA MinorLattice.complexLatticeBasis_holds MinorLattice.wDec_holds
    (IntegralMinorAction.xiPart_holds PolynomialActionHighestWeight.minorModelIrreducible_holds))) (PolynomialActionHighestWeight.off_holds ptsId_holds locIw_holds deep_elements_act_trivially)
end IwahoriTowerComparison
end Classicality
end
section

namespace Classicality
theorem classicality_at_place : T.ClS := IwahoriTowerComparison.clS actLat_holds
theorem concreteClassicalityData_holds : T.ConcreteClassicalityData := IwahoriTowerComparison.concreteClassicalityData_of_cellUnipotentRadicals cellUnipotentRadicals_holds
theorem concreteClassicality : T.ConcreteClassicalityStatement := IwahoriTowerComparison.ceb cellUnipotentRadicals_holds
end Classicality
end
