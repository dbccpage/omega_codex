import Gln.Reciprocity.RegularWeight.Algebra.PowerSeriesVariables.CoefficientsOfProduct
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Gln.Reciprocity.RegularWeight.Algebra.PowerSeriesVariables.NilpotentEvaluation
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
section

noncomputable section
namespace ChangeOfWeight
namespace VariableZeroRestriction
open MvPowerSeries ChangeOfWeight.ShiftedPointRestriction

section
variable {A σ O : Type} [CommRing A] [CommRing O] [DecidableEq σ] {rho : A →+* MvPowerSeries σ O}
  (hrho : Function.Surjective rho) {I : Ideal A} (hI : I = RingHom.ker rho) {yA : A} {y : σ}
  (hy : rho yA = X y)

theorem kerJ (hrho : Function.Surjective rho) (hI : I = RingHom.ker rho) (hy : rho yA = X y) : I ⊔ Ideal.span {yA} =
    RingHom.ker ((Ideal.Quotient.mk (Ideal.span {(X y : MvPowerSeries σ O)})).comp rho) := by
  rw [← RingHom.comap_ker, Ideal.mk_ker, ← hy, ← Set.image_singleton, ← Ideal.map_span,
    Ideal.comap_map_of_surjective _ hrho, ← RingHom.ker_eq_comap_bot, ← hI, sup_comm]

theorem surjective_mk_span_X_comp (hrho : Function.Surjective rho) : Function.Surjective
    ((Ideal.Quotient.mk (Ideal.span {(X y : MvPowerSeries σ O)})).comp rho) :=
  Ideal.Quotient.mk_surjective.comp hrho

def quotEquivPowerSeries : A ⧸ I ≃+* MvPowerSeries σ O :=
  (Ideal.quotEquivOfEq hI).trans (RingHom.quotientKerEquivOfSurjective hrho)

def quotSupEquivPowerSeriesModX : A ⧸ (I ⊔ Ideal.span {yA}) ≃+* MvPowerSeries σ O ⧸ Ideal.span {(X y : MvPowerSeries σ O)} :=
  (Ideal.quotEquivOfEq (kerJ hrho hI hy)).trans (RingHom.quotientKerEquivOfSurjective (surjective_mk_span_X_comp hrho))

theorem quotEquivPowerSeries_mk (a : A) : quotEquivPowerSeries hrho hI (Ideal.Quotient.mk I a) = rho a := by
  simp [quotEquivPowerSeries, Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]

theorem quotSupEquivPowerSeriesModX_mk (a : A) : quotSupEquivPowerSeriesModX hrho hI hy (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (rho a) := by
  simp [quotSupEquivPowerSeriesModX, Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]

theorem quotSupEquivPowerSeriesModX_symm_mk (a : A) :
    (quotSupEquivPowerSeriesModX hrho hI hy).symm (Ideal.Quotient.mk _ (rho a)) = Ideal.Quotient.mk _ a := by
  rw [RingEquiv.symm_apply_eq, quotSupEquivPowerSeriesModX_mk]

def quotVariableCoeff (x : A ⧸ I) : ℕ → A ⧸ (I ⊔ Ideal.span {yA}) := fun k =>
  (quotSupEquivPowerSeriesModX hrho hI hy).symm (Ideal.Quotient.mk _ (variableCoeff y k (quotEquivPowerSeries hrho hI x)))

theorem quotVariableCoeff_add (x x' : A ⧸ I) : quotVariableCoeff hrho hI hy (x + x') = quotVariableCoeff hrho hI hy x + quotVariableCoeff hrho hI hy x' := by
  funext k; simp only [quotVariableCoeff, map_add, Pi.add_apply]

theorem quotVariableCoeff_variable_mul (x : A ⧸ I) (k : ℕ) :
    quotVariableCoeff hrho hI hy (Ideal.Quotient.mk I yA * x) k = if k = 0 then 0 else quotVariableCoeff hrho hI hy x (k - 1) := by
  simp only [quotVariableCoeff, map_mul, quotEquivPowerSeries_mk, hy, variable_coeff_X_mul]
  split_ifs <;> simp

theorem quotVariableCoeff_apply_zero (x : A ⧸ I) : quotVariableCoeff hrho hI hy x 0 = Ideal.Quotient.factor le_sup_left x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.factor_mk, quotVariableCoeff, quotEquivPowerSeries_mk, variable_coeff_zero_eq_setVarsZero, ← quotSupEquivPowerSeriesModX_symm_mk hrho hI hy a]
  congr 1
  rw [Ideal.Quotient.eq]
  have := sub_setVarsZero_mem_span_X y (rho a)
  rw [← neg_mem_iff (G := MvPowerSeries σ O), neg_sub] at this
  exact this

theorem quotVariableCoeff_injective : Function.Injective (quotVariableCoeff hrho hI hy) := by
  intro x x' h
  rw [← sub_eq_zero]
  have h0 : ∀ k, variableCoeff y k (quotEquivPowerSeries hrho hI (x - x')) = 0 := by
    intro k
    have hk := congrFun h k
    simp only [quotVariableCoeff] at hk
    have hk' := (quotSupEquivPowerSeriesModX hrho hI hy).symm.injective hk
    rw [Ideal.Quotient.eq, ← map_sub, ← map_sub] at hk'
    exact yFree_span y (yFree_variableCoeff y k _) hk'
  have : quotEquivPowerSeries hrho hI (x - x') = 0 := by
    rw [← ofVariableCoeffs_variableCoeff y (quotEquivPowerSeries hrho hI (x - x'))]
    ext m
    rw [coeff_ofVariableCoeffs, h0]
    simp
  exact (map_eq_zero_iff _ (quotEquivPowerSeries hrho hI).injective).1 this

theorem quotVariableCoeff_surjective : Function.Surjective (quotVariableCoeff hrho hI hy) := by
  intro u
  choose g hg using fun k => Ideal.Quotient.mk_surjective (quotSupEquivPowerSeriesModX hrho hI hy (u k))
  refine ⟨(quotEquivPowerSeries hrho hI).symm (ofVariableCoeffs y g), ?_⟩
  funext k
  simp only [quotVariableCoeff, RingEquiv.apply_symm_apply, variable_coeff_assemble_eq_setVarsZero]
  rw [RingEquiv.symm_apply_eq, ← hg k, Ideal.Quotient.eq]
  have := sub_setVarsZero_mem_span_X y (g k)
  rw [← neg_mem_iff (G := MvPowerSeries σ O), neg_sub] at this
  exact this
end

end VariableZeroRestriction
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace VariableZeroRestriction
open MvPowerSeries ChangeOfWeight.ShiftedPointRestriction

theorem variable_coeff_of_variable_free {σ O : Type} [CommRing O] (y : σ) (k : ℕ) {c : MvPowerSeries σ O} (hc : yFree y c) :
    variableCoeff y k c = if k = 0 then c else 0 := by
  by_cases hk : k = 0
  · subst hk; rw [if_pos rfl, variable_coeff_zero_eq_setVarsZero, (yFree_iff y c).1 hc]
  · rw [if_neg hk]
    ext m
    rw [coeff_variableCoeff, map_zero]
    split_ifs with hm
    · exact hc _ (by simp [hm, hk])
    · rfl

section
variable {A σ O : Type} [CommRing A] [CommRing O] [DecidableEq σ] {rho : A →+* MvPowerSeries σ O}
  (hrho : Function.Surjective rho) {I : Ideal A} (hI : I = RingHom.ker rho) {yA : A} {y : σ}
  (hy : rho yA = X y)

theorem quotVariableCoeff_mul_of_variable_free {c : A} (hc : yFree y (rho c)) (x : A ⧸ I) (k : ℕ) :
    quotVariableCoeff hrho hI hy (Ideal.Quotient.mk I c * x) k = Ideal.Quotient.mk _ c * quotVariableCoeff hrho hI hy x k := by
  simp only [quotVariableCoeff, map_mul, quotEquivPowerSeries_mk, variable_coeff_mul_of_variable_free y k hc, quotSupEquivPowerSeriesModX_symm_mk]

theorem quotVariableCoeff_mk_of_variable_free {c : A} (hc : yFree y (rho c)) :
    quotVariableCoeff hrho hI hy (Ideal.Quotient.mk I c) = fun k => if k = 0 then Ideal.Quotient.mk _ c else 0 := by
  funext k
  simp only [quotVariableCoeff, quotEquivPowerSeries_mk, variable_coeff_of_variable_free y k hc]
  split_ifs
  · exact quotSupEquivPowerSeriesModX_symm_mk hrho hI hy c
  · simp
end

theorem exists_coeff_equiv_quotient {A σ O : Type} [CommRing A] [CommRing O] [DecidableEq σ] (rho : A →+* MvPowerSeries σ O)
    (hrho : Function.Surjective rho) (I : Ideal A) (hI : I = RingHom.ker rho) (yA : A) (y : σ)
    (hy : rho yA = X y) (A₀ : Subring A) (h0 : ∀ c ∈ A₀, yFree y (rho c)) :
    ∃ e : A ⧸ I ≃+ (ℕ → A ⧸ (I ⊔ Ideal.span {yA})),
      (∀ c ∈ A₀, ∀ x k, e (Ideal.Quotient.mk I c * x) k = Ideal.Quotient.mk _ c * e x k) ∧
      (∀ x k, e (Ideal.Quotient.mk I yA * x) k = if k = 0 then 0 else e x (k - 1)) ∧
      (∀ x, e x 0 = Ideal.Quotient.factor le_sup_left x) ∧
      ∀ c ∈ A₀, e (Ideal.Quotient.mk I c) = fun k => if k = 0 then Ideal.Quotient.mk _ c else 0 := by
  let f : A ⧸ I →+ (ℕ → A ⧸ (I ⊔ Ideal.span {yA})) := AddMonoidHom.mk' (quotVariableCoeff hrho hI hy) (quotVariableCoeff_add hrho hI hy)
  refine ⟨AddEquiv.ofBijective f ⟨quotVariableCoeff_injective hrho hI hy, quotVariableCoeff_surjective hrho hI hy⟩, ?_, ?_, ?_, ?_⟩
  · intro c hc x k; exact quotVariableCoeff_mul_of_variable_free hrho hI hy (h0 c hc) x k
  · intro x k; exact quotVariableCoeff_variable_mul hrho hI hy x k
  · intro x; exact quotVariableCoeff_apply_zero hrho hI hy x
  · intro c hc; exact quotVariableCoeff_mk_of_variable_free hrho hI hy (h0 c hc)

end VariableZeroRestriction
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace VariableZeroRestriction
open MvPowerSeries MvPowerSeries.WithPiTopology ChangeOfWeight.ShiftedPointRestriction

variable {σ τ O : Type} [CommRing O] [UniformSpace O] [IsUniformAddGroup O] [IsTopologicalRing O]
  [IsLinearTopology O O] [CompleteSpace O] [T2Space O] [Finite σ] [Finite τ] [DecidableEq σ] [DecidableEq τ]

theorem homExt2 {f g : MvPowerSeries σ O →+* MvPowerSeries τ O} (hf : Continuous f) (hg : Continuous g)
    (hC : ∀ c, f (C c) = g (C c)) (hX : ∀ s, f (X s) = g (X s)) : f = g := by
  have h2 : f.comp (MvPolynomial.coeToMvPowerSeries.ringHom) = g.comp (MvPolynomial.coeToMvPowerSeries.ringHom) :=
    MvPolynomial.ringHom_ext (fun c => by simpa using hC c) (fun s => by simpa using hX s)
  have h3 : (f : MvPowerSeries σ O → MvPowerSeries τ O) ∘ MvPolynomial.toMvPowerSeries =
      (g : MvPowerSeries σ O → MvPowerSeries τ O) ∘ MvPolynomial.toMvPowerSeries := by
    funext p; exact RingHom.congr_fun h2 p
  ext1 x
  exact congrFun (denseRange_toMvPowerSeries.equalizer hf hg h3) x

theorem specialisation_setVarsZero_comm (V : Finset σ) (b : σ → O) (e : τ ≃ {s // s ∉ V}) (hb : ∀ s, IsTopologicallyNilpotent (b s))
    (jy : σ) (hjy : jy ∉ V) (f : MvPowerSeries σ O) :
    evalToComplementRingHom V b e hb (setVariablesZero {jy} f) = setVariablesZero {e.symm ⟨jy, hjy⟩} (evalToComplementRingHom V b e hb f) := by
  have := homExt2 (f := (evalToComplementRingHom V b e hb).comp (setVariablesZero {jy})) (g := (setVariablesZero {e.symm ⟨jy, hjy⟩}).comp (evalToComplementRingHom V b e hb))
    ((rho_cont V b e hb).comp (continuous_setVariablesZero _)) ((continuous_setVariablesZero _).comp (rho_cont V b e hb))
    (fun c => by simp only [RingHom.comp_apply, setVariablesZero_C, rho_C]) (fun s => by
      rw [RingHom.comp_apply, RingHom.comp_apply, setVariablesZero_X, rho_X]
      by_cases hs : s = jy
      · subst hs
        rw [if_pos (Finset.mem_singleton_self _), map_zero, rhoPt, dif_neg hjy, setVariablesZero_X,
          if_pos (Finset.mem_singleton_self _)]
      · rw [if_neg (by simpa using hs), rho_X, rhoPt]
        split_ifs with hV
        · rw [setVariablesZero_C]
        · rw [setVariablesZero_X, if_neg]
          rw [Finset.mem_singleton]
          intro h
          apply hs
          have := congrArg (fun t => (e t).1) h
          simpa using this)
  exact RingHom.congr_fun this f

end VariableZeroRestriction
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace VariableZeroRestriction
open MvPowerSeries IsLocalRing ChangeOfWeight.ShiftedPointRestriction

variable {σ O : Type} [CommRing O] [IsLocalRing O] [DecidableEq σ] [IsLocalRing (MvPowerSeries σ O)]

theorem constantCoeff_setVarsZero (y : σ) (x : MvPowerSeries σ O) : constantCoeff (setVariablesZero {y} x) = constantCoeff x := by
  classical
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_setVariablesZero,
    if_pos (exponentVanishesOn_zero _)]

theorem setVarsZero_mem_maximalIdeal (y : σ) {x : MvPowerSeries σ O} (hx : x ∈ maximalIdeal (MvPowerSeries σ O)) :
    setVariablesZero {y} x ∈ maximalIdeal (MvPowerSeries σ O) := by
  rw [mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
  rwa [isUnit_iff_constantCoeff, constantCoeff_setVarsZero, ← isUnit_iff_constantCoeff]

theorem X_mem_max (y : σ) : (X y : MvPowerSeries σ O) ∈ maximalIdeal (MvPowerSeries σ O) := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, constantCoeff_X]
  exact not_isUnit_zero

theorem exists_variable_free_add_X_mul_of_mem_pow (y : σ) (i : ℕ) (m : MvPowerSeries σ O) (hm : m ∈ maximalIdeal (MvPowerSeries σ O) ^ i) :
    ∃ b, yFree y b ∧ b ∈ maximalIdeal (MvPowerSeries σ O) ^ i ∧ ∃ c, m = b + X y * c := by
  have hmap : Ideal.map (setVariablesZero {y}) (maximalIdeal (MvPowerSeries σ O)) ≤ maximalIdeal (MvPowerSeries σ O) :=
    Ideal.map_le_iff_le_comap.2 fun x hx => setVarsZero_mem_maximalIdeal y hx
  refine ⟨setVariablesZero {y} m, variable_free_setVarsZero y m, ?_, ?_⟩
  · have h1 : setVariablesZero {y} m ∈ Ideal.map (setVariablesZero {y}) (maximalIdeal (MvPowerSeries σ O) ^ i) :=
      Ideal.mem_map_of_mem _ hm
    rw [Ideal.map_pow] at h1
    exact Ideal.pow_right_mono hmap i h1
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (sub_setVarsZero_mem_span_X y m)
    exact ⟨c, by rw [mul_comm, hc, add_sub_cancel]⟩

end VariableZeroRestriction
end ChangeOfWeight
end
end
