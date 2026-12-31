import Mathlib
import Gln.AbelianVarieties.IsogenyEstimate.Statement
import Gln.AbelianVarieties.IsogenyEstimate.GeneralLemmas.HeightFieldIndependence
import Gln.ZilberPink.Modular.ModularTorusHeights.Statement
import Gln.ZilberPink.ModularCurves.JInvariant.Lemmas
import Gln.ZilberPink.ModularCurves.GeneralField.FinitenessAlgebraicity
import Gln.ZilberPink.ModularCurves.GeneralField.DescentMain
import Gln.ZilberPink.ModularCurves.GeneralField.ModularRelationAlgebraic
import Gln.ZilberPink.Modular.ModularTorusHeights.HeightLemmas
import Gln.ZilberPink.Modular.ModularTorusHeights.Main
import Gln.ZilberPink.Modular.ModularTorusHeights.ModularPolynomial
import Gln.ZilberPink.Modular.ModularTorusHeights.IsogenyHeight

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.MixedModularTorusHeights.CurveHeightBounds

open IntermediateField Polynomial Height

noncomputable section

theorem logHeight_le_sum_fintype {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*}
    [Fintype ι] (r : ι → K) : logHeight r ≤ ∑ i, logHeight₁ (r i) := by
  classical
  let e := Fintype.equivFin ι
  have h1 := ZilberPinkModular.MixedModularTorusHeights.H0Rest.logHeight_le_sum (r ∘ e.symm)
  rw [logHeight_comp_equiv] at h1
  have h2 : ∑ i : Fin (Fintype.card ι), logHeight₁ ((r ∘ e.symm) i) = ∑ i, logHeight₁ (r i) :=
    Equiv.sum_comp e.symm (fun i => logHeight₁ (r i))
  linarith

theorem logHeight_powers_le {K : Type*} [Field K] [AdmissibleAbsValues K] (δ : ℕ) (φ : K) :
    logHeight (fun j : Fin (δ + 1) => φ ^ (j : ℕ)) ≤ δ * logHeight₁ φ := by
  classical
  let x : Fin δ → Fin 2 → K := fun _ => ![φ, 1]
  have hx : ∀ a, x a ≠ 0 := fun a h0 =>
    (one_ne_zero : (1 : K) ≠ 0) (by simpa [x] using congrFun h0 1)
  let f : Fin (δ + 1) → (Fin δ → Fin 2) := fun j a => if (a : ℕ) < j then 0 else 1
  have hT : (fun I : Fin δ → Fin 2 ↦ ∏ a, x a (I a)) ∘ f =
      fun j : Fin (δ + 1) => φ ^ (j : ℕ) := by
    ext j
    have hj := j.isLt
    have e1 : ∀ a : Fin δ, x a (f j a) = if (a : ℕ) < j then φ else 1 := by
      intro a
      simp only [x, f]
      split_ifs <;> rfl
    simp only [Function.comp_apply, e1]
    rw [Fin.prod_univ_eq_prod_range (fun a => if a < (j : ℕ) then φ else 1) δ, Finset.prod_ite,
      Finset.prod_const, Finset.prod_const_one, mul_one]
    have hf : (Finset.range δ).filter (fun a => a < (j : ℕ)) = Finset.range j := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, Finset.card_range]
  have h1 := logHeight_comp_le f (fun I : Fin δ → Fin 2 ↦ ∏ a, x a (I a))
  rw [hT, logHeight_fun_prod_eq hx] at h1
  simpa [x, logHeight₁_eq_logHeight] using h1

theorem logHeight₁_root_linear {K : Type*} [Field K] [AdmissibleAbsValues K] (d δ : ℕ)
    (hd : 1 ≤ d) (A : Fin (d + 1) × Fin (δ + 1) → K) (φ y : K)
    (hr : ∑ j : Fin (δ + 1), A (Fin.last d, j) * φ ^ (j : ℕ) ≠ 0)
    (h : ∑ i : Fin (d + 1), (∑ j : Fin (δ + 1), A (i, j) * φ ^ (j : ℕ)) * y ^ (i : ℕ) = 0) :
    logHeight₁ y ≤ (totalWeight K : ℝ) * Real.log d + (totalWeight K : ℝ) * Real.log (δ + 1) +
      ∑ ij, logHeight₁ (A ij) + δ * logHeight₁ φ := by
  let r : Fin (d + 1) → K := fun i => ∑ j : Fin (δ + 1), A (i, j) * φ ^ (j : ℕ)
  have hmh := ZilberPinkModular.MixedModularTorusHeights.H0Rest.mulHeight₁_root_le d hd r hr y h
  have hdpos : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have h1 : logHeight₁ y ≤ Real.log ((d : ℝ) ^ totalWeight K * mulHeight r) :=
    Real.log_le_log (mulHeight₁_pos _) hmh
  rw [Real.log_mul (pow_ne_zero _ hdpos) (mulHeight_ne_zero r), Real.log_pow,
    ← logHeight_eq_log_mulHeight] at h1
  have h2 : logHeight r ≤ totalWeight K * Real.log (Nat.card (Fin (δ + 1))) + logHeight A +
      logHeight (fun j : Fin (δ + 1) => φ ^ (j : ℕ)) :=
    logHeight_linearMap_apply_le A (fun j : Fin (δ + 1) => φ ^ (j : ℕ))
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h2
  have h3 := logHeight_le_sum_fintype A
  have h4 := logHeight_powers_le δ φ
  linarith

end

end ZilberPinkModular.MixedModularTorusHeights.CurveHeightBounds

namespace ZilberPinkModular.MixedModularTorusHeights.CurveHeightBounds

open IntermediateField Polynomial Height

noncomputable section

theorem evalEval_eq_eval_map (φ y : ℂ) (G : Polynomial (Polynomial ℂ)) :
    Polynomial.evalEval φ y G = (G.map (Polynomial.evalRingHom φ)).eval y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.evalEval_add, hp, hq, Polynomial.map_add, Polynomial.eval_add]
  | monomial n a => simp [Polynomial.evalEval]

theorem H5_holds : ZilberPinkModular.MixedModularTorusHeights.H5 := by
  intro G δ halg hdeg
  classical
  refine ⟨Real.log ((G.natDegree : ℝ) + 1) + Real.log ((δ : ℝ) + 1) +
    ∑ i ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
      IsogenyEstimate.hgt ((G.coeff i).coeff j), ?_⟩
  intro φ y hφ hroot hne
  set f := G.map (Polynomial.evalRingHom φ) with hf
  have hcoef : ∀ i, f.coeff i = ∑ j ∈ Finset.range (δ + 1), (G.coeff i).coeff j * φ ^ j := by
    intro i
    rw [hf, Polynomial.coeff_map, Polynomial.coe_evalRingHom,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg i))]
  have hfy : f.eval y = 0 := by rw [← evalEval_eq_eval_map]; exact hroot
  have hfdeg : f.natDegree ≤ G.natDegree := Polynomial.natDegree_map_le
  have hd : 1 ≤ f.natDegree := by
    by_contra h0
    have h00 : f.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h00
    rw [hC, Polynomial.eval_C] at hfy
    apply hne
    rw [hC, hfy, map_zero]
  have hmemF : ∀ L : IntermediateField ℚ ℂ, φ ∈ L →
      (∀ i, i ≤ G.natDegree → ∀ j, j ≤ δ → (G.coeff i).coeff j ∈ L) → ∀ n, f.coeff n ∈ L := by
    intro L hφL hgL n
    by_cases hn : n ≤ G.natDegree
    · rw [hcoef]
      exact sum_mem fun j hj => mul_mem (hgL n hn j (by
        have := Finset.mem_range.mp hj; omega)) (pow_mem hφL _)
    · rw [hf, Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      exact zero_mem _
  let T : Finset ℂ := insert φ ((Finset.range (G.natDegree + 1) ×ˢ Finset.range (δ + 1)).image
    (fun ij : ℕ × ℕ => (G.coeff ij.1).coeff ij.2))
  have hTalg : ∀ z ∈ T, IsAlgebraic ℚ z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hφ
    · obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp hz
      exact halg _ _
  have hTmem : ∀ L : IntermediateField ℚ ℂ, (∀ z ∈ T, z ∈ L) →
      ∀ i, i ≤ G.natDegree → ∀ j, j ≤ δ → (G.coeff i).coeff j ∈ L := by
    intro L hL i hi j hj
    have hij : ((i, j) : ℕ × ℕ) ∈ Finset.range (G.natDegree + 1) ×ˢ Finset.range (δ + 1) :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    exact hL _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun ij : ℕ × ℕ => (G.coeff ij.1).coeff ij.2) hij))
  obtain ⟨F0, hF0, hm0⟩ := ZilberPinkModular.MixedModularTorusHeights.H0Rest.exists_nf T hTalg
  have hyalg : IsAlgebraic ℚ y := by
    have : Algebra.IsAlgebraic ℚ F0 := Algebra.IsAlgebraic.of_finite ℚ F0
    have hlift : f ∈ Polynomial.lifts (algebraMap F0 ℂ) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨f.coeff n, hmemF F0 (hm0 φ (Finset.mem_insert_self _ _)) (hTmem F0 hm0) n⟩, rfl⟩
    obtain ⟨g, hg⟩ := (Polynomial.mem_lifts f).mp hlift
    have hg0 : g ≠ 0 := by
      rintro rfl
      apply hne
      rw [← hg, Polynomial.map_zero]
    have halg' : IsAlgebraic F0 y :=
      ⟨g, hg0, by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hg, hfy]⟩
    exact IsAlgebraic.restrictScalars ℚ halg'
  obtain ⟨F, hF, hm⟩ := ZilberPinkModular.MixedModularTorusHeights.H0Rest.exists_nf (insert y T) (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hyalg
    · exact hTalg z hz)
  have : NumberField F := {}
  have hmT : ∀ z ∈ T, z ∈ F := fun z hz => hm z (Finset.mem_insert_of_mem hz)
  have hgF := hTmem F hmT
  set d := f.natDegree with hdd
  have hA1 : ∀ i : Fin (d + 1), (i : ℕ) ≤ G.natDegree := fun i => by
    have := i.isLt
    omega
  have hA2 : ∀ j : Fin (δ + 1), (j : ℕ) ≤ δ := fun j => Nat.lt_succ_iff.mp j.isLt
  let A : Fin (d + 1) × Fin (δ + 1) → F := fun ij =>
    ⟨(G.coeff ij.1).coeff ij.2, hgF _ (hA1 ij.1) _ (hA2 ij.2)⟩
  let φ' : F := ⟨φ, hmT φ (Finset.mem_insert_self _ _)⟩
  let y' : F := ⟨y, hm y (Finset.mem_insert_self _ _)⟩
  have hrow : ∀ i : Fin (d + 1),
      algebraMap F ℂ (∑ j : Fin (δ + 1), A (i, j) * φ' ^ (j : ℕ)) = f.coeff i := by
    intro i
    rw [map_sum, hcoef, ← Fin.sum_univ_eq_sum_range (fun j => (G.coeff i).coeff j * φ ^ j)]
    simp only [map_mul, map_pow]
    rfl
  have hr : ∑ j : Fin (δ + 1), A (Fin.last d, j) * φ' ^ (j : ℕ) ≠ 0 := by
    intro h0
    have h1 := hrow (Fin.last d)
    rw [h0, map_zero, Fin.val_last] at h1
    exact hne (Polynomial.leadingCoeff_eq_zero.mp h1.symm)
  have hsum : ∑ i : Fin (d + 1), (∑ j : Fin (δ + 1), A (i, j) * φ' ^ (j : ℕ)) * y' ^ (i : ℕ) = 0 := by
    apply (algebraMap F ℂ).injective
    rw [map_sum, map_zero]
    simp only [map_mul, map_pow, hrow]
    rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hfy
    exact hfy
  have hL := logHeight₁_root_linear d δ hd A φ' y' hr hsum
  rw [ZilberPinkModular.MixedModularTorusHeights.H0Rest.totalWeight_eq_real F] at hL
  have hn := ZilberPinkModular.MixedModularTorusHeights.H0Rest.finrank_pos_real F
  set n : ℝ := (Module.finrank ℚ F : ℝ) with hndef
  have hy : IsogenyEstimate.hgt y = logHeight₁ y' / n := ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_algebraMap_eq_logHeight_div_finrank F y'
  have hφh : IsogenyEstimate.hgt φ = logHeight₁ φ' / n := ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_algebraMap_eq_logHeight_div_finrank F φ'
  have hAh : ∀ ij, IsogenyEstimate.hgt ((G.coeff ij.1).coeff ij.2) = logHeight₁ (A ij) / n :=
    fun ij => ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_algebraMap_eq_logHeight_div_finrank F (A ij)
  have key : IsogenyEstimate.hgt y ≤ Real.log d + Real.log (δ + 1) +
      ∑ ij : Fin (d + 1) × Fin (δ + 1), IsogenyEstimate.hgt ((G.coeff ij.1).coeff ij.2) + δ * IsogenyEstimate.hgt φ := by
    rw [hy, hφh, Finset.sum_congr rfl (fun ij _ => hAh ij), ← Finset.sum_div]
    have e1 := div_le_div_of_nonneg_right hL hn.le
    have e2 : (n * Real.log d + n * Real.log (δ + 1) + ∑ ij, logHeight₁ (A ij) +
        δ * logHeight₁ φ') / n = Real.log d + Real.log (δ + 1) + (∑ ij, logHeight₁ (A ij)) / n +
        δ * (logHeight₁ φ' / n) := by
      rw [add_div, add_div, add_div, mul_div_cancel_left₀ _ hn.ne',
        mul_div_cancel_left₀ _ hn.ne', mul_div_assoc]
    linarith
  have hlogd : Real.log d ≤ Real.log ((G.natDegree : ℝ) + 1) := by
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < d))
    have : (d : ℝ) ≤ G.natDegree := by exact_mod_cast hfdeg
    linarith
  have hsumle : ∑ ij : Fin (d + 1) × Fin (δ + 1), IsogenyEstimate.hgt ((G.coeff ij.1).coeff ij.2) ≤
      ∑ i ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        IsogenyEstimate.hgt ((G.coeff i).coeff j) := by
    have inner : ∀ i : ℕ, ∑ j : Fin (δ + 1), IsogenyEstimate.hgt ((G.coeff i).coeff j) =
        ∑ j ∈ Finset.range (δ + 1), IsogenyEstimate.hgt ((G.coeff i).coeff j) :=
      fun i => Fin.sum_univ_eq_sum_range (fun j => IsogenyEstimate.hgt ((G.coeff i).coeff j)) (δ + 1)
    rw [Fintype.sum_prod_type]
    dsimp only
    simp only [inner]
    rw [Fin.sum_univ_eq_sum_range
      (fun i => ∑ j ∈ Finset.range (δ + 1), IsogenyEstimate.hgt ((G.coeff i).coeff j)) (d + 1)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    · intro i _ _
      exact Finset.sum_nonneg fun j _ => ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_nonneg_of_isAlgebraic _ (halg _ _)
  linarith

end

end ZilberPinkModular.MixedModularTorusHeights.CurveHeightBounds

namespace ZilberPinkModular.MixedModularTorusHeights.CurveHeightBounds

open ZilberPinkModular

noncomputable section

theorem isAlgebraic_algebraMap_algebraicClosure (z : ZilberPinkModularCurves.Qb) : IsAlgebraic ℚ (algebraMap ZilberPinkModularCurves.Qb ℂ z) :=
  mem_algebraicClosure_iff.1 z.2

theorem mem_VG_of_mem_VoQ {n k : ℕ} (p : Ideal (ModularTorusPolynomialRing n k)) (P : Fin n ⊕ Fin k → ℂ) (hP : P ∈ OpenAlgebraicPoints p) :
    P ∈ ModularTorusZeroSet p := by
  obtain ⟨Q, hQ, -, rfl⟩ := hP
  intro F hF
  have h1 : MvPolynomial.aeval (fun v => algebraMap ZilberPinkModularCurves.Qb ℂ (Q v)) F =
      algebraMap ZilberPinkModularCurves.Qb ℂ (MvPolynomial.eval Q F) := by
    rw [MvPolynomial.aeval_def]
    show _ = algebraMap ZilberPinkModularCurves.Qb ℂ (MvPolynomial.eval₂ (RingHom.id _) Q F)
    rw [MvPolynomial.eval₂_comp_left]
    rfl
  rw [h1, hQ F hF, map_zero]

theorem isAlgebraic_coord_of_mem_VoQ {n k : ℕ} (p : Ideal (ModularTorusPolynomialRing n k)) (P : Fin n ⊕ Fin k → ℂ) (hP : P ∈ OpenAlgebraicPoints p)
    (w : Fin n ⊕ Fin k) : IsAlgebraic ℚ (P w) := by
  obtain ⟨Q, -, -, rfl⟩ := hP
  exact isAlgebraic_algebraMap_algebraicClosure (Q w)

theorem aeval_X_not_mem {n k : ℕ} (p : Ideal (ModularTorusPolynomialRing n k)) (hp : p.IsPrime) (v : Fin n ⊕ Fin k)
    (hv : v ∈ NonconstantCoordinates p) (w : Polynomial ZilberPinkModularCurves.Qb) (hw : w ≠ 0) :
    Polynomial.aeval (MvPolynomial.X v : ModularTorusPolynomialRing n k) w ∉ p := by
  have hv' : ∀ a : ZilberPinkModularCurves.Qb, (MvPolynomial.X v - MvPolynomial.C a : ModularTorusPolynomialRing n k) ∉ p := hv
  intro hwQ
  rw [(IsAlgClosed.splits w).eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map] at hwQ
  rcases hp.mem_or_mem hwQ with h | h
  · apply hp.ne_top
    refine p.eq_top_of_isUnit_mem h ?_
    rw [Polynomial.aeval_C]
    exact (isUnit_iff_ne_zero.2 (Polynomial.leadingCoeff_ne_zero.2 hw)).map _
  · obtain ⟨q, hq, hqQ⟩ := (hp.multiset_prod_mem_iff_exists_mem _).1 h
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hq
    exact hv' r (by simpa using hqQ)

def relPoly (w0 : Polynomial ZilberPinkModularCurves.Qb) (G0 : Polynomial (Polynomial ZilberPinkModularCurves.Qb)) :
    Polynomial (Polynomial ZilberPinkModularCurves.Qb) :=
  Polynomial.C w0 - Polynomial.X * G0

theorem H4_one (hCT : CurveElimination) (hFZ : FZ) (h5 : H5) {n k : ℕ} (p : Ideal (ModularTorusPolynomialRing n k)) (hp : IsModularTorusCurve p)
    (v : Fin n ⊕ Fin k) (hv : v ∈ NonconstantCoordinates p) (w : Fin n ⊕ Fin k) :
    ∃ (δ : ℕ) (C : ℝ) (E : Set (Fin n ⊕ Fin k → ℂ)), E.Finite ∧
      ∀ P ∈ OpenAlgebraicPoints p, P ∉ E → IsogenyEstimate.hgt (P w) ≤ δ * IsogenyEstimate.hgt (P v) + C := by
  classical
  by_cases hw : (MvPolynomial.X w : ModularTorusPolynomialRing n k) ∈ p
  · refine ⟨0, IsogenyEstimate.hgt (0 : ℂ), ∅, Set.finite_empty, fun P hP _ => ?_⟩
    have h0 : P w = 0 := by
      have := mem_VG_of_mem_VoQ p P hP _ hw
      simpa using this
    rw [h0]
    simp
  · obtain ⟨w0, G0, hw0, hG⟩ := hCT n k p hp v hv (MvPolynomial.X w) hw
    let H : Polynomial (Polynomial ℂ) :=
      (relPoly w0 G0).map (Polynomial.mapRingHom (algebraMap ZilberPinkModularCurves.Qb ℂ))
    let δ := H.support.sup fun i => (H.coeff i).natDegree
    have halg : ∀ i j : ℕ, IsAlgebraic ℚ ((H.coeff i).coeff j) := by
      intro i j
      simp only [H, Polynomial.coeff_map, Polynomial.coe_mapRingHom]
      exact isAlgebraic_algebraMap_algebraicClosure _
    have hdeg : ∀ i : ℕ, (H.coeff i).natDegree ≤ δ := by
      intro i
      by_cases hi : i ∈ H.support
      · exact Finset.le_sup (f := fun i => (H.coeff i).natDegree) hi
      · rw [Polynomial.notMem_support_iff.mp hi]
        simp
    obtain ⟨C, hC⟩ := h5 H δ halg hdeg
    have hF := aeval_X_not_mem p hp.1 v hv w0 hw0
    refine ⟨δ, C, {P | P ∈ ModularTorusZeroSet p ∧ MvPolynomial.aeval P
      (Polynomial.aeval (MvPolynomial.X v : ModularTorusPolynomialRing n k) w0) = 0}, (hFZ n k p hp _ hF).1, ?_⟩
    intro P hP hPE
    have hPG := mem_VG_of_mem_VoQ p P hP
    have hwv : Polynomial.aeval (P v) w0 ≠ 0 := by
      intro h0
      apply hPE
      refine ⟨hPG, ?_⟩
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
      exact h0
    have hrel := hPG _ hG
    rw [ZilberPinkModular.MixedModularTorusHeights.DimensionOneContraction.eval_rel, MvPolynomial.aeval_X] at hrel
    have hroot : Polynomial.evalEval (P v) (P w) H = 0 := by
      simp only [H]
      rw [ZilberPinkModular.MixedModularTorusHeights.DimensionOneContraction.evalEval_map']
      simp only [relPoly, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, Polynomial.coe_eval₂RingHom]
      rw [← Polynomial.aeval_def]
      exact hrel
    have hne : H.map (Polynomial.evalRingHom (P v)) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q => q.coeff 0) h0
      simp only [H, relPoly, Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coe_mapRingHom,
        Polynomial.coe_evalRingHom, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
        Polynomial.coeff_X_mul_zero, sub_zero, Polynomial.eval_map] at h1
      apply hwv
      rw [Polynomial.aeval_def]
      exact h1
    exact hC (P v) (P w) (isAlgebraic_coord_of_mem_VoQ p P hP v) hroot hne

theorem H4_of (hCT : CurveElimination) (hFZ : FZ) (h5 : H5) : ZilberPinkModular.MixedModularTorusHeights.H4 := by
  intro n k p hp v hv
  classical
  choose δ C E hE hb using fun w => H4_one hCT hFZ h5 p hp v hv w
  have hS : 0 ≤ ∑ w, ((δ w : ℝ) + |C w|) :=
    Finset.sum_nonneg fun w _ => add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  refine ⟨∑ w, ((δ w : ℝ) + |C w|) + 1, ⋃ w, E w, by linarith, Set.finite_iUnion hE, ?_⟩
  intro P hP hPE w
  have hPw : P ∉ E w := fun h => hPE (Set.mem_iUnion.mpr ⟨w, h⟩)
  have h1 := hb w P hP hPw
  have h0 : 0 ≤ IsogenyEstimate.hgt (P v) := ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_nonneg_of_isAlgebraic _ (isAlgebraic_coord_of_mem_VoQ p P hP v)
  have hle : (δ w : ℝ) + |C w| ≤ ∑ w, ((δ w : ℝ) + |C w|) :=
    Finset.single_le_sum (f := fun w => (δ w : ℝ) + |C w|)
      (fun w _ => add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (Finset.mem_univ w)
  have hCw := le_abs_self (C w)
  have e1 := mul_nonneg (sub_nonneg.mpr hle) (by linarith : (0 : ℝ) ≤ IsogenyEstimate.hgt (P v) + 1)
  have e2 := mul_nonneg (abs_nonneg (C w)) h0
  have e3 : (0 : ℝ) ≤ δ w := Nat.cast_nonneg _
  nlinarith

end

end ZilberPinkModular.MixedModularTorusHeights.CurveHeightBounds

namespace ZilberPinkModular.MixedModularTorusHeights.CurveHeightBounds

theorem H4_holds : ZilberPinkModular.MixedModularTorusHeights.H4 := H4_of ZilberPinkModular.MixedModularTorusHeights.DimensionOneContraction.curveElimination_holds ZilberPinkModular.MixedModularTorusHeights.DimensionOneContraction.FZ_holds H5_holds

end ZilberPinkModular.MixedModularTorusHeights.CurveHeightBounds

namespace ZilberPinkModular.MixedModularTorusHeights.CurveHeightBounds

open Polynomial

noncomputable section

theorem alg_mem (z : ℂ) : IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.symm

theorem hgt_one_complex : IsogenyEstimate.hgt (1 : ℂ) = 0 := by
  have h := ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_zpow_eq_abs_mul (1 : ℂ) 0 isAlgebraic_one
  simpa using h

theorem height_pow_le_mul (u : ℂ) (j : ℕ) (hu : IsAlgebraic ℚ u) : IsogenyEstimate.hgt (u ^ j) ≤ j * IsogenyEstimate.hgt u := by
  have h := ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_zpow_eq_abs_mul u (j : ℤ) hu
  rw [zpow_natCast] at h
  rw [h]
  simp

theorem height_multiset_prod_le_sum (s : Multiset ℂ) (hs : ∀ z ∈ s, IsAlgebraic ℚ z) :
    IsogenyEstimate.hgt s.prod ≤ (s.map IsogenyEstimate.hgt).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [hgt_one_complex]
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ z ∈ s, IsAlgebraic ℚ z := fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    have hp : IsAlgebraic ℚ s.prod := by
      rw [alg_mem]
      exact multiset_prod_mem s fun z hz => (alg_mem z).1 (hs' z hz)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    have := ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_mul_le_add a s.prod ha hp
    linarith [ih hs']

theorem height_natCast_le_add_one (a : ℕ) : IsogenyEstimate.hgt (a : ℂ) ≤ (a : ℝ) + 1 := by
  have h1 := ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_ratCast_eq_logHeight (a : ℚ)
  have h2 := ZilberPinkModular.MixedModularTorusHeights.H0Rest.logHeight₁_intCast_le (a : ℤ) (a + 1) (by simp) (by omega)
  have e1 : (((a : ℚ)) : ℂ) = (a : ℂ) := Rat.cast_natCast a
  have e2 : ((a : ℤ) : ℚ) = (a : ℚ) := Int.cast_natCast a
  rw [e1] at h1
  rw [e2] at h2
  rw [h1]
  have h3 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((a + 1 : ℕ) : ℝ))
  push_cast at h2 h3
  linarith

theorem natDegree_det_le {m : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial ℂ)) (D : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ D) : M.det.natDegree ≤ m * D := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin m, D := Finset.sum_le_sum fun i _ => h _ _
    _ = m * D := by simp

theorem natDegree_resultant_le (f g : Polynomial (Polynomial ℂ)) (D : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ D) (hg : ∀ i, (g.coeff i).natDegree ≤ D) :
    (Polynomial.resultant f g).natDegree ≤ (f.natDegree + g.natDegree) * D := by
  unfold Polynomial.resultant
  apply natDegree_det_le
  intro i j
  simp only [Polynomial.sylvester, Matrix.of_apply]
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [Fin.addCases_left]
    split_ifs
    · exact hg _
    · simp
  | right j₁ =>
    simp only [Fin.addCases_right]
    split_ifs
    · exact hf _
    · simp

theorem resultant_eval (Φ G : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic) (a : ℂ) :
    (Polynomial.resultant Φ G).eval a =
      ((Φ.map (evalRingHom a)).roots.map fun y => evalEval a y G).prod := by
  have hm : (Φ.map (evalRingHom a)).natDegree = Φ.natDegree := hΦ.natDegree_map _
  have h1 : (evalRingHom a) (Polynomial.resultant Φ G Φ.natDegree G.natDegree) =
      Polynomial.resultant (Φ.map (evalRingHom a)) (G.map (evalRingHom a)) Φ.natDegree
        G.natDegree := (Polynomial.resultant_map_map Φ G Φ.natDegree G.natDegree _).symm
  rw [← coe_evalRingHom, h1]
  conv_lhs => rw [← hm]
  rw [Polynomial.resultant_eq_prod_eval _ _ _ natDegree_map_le (IsAlgClosed.splits _),
    (hΦ.map _).leadingCoeff, one_pow, one_mul]
  congr 1
  apply Multiset.map_congr rfl
  intro y _
  exact (evalEval_eq_eval_map a y G).symm

theorem roots_mem (Φ : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic) (a y : ℂ) :
    y ∈ (Φ.map (evalRingHom a)).roots ↔ evalEval a y Φ = 0 := by
  rw [Polynomial.mem_roots (hΦ.map _).ne_zero, Polynomial.IsRoot.def, evalEval_eq_eval_map]

theorem resultant_eval_zero (Φ G : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic) (x y : ℂ)
    (h1 : evalEval x y Φ = 0) (h2 : evalEval x y G = 0) :
    (Polynomial.resultant Φ G).eval x = 0 := by
  rw [resultant_eval Φ G hΦ]
  apply Multiset.prod_eq_zero
  exact Multiset.mem_map.mpr ⟨y, (roots_mem Φ hΦ x y).mpr h1, h2⟩

theorem common_zero_of_resultant_eq_zero (Φ G : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic)
    (h0 : Polynomial.resultant Φ G = 0) (a : ℂ) :
    ∃ y : ℂ, evalEval a y Φ = 0 ∧ evalEval a y G = 0 := by
  have h := resultant_eval Φ G hΦ a
  rw [h0, eval_zero] at h
  obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h.symm)
  exact ⟨y, (roots_mem Φ hΦ a y).mp hy, hy0⟩

theorem resultant_diag_ne (N : ℕ) (hN : 2 ≤ N) (Φ : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic)
    (hiff : ∀ x y : ℂ, evalEval x y Φ = 0 ↔ ZilberPinkModularCurves.ModRel N x y) :
    Polynomial.resultant Φ (Polynomial.X - Polynomial.C Polynomial.X) ≠ 0 := by
  intro h0
  have hall : ∀ a : ℂ, ZilberPinkModularCurves.ModRel N a a := by
    intro a
    obtain ⟨y, h1, h2⟩ := common_zero_of_resultant_eq_zero Φ _ hΦ h0 a
    have hy : y = a := by
      simp only [evalEval_sub, evalEval_X, evalEval_C, eval_X] at h2
      exact sub_eq_zero.mp h2
    rw [hy] at h1
    exact (hiff a a).mp h1
  have hfin := ZilberPinkModularCurves.C.modularRelSelfFinite_holds N hN
  have : {x : ℂ | ZilberPinkModularCurves.ModRel N x x} = Set.univ := Set.eq_univ_of_forall hall
  rw [this] at hfin
  exact Set.infinite_univ hfin

end

end ZilberPinkModular.MixedModularTorusHeights.CurveHeightBounds

namespace ZilberPinkModular.MixedModularTorusHeights.CurveHeightBounds

open Polynomial

noncomputable section

theorem evalEval_le (G : Polynomial (Polynomial ℂ)) (δ : ℕ)
    (halg : ∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) (hdeg : ∀ i, (G.coeff i).natDegree ≤ δ)
    (a y : ℂ) (ha : IsAlgebraic ℚ a) (hy : IsAlgebraic ℚ y) :
    IsAlgebraic ℚ (evalEval a y G) ∧
    IsogenyEstimate.hgt (evalEval a y G) ≤ Real.log ((G.natDegree : ℝ) + 1) +
      ((G.natDegree : ℝ) + 1) * Real.log ((δ : ℝ) + 1) +
      (∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        IsogenyEstimate.hgt ((G.coeff l).coeff j)) +
      ((G.natDegree : ℝ) + 1) * ((δ : ℝ) + 1) * (δ * IsogenyEstimate.hgt a + G.natDegree * IsogenyEstimate.hgt y) := by
  classical
  set n := G.natDegree with hn
  have hterm_alg : ∀ l j : ℕ, IsAlgebraic ℚ ((G.coeff l).coeff j * a ^ j * y ^ l) := fun l j =>
    (alg_mem _).2 (mul_mem (mul_mem ((alg_mem _).1 (halg l j)) (pow_mem ((alg_mem _).1 ha) _))
      (pow_mem ((alg_mem _).1 hy) _))
  have hS_alg : ∀ l : ℕ, IsAlgebraic ℚ
      (∑ j ∈ Finset.range (δ + 1), (G.coeff l).coeff j * a ^ j * y ^ l) := fun l =>
    (alg_mem _).2 (sum_mem fun j _ => (alg_mem _).1 (hterm_alg l j))
  have heq : evalEval a y G = ∑ l ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (δ + 1),
      (G.coeff l).coeff j * a ^ j * y ^ l := by
    rw [evalEval_eq_eval_map, eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coeff_map, coe_evalRingHom, eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg l)),
      Finset.sum_mul]
  have ha0 := ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_nonneg_of_isAlgebraic a ha
  have hy0 := ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_nonneg_of_isAlgebraic y hy
  refine ⟨heq ▸ (alg_mem _).2 (sum_mem fun l _ => (alg_mem _).1 (hS_alg l)), ?_⟩
  rw [heq]
  have h1 := ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_sum_le_log_card_add (Finset.range (n + 1)) _ (fun l _ => hS_alg l)
  have h2 : ∀ l ∈ Finset.range (n + 1),
      IsogenyEstimate.hgt (∑ j ∈ Finset.range (δ + 1), (G.coeff l).coeff j * a ^ j * y ^ l) ≤
        Real.log ((δ : ℝ) + 1) + ∑ j ∈ Finset.range (δ + 1),
          (IsogenyEstimate.hgt ((G.coeff l).coeff j) + (δ * IsogenyEstimate.hgt a + n * IsogenyEstimate.hgt y)) := by
    intro l hl
    have h3 := ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_sum_le_log_card_add (Finset.range (δ + 1)) _ (fun j _ => hterm_alg l j)
    rw [Finset.card_range] at h3
    push_cast at h3
    refine h3.trans (add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_))
    have hl' : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hj' : j ≤ δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have e1 := ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_mul_le_add ((G.coeff l).coeff j * a ^ j) (y ^ l)
      ((alg_mem _).2 (mul_mem ((alg_mem _).1 (halg l j)) (pow_mem ((alg_mem _).1 ha) j)))
      ((alg_mem _).2 (pow_mem ((alg_mem _).1 hy) l))
    have e2 := ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_mul_le_add ((G.coeff l).coeff j) (a ^ j) (halg l j)
      ((alg_mem _).2 (pow_mem ((alg_mem _).1 ha) j))
    have e3 := height_pow_le_mul a j ha
    have e4 := height_pow_le_mul y l hy
    have e5 : (j : ℝ) * IsogenyEstimate.hgt a ≤ δ * IsogenyEstimate.hgt a :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj') ha0
    have e6 : (l : ℝ) * IsogenyEstimate.hgt y ≤ n * IsogenyEstimate.hgt y :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hl') hy0
    linarith
  rw [Finset.card_range] at h1
  push_cast at h1
  have h4 := Finset.sum_le_sum h2
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
  push_cast at h4
  nlinarith [h1, h4]

end

end ZilberPinkModular.MixedModularTorusHeights.CurveHeightBounds

namespace ZilberPinkModular.MixedModularTorusHeights.CurveHeightBounds

open Polynomial

noncomputable section

theorem exists_K (G : Polynomial (Polynomial ℂ))
    (halg : ∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a z : ℂ, IsAlgebraic ℚ a → IsAlgebraic ℚ z →
      IsAlgebraic ℚ (evalEval a z G) ∧ IsogenyEstimate.hgt (evalEval a z G) ≤ K * (1 + IsogenyEstimate.hgt a + IsogenyEstimate.hgt z) := by
  classical
  obtain ⟨δ, hdeg⟩ : ∃ δ : ℕ, ∀ i, (G.coeff i).natDegree ≤ δ :=
    ⟨G.support.sup fun i => (G.coeff i).natDegree, fun i => by
      by_cases hi : i ∈ G.support
      · exact Finset.le_sup (f := fun i => (G.coeff i).natDegree) hi
      · rw [Polynomial.notMem_support_iff.mp hi]
        simp⟩
  have hMG0 : 0 ≤ ∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
      IsogenyEstimate.hgt ((G.coeff l).coeff j) :=
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ =>
      ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_nonneg_of_isAlgebraic _ (halg l j)
  have hn0 : (0 : ℝ) ≤ G.natDegree := Nat.cast_nonneg _
  have hδ0 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have hl1 : 0 ≤ Real.log ((G.natDegree : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hl2 : 0 ≤ Real.log ((δ : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hP : (0 : ℝ) ≤ ((G.natDegree : ℝ) + 1) * ((δ : ℝ) + 1) := by positivity
  have hX : 0 ≤ Real.log ((G.natDegree : ℝ) + 1) + ((G.natDegree : ℝ) + 1) * Real.log ((δ : ℝ) + 1) +
      ∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        IsogenyEstimate.hgt ((G.coeff l).coeff j) := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ (G.natDegree : ℝ) + 1) hl2
    linarith
  refine ⟨Real.log ((G.natDegree : ℝ) + 1) + ((G.natDegree : ℝ) + 1) * Real.log ((δ : ℝ) + 1) +
      (∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        IsogenyEstimate.hgt ((G.coeff l).coeff j)) +
      ((G.natDegree : ℝ) + 1) * ((δ : ℝ) + 1) * ((δ : ℝ) + G.natDegree),
    add_nonneg hX (mul_nonneg hP (by linarith)), ?_⟩
  intro a z ha hz
  obtain ⟨h1, h2⟩ := evalEval_le G δ halg hdeg a z ha hz
  refine ⟨h1, h2.trans ?_⟩
  have ha0 := ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_nonneg_of_isAlgebraic a ha
  have hz0 := ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_nonneg_of_isAlgebraic z hz
  have s1 := le_mul_of_one_le_right hX (by linarith : (1 : ℝ) ≤ 1 + IsogenyEstimate.hgt a + IsogenyEstimate.hgt z)
  have s2 : (δ : ℝ) * IsogenyEstimate.hgt a + G.natDegree * IsogenyEstimate.hgt z ≤
      ((δ : ℝ) + G.natDegree) * (1 + IsogenyEstimate.hgt a + IsogenyEstimate.hgt z) := by
    linarith [mul_nonneg hδ0 hz0, mul_nonneg hn0 ha0]
  have s3 := mul_le_mul_of_nonneg_left s2 hP
  linarith [s1, s3]

theorem key_height (C2 : ℝ) (hC2 : 0 < C2)
    (hH2 : ∀ (N : ℕ) (x y : ℂ), ZilberPinkModularCurves.ModRel N x y → IsAlgebraic ℚ x →
      IsogenyEstimate.hgt y ≤ C2 * (IsogenyEstimate.hgt x + Real.log (N : ℝ) + 1))
    (G : Polynomial (Polynomial ℂ)) (halg : ∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (Φ : Polynomial (Polynomial ℂ)), 1 ≤ N → Φ.Monic →
      Φ.natDegree ≤ N ^ 4 → (∀ i : ℕ, (Φ.coeff i).natDegree ≤ N ^ 4) →
      (∀ x y : ℂ, evalEval x y Φ = 0 ↔ ZilberPinkModularCurves.ModRel N x y) → Polynomial.resultant Φ G ≠ 0 →
      ∀ x y : ℂ, ZilberPinkModularCurves.ModRel N x y → evalEval x y G = 0 → IsogenyEstimate.hgt x ≤ C * (N : ℝ) ^ 40 := by
  classical
  obtain ⟨Cl, hCl, hlag⟩ := ZilberPinkModular.MixedModularTorusHeights.lagrangeInterpolationHeightBound_holds
  obtain ⟨δ, hdeg⟩ : ∃ δ : ℕ, ∀ i, (G.coeff i).natDegree ≤ δ :=
    ⟨G.support.sup fun i => (G.coeff i).natDegree, fun i => by
      by_cases hi : i ∈ G.support
      · exact Finset.le_sup (f := fun i => (G.coeff i).natDegree) hi
      · rw [Polynomial.notMem_support_iff.mp hi]
        simp⟩
  obtain ⟨K, hK0, hKb⟩ := exists_K G halg
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = (1 + (G.natDegree : ℝ)) * (1 + (δ : ℝ)) := ⟨_, rfl⟩
  have hc00 : 0 ≤ c0 := by rw [hc0]; positivity
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℝ, A0 = K * (2 + 3 * C2) + 1 := ⟨_, rfl⟩
  have hA00 : 0 < A0 := by
    have := mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ 2 + 3 * C2)
    linarith
  refine ⟨Cl * A0 * (c0 + 1) ^ 5 + (c0 + 1), by positivity, ?_⟩
  intro N Φ hN hΦ hΦd hΦc hiff hR x y hxy hG
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hU1 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN1
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = (Φ.natDegree + G.natDegree) * max (N ^ 4) δ := ⟨_, rfl⟩
  have hRdeg : (Polynomial.resultant Φ G).natDegree ≤ e := by
    rw [he]
    exact natDegree_resultant_le Φ G _ (fun i => (hΦc i).trans (le_max_left _ _))
      (fun i => (hdeg i).trans (le_max_right _ _))
  have hm : (Φ.natDegree : ℝ) ≤ (N : ℝ) ^ 4 := by exact_mod_cast hΦd
  have hE : (e : ℝ) ≤ c0 * ((N : ℝ) ^ 4) ^ 2 := by
    have hD : max (N ^ 4) δ ≤ N ^ 4 + δ := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have hD' : ((max (N ^ 4) δ : ℕ) : ℝ) ≤ (N : ℝ) ^ 4 + δ := by exact_mod_cast hD
    have h1 : (e : ℝ) = ((Φ.natDegree : ℝ) + G.natDegree) * ((max (N ^ 4) δ : ℕ) : ℝ) := by
      rw [he]
      push_cast
      ring
    have hn0 : (0 : ℝ) ≤ G.natDegree := Nat.cast_nonneg _
    have hδ0 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
    have a1 : (Φ.natDegree : ℝ) + G.natDegree ≤ (1 + G.natDegree) * (N : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left hU1 hn0
      linarith
    have a2 : ((max (N ^ 4) δ : ℕ) : ℝ) ≤ (1 + δ) * (N : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left hU1 hδ0
      linarith
    rw [h1, hc0]
    calc ((Φ.natDegree : ℝ) + G.natDegree) * ((max (N ^ 4) δ : ℕ) : ℝ)
        ≤ ((1 + G.natDegree) * (N : ℝ) ^ 4) * ((1 + δ) * (N : ℝ) ^ 4) :=
          mul_le_mul a1 a2 (Nat.cast_nonneg _) (by positivity)
      _ = (1 + (G.natDegree : ℝ)) * (1 + (δ : ℝ)) * ((N : ℝ) ^ 4) ^ 2 := by ring
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (N : ℝ) ^ 4 *
      (K * (1 + ((e : ℝ) + 1) + C2 * (((e : ℝ) + 1) + N + 1))) := ⟨_, rfl⟩
  have hb0 : 0 ≤ K * (1 + ((e : ℝ) + 1) + C2 * (((e : ℝ) + 1) + N + 1)) := by
    apply mul_nonneg hK0
    have : 0 ≤ C2 * (((e : ℝ) + 1) + N + 1) := mul_nonneg hC2.le (by positivity)
    have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    linarith
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (by positivity) hb0
  have hval : ∀ a : ℕ, a ≤ e → IsAlgebraic ℚ ((Polynomial.resultant Φ G).eval (a : ℂ)) ∧
      IsogenyEstimate.hgt ((Polynomial.resultant Φ G).eval (a : ℂ)) ≤ B := by
    intro a hae
    have ha : IsAlgebraic ℚ (a : ℂ) := (alg_mem _).2 (natCast_mem _ a)
    have ha1 : IsogenyEstimate.hgt (a : ℂ) ≤ (e : ℝ) + 1 := by
      have h1 := height_natCast_le_add_one a
      have : (a : ℝ) ≤ e := by exact_mod_cast hae
      linarith
    have hlogN : Real.log (N : ℝ) ≤ N := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N)
      linarith
    have hroot : ∀ z ∈ (Φ.map (evalRingHom (a : ℂ))).roots, ZilberPinkModularCurves.ModRel N a z :=
      fun z hz => (hiff _ _).mp ((roots_mem Φ hΦ _ _).mp hz)
    have hzalg : ∀ z ∈ (Φ.map (evalRingHom (a : ℂ))).roots, IsAlgebraic ℚ z :=
      fun z hz => ZilberPinkModularCurves.C.modularRelAlgebraic_holds N _ _ (hroot z hz) ha
    have hfac : ∀ z ∈ (Φ.map (evalRingHom (a : ℂ))).roots, IsAlgebraic ℚ (evalEval (a : ℂ) z G) ∧
        IsogenyEstimate.hgt (evalEval (a : ℂ) z G) ≤
          K * (1 + ((e : ℝ) + 1) + C2 * (((e : ℝ) + 1) + N + 1)) := by
      intro z hz
      obtain ⟨h1, h2⟩ := hKb _ _ ha (hzalg z hz)
      refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ?_ hK0)⟩
      have hz' := hH2 N _ _ (hroot z hz) ha
      have b2 : IsogenyEstimate.hgt z ≤ C2 * (((e : ℝ) + 1) + N + 1) :=
        hz'.trans (mul_le_mul_of_nonneg_left (by linarith) hC2.le)
      linarith
    rw [resultant_eval Φ G hΦ]
    have hmalg : ∀ w ∈ (Φ.map (evalRingHom (a : ℂ))).roots.map (fun z => evalEval (a : ℂ) z G),
        IsAlgebraic ℚ w := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
      exact (hfac z hz).1
    refine ⟨(alg_mem _).2 (multiset_prod_mem _ fun w hw => (alg_mem w).1 (hmalg w hw)), ?_⟩
    refine (height_multiset_prod_le_sum _ hmalg).trans ?_
    rw [Multiset.map_map]
    refine (Multiset.sum_le_card_nsmul _
      (K * (1 + ((e : ℝ) + 1) + C2 * (((e : ℝ) + 1) + N + 1))) ?_).trans ?_
    · intro w hw
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
      exact (hfac z hz).2
    · rw [Multiset.card_map, nsmul_eq_mul, hB]
      apply mul_le_mul_of_nonneg_right _ hb0
      have h1 := Polynomial.card_roots' (Φ.map (evalRingHom (a : ℂ)))
      rw [hΦ.natDegree_map] at h1
      have h2 : (Multiset.card (Φ.map (evalRingHom (a : ℂ))).roots : ℝ) ≤ Φ.natDegree := by
        exact_mod_cast h1
      linarith
  have hcoef := hlag e (Polynomial.resultant Φ G) B hRdeg hval
  have hx0 : (Polynomial.resultant Φ G).eval x = 0 :=
    resultant_eval_zero Φ G hΦ x y ((hiff x y).mpr hxy) hG
  have hx := ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_root_le_sum_coeff _ hR (fun i => (hcoef i).1) x hx0
  obtain ⟨bc, hbc⟩ : ∃ bc : ℝ, bc = Cl * ((e : ℝ) + 1) ^ 2 * (B + Real.log ((e : ℝ) + 2)) :=
    ⟨_, rfl⟩
  have hlog0 : 0 ≤ Real.log ((e : ℝ) + 2) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    linarith)
  have hbc0 : 0 ≤ bc := by
    rw [hbc]
    exact mul_nonneg (mul_nonneg hCl.le (by positivity)) (add_nonneg hB0 hlog0)
  have hsum : ∑ i ∈ Finset.range ((Polynomial.resultant Φ G).natDegree + 1),
      IsogenyEstimate.hgt ((Polynomial.resultant Φ G).coeff i) ≤ ((e : ℝ) + 1) * bc := by
    refine (Finset.sum_le_card_nsmul _ _ bc fun i _ => ?_).trans ?_
    · rw [hbc]; exact (hcoef i).2
    · rw [Finset.card_range, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hbc0
      have : ((Polynomial.resultant Φ G).natDegree : ℝ) ≤ e := by exact_mod_cast hRdeg
      push_cast
      linarith
  have hlogd : Real.log ((Polynomial.resultant Φ G).natDegree : ℝ) ≤ e := by
    have h1 : ((Polynomial.resultant Φ G).natDegree : ℝ) ≤ e := by exact_mod_cast hRdeg
    rcases Nat.eq_zero_or_pos (Polynomial.resultant Φ G).natDegree with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Nat.cast_nonneg _
    · have := Real.log_le_sub_one_of_pos (by exact_mod_cast hpos :
        (0 : ℝ) < (Polynomial.resultant Φ G).natDegree)
      linarith
  have hxb : IsogenyEstimate.hgt x ≤ ((e : ℝ) + 1) * bc + e := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (c0 + 1) * ((N : ℝ) ^ 4) ^ 2 := ⟨_, rfl⟩
  have hU2 : (1 : ℝ) ≤ ((N : ℝ) ^ 4) ^ 2 := one_le_pow₀ hU1
  have hQU : ((N : ℝ) ^ 4) ^ 2 ≤ Q := by
    rw [hQ]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have h1Q : 1 ≤ Q := hU2.trans hQU
  have hE1 : (e : ℝ) + 1 ≤ Q := by
    rw [hQ]
    have : (c0 + 1) * ((N : ℝ) ^ 4) ^ 2 = c0 * ((N : ℝ) ^ 4) ^ 2 + ((N : ℝ) ^ 4) ^ 2 := by ring
    linarith
  have hUQ : (N : ℝ) ^ 4 ≤ Q := by
    have : (N : ℝ) ^ 4 ≤ ((N : ℝ) ^ 4) ^ 2 := le_self_pow₀ hU1 (by norm_num)
    linarith
  have hNQ : (N : ℝ) ≤ Q := by
    have : (N : ℝ) ≤ (N : ℝ) ^ 4 := by
      calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
    linarith
  have hQQ : Q ≤ Q ^ 2 := le_self_pow₀ h1Q (by norm_num)
  have hBQ : B ≤ K * (2 + 3 * C2) * Q ^ 2 := by
    rw [hB]
    have i1 : 1 + ((e : ℝ) + 1) + C2 * (((e : ℝ) + 1) + N + 1) ≤ (2 + 3 * C2) * Q := by
      have : C2 * (((e : ℝ) + 1) + N + 1) ≤ C2 * (3 * Q) :=
        mul_le_mul_of_nonneg_left (by linarith) hC2.le
      have : (2 + 3 * C2) * Q = 2 * Q + C2 * (3 * Q) := by ring
      linarith
    have i2 : K * (1 + ((e : ℝ) + 1) + C2 * (((e : ℝ) + 1) + N + 1)) ≤ K * ((2 + 3 * C2) * Q) :=
      mul_le_mul_of_nonneg_left i1 hK0
    calc (N : ℝ) ^ 4 * (K * (1 + ((e : ℝ) + 1) + C2 * (((e : ℝ) + 1) + N + 1)))
        ≤ Q * (K * ((2 + 3 * C2) * Q)) := mul_le_mul hUQ i2 hb0 (by linarith)
      _ = K * (2 + 3 * C2) * Q ^ 2 := by ring
  have hlogQ : Real.log ((e : ℝ) + 2) ≤ Q := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (e : ℝ) + 2)
    linarith
  have t1 : ((e : ℝ) + 1) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by positivity) hE1 2
  have t2 : B + Real.log ((e : ℝ) + 2) ≤ A0 * Q ^ 2 := by
    rw [hA0]
    have : (K * (2 + 3 * C2) + 1) * Q ^ 2 = K * (2 + 3 * C2) * Q ^ 2 + Q ^ 2 := by ring
    linarith
  have hbcQ : bc ≤ Cl * (Q ^ 2 * (A0 * Q ^ 2)) := by
    rw [hbc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul t1 t2 (by positivity) (by positivity)) hCl.le
  have hfin : ((e : ℝ) + 1) * bc + e ≤ Q * (Cl * (Q ^ 2 * (A0 * Q ^ 2))) + Q := by
    have := mul_le_mul hE1 hbcQ hbc0 (by linarith)
    linarith
  have hQ5 : Q * (Cl * (Q ^ 2 * (A0 * Q ^ 2))) = Cl * A0 * (c0 + 1) ^ 5 * (N : ℝ) ^ 40 := by
    rw [hQ]
    ring
  have hQ40 : Q ≤ (c0 + 1) * (N : ℝ) ^ 40 := by
    rw [hQ]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    calc ((N : ℝ) ^ 4) ^ 2 = (N : ℝ) ^ 8 := by ring
      _ ≤ (N : ℝ) ^ 40 := pow_le_pow_right₀ hN1 (by norm_num)
  rw [hQ5] at hfin
  have : (Cl * A0 * (c0 + 1) ^ 5 + (c0 + 1)) * (N : ℝ) ^ 40 =
      Cl * A0 * (c0 + 1) ^ 5 * (N : ℝ) ^ 40 + (c0 + 1) * (N : ℝ) ^ 40 := by ring
  linarith

end

end ZilberPinkModular.MixedModularTorusHeights.CurveHeightBounds

namespace ZilberPinkModular.MixedModularTorusHeights.CurveHeightBounds

open Polynomial ZilberPinkModular

noncomputable section

def evB {n k : ℕ} (a b : Fin n ⊕ Fin k) : Polynomial (Polynomial ZilberPinkModularCurves.Qb) →+* ModularTorusPolynomialRing n k :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (algebraMap ZilberPinkModularCurves.Qb (ModularTorusPolynomialRing n k)) (MvPolynomial.X a)) (MvPolynomial.X b)

theorem aeval_evB {n k : ℕ} (a b : Fin n ⊕ Fin k) (P : Fin n ⊕ Fin k → ℂ)
    (Ψ : Polynomial (Polynomial ZilberPinkModularCurves.Qb)) :
    MvPolynomial.aeval P (evB a b Ψ) = evalEval (P a) (P b) (ZilberPinkModularCurves.C.mapBivariatePolynomial ZilberPinkModularCurves.Qb Ψ) := by
  simp only [ZilberPinkModularCurves.C.mapBivariatePolynomial, Polynomial.coe_mapRingHom]
  rw [ZilberPinkModular.MixedModularTorusHeights.DimensionOneContraction.evalEval_map']
  have h := Polynomial.hom_eval₂ Ψ
    (Polynomial.eval₂RingHom (algebraMap ZilberPinkModularCurves.Qb (ModularTorusPolynomialRing n k)) (MvPolynomial.X a))
    ((MvPolynomial.aeval P : ModularTorusPolynomialRing n k →ₐ[ZilberPinkModularCurves.Qb] ℂ) : ModularTorusPolynomialRing n k →+* ℂ) (MvPolynomial.X b)
  simp only [RingHom.coe_coe] at h
  simp only [evB, Polynomial.coe_eval₂RingHom]
  rw [h, MvPolynomial.aeval_X]
  congr 1
  apply Polynomial.ringHom_ext
  · intro c
    simp
  · simp

theorem mapBivariatePolynomial_alg (G : Polynomial (Polynomial ZilberPinkModularCurves.Qb)) (i j : ℕ) :
    IsAlgebraic ℚ (((ZilberPinkModularCurves.C.mapBivariatePolynomial ZilberPinkModularCurves.Qb G).coeff i).coeff j) := by
  simp only [ZilberPinkModularCurves.C.mapBivariatePolynomial, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  exact isAlgebraic_algebraMap_algebraicClosure _

theorem const_val {n k : ℕ} (p : Ideal (ModularTorusPolynomialRing n k)) (v : Fin n ⊕ Fin k) (hv : v ∉ NonconstantCoordinates p) :
    ∃ a : ZilberPinkModularCurves.Qb, ∀ P ∈ OpenAlgebraicPoints p, P v = algebraMap ZilberPinkModularCurves.Qb ℂ a := by
  have hv' : ∃ a : ZilberPinkModularCurves.Qb, (MvPolynomial.X v - MvPolynomial.C a : ModularTorusPolynomialRing n k) ∈ p := by
    by_contra hc
    push_neg at hc
    exact hv hc
  obtain ⟨a, ha⟩ := hv'
  refine ⟨a, fun P hP => ?_⟩
  have h := mem_VG_of_mem_VoQ p P hP _ ha
  simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h
  exact sub_eq_zero.mp h

theorem exists_irred_rel {n k : ℕ} (p : Ideal (ModularTorusPolynomialRing n k)) (hp : IsModularTorusCurve p)
    (a b : Fin n ⊕ Fin k) (ha : a ∈ NonconstantCoordinates p) (hb : b ∈ NonconstantCoordinates p) :
    ∃ G : Polynomial (Polynomial ZilberPinkModularCurves.Qb), Irreducible G ∧ G.natDegree ≠ 0 ∧ evB a b G ∈ p := by
  classical
  have hpr : p.IsPrime := hp.1
  have hI : (Ideal.comap (evB a b) p).IsPrime := Ideal.comap_isPrime _ _
  have hXb : (MvPolynomial.X b : ModularTorusPolynomialRing n k) ∉ p := by
    have hb' : ∀ c : ZilberPinkModularCurves.Qb, (MvPolynomial.X b - MvPolynomial.C c : ModularTorusPolynomialRing n k) ∉ p := hb
    simpa using hb' 0
  obtain ⟨w0, G0, hw0, hG⟩ := ZilberPinkModular.MixedModularTorusHeights.DimensionOneContraction.curveElimination_holds n k p hp a ha (MvPolynomial.X b) hXb
  have hev : evB a b (relPoly w0 G0) = Polynomial.aeval (MvPolynomial.X a : ModularTorusPolynomialRing n k) w0 -
      MvPolynomial.X b * evalEval (MvPolynomial.X a) (MvPolynomial.X b)
        (G0.map (Polynomial.mapRingHom (algebraMap ZilberPinkModularCurves.Qb (ModularTorusPolynomialRing n k)))) := by
    rw [ZilberPinkModular.MixedModularTorusHeights.DimensionOneContraction.evalEval_map']
    simp [evB, relPoly, Polynomial.aeval_def]
  have hrel : relPoly w0 G0 ∈ Ideal.comap (evB a b) p := by
    rw [Ideal.mem_comap, hev]
    exact hG
  have hne : relPoly w0 G0 ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q => q.coeff 0) h0
    simp only [relPoly, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
      Polynomial.coeff_X_mul_zero, sub_zero, Polynomial.coeff_zero] at h1
    exact hw0 h1
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hne
  have hprod : (UniqueFactorizationMonoid.factors (relPoly w0 G0)).prod ∈
      Ideal.comap (evB a b) p := by
    have e : (UniqueFactorizationMonoid.factors (relPoly w0 G0)).prod =
        relPoly w0 G0 * ↑u⁻¹ := (Units.eq_mul_inv_iff_mul_eq u).mpr hu
    rw [e]
    exact Ideal.mul_mem_right _ _ hrel
  obtain ⟨q, hq, hqI⟩ := (hI.multiset_prod_mem_iff_exists_mem _).1 hprod
  have hqirr := UniqueFactorizationMonoid.irreducible_of_factor q hq
  refine ⟨q, hqirr, ?_, hqI⟩
  intro hd
  have hC := Polynomial.eq_C_of_natDegree_eq_zero hd
  have hc0 : q.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hC
    exact hqirr.ne_zero hC
  have hmem : evB a b (Polynomial.C (q.coeff 0)) ∈ p := by
    rw [← hC]
    exact hqI
  have : evB a b (Polynomial.C (q.coeff 0)) = Polynomial.aeval (MvPolynomial.X a : ModularTorusPolynomialRing n k) (q.coeff 0) := by
    simp [evB, Polynomial.aeval_def]
  rw [this] at hmem
  exact aeval_X_not_mem p hpr a ha _ hc0 hmem

theorem bezout_irred (G Ψ : Polynomial (Polynomial ZilberPinkModularCurves.Qb)) (hG : Irreducible G)
    (hd : G.natDegree ≠ 0) (hnd : ¬ G ∣ Ψ) :
    ∃ (u v : Polynomial (Polynomial ZilberPinkModularCurves.Qb)) (w : Polynomial ZilberPinkModularCurves.Qb), w ≠ 0 ∧
      G * u + Ψ * v = Polynomial.C w := by
  obtain ⟨u, v, -, -, huv⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant G Ψ le_rfl le_rfl (Or.inl hd)
  refine ⟨u, v, _, ?_, huv⟩
  intro h0
  have hinj := IsFractionRing.injective (Polynomial ZilberPinkModularCurves.Qb) (FractionRing (Polynomial ZilberPinkModularCurves.Qb))
  have hprim := hG.isPrimitive hd
  have hirrK : Irreducible (G.map (algebraMap (Polynomial ZilberPinkModularCurves.Qb)
      (FractionRing (Polynomial ZilberPinkModularCurves.Qb)))) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map
      (K := FractionRing (Polynomial ZilberPinkModularCurves.Qb))).1 hG
  have hndK : ¬ (G.map (algebraMap (Polynomial ZilberPinkModularCurves.Qb) (FractionRing (Polynomial ZilberPinkModularCurves.Qb)))) ∣
      (Ψ.map (algebraMap (Polynomial ZilberPinkModularCurves.Qb) (FractionRing (Polynomial ZilberPinkModularCurves.Qb)))) :=
    fun h => hnd (hprim.dvd_of_fraction_map_dvd_fraction_map h)
  have hcop := (hirrK.coprime_iff_not_dvd).2 hndK
  have hres := Polynomial.resultant_ne_zero _ _ hcop
  rw [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.resultant_map_map, h0, map_zero] at hres
  exact hres rfl

end

end ZilberPinkModular.MixedModularTorusHeights.CurveHeightBounds

namespace ZilberPinkModular.MixedModularTorusHeights.CurveHeightBounds

open Polynomial ZilberPinkModular

noncomputable section

theorem resultant_offdiag_ne {n k : ℕ} (p : Ideal (ModularTorusPolynomialRing n k)) (hNSG : NotInProperSpecial p) (i i' : Fin n)
    (hii : i ≠ i') (G : Polynomial (Polynomial ZilberPinkModularCurves.Qb)) (hG : Irreducible G) (hd : G.natDegree ≠ 0)
    (hGp : evB (Sum.inl i) (Sum.inl i') G ∈ p) (N : ℕ) (hN : 1 ≤ N)
    (Φ : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic)
    (hiff : ∀ x y : ℂ, evalEval x y Φ = 0 ↔ ZilberPinkModularCurves.ModRel N x y) :
    Polynomial.resultant Φ (ZilberPinkModularCurves.C.mapBivariatePolynomial ZilberPinkModularCurves.Qb G) ≠ 0 := by
  intro h0
  obtain ⟨q, Ψ, hΨ⟩ := ZilberPinkModularCurves.C.C3_holds N hN
  obtain ⟨Q, hQ, hQn⟩ := hNSG.2.1 i i' N hii
  have hj : ∃ j, evalEval (Q (Sum.inl i)) (Q (Sum.inl i')) (ZilberPinkModularCurves.C.mapBivariatePolynomial ZilberPinkModularCurves.Qb (Ψ j)) ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hQn ((hΨ _ _).2 hc)
  obtain ⟨j, hj⟩ := hj
  have hnd : ¬ G ∣ Ψ j := by
    rintro ⟨c, hc⟩
    apply hj
    rw [← aeval_evB, hc, map_mul, map_mul, mem_VG_of_mem_VoQ p Q hQ _ hGp, zero_mul]
  obtain ⟨u, v, w, hw, huv⟩ := bezout_irred G (Ψ j) hG hd hnd
  have hall : ∀ a : ℂ, (w.map (algebraMap ZilberPinkModularCurves.Qb ℂ)).eval a = 0 := by
    intro a
    obtain ⟨y, h1, h2⟩ := common_zero_of_resultant_eq_zero Φ _ hΦ h0 a
    have hψ := (hΨ a y).mp ((hiff a y).mp h1) j
    have h3 : evalEval a y (ZilberPinkModularCurves.C.mapBivariatePolynomial ZilberPinkModularCurves.Qb (G * u + Ψ j * v)) =
        evalEval a y (ZilberPinkModularCurves.C.mapBivariatePolynomial ZilberPinkModularCurves.Qb (Polynomial.C w)) := by rw [huv]
    rw [map_add, map_mul, map_mul, evalEval_add, evalEval_mul, evalEval_mul, h2, hψ, zero_mul,
      zero_mul, add_zero] at h3
    have h4 : evalEval a y (ZilberPinkModularCurves.C.mapBivariatePolynomial ZilberPinkModularCurves.Qb (Polynomial.C w)) =
        (w.map (algebraMap ZilberPinkModularCurves.Qb ℂ)).eval a := by
      simp [ZilberPinkModularCurves.C.mapBivariatePolynomial, Polynomial.evalEval_C]
    rw [← h4, ← h3]
  have hw0 : w.map (algebraMap ZilberPinkModularCurves.Qb ℂ) = 0 :=
    Polynomial.funext (fun a => by rw [hall a, eval_zero])
  exact hw ((Polynomial.map_eq_zero_iff (algebraMap ZilberPinkModularCurves.Qb ℂ).injective).mp hw0)

theorem one_le_of_modRel {N : ℕ} {x y : ℂ} (h : ZilberPinkModularCurves.ModRel N x y) : 1 ≤ N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    exact absurd h (ZilberPinkModularCurves.not_modRel_zero x y)
  · exact h0

theorem log_add_le_pow (N : ℕ) (hN : 1 ≤ N) (h0 : ℝ) (hh0 : 0 ≤ h0) :
    h0 + Real.log (N : ℝ) + 1 ≤ (h0 + 2) * (N : ℝ) ^ 40 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : Real.log (N : ℝ) ≤ N := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N)
    linarith
  have hNN : (N : ℝ) ≤ (N : ℝ) ^ 40 := le_self_pow₀ hN1 (by norm_num)
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 40 := one_le_pow₀ hN1
  have := le_mul_of_one_le_right hh0 h1
  linarith

theorem H3_pair (h2 : H2) {n k : ℕ} (p : Ideal (ModularTorusPolynomialRing n k)) (hp : IsModularTorusCurve p) (hNSG : NotInProperSpecial p)
    (i i' : Fin n) :
    ∃ C : ℝ, 0 < C ∧ ∀ P ∈ OpenAlgebraicPoints p, ∀ N : ℕ, ZilberPinkModularCurves.Rel N (modularCoordinates₂ P) i i' →
      ∃ v : Fin n, (v = i ∨ v = i') ∧ Sum.inl v ∈ NonconstantCoordinates p ∧
        IsogenyEstimate.hgt (P (Sum.inl v)) ≤ C * (N : ℝ) ^ 40 := by
  classical
  obtain ⟨C2, hC2, hH2⟩ := h2
  by_cases hii : i = i'
  · subst hii
    by_cases hi : Sum.inl i ∈ NonconstantCoordinates p
    · have hGd : (Polynomial.X - Polynomial.C Polynomial.X : Polynomial (Polynomial ℂ)) =
          ZilberPinkModularCurves.C.mapBivariatePolynomial ZilberPinkModularCurves.Qb (Polynomial.X - Polynomial.C Polynomial.X) := by
        simp [ZilberPinkModularCurves.C.mapBivariatePolynomial]
      obtain ⟨C, hC, hkey⟩ := key_height C2 hC2 hH2
        (Polynomial.X - Polynomial.C Polynomial.X) (by rw [hGd]; exact mapBivariatePolynomial_alg _)
      refine ⟨C, hC, fun P hP N hrel => ⟨i, Or.inl rfl, hi, ?_⟩⟩
      obtain ⟨hmod, hN2⟩ := hrel
      have hN2' := hN2 rfl
      obtain ⟨m, Φ, hm, hmon, hdeg, hcoef, hiff⟩ :=
        ZilberPinkModular.MixedModularTorusHeights.ModularPolynomialHeights.H1_holds N (by omega)
      exact hkey N Φ (by omega) hmon (hdeg.trans hm) (fun j => (hcoef j).trans hm) hiff
        (resultant_diag_ne N hN2' Φ hmon hiff) _ _ hmod
        (by simp only [evalEval_sub, evalEval_X, evalEval_C, eval_X, modularCoordinates₂, sub_self])
    · obtain ⟨a, ha⟩ := const_val p _ hi
      refine ⟨1, one_pos, fun P hP N hrel => ?_⟩
      exfalso
      obtain ⟨hmod, hN2⟩ := hrel
      have hx : modularCoordinates₂ P i = algebraMap ZilberPinkModularCurves.Qb ℂ a := ha P hP
      rw [hx] at hmod
      have hcm : ZilberPinkModularCurves.IsCMValue (algebraMap ZilberPinkModularCurves.Qb ℂ a) := (ZilberPinkModularCurves.J.isCMIffModularRelSelf_holds _).2 ⟨N, hN2 rfl, hmod⟩
      obtain ⟨P', hP', hne⟩ := hNSG.1 i _ hcm
      exact hne (ha P' hP')
  · by_cases hi : Sum.inl i ∈ NonconstantCoordinates p
    · by_cases hi' : Sum.inl i' ∈ NonconstantCoordinates p
      · obtain ⟨G, hG, hd, hGp⟩ := exists_irred_rel p hp _ _ hi hi'
        obtain ⟨C, hC, hkey⟩ := key_height C2 hC2 hH2 (ZilberPinkModularCurves.C.mapBivariatePolynomial ZilberPinkModularCurves.Qb G) (mapBivariatePolynomial_alg G)
        refine ⟨C, hC, fun P hP N hrel => ⟨i, Or.inl rfl, hi, ?_⟩⟩
        obtain ⟨hmod, -⟩ := hrel
        have hN := one_le_of_modRel hmod
        obtain ⟨m, Φ, hm, hmon, hdeg, hcoef, hiff⟩ := ZilberPinkModular.MixedModularTorusHeights.ModularPolynomialHeights.H1_holds N hN
        have hGz : evalEval (P (Sum.inl i)) (P (Sum.inl i')) (ZilberPinkModularCurves.C.mapBivariatePolynomial ZilberPinkModularCurves.Qb G) = 0 := by
          rw [← aeval_evB]
          exact mem_VG_of_mem_VoQ p P hP _ hGp
        exact hkey N Φ hN hmon (hdeg.trans hm) (fun j => (hcoef j).trans hm) hiff
          (resultant_offdiag_ne p hNSG i i' hii G hG hd hGp N hN Φ hmon hiff) _ _ hmod hGz
      · obtain ⟨a', ha'⟩ := const_val p _ hi'
        have h0 := ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_nonneg_of_isAlgebraic _ (isAlgebraic_algebraMap_algebraicClosure a')
        refine ⟨C2 * (IsogenyEstimate.hgt (algebraMap ZilberPinkModularCurves.Qb ℂ a') + 2), mul_pos hC2 (by linarith),
          fun P hP N hrel => ⟨i, Or.inl rfl, hi, ?_⟩⟩
        obtain ⟨hmod, -⟩ := hrel
        have hN := one_le_of_modRel hmod
        have hsym := ZilberPinkModularCurves.J.modularRelSymm_holds₂ N _ _ hmod
        have hx : modularCoordinates₂ P i' = algebraMap ZilberPinkModularCurves.Qb ℂ a' := ha' P hP
        rw [hx] at hsym
        have hb := hH2 N _ _ hsym (isAlgebraic_algebraMap_algebraicClosure a')
        have hl := log_add_le_pow N hN _ h0
        calc IsogenyEstimate.hgt (P (Sum.inl i)) ≤
            C2 * (IsogenyEstimate.hgt (algebraMap ZilberPinkModularCurves.Qb ℂ a') + Real.log (N : ℝ) + 1) := hb
          _ ≤ C2 * ((IsogenyEstimate.hgt (algebraMap ZilberPinkModularCurves.Qb ℂ a') + 2) * (N : ℝ) ^ 40) :=
            mul_le_mul_of_nonneg_left hl hC2.le
          _ = C2 * (IsogenyEstimate.hgt (algebraMap ZilberPinkModularCurves.Qb ℂ a') + 2) * (N : ℝ) ^ 40 := by ring
    · obtain ⟨a, ha⟩ := const_val p _ hi
      by_cases hi' : Sum.inl i' ∈ NonconstantCoordinates p
      · have h0 := ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_nonneg_of_isAlgebraic _ (isAlgebraic_algebraMap_algebraicClosure a)
        refine ⟨C2 * (IsogenyEstimate.hgt (algebraMap ZilberPinkModularCurves.Qb ℂ a) + 2), mul_pos hC2 (by linarith),
          fun P hP N hrel => ⟨i', Or.inr rfl, hi', ?_⟩⟩
        obtain ⟨hmod, -⟩ := hrel
        have hN := one_le_of_modRel hmod
        have hx : modularCoordinates₂ P i = algebraMap ZilberPinkModularCurves.Qb ℂ a := ha P hP
        rw [hx] at hmod
        have hb := hH2 N _ _ hmod (isAlgebraic_algebraMap_algebraicClosure a)
        have hl := log_add_le_pow N hN _ h0
        calc IsogenyEstimate.hgt (P (Sum.inl i')) ≤
            C2 * (IsogenyEstimate.hgt (algebraMap ZilberPinkModularCurves.Qb ℂ a) + Real.log (N : ℝ) + 1) := hb
          _ ≤ C2 * ((IsogenyEstimate.hgt (algebraMap ZilberPinkModularCurves.Qb ℂ a) + 2) * (N : ℝ) ^ 40) :=
            mul_le_mul_of_nonneg_left hl hC2.le
          _ = C2 * (IsogenyEstimate.hgt (algebraMap ZilberPinkModularCurves.Qb ℂ a) + 2) * (N : ℝ) ^ 40 := by ring
      · obtain ⟨a', ha'⟩ := const_val p _ hi'
        refine ⟨1, one_pos, fun P hP N hrel => ?_⟩
        exfalso
        obtain ⟨hmod, -⟩ := hrel
        obtain ⟨Q, hQ, hQn⟩ := hNSG.2.1 i i' N hii
        apply hQn
        have e1 : Q (Sum.inl i) = P (Sum.inl i) := (ha Q hQ).trans (ha P hP).symm
        have e2 : Q (Sum.inl i') = P (Sum.inl i') := (ha' Q hQ).trans (ha' P hP).symm
        rw [e1, e2]
        exact hmod

theorem H3_of (h2 : H2) : ZilberPinkModular.MixedModularTorusHeights.H3 := by
  intro n k p hp hNSG
  classical
  choose C hC hb using fun ii : Fin n × Fin n => H3_pair h2 p hp hNSG ii.1 ii.2
  have hS : 0 ≤ ∑ ii, C ii := Finset.sum_nonneg fun ii _ => (hC ii).le
  refine ⟨∑ ii, C ii + 1, by linarith, fun P hP i i' N hrel => ?_⟩
  obtain ⟨v, hv, hvNC, hh⟩ := hb (i, i') P hP N hrel
  refine ⟨v, hv, hvNC, hh.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  have := Finset.single_le_sum (f := C) (fun ii _ => (hC ii).le) (Finset.mem_univ (i, i'))
  linarith

end

end ZilberPinkModular.MixedModularTorusHeights.CurveHeightBounds

namespace ZilberPinkModular.MixedModularTorusHeights.CurveHeightBounds

theorem H3_holds : ZilberPinkModular.MixedModularTorusHeights.H3 := H3_of ZilberPinkModular.MixedModularTorusHeights.H2_holds

end ZilberPinkModular.MixedModularTorusHeights.CurveHeightBounds
