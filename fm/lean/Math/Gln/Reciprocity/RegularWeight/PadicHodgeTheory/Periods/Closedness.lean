import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Periods.Reindexing
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Periods.AdicDescent
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.SuccessiveApproximation
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.BoundedBasis
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Periods.OpenSubgroupLemmas
section

open scoped Matrix
open PadicHodge PadicHodge.G PeriodModule

namespace PhiModuleTheory.Y
namespace PeriodSpanByLifts
open PeriodLinearIndependence
noncomputable section
variable {p : ℕ} [Fact p.Prime]
section
variable {A C : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing C] [Algebra ℤ_[p] C]
  {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem rat_step {K' : PadicCoeffField p} [FiniteDimensional ℚ_[p] K'] {g c : ℕ} (Z : ι → BdRPlusWithCoefficients p C)
    (w : ι → ℕ → BdRPlusWithCoefficients p C) (hw : ∀ i j, IsRationalOverField K' (w i j))
    (hd : ∀ i, xiD p C ^ g ∣ (p : BdRPlusWithCoefficients p C) ^ c * Z i - ∑ j ∈ Finset.range g, w i j * jD p C (W.tD p) ^ j) :
    ∃ (c' : ℕ) (u : Fin (dK K') × Fin g × ι → C), ∀ i, xiD p C ^ g ∣ (p : BdRPlusWithCoefficients p C) ^ c' * Z i - wv u i := by
  obtain ⟨c3, hc3⟩ := unif (T := ι × Fin g) (fun c t => ∃ a : Fin (dK K') → C,
      (p : BdRPlusWithCoefficients p C) ^ c * w t.1 t.2 =
        ∑ m, coeffAinfToBdRPlus p C (aR p C (a m)) * jD p C (fD p ((Module.finBasis ℚ_[p] K' m : K') : Qp p)))
    (fun t c c' hcc ⟨a, ha⟩ => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hcc
      refine ⟨fun m => (p : C) ^ k * a m, ?_⟩
      rw [pow_add, mul_comm ((p : BdRPlusWithCoefficients p C) ^ c), mul_assoc, ha, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast]; ring)
    (fun t => PeriodIntegralityBound.L_rat _ _ (hw t.1 t.2))
  choose a ha using hc3
  refine ⟨c3 + c, fun q => a (q.2.2, q.2.1) q.1, fun i => ?_⟩
  have e : wv (fun q => a (q.2.2, q.2.1) q.1) i =
      (p : BdRPlusWithCoefficients p C) ^ c3 * ∑ j ∈ Finset.range g, w i j * jD p C (W.tD p) ^ j := by
    rw [wv, Finset.sum_comm, ← Fin.sum_univ_eq_sum_range (fun j => w i j * jD p C (W.tD p) ^ j),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ha (i, j), Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [bt, map_mul, map_pow]; ring
  rw [e, pow_add, mul_assoc, ← mul_sub]
  exact dvd_mul_of_dvd_right (hd i) _


theorem span (hA : Coef p A) {K' : PadicCoeffField p} [FiniteDimensional ℚ_[p] K'] (M : GL ι (BdRPlusWithCoefficients p A)) {g c1 : ℕ}
    {X : Fin (dK K') × Fin g × ι → ι → BmaxPlusWithCoefficients p A}
    (hX1 : ∀ q k, BreuilKisin.fB (p := p) A (X q k) = (p : BmaxPlusWithCoefficients p A) ^ g * X q k)
    (hX : ∀ q k, xiD p A ^ g ∣ iota p A (X q k) -
      (p : BdRPlusWithCoefficients p A) ^ c1 * (M.val k q.2.2 * jD p A (bt K' q.1 q.2.1)))
    (y : A →ₐ[ℤ_[p]] C) (hF : BreuilKisin.FF p C) (z : ι → BmaxPlusWithCoefficients p C)
    (hφ : ∀ i, BreuilKisin.fB (p := p) C (z i) = (p : BmaxPlusWithCoefficients p C) ^ g * z i) {c : ℕ} (w : ι → ℕ → BdRPlusWithCoefficients p C)
    (hw : ∀ i j, IsRationalOverField K' (w i j))
    (hd : ∀ i, xiD p C ^ g ∣ (p : BdRPlusWithCoefficients p C) ^ c * (((Matrix.GeneralLinearGroup.map (xD y) M)⁻¹ :
      GL ι (BdRPlusWithCoefficients p C)).val *ᵥ fun k => iota p C (z k)) i - ∑ j ∈ Finset.range g, w i j * jD p C (W.tD p) ^ j) :
    ∃ (c' : ℕ) (v : LiftIndexSet K' g ι → C), ∀ k,
      (p : BmaxPlusWithCoefficients p C) ^ c' * z k = ∑ t, BreuilKisin.aB (p := p) C (v t) * (mx y).B (liftFamily₂ X t k) := by
  have hC := (BreuilKisin.fn p C hF).1
  have hD := (PadicHodge.drs (p := p)) C hC
  set N := Matrix.GeneralLinearGroup.map (xD y) M
  set Z : ι → BdRPlusWithCoefficients p C := fun k => iota p C (z k)
  obtain ⟨c3, u, hu⟩ := rat_step _ w hw hd
  have hB : ∀ k, xiD p C ^ g ∣ (p : BdRPlusWithCoefficients p C) ^ c1 * (M.val.map (xD y) *ᵥ wv u) k -
      (p : BdRPlusWithCoefficients p C) ^ c1 * ((p : BdRPlusWithCoefficients p C) ^ c3 * Z k) := fun k => by
    have e : Z = N.val *ᵥ ((N⁻¹ : GL ι (BdRPlusWithCoefficients p C)).val *ᵥ Z) := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    have e2 : (p : BdRPlusWithCoefficients p C) ^ c3 * Z k - (M.val.map (xD y) *ᵥ wv u) k =
        (N.val *ᵥ ((p : BdRPlusWithCoefficients p C) ^ c3 • ((N⁻¹ : GL ι (BdRPlusWithCoefficients p C)).val *ᵥ Z) - wv u)) k := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, ← e]; rfl
    have : xiD p C ^ g ∣ (p : BdRPlusWithCoefficients p C) ^ c1 * ((p : BdRPlusWithCoefficients p C) ^ c3 * Z k - (M.val.map (xD y) *ᵥ wv u) k) := by
      rw [e2]; exact dvd_mul_of_dvd_right (PeriodLinearIndependence.vec_dvd N.val _ _ hu k) _
    convert this.neg_right using 1; ring
  have hC' := fun k => (PeriodLinearIndependence.key_dvd hA M.val hX hC y u k _).1 (hB k)
  set Y : ι → BmaxPlusWithCoefficients p C := fun k => (p : BmaxPlusWithCoefficients p C) ^ (c1 + c3) * z k -
    ∑ q, BreuilKisin.aB (p := p) C (u q) * (mx y).B (X q k) with hYd
  have hY1 : ∀ k, xiD p C ^ g ∣ iota p C (Y k) := fun k => by
    have e : iota p C (Y k) = -(iota p C (∑ q, BreuilKisin.aB (p := p) C (u q) * (mx y).B (X q k)) -
        (p : BdRPlusWithCoefficients p C) ^ c1 * ((p : BdRPlusWithCoefficients p C) ^ c3 * Z k)) := by
      rw [hYd, ← ιH_eq hD, map_sub, map_mul, map_pow, map_natCast,
        show Z k = ιH hD (z k) by rw [ιH_eq hD]]; ring
    rw [e]; exact (hC' k).neg_right
  have hY2 : ∀ k, (mφ p C).B (Y k) = (p : BmaxPlusWithCoefficients p C) ^ g * Y k := fun k => by
    have e : ∀ q, (mφ p C).B (BreuilKisin.aB (p := p) C (u q) * (mx y).B (X q k)) =
        (p : BmaxPlusWithCoefficients p C) ^ g * (BreuilKisin.aB (p := p) C (u q) * (mx y).B (X q k)) := fun q => by
      rw [map_mul, ← coeffMap_frobenius_comm, hX1, map_mul, map_pow, map_natCast]
      erw [PeriodRingInclusion₂.frobenius_bmax_coefficient]; ring
    simp only [hYd, map_sub, map_mul, map_pow, map_natCast, map_sum, e, ← Finset.mul_sum]
    erw [hφ k]; ring
  obtain ⟨c4, hc4⟩ := unif (T := ι) (fun c k => ∃ a : C, (p : BmaxPlusWithCoefficients p C) ^ c * Y k = tB p C ^ g * BreuilKisin.aB (p := p) C a)
    (fun k c c' hcc ⟨a, ha⟩ => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hcc
      refine ⟨(p : C) ^ j * a, ?_⟩
      rw [pow_add, mul_comm ((p : BmaxPlusWithCoefficients p C) ^ c), mul_assoc, ha, map_mul, map_pow, map_natCast]; ring)
    (fun k => by
      obtain ⟨a, c', h⟩ := ((PadicHodge.fs (p := p)) C hC).fs2 g (Y k) (hY2 k) (hY1 k)
      exact ⟨c', a, h⟩)
  choose a ha using hc4
  refine ⟨c4 + (c1 + c3), Sum.elim (fun q => (p : C) ^ c4 * u q) a, fun k => ?_⟩
  rw [PeriodLinearIndependence.lcT_eq]
  have := ha k
  simp only [hYd, Sum.elim_inl, Sum.elim_inr] at this ⊢
  have e : ∑ q, BreuilKisin.aB (p := p) C ((p : C) ^ c4 * u q) * (mx y).B (X q k) =
      (p : BmaxPlusWithCoefficients p C) ^ c4 * ∑ q, BreuilKisin.aB (p := p) C (u q) * (mx y).B (X q k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, map_pow, map_natCast]; ring
  rw [e, pow_add]
  linear_combination this

end
end
end PeriodSpanByLifts
end PhiModuleTheory.Y
end
section

open scoped Matrix
open PadicHodge PeriodModule

namespace PhiModuleTheory.Y
namespace PeriodClosedness
open PeriodLinearIndependence
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem xT_period_fB_relation {A : Type} [CommRing A] [Algebra ℤ_[p] A] (hA : Coef p A) {ι : Type} [DecidableEq ι]
    {K : PadicCoeffField p} {g : ℕ} {X : Fin (dK K) × Fin g × ι → ι → BmaxPlusWithCoefficients p A}
    (hX1 : ∀ q k, BreuilKisin.fB (p := p) A (X q k) = (p : BmaxPlusWithCoefficients p A) ^ g * X q k) (t : LiftIndexSet K g ι) (i : ι) :
    BreuilKisin.fB (p := p) A (liftFamily₂ X t i) = (p : BmaxPlusWithCoefficients p A) ^ g * liftFamily₂ X t i := by
  rcases t with q | j
  · exact hX1 q i
  · simp only [liftFamily₂, Sum.elim_inr]
    split_ifs
    · rw [map_pow, ((PadicHodge.max (p := p)) A hA).t_phi, mul_pow]
    · rw [map_zero, mul_zero]

end
end PeriodClosedness

open PeriodLinearIndependence PeriodClosedness in
theorem clPer (p : ℕ) [Fact p.Prime] (h1 : RationalDecompletionOverCoefficients p) (h2 : ApproximateInvariantsRational p) (h3 : XiDivisibilityByLinearForms p) : ClPer p := by
  intro A _ _ E _ o ι _ _ H V g k hA _ hV
  obtain ⟨c₀, hc₀⟩ := h2
  obtain ⟨K, H', M, U, hK, hH'o, hH', hfix, hE, hR, h1', hS⟩ := h1 A ι H V c₀ hA hV
  obtain ⟨K', hK', -, hcan⟩ := hc₀ K H' hK hH'o hfix
  obtain ⟨c1, X, hX1, hX⟩ := ex_X hA K' M.val g
  set eT := Fintype.equivFin (LiftIndexSet K' g ι)
  set x : Fin (Fintype.card (LiftIndexSet K' g ι)) → ι → BmaxPlusWithCoefficients p A := fun l => liftFamily₂ X (eT.symm l) with hx
  obtain ⟨J, a, ha⟩ := LinearCombinationAssembly.assemble h3 E o ι H V g k hA x fun l i => xT_period_fB_relation hA hX1 _ i
  refine ⟨Fintype.card (LiftIndexSet K' g ι), x, J, a, fun C _ _ y hF => ⟨fun v hv => ?_, fun v => ha C y hF v,
    fun z hz => ?_⟩⟩
  · have e : ∀ (v : Fin (Fintype.card (LiftIndexSet K' g ι)) → C) i, lc y x v i =
        ∑ t, BreuilKisin.aB (p := p) C (v (eT t)) * (mx y).B (liftFamily₂ X t i) := fun v i => by
      rw [lc, ← Equiv.sum_comp eT]; simp [hx]
    have := indep hA M hX y hF (fun t => v (eT t)) fun i => by rw [← e, hv]; rfl
    funext l
    simpa using congrFun this (eT.symm l)
  · have hC := (BreuilKisin.fn p C hF).1
    obtain ⟨hc1, hc2, hc3, hc4⟩ := PeriodPushforward.map_xD_cocycle_conditions (C := C) hV hH' hE hR h1' hS y
    obtain ⟨hzφ, hzG, -⟩ := hz
    have hp : ∀ h ∈ H', (V h).map (fun a => coeffAinfToBdRPlus p C (aR p C (y a))) *ᵥ
        (fun i => gD C h (iota p C (z i))) = chD C h ^ g • fun i => iota p C (z i) := fun h hh => by
      have hg := hzG h (hH' hh)
      have hq := PeriodPushforward.per_eq hC _ g h z hg
      simp only [bcR, Matrix.map_map, Function.comp_def, RingHom.coe_coe] at hq
      exact hq
    have htw : ∀ h ∈ H', ((U h).map (xD y) *ᵥ fun i => gD C h
        ((((Matrix.GeneralLinearGroup.map (xD y) M)⁻¹ : GL ι (BdRPlusWithCoefficients p C)).val *ᵥ fun k => iota p C (z k)) i)) =
        chD C h ^ g • (((Matrix.GeneralLinearGroup.map (xD y) M)⁻¹ : GL ι (BdRPlusWithCoefficients p C)).val *ᵥ
          fun k => iota p C (z k)) := fun h hh => by
      exact PeriodPushforward.twist (gD C h) ((V h).map fun a => coeffAinfToBdRPlus p C (aR p C (y a))) ((U h).map (xD y))
        (Matrix.GeneralLinearGroup.map (xD y) M) (chD C h ^ g) (fun k => iota p C (z k))
        (PeriodPushforward.eq_push hE y h hh) (hp h hh)
    obtain ⟨c, w, hw, hd⟩ := hcan C ι (fun h => (U h).map (xD y)) g g _ hF hc1 hc2 hc3 hc4
      (fun h hh i => by rw [htw h hh, Pi.smul_apply, smul_eq_mul, sub_self]; exact dvd_zero _)
    obtain ⟨c', v, hv⟩ := PeriodSpanByLifts.span hA M hX1 hX y hF z hzφ w hw hd
    refine ⟨c', fun l => v (eT.symm l), funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, hv i, lc, ← Equiv.sum_comp eT]
    simp [hx]

end PhiModuleTheory.Y
end
section

namespace PhiModuleTheory.Y

theorem h1t (p : ℕ) [Fact p.Prime] : PeriodModule.H1t p := by
  intro U n c hU hn hc hd hct
  obtain ⟨y, hy, hy2⟩ := CoboundarySequenceLimit.limit hU hn hc hct hd
  exact ⟨y, hy, fun h hh => hy2 h hh⟩

end PhiModuleTheory.Y
end
section

namespace PhiModuleTheory.Y
open PhiModuleTheory.T
variable (p : ℕ) [Fact p.Prime]
theorem decAMain : PeriodModule.RationalDecompletionOverCoefficients p := decA p (normalisedTracesExist_holds p) (tateSenCoordinatewise_holds p) (decBMain p) (specB p)
theorem canCMain : PeriodModule.ApproximateInvariantsRational p := approximateInvariants_rationalPolynomial p (normalisedTracesExist_holds p) (twistPerturbation_holds p) (tateSenCoordinatewise_holds p)
theorem clPerMain : PeriodModule.ClPer p := clPer p (decAMain p) (canCMain p) (deRham_separated p)
end PhiModuleTheory.Y
end
