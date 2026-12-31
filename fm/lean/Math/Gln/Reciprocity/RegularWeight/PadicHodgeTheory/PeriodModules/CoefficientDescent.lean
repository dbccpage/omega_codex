import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.FirstBlockPeriods
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.BasePoint
section

open scoped Matrix
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace ProportionalityDescent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem aB_pow {A : Type} [CommRing A] [Algebra ℤ_[p] A] (c : ℕ) :
    BreuilKisin.aB (p := p) A ((p : A) ^ c) = (p : BmaxPlusWithCoefficients p A) ^ c := by
  rw [map_pow, map_natCast]

theorem smul_app {A ι : Type} [CommRing A] [Algebra ℤ_[p] A] (c : ℕ) (x : ι → BmaxPlusWithCoefficients p A) (l : ι) :
    ((p : BmaxPlusWithCoefficients p A) ^ c • x) l = (p : BmaxPlusWithCoefficients p A) ^ c * x l := rfl

theorem baseChangePeriodVector_p_pow_smul {E E' : PadicCoeffField p} (hE : E ≤ E') {ι : Type} (c : ℕ) (x : ι → BmaxPlusWithCoefficients p (OE E)) :
    baseChangePeriodVector (inc hE) ((p : BmaxPlusWithCoefficients p (OE E)) ^ c • x) = (p : BmaxPlusWithCoefficients p (OE E')) ^ c • baseChangePeriodVector (inc hE) x := by
  funext l
  simp [baseChangePeriodVector, map_mul, map_pow, map_natCast]

section gen
variable {A C : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing C] [Algebra ℤ_[p] C] {ι : Type} {r : ℕ}

theorem img (y : A →ₐ[ℤ_[p]] C) (xb : Fin r → ι → BmaxPlusWithCoefficients p A) (x : ι → BmaxPlusWithCoefficients p A) (c : ℕ) (v : Fin r → A)
    (hv : (p : BmaxPlusWithCoefficients p A) ^ c • x = lc (AlgHom.id ℤ_[p] A) xb v) (l : ι) :
    (p : BmaxPlusWithCoefficients p C) ^ c * baseChangePeriodVector y x l = lc y xb (fun j => y (v j)) l := by
  have := congrFun (congrArg (baseChangePeriodVector y) hv) l
  rw [PeriodModuleCoordinates.baseChangePeriodVector_linearCombination, AlgHom.comp_id] at this
  rw [← this]
  show _ = (mx y).B ((p : BmaxPlusWithCoefficients p A) ^ c * x l)
  rw [map_mul, map_pow, map_natCast]
  rfl

theorem comb (y : A →ₐ[ℤ_[p]] C) (xb : Fin r → ι → BmaxPlusWithCoefficients p A) (x x' : ι → BmaxPlusWithCoefficients p A) (c c' : ℕ) (v v' : Fin r → A)
    (a b : C) (hw : ∀ l, (p : BmaxPlusWithCoefficients p C) ^ c * baseChangePeriodVector y x l = lc y xb (fun j => y (v j)) l)
    (hw' : ∀ l, (p : BmaxPlusWithCoefficients p C) ^ c' * baseChangePeriodVector y x' l = lc y xb (fun j => y (v' j)) l)
    (he : (fun l => BreuilKisin.aB C a * baseChangePeriodVector y x l) = fun l => BreuilKisin.aB C b * baseChangePeriodVector y x' l) :
    lc y xb (fun j => (a * (p : C) ^ c') * y (v j) - (b * (p : C) ^ c) * y (v' j)) = 0 := by
  rw [PeriodModuleCoordinates.lc_comb]
  funext l
  have e3 := congrFun he l
  rw [Pi.zero_apply, ← hw l, ← hw' l, map_mul, map_mul, aB_pow, aB_pow]
  linear_combination ((p : BmaxPlusWithCoefficients p C) ^ c' * (p : BmaxPlusWithCoefficients p C) ^ c) * e3

end gen

theorem fin_prop {E : PadicCoeffField p} {ι : Type} {r : ℕ} (xb : Fin r → ι → BmaxPlusWithCoefficients p (OE E)) (x x' : ι → BmaxPlusWithCoefficients p (OE E)) (c c' : ℕ)
    (v v' : Fin r → OE E) (hv : (p : BmaxPlusWithCoefficients p (OE E)) ^ c • x = lc (AlgHom.id ℤ_[p] (OE E)) xb v)
    (hv' : (p : BmaxPlusWithCoefficients p (OE E)) ^ c' • x' = lc (AlgHom.id ℤ_[p] (OE E)) xb v')
    (hD : ∀ l j, v l * v' j = v j * v' l) :
    ∃ a b : OE E, (a ≠ 0 ∨ b ≠ 0) ∧ (fun l => BreuilKisin.aB _ a * x l) = fun l => BreuilKisin.aB _ b * x' l := by
  by_cases hv0 : v = 0
  · refine ⟨(p : OE E) ^ c, 0, Or.inl (ExactOrderDescent.pow_ne c), funext fun l => ?_⟩
    have := congrFun hv l
    rw [hv0, PeriodModuleCoordinates.lc_zero, smul_app] at this
    simp only [map_zero, zero_mul]
    rw [aB_pow]
    exact this
  · obtain ⟨j, hj0⟩ := Function.ne_iff.1 hv0
    refine ⟨v' j * (p : OE E) ^ c, v j * (p : OE E) ^ c', Or.inr (mul_ne_zero hj0 (ExactOrderDescent.pow_ne c')),
      funext fun l => ?_⟩
    have hz0 : lc (AlgHom.id ℤ_[p] (OE E)) xb (fun l => v j * v' l - v' j * v l) = 0 := by
      have e0 : (fun l => v j * v' l - v' j * v l) = 0 := funext fun l => by
        rw [Pi.zero_apply, sub_eq_zero, ← hD l j]; ring
      rw [e0, PeriodModuleCoordinates.lc_zero]
    rw [PeriodModuleCoordinates.lc_comb] at hz0
    have e := congrFun hz0 l
    rw [← hv, ← hv', smul_app, smul_app] at e
    simp only [Pi.zero_apply] at e
    simp only [map_mul, aB_pow]
    linear_combination (-1 : BmaxPlusWithCoefficients p (OE E)) * e

variable {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E'] (hE : E ≤ E')
  {H : Subgroup (Γ p)} {ι : Type} [Fintype ι] [DecidableEq ι] {V : Γ p → Matrix ι ι (OE E)}
  {V' : Γ p → Matrix ι ι (OE E')} {g : ℕ}

omit [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E'] in
theorem minors {r : ℕ} (v v' : Fin r → OE E) (a' b' : OE E') (c c' : ℕ) (hab : a' ≠ 0 ∨ b' ≠ 0)
    (hz : (fun j => (a' * (p : OE E') ^ c') * inc hE (v j) - (b' * (p : OE E') ^ c) * inc hE (v' j)) = 0) :
    ∀ l j, v l * v' j = v j * v' l := by
  have hj : ∀ j, (a' * (p : OE E') ^ c') * inc hE (v j) = (b' * (p : OE E') ^ c) * inc hE (v' j) :=
    fun j => sub_eq_zero.1 (congrFun hz j)
  have hαβ : a' * (p : OE E') ^ c' ≠ 0 ∨ b' * (p : OE E') ^ c ≠ 0 := by
    rcases hab with ha | hb
    · exact Or.inl (mul_ne_zero ha (ExactOrderDescent.pow_ne c'))
    · exact Or.inr (mul_ne_zero hb (ExactOrderDescent.pow_ne c))
  exact fun l j => CoefficientInclusion.inc_inj hE (by
    rw [map_mul, map_mul]; exact ExactOrderDescent.minor hαβ (hj l) (hj j))

theorem prop_desc (h1 : ClPer p) (hB : Big H E) (hR : Rp H V) (hV : ∀ h ∈ H, (V h).map (inc hE) = V' h)
    (h : ∀ x x', Per H V' (AlgHom.id ℤ_[p] (OE E')) g 0 x → Per H V' (AlgHom.id ℤ_[p] (OE E')) g 0 x' →
      ∃ a b : OE E', (a ≠ 0 ∨ b ≠ 0) ∧ (fun l => BreuilKisin.aB _ a * x l) = fun l => BreuilKisin.aB _ b * x' l) :
    ∀ x x', Per H V (AlgHom.id ℤ_[p] (OE E)) g 0 x → Per H V (AlgHom.id ℤ_[p] (OE E)) g 0 x' →
      ∃ a b : OE E, (a ≠ 0 ∨ b ≠ 0) ∧ (fun l => BreuilKisin.aB _ a * x l) = fun l => BreuilKisin.aB _ b * x' l := by
  intro x x' hx hx'
  obtain ⟨r, xb, J, aa, hc⟩ := h1 (OE E) E (AlgHom.id _ _) ι H V g 0 (integers_isCoefficientRing E) hB hR
  obtain ⟨-, -, h3⟩ := hc (OE E) (AlgHom.id _ _) ⟨inferInstance, inferInstance⟩
  obtain ⟨i1, -, -⟩ := hc (OE E') (inc hE) ⟨inferInstance, inferInstance⟩
  have hV0 : ∀ γ ∈ H, V γ = bcR (AlgHom.id ℤ_[p] (OE E)) V γ := fun γ _ => by ext a b; rfl
  obtain ⟨c, v, hv⟩ := h3 x (WedgePeriodBaseChange.isPeriod_zero_change_structureMap _ (ExactOrderDescent.per_V hV0 hx))
  obtain ⟨c', v', hv'⟩ := h3 x' (WedgePeriodBaseChange.isPeriod_zero_change_structureMap _ (ExactOrderDescent.per_V hV0 hx'))
  obtain ⟨a', b', hab, he⟩ := h _ _ (WedgePeriodBaseChange.isPeriod_zero_change_structureMap (AlgHom.id ℤ_[p] (OE E')) (ExactOrderDescent.per_inc hE hV hx))
    (WedgePeriodBaseChange.isPeriod_zero_change_structureMap (AlgHom.id ℤ_[p] (OE E')) (ExactOrderDescent.per_inc hE hV hx'))
  have hz := comb (inc hE) xb x x' c c' v v' a' b' (img (inc hE) xb x c v hv) (img (inc hE) xb x' c' v' hv') he
  exact fin_prop xb x x' c c' v v' hv hv' (minors hE v v' a' b' c c' hab (i1 _ hz))

end
end ProportionalityDescent
end PeriodModule
end
section

open scoped Matrix
open PadicHodge

namespace PeriodModule
namespace IdentityCongruenceDescent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem dvd_one {E E' : PadicCoeffField p} (hE : E ≤ E') {m : ℕ} (M : Matrix (Fin m) (Fin m) (OE E)) (a b : Fin m)
    (h : (p : OE E') ∣ (M.map (inc hE) - 1) a b) : (p : OE E) ∣ (M - 1) a b := by
  refine CoefficientInclusion.dvd_desc hE _ ?_
  have e : (M.map (inc hE) - 1) a b = inc hE ((M - 1) a b) := by
    simp [Matrix.sub_apply, Matrix.one_apply, apply_ite (inc hE), map_sub]
  rwa [e] at h

end
end IdentityCongruenceDescent

theorem baseDesc_of (p : ℕ) [Fact p.Prime] (h1 : ClPer p) : BaseDesc p := by
  intro E E' _ _ hE H m g IsB kB IsA lo hi ρ ρ' η η' wt ew hB hR hη hρ' hη' hOK
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ := hOK
  have hH : IsOpen (H : Set (Γ p)) := hR.op
  have eL : ∀ g ∈ H, toL ρ' g = toL ρ g := fun g hg => (CoefficientInclusion.toQpBarRep_eq_of_map_inclusion hE ρ ρ' hρ' g hg).symm
  have eC : ∀ i, ∀ g ∈ H, chL (η' i) g = chL (η i) g :=
    fun i g hg => (CoefficientInclusion.qpBarCharacter_eq_of_inclusion hE (η i) (η' i) (hη' i) g hg).symm
  have hW : ∀ i, ∀ h ∈ H, (twistedExteriorPower₂ i (fun h => (ρ h).val) (η i) h).map (inc hE) =
      twistedExteriorPower₂ i (fun h => (ρ' h).val) (η' i) h :=
    fun i => WedgePeriodBaseChange.wdg_map_inc_eq hE i ρ ρ' (η i) (η' i) hρ' (hη' i)
  refine ⟨CoefficientInclusion.deRham_congr₃ eL c1, fun h hh a b => ?_, c3, fun δ => CoefficientInclusion.deRhamBasis_congr_of_isOpen hH eL (c4 δ),
    fun i δ => CoefficientInclusion.deRhamBasis_congr_of_isOpen hH (eC i) (c5 i δ), fun δ σ hc => ?_, fun δ σ hc => ?_,
    fun δ hA => DeRhamBoxCongruence.isTauDeRham_congr H eL δ _ _ (c8 δ hA), fun i σ hb => ?_, fun i δ σ hi hm hc hb => ?_,
    fun i hi hm => ?_, fun i σ hi hm hb => ?_, fun i hi hm => ?_, fun i hi hm => ?_, fun g' => ?_⟩
  · have := c2 h hh a b
    rw [hρ' h hh] at this
    exact IdentityCongruenceDescent.dvd_one hE _ a b this
  · obtain ⟨σ', hc', hr⟩ := CoefficientInclusion.cmp_ext hE hc
    subst hr
    exact c6 δ σ' hc'
  · obtain ⟨σ', hc', hr⟩ := CoefficientInclusion.cmp_ext hE hc
    subst hr
    exact c7 δ σ' hc'
  · obtain ⟨σ', hr⟩ := CoefficientInclusion.exists_restrictEmbedding_eq hE σ
    subst hr
    exact c9 i σ' hb
  · obtain ⟨σ', hc', hr⟩ := CoefficientInclusion.cmp_ext hE hc
    subst hr
    exact c10 i δ σ' hi hm hc' hb
  · exact ExactOrderDescent.has_desc hE h1 hB (WedgePeriodBaseChange.isContinuousRep_exteriorPowerTwist_val i ρ (η i) hR (hη i hi hm)) (hW i) (c11 i hi hm)
  · obtain ⟨σ', hr⟩ := CoefficientInclusion.exists_restrictEmbedding_eq hE σ
    subst hr
    exact ExactOrderDescent.exact_desc hE (hW i) σ' rfl (c12 i σ' hi hm hb)
  · exact fun hJ => c13 i hi hm (WedgePeriodBaseChange.jord_of_map_injective (inc hE) (SemistableCompatibility.PeriodRingInclusion.periodRing_inclusion_injective hE) (hW i) hJ)
  · exact ProportionalityDescent.prop_desc hE h1 hB (WedgePeriodBaseChange.isContinuousRep_exteriorPowerTwist_val i ρ (η i) hR (hη i hi hm)) (hW i) (c14 i hi hm)
  · exact ExactOrderDescent.none_desc hE (WedgePeriodBaseChange.cyclotomicTwist_adjoint_map_inclusion hE ρ ρ' hρ') (c15 g')

end PeriodModule
end
