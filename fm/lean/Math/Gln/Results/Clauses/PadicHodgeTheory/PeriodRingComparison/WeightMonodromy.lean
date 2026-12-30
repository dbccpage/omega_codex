import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.WeightMonodromyStatement
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.ResidueDegree
import Gln.Results.Clauses.GaloisRepresentations.WeightMonodromy.Main
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.JannsenWeightMonodromy.PurityAlongEmbedding
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.JannsenWeightMonodromy.WeilGroupComparison
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.JannsenWeightMonodromy.PurityInvariance

set_option autoImplicit false

noncomputable section

open Matrix NumberField ReciprocityAllWeights.EtaleCohomologyOfVarieties FontaineMazurTheory.Automorphy.CMFields

namespace MainClauses.ArithmeticGeometry.Ring

theorem Weight.along (Rg : Rings) (Fn : Functors) (T : FontaineDefinitionsAgree) {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime]
    {R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} (cont : Continuous R) {C}
    (conj : ∀ (T : GL (Fin r) (PadicAlgCl ℓ)) Φ N q, C Φ N q → C (T.val * Φ * T⁻¹.val) (T.val * N * T⁻¹.val) q)
    (h : ∀ v, (∃ V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R v V) ∧ ∀ V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R v V → ∀ Φ : (WeilDeligneTheory.ptV F v).W,
      WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P Φ = -1 → C (V.ρ Φ) V.N (Ideal.absNorm v.asIdeal)) : AlongEmbeddings R C := by
  refine ⟨PadicHodge.exists_place.nonempty, fun e => ?_⟩
  obtain ⟨v, e₁, X, mem, along, group, moved⟩ := exists_along R e
  obtain ⟨fix, rep, -⟩ := (T F ℓ r R cont).2 e
  obtain ⟨fix₁, rep₁, -, -, -, -, wd⟩ := (T F ℓ r R cont).2 e₁
  obtain ⟨⟨V, hV⟩, all⟩ := h v
  have wd := ((Fn ℓ r _ _ rep₁).2.2.1.agrees _ _).1 ((wd v along V).1 (hV.resolve_left fun k => k.1 mem).2)
  have := rep.finite
  rw [fix₁, group, ← fix] at wd
  rw [← fix] at moved group
  have W := (Fn ℓ r _ _ rep).2.2.1
  have wd := (W.agrees _ _).2 ((Move.conj X moved (completion F e).fixingSubgroup_isOpen).2 _ _ wd)
  obtain ⟨Fr, hF⟩ := (Rg ℓ).2.2.2.2.1.frobenius.1
  obtain ⟨ex, dvd⟩ := Degree.degree (completion F e) hF
  refine ⟨rep, W.exists_iff.2 ⟨_, _, wd⟩, ⟨_, _, wd⟩, ex, fun D N k g m deg => ?_⟩
  obtain ⟨f, pos, size, deg_eq, onto⟩ := exists_weil (x := WeilDeligneTheory.ptV F v) along
  obtain ⟨weil, d, -, q⟩ := WeilDeligneTheory.weil.phi (WeilDeligneTheory.ptV F v)
  obtain ⟨g', a, b, lifts, deg'⟩ := onto _ weil
  have mem' : PadicHodge.res e₁ g' ∈ CharactersWithLocalConditions.Gal F := lifts ▸ ((WeilDeligneTheory.weil.mem _ _).1 weil).choose_spec.1
  have one := (deg_eq g' a b mem' deg').2
  rw [lifts, d] at one
  have two := dvd g' (group.le mem') a b deg'
  obtain ⟨weil₁, three⟩ := deg_eq g 0 _ (group.ge m) deg
  obtain rfl : Module.finrank ℚ_[ℓ] (unramifiedPart (completion F e)) = f := by
    refine Nat.dvd_antisymm (Int.natCast_dvd_natCast.1 ?_) (Int.natCast_dvd_natCast.1 ?_)
    · rw [← one] at two
      simpa using two
    · have := Dvd.intro _ three
      simpa using this
  have five := all V hV ⟨_, weil₁⟩ (mul_left_cancel₀ (Int.natCast_ne_zero.2 pos.ne') (three.trans (by simp)))
  obtain ⟨Y, hN, hD⟩ := W.unique _ _ _ _ wd k
  have six : WeilDeligneTheory.subgroupExtendByZero₃ (fun w => V.ρ w) (PadicHodge.res e₁ g) = V.ρ ⟨_, weil₁⟩ := dif_pos weil₁
  have seven : Y.val * V.ρ ⟨_, weil₁⟩ = D g * Y.val := six ▸ hD g m 0 _ deg
  have := conj Y _ _ _ five
  rwa [seven, hN, Units.mul_inv_cancel_right, Units.mul_inv_cancel_right, show Ideal.absNorm v.asIdeal = _ from q.symm.trans size] at this

theorem weights_of (Rg : Rings) (Fn : Functors) (T : FontaineDefinitionsAgree) : Weights := fun F _ ℓ _ r R cont => by
  obtain ⟨σ₀⟩ := Etale.nonempty_ringEquiv ℓ
  refine ⟨fun C conj h => Weight.along Rg Fn T cont conj fun v => ⟨(h (WeilDeligneTheory.ptV F v) rfl).1, (h (WeilDeligneTheory.ptV F v) rfl).2.2⟩,
    Etale.nonempty_equiv F, ⟨σ₀⟩, fun c => ?_⟩
  have back : (R.comp c.autCongr.symm.toMonoidHom).comp c.autCongr.toMonoidHom = R :=
    MonoidHom.ext fun s => congrArg R (c.autCongr.symm_apply_apply s)
  have pure (σ : PadicAlgCl ℓ ≃+* ℂ) (w : ℤ) (geo : IsGeometric (R.comp c.autCongr.symm.toMonoidHom)) (k : MainClauses.ArithmeticGeometry.IsPure σ R w) :
      AlongEmbeddings R (ReciprocityAllWeights.WeightMonodromy₂.IsPure · · · w) :=
    Weight.along Rg Fn T cont (fun T Φ N q h => h.of_retract (X := T⁻¹.val) (Y := T.val) T.mul_inv (by rw [← mul_assoc, T.inv_mul_cancel_left])
      (T.inv_mul_cancel_right _) (by rw [← mul_assoc, T.inv_mul_cancel_left]) (T.inv_mul_cancel_right _)) (pureWeilDeligne F c ℓ σ r R w geo k)
  refine ⟨pure, fun geo ss => Weight.along Rg Fn T cont (fun T Φ N q h => ?_) fun v => ?_, fun w ar ss => ?_⟩
  · refine (LinearEquiv.isSemisimple_iff _ _ (Matrix.GeneralLinearGroup.toLin T).toLinearEquiv (LinearMap.ext fun y => ?_)).1 h
    change T.val *ᵥ (Φ *ᵥ y) = (T.val * Φ * T⁻¹.val) *ᵥ (T.val *ᵥ y)
    rw [mulVec_mulVec, mulVec_mulVec, T.inv_mul_cancel_right]
  · have rc := isobaricReciprocity.2 F c ℓ σ₀
    obtain ⟨A, -, m⟩ := rc.automorphic r _ geo ss
    obtain ⟨wt, ex⟩ := (rc.compatible r _ A geo ss m).2.2
    refine ⟨back ▸ (ex.finite v).1, fun V hV Φ deg => rc.frobenius r _ geo ss v V (back.symm ▸ hV) Φ fun mem => ?_⟩
    exact absurd (deg.symm.trans ((WeilDeligneTheory.weil.ker (WeilDeligneTheory.ptV F v) _ Φ.2).1.2 mem)) (by decide)
  · have : Algebra.IsIntegral F CharactersWithLocalConditions.Qb := .tower_top (R := ℚ)
    have := ((WeightMonodromyEveryPrime.result.2.2.2.2.2.2 F c ℓ σ₀ r _ (cont.comp (FontaineMazurTheory.Character.Euler.continuous_autCongr c.symm)) ss).2 w).2
      ⟨0, w, _, by simp, fun g => by simp [tateCharacter], ar⟩
    exact pure σ₀ w this.1 (back ▸ this.2)

end MainClauses.ArithmeticGeometry.Ring
