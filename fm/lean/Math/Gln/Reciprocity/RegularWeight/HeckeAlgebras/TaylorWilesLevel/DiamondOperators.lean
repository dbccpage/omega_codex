import Gln.Reciprocity.RegularWeight.AutomorphicForms.ChangeOfWeight.IntegralGroupAlgebra
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.BlockWeights.ProductInductionLaws
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain

noncomputable section
namespace DeRhamReciprocity.F.IwahoriDiamondInterpolation.DiamondOperatorTranslation
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {K : Fld} [NumberField K]

theorem inclusion_mem_level (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) {Q : Finset (TameTaylorWilesSystems.Pl K)} {J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (Gv w a)}
    {η : ∀ w : TameTaylorWilesSystems.Pl K, Gv w a → Ql l} (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η) {w : TameTaylorWilesSystems.Pl K} (hw : w ∈ Q)
    {t : Gv w a} (ht : t ∈ J w) : 𝒢.D.i w t ∈ 𝒢.D.levelAtPlaces Q J := by
  obtain ⟨hgd, hJK, -⟩ := hA.1 w hw
  refine (mem_levelSubgroup₂ 𝒢 Q J _).2 ⟨𝒢.D.iU w hgd t (hJK ht), fun w' hw' => ?_⟩
  by_cases e : w' = w
  · subst e; rw [𝒢.D.pi w' hgd t]; exact ht
  · rw [𝒢.D.po w w' hgd (hA.1 w' hw').1 (hA.2 w hw w' hw' (Ne.symm e)) t]; exact one_mem _

theorem prod_i (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) {Q : Finset (TameTaylorWilesSystems.Pl K)} {J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (Gv w a)}
    {η : ∀ w : TameTaylorWilesSystems.Pl K, Gv w a → Ql l} (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η) {w : TameTaylorWilesSystems.Pl K} (hw : w ∈ Q)
    (t : Gv w a) : ∏ w' ∈ Q, η w' (𝒢.D.p w' (𝒢.D.i w t)⁻¹) = η w t⁻¹ := by
  have hgd := (hA.1 w hw).1
  rw [Finset.prod_eq_single_of_mem w hw]
  · rw [map_inv, 𝒢.D.pi w hgd t]
  · intro w' hw' e
    rw [map_inv, 𝒢.D.po w w' hgd (hA.1 w' hw').1 (hA.2 w hw w' hw' (Ne.symm e)) t, inv_one]
    exact (hA.1 w' hw').2.2.1

theorem eta_inv {Q : Finset (TameTaylorWilesSystems.Pl K)} {J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (Gv w a)}
    {η : ∀ w : TameTaylorWilesSystems.Pl K, Gv w a → Ql l} (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η) {w : TameTaylorWilesSystems.Pl K} (hw : w ∈ Q)
    {t : Gv w a} (ht : t ∈ J w) : η w t * η w t⁻¹ = 1 := by
  obtain ⟨-, -, h1, hm, -⟩ := hA.1 w hw
  rw [← hm _ ht _ (inv_mem ht), mul_inv_cancel, h1]

theorem tau_i (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) (hρ : ∀ g, 𝒢.ρ g = 1) {d : ℕ} (ξ : 𝒢.Γ →* Matrix (Fin d) (Fin d) (Ql l))
    {w : TameTaylorWilesSystems.Pl K} {t : Gv w a} (hξ : ξ (𝒢.D.i w t) = 1) : 𝒢.τ ξ (𝒢.D.i w t) = 1 := by
  rw [DefiniteUnitaryGroupDatum.τ, hρ, hξ]; exact Matrix.one_kronecker_one

theorem diamond_act_eq_smul (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) (hρ : ∀ g, 𝒢.ρ g = 1) {d : ℕ} (ξ : 𝒢.Γ →* Matrix (Fin d) (Fin d) (Ql l))
    {Q : Finset (TameTaylorWilesSystems.Pl K)} {J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (Gv w a)}
    {η : ∀ w : TameTaylorWilesSystems.Pl K, Gv w a → Ql l} (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η) {w : TameTaylorWilesSystems.Pl K} (hw : w ∈ Q)
    {t : Gv w a} (ht : t ∈ J w) (hξ : ξ (𝒢.D.i w t) = 1) {f : 𝒢.Γ → Fin 𝒢.n × Fin d → Ql l}
    (hf : f ∈ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ ξ) Q J η) :
    DeRhamReciprocity.W.IntegralGroupAlgebraAction.groupAlgebraTranslationAction (Finsupp.single (𝒢.D.i w t) (1 : Ol l)) f = η w t • f := by
  rw [DeRhamReciprocity.W.IntegralGroupAlgebraAction.groupAlgebraTranslationAction_single]
  funext x
  have h := hf.2 _ (inclusion_mem_level 𝒢 hA hw ht) x
  beta_reduce at h
  rw [prod_i 𝒢 hA hw t, tau_i 𝒢 hρ ξ hξ, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  have e := eta_inv hA hw ht
  simp only [OneMemClass.coe_one, one_smul, Pi.smul_apply]
  rw [← h, smul_smul, e, one_smul]

end DeRhamReciprocity.F.IwahoriDiamondInterpolation.DiamondOperatorTranslation
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain

noncomputable section
namespace DeRhamReciprocity.F.IwahoriDiamondInterpolation.DiamondVariableCongruence
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
open DeRhamReciprocity.W

theorem diamondCongruencePairs_holds : DiamondCongruencePairsOfBaseChange := by
  intro hAN hSD hFm l a k _ K _ ι 𝒢 wt wt' 𝒟 𝒟' Q J S _ _ η m ha hFd hn hρ hA1 hAs hint hS hm hξ x hx
  let S' := ∀ w : Q, S w.1
  let es : S' → ∀ w, S w := ProductExtension.extendChoiceToAllPlaces Q
  let ηs : S' → 𝒢.Γ → Ql l := fun s g => ∏ w ∈ Q, η w (es s w) (𝒢.D.p w g⁻¹)
  let ms : S' → Ql l := fun s => ∏ w : Q, m w.1 (s w)
  obtain ⟨hDG, hDc⟩ := DenseActionSupremum.dense hSD 𝒢 Q hFd
  have hch : ∀ d : DenseActionSupremum.InverseFrobeniiAtGoodPlaces 𝒢 Q, ∃ (w : TameTaylorWilesSystems.Pl K) (P : Ideal Zb) (φ : G),
      Good 𝒢 Q w ∧ Ov w P ∧ IsFrob K P φ ∧ d.1 = φ⁻¹ := fun d => d.2
  choose wd Pd φd hgd hov hfr heq using hch
  choose ϖ hϖ using fun w : TameTaylorWilesSystems.Pl K => IntegralEigenvalues₂.exists_unif w
  let av : DenseActionSupremum.InverseFrobeniiAtGoodPlaces 𝒢 Q × ℕ → 𝒢.Γ →₀ Ol l := fun v => HeckeAveragingElements.avE 𝒢 (wd v.1) (ϖ (wd v.1)) v.2
  let av' : (DenseActionSupremum.InverseFrobeniiAtGoodPlaces 𝒢 Q × ℕ) ⊕ DgV l Q J → 𝒢.Γ →₀ Ol l :=
    Sum.elim av fun v => Finsupp.single (𝒢.D.i v.1.1 v.2) 1
  have heig : ∀ {wt₀ : (K →+* ℂ) → Fin a → ℤ} (𝒟₀ : UnitaryDatumOne 𝒢 ι wt₀) {η₀ : ∀ w : TameTaylorWilesSystems.Pl K, Gv w a → Ql l},
      IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η₀ → ∀ x₀ f, f ∈ 𝒟₀.V x₀ ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟₀.ξ) Q J η₀ → ∀ v,
      IntegralGroupAlgebraAction.groupAlgebraTranslationAction (av v) f = ((((𝒟₀.r x₀ v.1.1).val.charpoly.coeff v.2 : Ol l)) : Ql l) • f := by
    intro wt₀ 𝒟₀ η₀ hA₀ x₀ f hf v
    rw [heq v.1]
    exact HeckeAveragingElements.action_avE_eq_charpoly_coeff_smul 𝒢 𝒟₀ hA₀ (hgd v.1) (hϖ _) (hov v.1) (hfr v.1) x₀ hf v.2
  have heig2 : ∀ {wt₀ : (K →+* ℂ) → Fin a → ℤ} (𝒟₀ : UnitaryDatumOne 𝒢 ι wt₀) {η₀ : ∀ w : TameTaylorWilesSystems.Pl K, Gv w a → Ql l}
      (e : DgV l Q J → Ol l), (∀ v : DgV l Q J, (e v : Ql l) = η₀ v.1.1 v.2) →
      IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η₀ → ∀ x₀ f, f ∈ 𝒟₀.V x₀ ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟₀.ξ) Q J η₀ → ∀ v,
      IntegralGroupAlgebraAction.groupAlgebraTranslationAction (av' v) f = (((Sum.elim (fun v : DenseActionSupremum.InverseFrobeniiAtGoodPlaces 𝒢 Q × ℕ => (𝒟₀.r x₀ v.1.1).val.charpoly.coeff v.2)
        e v : Ol l)) : Ql l) • f := by
    intro wt₀ 𝒟₀ η₀ e he hA₀ x₀ f hf v
    rcases v with v | v
    · exact heig 𝒟₀ hA₀ x₀ f hf v
    · have hw := v.1.2
      have := DiamondOperatorTranslation.diamond_act_eq_smul 𝒢 hρ 𝒟₀.ξ hA₀ hw.1 v.2.2 (𝒟₀.ξ1 _ (hA₀.1 _ hw.1).1 hw.2 _) hf.2
      simp only [av', Sum.elim_inr]
      rw [this, he]
  have hX : ∀ s : S', ∃ X : Finset 𝒟'.X, 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟'.ξ) Q J (fun w => η w (es s w)) ≤
      ⨆ x' ∈ X, 𝒟'.V x' ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟'.ξ) Q J (fun w => η w (es s w)) :=
    fun s => DenseActionSupremum.fin_sup hFm 𝒢 𝒟' (hAs (es s)) hS
  choose Xs hXs using hX
  let X₀ : Finset (𝒟'.X × ∀ w, S w) := Finset.univ.biUnion fun s => ((Xs s).filter fun x' =>
    𝒟'.V x' ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟'.ξ) Q J (fun w => η w (es s w)) ≠ ⊥).image fun x' => (x', es s)
  refine ⟨X₀, DenseActionSupremum.InverseFrobeniiAtGoodPlaces 𝒢 Q, hDG, hDc, fun p hp => ?_, ?_⟩
  · obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hs
    exact (Finset.mem_filter.1 hx').2
  intro Qp hQ
  obtain ⟨b, hb⟩ := IntegralGroupAlgebraAction.lift av' Qp
  obtain ⟨f₀, hf₀, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
  have hf₀F : f₀ ∈ AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J) (𝒢.τ 𝒟.ξ) := ProductExtension.SJ_one_eq_Fm_levJ 𝒢 𝒟.ξ Q J ▸ hf₀.2
  have hact := hb _ _ f₀ (heig2 𝒟 (fun _ => 1) (fun _ => by simp) hA1 x f₀ hf₀)
  apply IntegralGroupAlgebraAction.pow_dvd_of_norm
  have : Nonempty (Fin 𝒢.n × Fin 𝒟'.d) := ⟨(⟨0, by omega⟩, ⟨0, 𝒟'.pos⟩)⟩
  have hlev : 𝒢.D.levelAtPlaces Q J ≤ 𝒢.U := inf_le_left
  refine hAN l k 𝒢.Γ 𝒢.Δ (𝒢.D.levelAtPlaces Q J) (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟'.d) (𝒢.τ 𝒟.ξ) (𝒢.τ 𝒟'.ξ)
    S' ηs ms (ProductExtension.repOn_tau 𝒢 𝒟.ξ _ hlev) (ProductExtension.repOn_tau 𝒢 𝒟'.ξ _ hlev) hS
    (fun u hu => ⟨fun i j => (ProductExtension.tau_sub 𝒢 hρ 𝒟.ξ u i j).trans ((hξ u hu).1 _ _),
      fun i j => (ProductExtension.tau_sub 𝒢 hρ 𝒟'.ξ u i j).trans ((hξ u hu).2 _ _)⟩)
    (fun s => ⟨ProductExtension.eta_one 𝒢 (hAs (es s)), fun y hy z hz => ProductExtension.eta_mul 𝒢 (hAs (es s)) hy hz⟩)
    ?_ f₀ hf₀F h0 (Finsupp.mapRange (fun t : Ol l => (t : Ql l)) (by simp) b) _ ?_ ?_ ?_
  · intro u hu
    have e : ∀ s : S', ms s * ηs s u =
        (∏ w : Q, m w.1 (s w)) * ∏ w : Q, η w.1 (s w) (𝒢.D.p w.1 u⁻¹) := fun s => by
      have := ProductExtension.prod_extendChoiceToAllPlaces Q (fun w t => η w t (𝒢.D.p w u⁻¹)) s
      simp only [ms, ηs, es]
      rw [this]
    simp only [e]
    exact ProductExtension.prod_sum_near (fun w : Q => S w.1) (fun w => m w.1) (fun w t => η w.1 t (𝒢.D.p w.1 u⁻¹))
      fun w => hm w.1 w.2 _ (((mem_levelSubgroup₂ 𝒢 Q J _).1 (inv_mem hu)).2 w.1 w.2)
  · intro g
    rw [Finsupp.mapRange_apply]
    exact mem_padicClosureIntegers_iff_norm_le_one₂.1 (b g).2
  · intro z
    rw [Finsupp.sum_mapRange_index (by intro g; simp)]
    exact congrFun hact z
  · intro s F hF z
    rw [Finsupp.sum_mapRange_index (by intro g; simp)]
    have hF' : F ∈ ⨆ x' ∈ Xs s, 𝒟'.V x' ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟'.ξ) Q J (fun w => η w (es s w)) := hXs s hF
    have := DenseActionSupremum.act_sup_zero b _ (Xs s) (fun x' hx' F' hF' => ?_) F hF'
    · exact congrFun this z
    by_cases hbot : 𝒟'.V x' ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟'.ξ) Q J (fun w => η w (es s w)) = ⊥
    · rw [hbot, Submodule.mem_bot] at hF'
      rw [hF']
      exact IntegralGroupAlgebraAction.groupAlgebraTranslationAction_zero_fun b
    · have hx₀ : (x', es s) ∈ X₀ := Finset.mem_biUnion.2 ⟨s, Finset.mem_univ _,
        Finset.mem_image.2 ⟨x', Finset.mem_filter.2 ⟨hx', hbot⟩, rfl⟩⟩
      have hz := hQ ⟨(x', es s), hx₀⟩
      rw [hb _ _ F' (heig2 𝒟' (fun v => toO (η v.1.1 (es s v.1.1) v.2)) (fun v => by rw [toO, dif_pos (hint _ v.1.2.1 v.1.2.2 _ _ v.2.2)]) (hAs (es s)) x' F' hF')]
      rw [show MvPolynomial.eval _ Qp = (0 : Ol l) from hz, ZeroMemClass.coe_zero, zero_smul]

end DeRhamReciprocity.F.IwahoriDiamondInterpolation.DiamondVariableCongruence
end

end
