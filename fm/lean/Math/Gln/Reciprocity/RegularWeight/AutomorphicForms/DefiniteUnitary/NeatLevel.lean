import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.SymmetricPairingHomomorphism
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.AutomorphicModule
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.SphericalAtGoodPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SupportTransport
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.FreeModule
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.LiftingTheorems
section

open scoped Classical NumberField
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.NeatCongruenceLevelShrinking

theorem exists_congruenceLevel_stabiliser_trivial {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] (𝒢 : TameTaylorWilesSystems.DefiniteUnitaryGroupDatum l a K ∅) (w₀ : TameTaylorWilesSystems.Pl K)
    (hw : TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w₀) : ∃ m₁ : ℕ, ∀ x : 𝒢.Γ, ∀ g ∈ 𝒢.U, 𝒢.D.p w₀ g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w₀ (Fin a) m₁ →
      g ∈ 𝒢.Δ.map (MulAut.conj x).toMonoidHom → g = 1 := by
  obtain ⟨X, hX⟩ := 𝒢.cls
  set B : Set 𝒢.Γ := ⋃ y ∈ X, ((𝒢.U ⊓ 𝒢.Δ.map (MulAut.conj y⁻¹).toMonoidHom : Subgroup 𝒢.Γ) : Set 𝒢.Γ) with hB
  have hBf : B.Finite := Set.Finite.biUnion X.finite_toSet fun y _ => by
    have := 𝒢.fin y⁻¹
    exact Set.toFinite _
  set P : Set (TameTaylorWilesSystems.Gv w₀ a) := (𝒢.D.p w₀) '' (B \ {1}) with hP
  have hPf : P.Finite := (hBf.sdiff).image _
  have h1P : (1 : TameTaylorWilesSystems.Gv w₀ a) ∉ P := by
    rintro ⟨f, ⟨hfB, hf1⟩, hpf⟩
    apply hf1
    simp only [hB, Set.mem_iUnion] at hfB
    obtain ⟨y, _, hf⟩ := hfB
    obtain ⟨d, hd, rfl⟩ := Subgroup.mem_map.1 (Subgroup.mem_inf.1 hf).2
    change 𝒢.D.p w₀ (y⁻¹ * d * y⁻¹⁻¹) = 1 at hpf
    rw [inv_inv, map_mul, map_mul, map_inv] at hpf
    have hpd : 𝒢.D.p w₀ d = 1 := by
      simpa [mul_assoc] using congrArg (fun z => 𝒢.D.p w₀ y * z * (𝒢.D.p w₀ y)⁻¹) hpf
    change y⁻¹ * d * y⁻¹⁻¹ = 1
    rw [𝒢.emb w₀ hw d hd hpd]
    group
  have h2 : T2Space (GL (Fin a) (TameTaylorWilesSystems.Fv w₀)) := inferInstance
  have : T1Space (TameTaylorWilesSystems.Gv w₀ a) := @T2Space.t1Space (TameTaylorWilesSystems.Gv w₀ a) _ h2
  have hO : Pᶜ ∈ nhds (1 : TameTaylorWilesSystems.Gv w₀ a) := hPf.isClosed.isOpen_compl.mem_nhds h1P
  obtain ⟨m₁, hm⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL hO
  refine ⟨m₁, fun x g hgU hgK hgx => ?_⟩
  obtain ⟨d, hd, rfl⟩ := Subgroup.mem_map.1 hgx
  obtain ⟨δ, hδ, y, hy, u, hu, hxe⟩ := hX x⁻¹
  have hx' : x = u⁻¹ * y⁻¹ * δ⁻¹ := by rw [← inv_inv x, hxe]; group
  subst hx'
  set g := (MulAut.conj (u⁻¹ * y⁻¹ * δ⁻¹)).toMonoidHom d with hg
  have hfB : u * g * u⁻¹ ∈ B := by
    simp only [hB, Set.mem_iUnion]
    refine ⟨y, hy, Subgroup.mem_inf.2 ⟨mul_mem (mul_mem hu hgU) (inv_mem hu), ?_⟩⟩
    refine Subgroup.mem_map.2 ⟨δ⁻¹ * d * δ, mul_mem (mul_mem (inv_mem hδ) hd) hδ, ?_⟩
    simp only [hg, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group
  have hpu : 𝒢.D.p w₀ u ∈ SymplecticTransfer.IntegralGLSubgroup w₀ (Fin a) := by
    rw [← TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃]; exact 𝒢.D.pU w₀ hw u hu
  have hpf : 𝒢.D.p w₀ (u * g * u⁻¹) ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w₀ (Fin a) m₁ := by
    rw [map_mul, map_mul, map_inv]
    exact SymplecticTransfer.principalCongruenceSubgroupGL_conj hpu hgK
  by_contra hne
  have h1 : u * g * u⁻¹ ≠ 1 := fun h => hne (by
    have : u * g = u := mul_inv_eq_one.1 h
    simpa using this)
  exact hm _ hpf ⟨_, ⟨hfB, h1⟩, rfl⟩

theorem iso_anti {a : ℕ} {K : Fld} [NumberField K] {w : TameTaylorWilesSystems.Pl K} {A M : Type} [CommRing A]
    [AddCommGroup M] [Module A M] (ρ : Representation A (TameTaylorWilesSystems.Gv w a) M) {H H' : Subgroup (TameTaylorWilesSystems.Gv w a)}
    (h : H' ≤ H) (ψ : TameTaylorWilesSystems.Gv w a → A) : TameTaylorWilesSystems.Iso ρ H ψ ≤ TameTaylorWilesSystems.Iso ρ H' ψ := fun f hf => by
  simp only [TameTaylorWilesSystems.Iso, Submodule.mem_iInf] at hf ⊢
  exact fun u hu => hf u (h hu)

theorem congruenceSubgroup_antitone₃ {a : ℕ} {K : Fld} [NumberField K] (w : TameTaylorWilesSystems.Pl K) {m m' : ℕ} (h : m ≤ m') :
    TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ w a m' ≤ TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ w a m :=
  Subgroup.closure_mono fun g hg =>
    ⟨hg.1, fun i j => (hg.2 i j).trans (WithZero.exp_le_exp.2 (by omega))⟩

theorem shrink {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] (iw : Prop) (π : Cusp K (Fin a))
    (Q : Finset (TameTaylorWilesSystems.Pl K)) (J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (TameTaylorWilesSystems.Gv w a)) (w₀ : TameTaylorWilesSystems.Pl K)
    (hl₀ : (l : 𝓞 K) ∉ w₀.asIdeal) (m₀ m₁ : ℕ)
    (hadm : TameTaylorWilesSystems.IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun _ _ => (1 : Ql l))) (hopen : ∀ w ∈ Q, IsOpen (J w : Set (TameTaylorWilesSystems.Gv w a)))
    (hJ₀ : J w₀ ≤ SymplecticTransfer.PrincipalCongruenceSubgroupGL w₀ (Fin a) m₀)
    (hJl : ∀ w ∈ Q, (l : 𝓞 K) ∈ w.asIdeal → J w = if iw then TameTaylorWilesSystems.IwahoriSubgroup₃ w a else TameTaylorWilesSystems.Kx w a)
    (hfix : ∀ (ι : Ql l ≃+* ℂ), ∀ w ∈ Q, TameTaylorWilesSystems.Iso (π.loc w).π (J w) (fun _ => ι 1) ≠ ⊥) :
    ∃ J' : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (TameTaylorWilesSystems.Gv w a),
      TameTaylorWilesSystems.IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J' (fun _ _ => (1 : Ql l)) ∧ (∀ w ∈ Q, IsOpen (J' w : Set (TameTaylorWilesSystems.Gv w a))) ∧
      J' w₀ ≤ SymplecticTransfer.PrincipalCongruenceSubgroupGL w₀ (Fin a) m₀ ∧
      (∀ w ∈ Q, (l : 𝓞 K) ∈ w.asIdeal → J' w = if iw then TameTaylorWilesSystems.IwahoriSubgroup₃ w a else TameTaylorWilesSystems.Kx w a) ∧
      (∀ (ι : Ql l ≃+* ℂ), ∀ w ∈ Q, TameTaylorWilesSystems.Iso (π.loc w).π (J' w) (fun _ => ι 1) ≠ ⊥) ∧
      J' w₀ ≤ SymplecticTransfer.PrincipalCongruenceSubgroupGL w₀ (Fin a) m₁ := by
  let J' : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (TameTaylorWilesSystems.Gv w a) := fun w => if w = w₀ then J w ⊓ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin a) m₁ else J w
  have hle : ∀ w, J' w ≤ J w := fun w => by
    by_cases h : w = w₀
    · simp only [J', if_pos h]; exact inf_le_left
    · simp only [J', if_neg h]; exact le_rfl
  have h0 : J' w₀ = J w₀ ⊓ SymplecticTransfer.PrincipalCongruenceSubgroupGL w₀ (Fin a) m₁ := by simp only [J', if_pos rfl]
  refine ⟨J', ⟨fun w hw => ?_, hadm.2⟩, fun w hw => ?_, (hle w₀).trans hJ₀, fun w hw hl => ?_,
    fun ι w hw hb => hfix ι w hw (eq_bot_iff.2 (hb ▸ iso_anti _ (hle w) _)), by rw [h0]; exact inf_le_right⟩
  · obtain ⟨hg, hK, h1, hmul, m, hm, hη⟩ := hadm.1 w hw
    refine ⟨hg, (hle w).trans hK, h1, fun x hx y hy => hmul x (hle w hx) y (hle w hy), ?_⟩
    by_cases h : w = w₀
    · subst h
      refine ⟨max m m₁, ?_, fun x _ => rfl⟩
      rw [h0]
      exact le_inf ((congruenceSubgroup_antitone₃ w (le_max_left _ _)).trans hm)
        ((TameTaylorWilesSystems.UnitaryFormTowers.principalCongruence_le_principalCongruenceGL _).trans (SymplecticTransfer.principalCongruenceSubgroupGL_anti (le_max_right _ _)))
    · exact ⟨m, by simp only [J', if_neg h]; exact hm, hη⟩
  · by_cases h : w = w₀
    · subst h; rw [h0]
      exact (hopen w hw).inter (SymplecticTransfer.principalCongruenceSubgroupGL_open _)
    · simp only [J', if_neg h]; exact hopen w hw
  · have h : w ≠ w₀ := by rintro rfl; exact hl₀ hl
    simp only [J', if_neg h]; exact hJl w hw hl

end FramedDeformation.NeatCongruenceLevelShrinking
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.CMSubfieldIrreducibleSpan

theorem conj_fix {F : Fld} (hF : TR F) {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) : c ∈ Gal F := by
  obtain ⟨φ, hφ⟩ := hc
  have := hF.1
  refine mem_Gal.2 fun x hx => φ.injective ?_
  rw [hφ]
  let ψ : F →+* ℂ := φ.comp (algebraMap F Qb)
  have hr : NumberField.ComplexEmbedding.IsReal ψ :=
    NumberField.InfinitePlace.isReal_mk_iff.1 (hF.2.isReal _)
  have := RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.1 hr) ⟨x, hx⟩
  exact this

theorem cmBaseEqMaximalReal_aux (F L : Fld) (h : PolarisedDeformation.CM F L) : F = PolarisedDeformation.kp L := by
  apply le_antisymm
  · intro x hx
    refine IntermediateField.mem_inf.2 ⟨h.le hx, (IntermediateField.mem_fixedField_iff _ _).2 fun f hf => ?_⟩
    have hle : Subgroup.closure {c : G | PolarisedDeformation.GreenbergWilesCohomology.Conj c} ≤ Gal F :=
      (Subgroup.closure_le _).2 fun c hc => conj_fix h.tr hc
    exact mem_Gal.1 (hle hf) x hx
  · intro x hx
    obtain ⟨hL, hfix⟩ := IntermediateField.mem_inf.1 hx
    obtain ⟨c, hc⟩ := exists_conj ((IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ) : Qb →+* ℂ)
    have hcC : PolarisedDeformation.GreenbergWilesCohomology.Conj c := ⟨_, hc⟩
    have hcx : c x = x := (IntermediateField.mem_fixedField_iff _ _).1 hfix c (Subgroup.subset_closure hcC)
    have hcF : c ∈ Gal F := conj_fix h.tr hcC
    refine mem_of_fixed fun g hg => ?_
    by_cases hgL : g ∈ Gal L
    · exact mem_Gal.1 hgL x hL
    · have hgc : g * c ∈ Gal L := h.two g hg c hcF hgL (h.cx c hcC)
      have := mem_Gal.1 hgc x hL
      rw [AlgEquiv.mul_apply, hcx] at this
      exact this

theorem exists_mulVec {K : Type} [Field K] {m : ℕ} {v : Fin m → K} (hv : v ≠ 0) (w : Fin m → K) :
    ∃ M : Matrix (Fin m) (Fin m) K, M *ᵥ v = w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  refine ⟨fun a b => if b = i then w a / v i else 0, funext fun a => ?_⟩
  simp [Matrix.mulVec, dotProduct, ite_mul, Finset.sum_ite_eq', div_mul_cancel₀ _ hi]

theorem irrSpan_aux (l m : ℕ) [Fact l.Prime] (L : Fld) (X : G → Matrix (Fin m) (Fin m) (Ql l))
    (R : Rep m (Ol l)) (hs : Submodule.span (Ql l) {Y | ∃ g ∈ Gal L, Y = X g} = ⊤)
    (hX : ∀ g ∈ Gal L, X g = (gen R g).val) : Irr (Gal L) (gen R) := by
  intro V hV
  by_cases h0 : V = ⊥
  · exact Or.inl h0
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have key : ∀ M ∈ Submodule.span (Ql l) {Y | ∃ g ∈ Gal L, Y = X g}, M *ᵥ v ∈ V := by
    intro M hM
    induction hM using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨g, hg, rfl⟩ := hY
      rw [hX g hg]
      exact hV g hg v hv
    | zero => simp
    | add A C _ _ hA hC => rw [Matrix.add_mulVec]; exact V.add_mem hA hC
    | smul a A _ hA => rw [Matrix.smul_mulVec]; exact V.smul_mem a hA
  refine eq_top_iff.2 fun w _ => ?_
  obtain ⟨M, hM⟩ := exists_mulVec hv0 w
  have := key M (hs ▸ Submodule.mem_top)
  rwa [hM] at this

end FramedDeformation.CMSubfieldIrreducibleSpan
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace FramedDeformation.DefiniteSystemInputs

theorem cmBaseEqMaximalReal_holds : FramedDeformation.DefiniteSystemInputs.CMBaseEqMaximalReal := FramedDeformation.CMSubfieldIrreducibleSpan.cmBaseEqMaximalReal_aux

theorem irrSpan_holds : FramedDeformation.DefiniteSystemInputs.IrrSpan := fun l m _ L X R hs hX => FramedDeformation.CMSubfieldIrreducibleSpan.irrSpan_aux l m L X R hs hX

theorem conjSelfDualWeightDominant_holds : FramedDeformation.DefiniteSystemInputs.ConjSelfDualWeightDominant := fun _ _ _ _ _ hc hw => AutomorphyLifting.AdmissibleWeightFixedVector.wtOk_of_conjSelfDual hc hw

theorem sphericalAtInertPlaces_holds : FramedDeformation.DefiniteSystemInputs.SphericalAtInertPlaces₂ := by
  intro l a _ K _ T wt π hB _ hT hc hw hS
  refine ⟨hc, hw, fun P hP hns => hS P hP fun P' hP' hsame => hns ?_⟩
  obtain ⟨g, hg, rfl⟩ := hsame
  exact PolarisedDeformation.kb.split_smul_of_mem_gal_maximalReal hB.fd hg (hT P' hP')

theorem uniEx_holds : FramedDeformation.DefiniteSystemInputs.UniEx := fun _ _ w => TameTaylorWilesSystems.IntegralEigenvalues₂.exists_unif w

end FramedDeformation.DefiniteSystemInputs

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.AtNAut

theorem mem_integerRing_sup {l : ℕ} [Fact l.Prime] (E E' : Cf l) {x : Ql l} (h : x ∈ OE E') : x ∈ OE (E ⊔ E') :=
  LocalLiftingRing.mem_coefficientRing_iff.2 ⟨(le_sup_right : E' ≤ E ⊔ E') (LocalLiftingRing.mem_coefficientRing_iff.1 h).1, (LocalLiftingRing.mem_coefficientRing_iff.1 h).2⟩

theorem one_apply_mem_integerRing {l : ℕ} [Fact l.Prime] (E : Cf l) {ι : Type} [DecidableEq ι] (i j : ι) :
    (1 : Matrix ι ι (Ql l)) i j ∈ OE E := by
  by_cases h : i = j
  · subst h; rw [Matrix.one_apply_eq]; exact (OE E).one_mem
  · rw [Matrix.one_apply_ne h]; exact (OE E).zero_mem

theorem comp_incl {L : Fld} (φ : L →+* ℂ) : φ.comp (IntermediateField.inclusion (le_refl L)).toRingHom = φ := by
  ext x; rfl

theorem integerRing_mono₃ {l : ℕ} [Fact l.Prime] {E₀ E : Cf l} (h : E₀ ≤ E) {x : Ql l} (hx : x ∈ OE E₀) : x ∈ OE E :=
  LocalLiftingRing.mem_coefficientRing_iff.2 ⟨h (LocalLiftingRing.mem_coefficientRing_iff.1 hx).1, (LocalLiftingRing.mem_coefficientRing_iff.1 hx).2⟩

end FramedDeformation.AtNAut

open FramedDeformation.AtNAut in
theorem FramedDeformation.AtNAut.autExN (hU : AutomorphyLifting.E.UnitaryFormsExistEveryRank) (hA : AutomorphyLifting.X.AutOfW) (hLv : FramedDeformation.DefiniteSystemInputs.AutLvl)
    (hSys : FramedDeformation.AtNSt.SysFOf) : FramedDeformation.DefiniteUnitaryForms.T.AutEx := by
  intro l _ m L _ ι wt
  by_cases hB : 1 < m ∧ AutomorphyLifting.IsDefiniteUnitaryBaseField l m L ∧ TameTaylorWilesSystems.IsDominantConjSelfDualWeight wt
  swap
  · refine ⟨⊥, inferInstance, fun E D h hE _ C iw π' R' => ?_⟩
    intro wt' hOk polarization_condition hBf hcsd hwt hatt hR' hlvl hsph hC h1m hT0
    exfalso; apply hB
    rcases D with ⟨pol, F, L', T, c, a0, R0, R₀, ρ, J0⟩
    dsimp only at *
    subst h
    have hw : wt' = wt := by funext φ; rfl
    clear_value wt'
    subst hw
    exact ⟨h1m, hBf, FramedDeformation.DefiniteSystemInputs.conjSelfDualWeightDominant_holds m _ π' wt' hcsd hwt⟩
  obtain ⟨h1m, hBf, hwok⟩ := hB
  obtain ⟨𝒢, hn, hρ, hud⟩ := hU l m L ι h1m hBf
  obtain ⟨𝒟⟩ := hud wt hwok
  obtain ⟨E₀, hfd0, hint⟩ := 𝒟.int
  refine ⟨E₀, hfd0, fun E D h hE _ C iw π' R' => ?_⟩
  intro wt' hOk polarization_condition hBf' hcsd hwt hatt hR' hlvl hsph hC _ hT0
  rcases D with ⟨pol, F, L', T, c, a0, R0, R₀, ρ, J0⟩
  dsimp only at *
  subst h
  have hw : wt' = wt := by funext φ; rfl
  clear_value wt'
  subst hw
  have hF : F = PolarisedDeformation.kp L' := FramedDeformation.DefiniteSystemInputs.cmBaseEqMaximalReal_holds F L' hOk.cm
  subst hF
  have hm0 : 0 < m := by omega
  obtain ⟨Q, J, hQuotientSolutionExists, hadm, hopen, ⟨w₀, hw₀Q, hw₀l, m₀, hm₀, hJ₀⟩, hJl, hfix, hsphQ⟩ :=
    FramedDeformation.AtBLc2.locCh l m L' iw T π' hBf hOk.cm hOk.reps hOk.split hOk.ell hlvl hsph hT0
  have hQgd : ∀ w ∈ Q, TameTaylorWilesSystems.Gd (PolarisedDeformation.kp L') ∅ w := fun w hw => (hadm.1 w hw).1
  obtain ⟨m₁, hyp454⟩ := FramedDeformation.NeatCongruenceLevelShrinking.exists_congruenceLevel_stabiliser_trivial 𝒢 w₀ (hQgd w₀ hw₀Q)
  obtain ⟨J, hadm, hopen, hJ₀, hJl, hfix, hJ₁⟩ :=
    FramedDeformation.NeatCongruenceLevelShrinking.shrink iw π' Q J w₀ hw₀l m₀ m₁ hadm hopen hJ₀ hJl hfix
  have hsmall := FramedDeformation.SymmetricPairingHomomorphism.smallQ l m L' 𝒢 E Q J hQgd hopen w₀ hw₀Q hw₀l m₀ hm₀ hJ₀
  have hξE : ∀ u ∈ 𝒢.U, ∀ i j, 𝒟.ξ u i j ∈ OE E := fun u hu i j => integerRing_mono₃ hE (hint u hu i j)
  have hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E := fun g i j => by rw [hρ g]; exact one_apply_mem_integerRing E i j
  obtain ⟨D', hi, hp, hη⟩ := hA l m L' ι T 𝒢 wt' 𝒟 Q J E h1m hBf.fd
    (fun P hP ho => ⟨hOk.ell P hP ho, hQuotientSolutionExists P hP ho⟩) hOk.reps.1 hOk.fd hρE hξE hsmall hQgd
  obtain ⟨τ, 𝒜, e, hτ, he⟩ := hη (fun _ _ => 1) hadm
  have hG0 : ∀ w : TameTaylorWilesSystems.Pl L', TameTaylorWilesSystems.Gd (PolarisedDeformation.kp L') T w → TameTaylorWilesSystems.Gd (PolarisedDeformation.kp L') ∅ w :=
    fun w hw P hP => ⟨fun P' h => absurd h (Finset.notMem_empty _), (hw P hP).2⟩
  have hnl : ∀ w : TameTaylorWilesSystems.Pl L', TameTaylorWilesSystems.Gd (PolarisedDeformation.kp L') T w → ∀ P, TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P :=
    fun w hw P hP => hOk.ell P hP.1 (hw P hP).1
  have hwl : ∀ w : TameTaylorWilesSystems.Pl L', TameTaylorWilesSystems.Gd (PolarisedDeformation.kp L') T w → (l : 𝓞 L') ∉ w.asIdeal := fun w hw h => by
    obtain ⟨P', o⟩ := TameTaylorWilesSystems.A2.exists_prime_over_place₂ w
    exact hnl w hw P' o ((TameTaylorWilesSystems.ReducedTraces.natCast_mem_iff_of_over o l).2 h)
  have hHT : TameTaylorWilesSystems.S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp L') ∅ T Q := fun P hP ho =>
    ⟨fun P' h => absurd h (Finset.notMem_empty _), hOk.ell P hP ho, hQuotientSolutionExists P hP ho⟩
  have hFm : ∀ V : Subgroup 𝒢.Γ, V ≤ 𝒢.U →
      TameTaylorWilesSystems.AlgebraicForms₃ 𝒢.Δ V (fun g => (τ g).map ((↑) : OE E → Ql l)) = TameTaylorWilesSystems.AlgebraicForms₃ 𝒢.Δ V (𝒢.τ 𝒟.ξ) := fun V hV =>
    TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.Fm_eq_of_eq_on_subgroup fun u hu => by
      ext i j
      simp [Matrix.map_apply, hτ u (hV hu) i j]
  have hlevU : 𝒢.D.levelAtPlaces Q J ≤ 𝒢.U := inf_le_left
  have hSJ : 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J (fun _ _ => (1 : Ql l)) = TameTaylorWilesSystems.AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J) (𝒢.τ 𝒟.ξ) := by
    unfold TameTaylorWilesSystems.Fac.CharacterIsotypicForms
    simp
  obtain ⟨Sys, e', he'⟩ := hSys l m L' ι wt' 𝒢 𝒟 T Q J D' E τ 𝒜 e hi hp
    (fun g hg i j => by simpa using hτ g hg i j) he h1m hBf hBf.fd hOk.cm hOk.reps.1 hadm hHT hG0 hnl
  have hIn0 := FramedDeformation.DefiniteSystemInputs.sphericalAtInertPlaces_holds l m L' T wt' π' hBf hOk.reps hOk.split hcsd hwt hsph
  obtain ⟨x₀, hgd₀, hπ₀⟩ := 𝒟.desc π' hIn0
  have hne₀ := 𝒟.glob x₀ Q J (fun _ _ => 1) hgd₀ hadm (by rw [hπ₀]; exact fun w hw => hfix ι w hw)
    (by rw [hπ₀]; exact hsphQ)
  have hIrrR' := FramedDeformation.DefiniteSystemInputs.irrSpan_holds l m L' (fun g => (R0 g).toBlocks₁₁.map ((↑) : OE E → Ql l)) R'
    hOk.irr hR'
  have hatt₀ : AutomorphyLifting.E.IsAttachedHalfExponent π' ι (AutomorphyLifting.E.hf m) (𝒟.r x₀) := hπ₀ ▸ 𝒟.att x₀ hgd₀
  have hiso := (((AutomorphyLifting.E.at' l m L' ι π' (AutomorphyLifting.E.hf m) R').2 hm0 hcsd.1 hatt).2.2.2.1 (𝒟.r x₀) hatt₀).2.1 hIrrR'
  refine ⟨{
    Γ := 𝒢.Γ,
    Δ := 𝒢.Δ,
    U := 𝒢.D.levelAtPlaces Q J,
    Fc := D',
    ι₀ := Fin 𝒢.n × Fin 𝒟.d,
    τ := τ,
    A := Sys,
    seed := ⟨e'.symm x₀, ?_, ?_⟩,
    aut := ?_,
    cnd := ?_,
    ss := ?_,
    neat := ?_,
    uni := FramedDeformation.DefiniteSystemInputs.uniEx_holds L' }⟩
  · change Sys.V (e'.symm x₀) ⊓ _ ≠ ⊥
    rw [hFm _ hlevU, (he' _).1, e'.apply_symm_apply, ← hSJ]
    exact hne₀
  · change AutomorphyLiftingStatement.Iso (Gal L') (gen R') (gen (Sys.r (e'.symm x₀)))
    rw [(he' _).2, e'.apply_symm_apply]
    exact hiso
  · intro x hirr hne
    change AutomorphyLiftingStatement.Irr (Gal L') (gen (Sys.r x)) at hirr
    change Sys.V x ⊓ _ ≠ ⊥ at hne
    show ∃ π : Cusp L' (Fin m), PolarisedDeformation.IsUnitaryConjSelfDual π ∧ π.Wt wt' ∧ AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf m) (Sys.r x) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → FramedDeformation.Lvl iw π P
    rw [(he' x).2] at hirr ⊢
    have hgd := 𝒟.up (e' x) hirr
    have hne' : 𝒟.V (e' x) ⊓ TameTaylorWilesSystems.AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J ⊓ ⨅ w ∈ (∅ : Finset (TameTaylorWilesSystems.Pl L')),
        ((fun _ => ⊤ : ∀ w : TameTaylorWilesSystems.Pl L', Subgroup (TameTaylorWilesSystems.Gv w m)) w).comap (𝒢.D.p w)) (𝒢.τ 𝒟.ξ) ≠ ⊥ := by
      simp only [Finset.notMem_empty, iInf_false, iInf_top, inf_top_eq]
      rw [← hFm _ hlevU, ← (he' x).1]
      exact hne
    exact ⟨𝒟.π (e' x), (𝒟.mem _ hgd).conjSelfDual₂, (𝒟.mem _ hgd).wt, 𝒟.att _ hgd,
      hLv l m L' ι wt' 𝒢 𝒟 iw Q ∅ J (fun _ => ⊤) (e' x) h1m hBf hn hρ hadm hJl
        (fun w hw => absurd hw (Finset.notMem_empty _)) hgd hne'⟩
  · intro x Q' J' hQ' hirr hne P hP hlP
    change AutomorphyLiftingStatement.Irr (Gal L') (gen (Sys.r x)) at hirr
    change Sys.V x ⊓ TameTaylorWilesSystems.AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J ⊓ ⨅ w ∈ Q', (J' w).comap (D'.p w)) _ ≠ ⊥ at hne
    change C L' P (Sys.r x)
    rw [(he' x).2] at hirr ⊢
    have hgd := 𝒟.up (e' x) hirr
    have hQ'' : ∀ w ∈ Q', TameTaylorWilesSystems.Gd (PolarisedDeformation.kp L') ∅ w ∧ (l : 𝓞 L') ∉ w.asIdeal ∧ ∀ w' ∈ Q, TameTaylorWilesSystems.Apart (PolarisedDeformation.kp L') w w' :=
      fun w hw => ⟨hG0 w (hQ' w hw), hwl w (hQ' w hw), fun w' hw' => TameTaylorWilesSystems.S1.apart_Q hHT (hQ' w hw) hw'⟩
    have hne' : 𝒟.V (e' x) ⊓ TameTaylorWilesSystems.AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J ⊓ ⨅ w ∈ Q', (J' w).comap (𝒢.D.p w)) (𝒢.τ 𝒟.ξ) ≠ ⊥ := by
      rw [← hp, ← hFm _ (inf_le_left.trans hlevU), ← (he' x).1]
      exact hne
    have hlv := hLv l m L' ι wt' 𝒢 𝒟 iw Q Q' J J' (e' x) h1m hBf hn hρ hadm hJl hQ'' hgd hne'
    have hwt' : (𝒟.π (e' x)).Wt (fun φ => wt' (φ.comp (IntermediateField.inclusion (le_refl L')).toRingHom)) := by
      simpa only [comp_incl] using (𝒟.mem _ hgd).wt
    exact hC L' (le_refl L') (𝒟.π (e' x)) (𝒟.r (e' x)) Relation.ReflTransGen.refl (𝒟.mem _ hgd).conjSelfDual₂ hwt'
      (𝒟.att _ hgd) hirr hlv P hP hlP
  · intro x
    change AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L') (gen (Sys.r x))
    rw [(he' x).2]
    exact 𝒟.ss _
  · intro x
    refine eq_bot_iff.2 fun g hg => (Subgroup.mem_bot).2 ?_
    obtain ⟨hgU, hgx⟩ := Subgroup.mem_inf.1 hg
    obtain ⟨hgU', hgQ⟩ := (TameTaylorWilesSystems.UnitaryFormTowers.mem_levelAtPlaces 𝒢.D Q J g).1 hgU
    exact hyp454 x g hgU' (hJ₁ (hgQ w₀ hw₀Q)) hgx
end
end
section

theorem FramedDeformation.DefiniteUnitaryForms.autEx_final (hU : AutomorphyLifting.E.UnitaryFormsExistEveryRank) (hA : AutomorphyLifting.X.AutOfW) (_hGal : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank)
    (hSys : FramedDeformation.AtNSt.SysFOf) : FramedDeformation.DefiniteUnitaryForms.T.AutEx :=
  FramedDeformation.AtNAut.autExN hU hA FramedDeformation.DefiniteSystemInputs.autLvl_holds hSys

end
