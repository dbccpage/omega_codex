import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.ProductLevels
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AllWeights.RingComparison
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.ParametricShiftingStatements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.InverseParameter
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
noncomputable section
namespace NormFunctor.CentralHeckeEigenvalues
variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime]

omit [IsCMField L] in
theorem absNorm_cast_complex_ne_zero (v : Pl L) : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

theorem val_eq {ι : Ql l ≃+* ℂ} {iw : Prop} {A : ℕ} {wt : (L →+* ℂ) → Fin m → ℤ} {J : NormFunctor.LvJ L m} {S : Finset (Pl L)}
    {E₀ : Fld} {R' : Rep m (Ol l)} {π' : AutomorphicRepresentationsGL.Cusp L (Fin m)} (hS : WeightedShifting.InitialGaloisDatum ι iw A wt J S E₀ R' π') {v : Pl L} (hv : v ∉ S)
    {k : ℕ} (hk : k ≤ m) {c : Ql l} (hc : NormFunctor.IsHeckeEigenvalueOfRep R' v k c) : ι c = UnitaryTraceFormula.ev v m k (AutomorphicTensorProduct.sat (π'.loc v)) := by
  have hm : 0 < m := by have := hS.one; omega
  have hcard := NormFunctor.LocalSphericalOperators.sph_card π' hm v (hS.sph v hv)
  obtain ⟨V⟩ := UnitaryTraceFormula.HeckePolynomialLimits.ex_v (k := L) v
  have := V.max
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob L V.P
  have e := hc V.P φ (NormFunctor.TrivialLevelPlacesOver.liesOver_of_over V) hφ
  have h2 := NormFunctor.TrivialLevelPlacesOver.coeff_HP ι R' v hcard (hS.frob v hv V.P (NormFunctor.TrivialLevelPlacesOver.liesOver_of_over V)) hφ hk
  have hq0 := pow_ne_zero (k * (k - 1) / 2) (absNorm_cast_complex_ne_zero v)
  have e' := congrArg ι e
  rw [map_mul, map_pow, map_natCast, map_mul, map_pow, map_neg, map_one, h2] at e'
  have h1 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  apply mul_left_cancel₀ hq0
  rw [e']
  linear_combination ((((Ideal.absNorm v.asIdeal : ℕ) : ℂ)) ^ (k * (k - 1) / 2) * UnitaryTraceFormula.ev v m k (AutomorphicTensorProduct.sat (π'.loc v))) * h1

theorem cen_norm {R' : Rep m (Ol l)} {v : Pl L} (hv : v ∉ UnitaryTraceFormula.ovP L l) {c : Ql l} (hc : NormFunctor.IsHeckeEigenvalueOfRep R' v m c) : ‖c‖ = 1 := by
  obtain ⟨V⟩ := UnitaryTraceFormula.HeckePolynomialLimits.ex_v (k := L) v
  have := V.max
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob L V.P
  have e := hc V.P φ (NormFunctor.TrivialLevelPlacesOver.liesOver_of_over V) hφ
  rw [Nat.sub_self] at e
  have hd : (gen R' φ⁻¹).val.det = (-1) ^ m * (gen R' φ⁻¹).val.charpoly.coeff 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin]
  have hdet : ‖(gen R' φ⁻¹).val.det‖ = 1 := by
    have e1 : (gen R' φ⁻¹).val.det = (((Matrix.GeneralLinearGroup.det (R' φ⁻¹) : (Ol l)ˣ) : Ol l) : Ql l) := by
      rw [Matrix.GeneralLinearGroup.val_det_apply]
      exact (RingHom.map_det (algebraMap (Ol l) (Ql l)) (R' φ⁻¹).val).symm
    rw [e1]; exact (LocalLiftingRing.B.unit_norm _).1
  have hq : IsUnit ((Ideal.absNorm v.asIdeal : ℕ) : Ol l) := by
    rw [← NormFunctor.TrivialLevelPlacesOver.qw_eq_absNorm₂]; exact AutomorphicCohomology.HeckeEigenvalueIntegrality.isUnit_qw_of_not_mem_ovP hv
  have hqn : ‖((Ideal.absNorm v.asIdeal : ℕ) : Ql l)‖ = 1 := by
    have := (LocalLiftingRing.B.unit_norm hq.unit).1
    rw [IsUnit.unit_spec] at this; exact_mod_cast this
  have e2 := congrArg norm e
  rw [← hd, hdet, norm_mul, norm_pow, hqn, one_pow, one_mul] at e2
  exact e2
end NormFunctor.CentralHeckeEigenvalues
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting
open NormFunctor (TaylorWilesLevelData LvJ IxS TwOf placesOverSplitPrimes IsHeckeEigenvalueOfRep)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace NormFunctor.HeckePointExtension
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {E : Cf l} {J : LvJ L m} {S : Finset (Pl L)}
  {q n : ℕ} (Y : TaylorWilesLevelData₂ (l := l) E J S q n) (θ' : IxS m S → OE E)

def ptY : Y.T₁ →+* Ql l := eval₂Hom (OE E).subtype (Sum.elim (fun a => (θ' (Y.inj a) : Ql l)) fun _ => 0)

theorem evaluationPoint_C (o : OE E) : ptY Y θ' (C o) = (o : Ql l) := by simp [ptY]

theorem evaluationPoint_X (a : Y.I) : ptY Y θ' (X (Sum.inl a)) = (θ' (Y.inj a) : Ql l) := by simp [ptY]

theorem evaluationPoint_rename_inl (g : MvPolynomial Y.I (OE E)) :
    ptY Y θ' (rename Sum.inl g) = ((aeval (θ' ∘ Y.inj) g : OE E) : Ql l) := by
  show _ = (OE E).subtype (aeval (θ' ∘ Y.inj) g)
  rw [aeval_def, eval₂_comp_left, ptY, coe_eval₂Hom, eval₂_rename, Algebra.algebraMap_self, RingHom.comp_id]
  rfl

theorem exists_tY_eq_X {Q : FramedDeformation.TaylorWilesPrimes q} {E₀ : Fld} (hTw : TwOf Y Q (placesOverSplitPrimes E₀ L)) {v : Pl L} (hvS : v ∉ S) (hsp : UnitarySimilitudeShimura.SplitE E₀ v)
    (hvw : ∀ i, v ≠ Y.w i) {k : ℕ} (hk0 : 0 < k) (hk : k ≤ m) :
    ∃ a, (Y.inj a).1.1 = v ∧ (Y.inj a).2.val + 1 = k ∧ tY Y v k = X (Sum.inl a) := by
  have h : ∃ a : Y.I, (Y.inj a).1.1 = v ∧ (Y.inj a).2.val + 1 = k := by
    obtain ⟨a, ha⟩ := (hTw.rng (⟨v, hvS⟩, ⟨k - 1, by omega⟩)).2 ⟨hsp, hvw⟩
    exact ⟨a, by rw [ha], by rw [ha]; simp only; omega⟩
  refine ⟨h.choose, h.choose_spec.1, h.choose_spec.2, ?_⟩
  unfold tY; rw [if_neg (by omega), dif_pos h]

theorem cen_one {Q : FramedDeformation.TaylorWilesPrimes q} {E₀ : Fld} (hTw : TwOf Y Q (placesOverSplitPrimes E₀ L)) {R' : Rep m (Ol l)} (hov : UnitaryTraceFormula.ovP L l ⊆ S)
    (hm : 0 < m) (hT : ∀ x, IsHeckeEigenvalueOfRep R' x.1.1 (x.2.val + 1) (θ' x)) : ∀ D ∈ centralHeckeMonoid Y, ‖ptY Y θ' D‖ = 1 := by
  intro D hD
  induction hD using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨hsp, hvw⟩ := (hTw.rng (Y.inj a)).1 ⟨a, rfl⟩
    obtain ⟨a', h1, h2, hX⟩ := exists_tY_eq_X Y hTw (Y.inj a).1.2 hsp hvw hm le_rfl
    show ‖ptY Y θ' (tY Y (Y.inj a).1.1 m)‖ = 1
    rw [hX, evaluationPoint_X]
    have := hT (Y.inj a')
    rw [h1, h2] at this
    exact NormFunctor.CentralHeckeEigenvalues.cen_norm (fun h => (Y.inj a).1.2 (hov h)) this
  | one => simp
  | mul x y _ _ hx hy => rw [map_mul, norm_mul, hx, hy, one_mul]

theorem heckeGenerator_top_mem_central_or_eq_zero (v : Pl L) : tY Y v m ∈ centralHeckeMonoid Y ∨ tY Y v m = 0 := by
  by_cases h : ∃ a : Y.I, (Y.inj a).1.1 = v ∧ (Y.inj a).2.val + 1 = m
  · left; obtain ⟨a, ha, -⟩ := h; rw [← ha]; exact Submonoid.subset_closure ⟨a, rfl⟩
  · by_cases hm : m = 0
    · left; unfold tY; rw [if_pos hm]; exact one_mem _
    · right; unfold tY; rw [if_neg hm, dif_neg h]

theorem map_ringInverse_of_isUnit₂ {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) {a : R} (h : IsUnit a) :
    f (Ring.inverse a) = Ring.inverse (f a) := by
  calc f (Ring.inverse a) = f (Ring.inverse a) * (f a * Ring.inverse (f a)) := by
        rw [Ring.mul_inverse_cancel _ (h.map f), mul_one]
    _ = f (Ring.inverse a * a) * Ring.inverse (f a) := by rw [map_mul]; ring
    _ = _ := by rw [Ring.inverse_mul_cancel _ h, map_one, one_mul]

theorem lift_ext (hu : ∀ y : centralHeckeMonoid Y, IsUnit (ptY Y θ' y)) (S' : Finset (Pl L)) :
    (IsLocalization.lift (M := centralHeckeMonoid Y) (S := Localization (centralHeckeMonoid Y)) hu).comp
      (extendHeckePoint Y S' (A := Localization (centralHeckeMonoid Y)) (algebraMap Y.T₁ (Localization (centralHeckeMonoid Y)))) = extendHeckePoint Y S' (ptY Y θ') := by
  have hl : ∀ y, IsLocalization.lift (M := centralHeckeMonoid Y) (S := Localization (centralHeckeMonoid Y)) hu
      (algebraMap Y.T₁ (Localization (centralHeckeMonoid Y)) y) = ptY Y θ' y := fun y => IsLocalization.lift_eq hu y
  have hi : ∀ v, IsLocalization.lift (M := centralHeckeMonoid Y) (S := Localization (centralHeckeMonoid Y)) hu
      (Ring.inverse (algebraMap Y.T₁ (Localization (centralHeckeMonoid Y)) (tY Y v m))) = Ring.inverse (ptY Y θ' (tY Y v m)) := by
    intro v
    rcases heckeGenerator_top_mem_central_or_eq_zero Y v with h | h
    · have hU : IsUnit (algebraMap Y.T₁ (Localization (centralHeckeMonoid Y)) (tY Y v m)) :=
        IsLocalization.map_units (Localization (centralHeckeMonoid Y)) (⟨_, h⟩ : centralHeckeMonoid Y)
      rw [map_ringInverse_of_isUnit₂ (R := Localization (centralHeckeMonoid Y)) (T := Ql l) _ hU, hl]
    · rw [h, map_zero, Ring.inverse_zero, map_zero, map_zero, Ring.inverse_zero]
  apply MvPolynomial.ringHom_ext
  · intro o; simp only [extendHeckePoint, RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, hl]
  · intro i
    rcases i with z | z | z | z
    · simp only [extendHeckePoint, RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', Sum.elim_inl]
      split_ifs
      · exact hl _
      · rw [map_mul, hl, hi]
    all_goals simp only [extendHeckePoint, RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', Sum.elim_inl, Sum.elim_inr, hl]
end
end NormFunctor.HeckePointExtension
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting
open NormFunctor (TaylorWilesLevelData LvJ IxS TwOf placesOverSplitPrimes IsHeckeEigenvalueOfRep)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace NormFunctor.TwistRenameValues
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime]

theorem heckeOperatorScaling_comp_rename (q : ℕ) (S' : Finset (Pl L)) (w : Fin q → Pl L) (cv : Pl L → (Ol l)ˣ) :
    (heckeOperatorScaling l m q S' w cv).comp (rename (R := Ol l) (Sum.inl : IxG m S' → TaylorWilesVariableIndexGL m q S')) =
      (rename Sum.inl).comp (aeval fun x : IxG m S' =>
        C ((cv x.1.1 ^ (if x.2.2 then ((x.2.1 : ℕ) : ℤ) else -((x.2.1 : ℕ) : ℤ)) : (Ol l)ˣ) : Ol l) * X x) := by
  apply MvPolynomial.algHom_ext; intro x; simp [heckeOperatorScaling]

theorem genAll_mem (q A B' : ℕ) (S' : Finset (Pl L)) (w : Fin q → Pl L) (cv : Pl L → (Ol l)ˣ) (ℓ : ℕ) :
    genAll l m q A B' S' w cv ℓ ∈ (rename (R := Ol l) (Sum.inl : IxG m S' → TaylorWilesVariableIndexGL m q S')).range := by
  unfold genAll
  apply Subalgebra.prod_mem
  intro j _
  apply Subalgebra.mul_mem
  · exact ⟨_, rfl⟩
  · rw [← AlgHom.comp_apply, heckeOperatorScaling_comp_rename, AlgHom.comp_apply]; exact ⟨_, rfl⟩

theorem vars_inl {E : Cf l} {q A B' : ℕ} {S' : Finset (Pl L)} {w : Fin q → Pl L} {cv : Pl L → (Ol l)ˣ} {ℓ : ℕ}
    (t : MvPolynomial (TaylorWilesVariableIndexGL m q S') (OE E)) (ht : t.map (integersInclusion E) = genAll l m q A B' S' w cv ℓ) {i : TaylorWilesVariableIndexGL m q S'}
    (hi : i ∈ t.vars) : ∃ z, i = Sum.inl z := by
  have hinj : Function.Injective (integersInclusion E) := fun a b h => Subtype.ext (congrArg (fun x : Ol l => (x : Ql l)) h)
  rw [← vars_map_of_injective t hinj, ht] at hi
  obtain ⟨p, hp⟩ := genAll_mem (m := m) q A B' S' w cv ℓ
  rw [← hp] at hi
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ p hi)
  exact ⟨z, rfl⟩

variable {E : Cf l} {J : LvJ L m} {S : Finset (Pl L)} {q n : ℕ} (Y : TaylorWilesLevelData₂ (l := l) E J S q n) (θ' : IxS m S → OE E)
  {ι : Ql l ≃+* ℂ} {iw : Prop} {A : ℕ} {wt : (L →+* ℂ) → Fin m → ℤ} {E₀ : Fld} {R' : Rep m (Ol l)}
  {π' : AutomorphicRepresentationsGL.Cusp L (Fin m)} {Q : FramedDeformation.TaylorWilesPrimes q}

theorem ptY_tY_eq_satake_ev (hS : InitialGaloisDatum ι iw A wt J S E₀ R' π') (hT : ∀ x, IsHeckeEigenvalueOfRep R' x.1.1 (x.2.val + 1) (θ' x))
    (hTw : TwOf Y Q (placesOverSplitPrimes E₀ L)) {v : Pl L} (hvS : v ∉ S) (hsp : UnitarySimilitudeShimura.SplitE E₀ v) (hvw : ∀ i, v ≠ Y.w i)
    {k : ℕ} (hk : k ≤ m) : HeckePointExtension.ptY Y θ' (tY Y v k) = ι.symm (UnitaryTraceFormula.ev v m k (AutomorphicTensorProduct.sat (π'.loc v))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · unfold tY; rw [if_pos rfl, map_one, NormFunctor.EsymmOfInverses.ev_zero, map_one]
  · obtain ⟨a, h1, h2, hX⟩ := HeckePointExtension.exists_tY_eq_X Y hTw hvS hsp hvw hk0 hk
    rw [hX, HeckePointExtension.evaluationPoint_X]; apply ι.injective; rw [ι.apply_symm_apply]
    have := hT (Y.inj a); rw [h1, h2] at this
    exact NormFunctor.CentralHeckeEigenvalues.val_eq hS hvS hk this

theorem ext_eq (hS : InitialGaloisDatum ι iw A wt J S E₀ R' π') (hT : ∀ x, IsHeckeEigenvalueOfRep R' x.1.1 (x.2.val + 1) (θ' x))
    (hTw : TwOf Y Q (placesOverSplitPrimes E₀ L)) {A' B' ℓ : ℕ} {S' : Finset (Pl L)} {cv : Pl L → (Ol l)ˣ} (hSS' : S ⊆ S')
    (hw : ∀ i, Y.w i ∈ S') (t : MvPolynomial (TaylorWilesVariableIndexGL m q S') (OE E))
    (ht : t.map (integersInclusion E) = genAll l m q A' B' S' Y.w cv ℓ) (hsp : HasOnlySplitSphericalVars E₀ t) :
    extendHeckePoint Y S' (HeckePointExtension.ptY Y θ') t = thS ι π' q S' (genAll l m q A' B' S' Y.w cv ℓ) := by
  have hm : 0 < m := by have := hS.one; omega
  have hov : UnitaryTraceFormula.ovP L l ⊆ S := fun w h => hS.good.ell w h
  have hc : (HeckePointExtension.ptY Y θ').comp C = (algebraMap (Ol l) (Ql l)).comp (integersInclusion E) := by
    ext o; simp only [RingHom.comp_apply, HeckePointExtension.evaluationPoint_C]; rfl
  rw [← ht]
  unfold extendHeckePoint thS
  rw [coe_eval₂Hom, aeval_def, eval₂_map, hc]
  apply eval₂_congr
  intro i c hi hc0
  have hiv : i ∈ t.vars := (mem_vars i).2 ⟨c, mem_support_iff.2 hc0, hi⟩
  obtain ⟨z, rfl⟩ := vars_inl t ht hiv
  have hspz := hsp z hiv
  obtain ⟨⟨v, hvS', hvc⟩, k, b⟩ := z
  have hvS : v ∉ S := fun h => hvS' (hSS' h)
  have hvw : ∀ i, v ≠ Y.w i := fun i h => hvS' (by rw [h]; exact hw i)
  have hk : (k : ℕ) ≤ m := Nat.le_of_lt_succ k.isLt
  simp only [Sum.elim_inl, thP, aeval_X]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hcard := NormFunctor.LocalSphericalOperators.sph_card π' hm v (hS.sph v hvS)
    have hm' := ptY_tY_eq_satake_ev Y θ' hS hT hTw hvS hspz hvw (le_refl m)
    have hne : HeckePointExtension.ptY Y θ' (tY Y v m) ≠ 0 := by
      obtain ⟨a, h1, -, -⟩ := HeckePointExtension.exists_tY_eq_X Y hTw hvS hspz hvw hm le_rfl
      have hmem : tY Y v m ∈ centralHeckeMonoid Y := by rw [← h1]; exact Submonoid.subset_closure ⟨a, rfl⟩
      intro h0; have := HeckePointExtension.cen_one Y θ' hTw hov hm hT _ hmem; rw [h0, norm_zero] at this; exact zero_ne_one this
    have h0 : (0 : ℂ) ∉ AutomorphicTensorProduct.sat (π'.loc v) := fun h => hne (by
      rw [hm', NormFunctor.EsymmOfInverses.ev_top v _ hcard, Multiset.prod_eq_zero h, map_zero])
    rw [ptY_tY_eq_satake_ev Y θ' hS hT hTw hvS hspz hvw (Nat.sub_le m k), hm', Ring.inverse_eq_inv', ← map_inv₀, ← map_mul,
      NormFunctor.EsymmOfInverses.ev_inv v _ hcard h0 hk, div_eq_mul_inv]
  · simp only [↓reduceIte]
    exact ptY_tY_eq_satake_ev Y θ' hS hT hTw hvS hspz hvw hk
end
end NormFunctor.TwistRenameValues
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open NormFunctor (IsHeckeEigenvalueOfRep)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting

theorem heckeEigenvalueValues_holds : WeightedShifting.GenericElementValueAtEigensystem := by
  intro L _ _ m l _ E J S E₀ q n Q Y hm0 hE hJ hF hTw ι iw A B' ℓ wt R' π' θ' S' cv g hS hT hSS' hw hG
  obtain ⟨t, D, u, ht, hsp, heq⟩ := hG
  have hm : 0 < m := by have := hS.one; omega
  have hov : UnitaryTraceFormula.ovP L l ⊆ S := fun w h => hS.good.ell w h
  have hu1 := NormFunctor.HeckePointExtension.cen_one Y θ' hTw hov hm hT
  have hu : ∀ y : centralHeckeMonoid Y, IsUnit (NormFunctor.HeckePointExtension.ptY Y θ' y) := fun y => isUnit_iff_ne_zero.2 fun h0 => by
    have := hu1 y y.2; rw [h0, norm_zero] at this; exact zero_ne_one this
  have e := congrArg (IsLocalization.lift (M := centralHeckeMonoid Y) (S := Localization (centralHeckeMonoid Y)) hu) heq
  have hx : IsLocalization.lift (M := centralHeckeMonoid Y) (S := Localization (centralHeckeMonoid Y)) hu
      (extendHeckePoint Y S' (algebraMap Y.T₁ (Localization (centralHeckeMonoid Y))) t) = extendHeckePoint Y S' (NormFunctor.HeckePointExtension.ptY Y θ') t := by
    rw [← NormFunctor.HeckePointExtension.lift_ext Y θ' hu S']; rfl
  rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq, hx, NormFunctor.HeckePointExtension.evaluationPoint_rename_inl, map_mul, NormFunctor.HeckePointExtension.evaluationPoint_C] at e
  have hun : ‖((u : OE E) : Ql l)‖ = 1 := (LocalLiftingRing.B.unit_norm (Units.map (integersInclusion E).toMonoidHom u)).1
  rw [e, norm_mul, norm_mul, hu1 D D.2, one_mul, hun, one_mul,
    NormFunctor.TwistRenameValues.ext_eq Y θ' hS hT hTw hSS' hw t ht hsp]
end WeightedShifting
end
end
