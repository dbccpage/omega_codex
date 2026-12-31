import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PotentiallyCrystalline.FiniteHodgeTateWeights
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.DeRhamLifting
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.IsomorphismInvariance
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.ParahoricGenericity
import Gln.Reciprocity.RegularWeight.Statements.ChangeOfWeight.PatchedFunctorExistence
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.Main
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.SphericalMatching
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PreliminaryField.QuadraticStep
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.CrystallineLifting
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineRings.LiftingStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.ChangeOfWeightLifting
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.NormalisedFrobeniusValue
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.NonpolarisedIwahoriLifting
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.FrobeniusTraces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PreliminaryField.TotallyRealSubfield
section
open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false

noncomputable section
namespace SemistableCompatibility
namespace DeRhamWeightBounds
variable {p n : ℕ} [Fact p.Prime]

theorem drW_of_le {K L : Fld} {μ : HodgeTateWeightFamily p} {R : Rep n (Ol p)} (fd : FiniteDimensional ℚ L) (h : K ≤ L)
    (d : DrW K μ R) : DrW L μ R :=
  fun P hP hp => PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws p) fd (fun g hg => ⟨hg.1, NormFunctor.ConjugateBoxCondition.gal_anti h hg.2⟩) ⟨1, fun g _ => by simp⟩
    (d P hP hp)

theorem deRham_of_semistableBox {l N : ℕ} [Fact l.Prime] {lo hi : ℤ} {k : Fld} {P : Ideal Zb} {σ : Rep N (Ol l)}
    {j : Qb →+* Ql l} (hj : PadicHodge.Ind j P) (h : semistableBox l N lo hi k P σ) : PadicHodge.DeR (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j σ) := by
  obtain ⟨-, M, hd, -⟩ := h
  exact (hd.2 j hj).1

theorem sph_at {L : Fld} [NumberField L] {m : ℕ} {π : Cusp L (Fin m)} {w : Pl L} {P : Ideal Zb} (h : TameTaylorWilesSystems.Ov w P)
    (hs : PolarisedDeformation.Sph π P) : (π.loc w).Sph := by
  obtain ⟨hP, hs⟩ := hs
  rwa [NormFunctor.SphericalLevelExistence.pt_v h hP] at hs

theorem exists_unitary_baseChange_spherical {ι : Ql p ≃+* ℂ} {K L : Fld} [NumberField K] [NumberField L]
    {μ : HodgeTateWeightFamily p} {R' : Rep n (Ol p)} {π' : Cusp K (Fin n)} (hn : 1 < n) (fd : Fd K)
    (hA : DeRhamReciprocity.IsAttachedToUnitaryCuspForm False K ι (AutomorphyLifting.E.hf n) μ R' π') (twr : FieldTower₃ K L) (irr : Irr (Gal L) (gen R')) :
    ∃ π'' : Cusp L (Fin n), DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L ι (AutomorphyLifting.E.hf n) μ R' π'' ∧ π''.Unitary ∧ IsWeakBaseChangeOf π' π'' ∧
      ∀ P : Ideal Zb, P.IsMaximal → Sph π' P → Sph π'' P := by
  have hU : π'.Unitary := hA.uni
  obtain ⟨hbc, -, -, -, -, -, hex⟩ := (AutomorphyLifting.E.at' p n K ι π' (AutomorphyLifting.E.hf n) R').2 (by omega) hU hA.att
  obtain ⟨π'', hU'', bc⟩ := hex L twr irr
  have up := AutomorphicTensorProduct.TensorProductFromCohomology.lifting_auxiliary_third_holds n K L π' π'' fd twr hU hU'' bc
  have hinf := up.2.2.1
  refine ⟨π'', ⟨hU'', fun h => h.elim, (hbc L π'' (FramedDeformation.TowerRegularityDescent.le_of_fieldTower twr)).1 bc, hA.reg, fun j => ?_⟩, hU'', bc,
    fun P hP h => (up.2.2.2.2.2.2 P).2.1 h⟩
  rw [hinf]; exact hA.inf j

theorem dep {K : Fld} [FiniteDimensional ℚ K] {μ : HodgeTateWeightFamily p} {R : Rep n (Ol p)} (rep : IsRep (Gal K) R)
    (h : DrW K μ R) (j : Qb →+* Ql p) {σ : G} (hσ : σ ∈ Gal K) : μ (j.comp (σ : Qb →+* Qb)) = μ j := by
  have hL := PadicHodge.local_admissibility_laws p
  have hT := PadicHodge.trans p
  obtain ⟨P, hP, hp, hj⟩ := hT.ind j
  have hj' := DworkFamily.CyclotomicCyclicStep.ind_comp hj σ
  obtain ⟨P', hP', hp', hj''⟩ := hT.ind (j.comp (σ : Qb →+* Qb))
  obtain rfl := DworkFamily.CyclotomicCyclicStep.ind_uniq hj'' hj'
  have eqH := DworkFamily.CyclotomicCyclicStep.localSubgroup_comp_conj₂ (K := K) (M := K) (j := j) (P := P) hσ le_rfl
    (fun g hg x hx => (Gal K).mul_mem ((Gal K).mul_mem hg hx) ((Gal K).inv_mem hg))
  have d := (h P hP hp).2 j hj
  have d' := (h _ hP' hp').2 _ hj''
  rw [eqH] at d'
  have key : ∀ γ ∈ PadicHodge.localGaloisComap j K P, PadicHodge.localPullbackRep (j.comp (σ : Qb →+* Qb)) R γ =
      (gen R σ)⁻¹ * PadicHodge.localPullbackRep j R γ * (gen R σ)⁻¹⁻¹ := by
    intro γ hγ
    have hr : PadicHodge.res j γ ∈ Gal K := hγ.2
    have hg := rep.1.gen
    simp only [PadicHodge.localPullbackRep, DworkFamily.CyclotomicCyclicStep.res_comp, inv_inv]
    rw [hg _ ((Gal K).mul_mem ((Gal K).inv_mem hσ) hr) _ hσ, hg _ ((Gal K).inv_mem hσ) _ hr, hg.inv hσ]
  have r := PadicHodge.local_properties_restrict_iso hL (hT.op P j K hj inferInstance).1 le_rfl key
  have ht := ((r.2.2.2.1 (hL.hodgeTateOfDeRham _ _ _ d.1)).2 1 (μ j)).1 d.2
  exact (ht.uniq d'.2).symm

theorem mu_bdd {K : Fld} [FiniteDimensional ℚ K] {μ : HodgeTateWeightFamily p} {R : Rep n (Ol p)} (rep : IsRep (Gal K) R)
    (h : DrW K μ R) : ∃ C : ℕ, ∀ j, ∀ x ∈ μ j, |x| ≤ C := by
  obtain ⟨j₀, -, -⟩ := PadicHodge.exists_place (p := p)
  let r : G → (K →ₐ[ℚ] Qb) := fun g => g.toAlgHom.comp K.val
  have key : ∀ g g' : G, r g = r g' → μ (j₀.comp (g' : Qb →+* Qb)) = μ (j₀.comp (g : Qb →+* Qb)) := by
    intro g g' e
    have hs : g⁻¹ * g' ∈ Gal K := NormFunctor.ConjugateBoxCondition.mem_gal.2 fun x hx => by
      have := congrArg (fun f : K →ₐ[ℚ] Qb => f ⟨x, hx⟩) e
      change g x = g' x at this
      simp [AlgEquiv.mul_apply, ← this]
    have e2 : j₀.comp (g' : Qb →+* Qb) = (j₀.comp (g : Qb →+* Qb)).comp ((g⁻¹ * g' : G) : Qb →+* Qb) :=
      RingHom.ext fun x => by simp [AlgEquiv.mul_apply]
    rw [e2, dep rep h _ hs]
  have fin : (Set.range μ).Finite := by
    refine (Set.finite_range fun τ : Set.range r => μ (j₀.comp ((Classical.choose τ.2 : G) : Qb →+* Qb))).subset ?_
    rintro _ ⟨j, rfl⟩
    obtain ⟨g, hg⟩ := WeilDeligneTheory.S.emb_rel' j₀ j
    have ej : j = j₀.comp (g : Qb →+* Qb) := RingHom.ext fun x => (hg x).symm
    refine ⟨⟨r g, g, rfl⟩, ?_⟩
    rw [ej]
    exact key _ _ (Classical.choose_spec (⟨g, rfl⟩ : ∃ g', r g' = r g)).symm
  have fin2 : (⋃ M ∈ Set.range μ, {x : ℤ | x ∈ M}).Finite :=
    fin.biUnion fun M _ => M.toFinset.finite_toSet.subset fun x hx => by simpa using hx
  obtain ⟨C, hC⟩ := (fin2.image fun x => |x|).bddAbove
  exact ⟨C.toNat, fun j x hx => (hC ⟨x, Set.mem_biUnion ⟨j, rfl⟩ hx, rfl⟩).trans (Int.self_le_toNat C)⟩

theorem nuInv {K : Fld} [FiniteDimensional ℚ K] {μ : HodgeTateWeightFamily p} {R : Rep n (Ol p)} (rep : IsRep (Gal K) R)
    (h : DrW K μ R) (j j' : Qb →+* Ql p) (e : ∀ x ∈ K, j x = j' x) : μ j = μ j' := by
  obtain ⟨g, hg⟩ := WeilDeligneTheory.S.emb_rel' j j'
  have ej : j' = j.comp (g : Qb →+* Qb) := RingHom.ext fun x => (hg x).symm
  have hs : g ∈ Gal K := NormFunctor.ConjugateBoxCondition.mem_gal.2 fun x hx => j.injective ((hg x).trans (e x hx).symm)
  rw [ej, dep rep h j hs]

end DeRhamWeightBounds
end SemistableCompatibility
end
end
section

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL IsLev)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.ModifiedLevelStructure
open NormFunctor.SphericalLevelExistence
variable {L : CharactersWithLocalConditions.Fld} [NumberField L]
set_option linter.unusedSectionVars false

theorem exists_prime_over_place (w : Pl L) : ∃ P : Ideal CharactersWithLocalConditions.Zb, TameTaylorWilesSystems.Ov w P := by
  obtain ⟨P, hPm, hPw⟩ := WeilDeligneTheory.exists_over L w
  exact ⟨P, ⟨hPm, hPw⟩⟩

theorem mem_iff_mem_SB {B : Finset ℕ} {S : Finset (Pl L)} (hS : ∀ w P, TameTaylorWilesSystems.Ov w P → (AutomorphyLiftingStatement.Off B P ↔ w ∉ S)) (w : Pl L) :
    w ∈ S ↔ w ∈ PlacesOverPrimes₂ L B := by
  obtain ⟨P, hP⟩ := exists_prime_over_place w
  have h1 := hS w P hP
  have h2 := off_iff B hP
  tauto

theorem neat_of_le_small_level {m b : ℕ} (π : Cusp L (Fin m)) (hb : b.Prime) (J : NormFunctor.LvJ L m) (w : Pl L) (hw : (b : 𝓞 L) ∈ w.asIdeal)
    (hJ : J w ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m (kk b π hb w)) : ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicGL₅ L m) (prodGL J) := by
  intro g γ hg hγ
  have hmem : localComponentGL w (g⁻¹ * rationalToAdelicGL₅ L m γ * g) ∈ J w := by
    simp only [prodGL, Subgroup.mem_iInf, Subgroup.mem_comap] at hg; exact hg w
  replace hmem := hJ hmem
  have hx : (localComponentGL w g)⁻¹ * localComponentGL w (rationalToAdelicGL₅ L m γ) * localComponentGL w g = localComponentGL w (g⁻¹ * rationalToAdelicGL₅ L m γ * g) := by
    simp only [map_mul, map_inv]
  have hfin : IsOfFinOrder (localComponentGL w (g⁻¹ * rationalToAdelicGL₅ L m γ * g)) := by
    have := MonoidHom.isOfFinOrder ((MulAut.conj (localComponentGL w g)⁻¹).toMonoidHom.comp ((localComponentGL w).comp (rationalToAdelicGL₅ L m))) hγ
    rw [← hx]; simpa [MulAut.conj_apply] using this
  have h1 := UnitaryCusps.UnitarySymmetricSpace₂.congruenceTorsionFree_holds₃ L (Fin m) w b _ hb hw ((congruenceDepth_spec b π hb w).2 _ hmem) hfin
  rw [← hx] at h1
  have h2 : localComponentGL w (rationalToAdelicGL₅ L m γ) = 1 := by
    have := congrArg (fun x => localComponentGL w g * x * (localComponentGL w g)⁻¹) h1
    simpa [mul_assoc] using this
  refine Units.ext (Matrix.ext fun i j => ?_)
  have h3 := congrArg (fun x : GL (Fin m) (Fv L w) => x.val i j) h2
  change AdelicSymplecticBasics.toV w (γ.val i j) = (1 : Matrix (Fin m) (Fin m) (Fv L w)) i j at h3
  apply (AdelicSymplecticBasics.toV w).injective
  rw [h3, Units.val_one, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

section lev
open Classical in
def principalLevelOnSet {m : ℕ} (l : ℕ) (S : Finset (Pl L)) (K : ℕ) : NormFunctor.LvJ L m := fun w =>
  if w ∈ UnitaryTraceFormula.ovP L l then SymplecticTransfer.IntegralGLSubgroup w (Fin m) else if w ∈ S then UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m K else SymplecticTransfer.IntegralGLSubgroup w (Fin m)
open Classical in
def principalLevelOnSetUpdate {m : ℕ} (l : ℕ) (S : Finset (Pl L)) (K : ℕ) (w₀ : Pl L) (K₀ : Subgroup (GL (Fin m) (Fv L w₀))) : NormFunctor.LvJ L m := fun w => if h : w = w₀ then h ▸ K₀ else principalLevelOnSet l S K w

theorem levJ'_self {m : ℕ} (l : ℕ) (S : Finset (Pl L)) (K : ℕ) (w₀ : Pl L) (K₀ : Subgroup (GL (Fin m) (Fv L w₀))) : principalLevelOnSetUpdate l S K w₀ K₀ w₀ = K₀ := by simp [principalLevelOnSetUpdate]
theorem levJ'_ne {m : ℕ} (l : ℕ) (S : Finset (Pl L)) (K : ℕ) {w₀ : Pl L} (K₀ : Subgroup (GL (Fin m) (Fv L w₀))) {w : Pl L} (h : w ≠ w₀) : principalLevelOnSetUpdate l S K w₀ K₀ w = principalLevelOnSet l S K w := by simp [principalLevelOnSetUpdate, h]
end lev

theorem levG_holds : NormFunctor.C.ExistsLevelWithGivenLocalSubgroup := by
  intro L _ _ m l _ ι hm π B S w₀ K₀ hlB ⟨b, hbB, hb, hbl, hbw₀⟩ hsph hS hw₀S hw₀l hK₀o hK₀le ⟨y₀, hy₀, hfix₀⟩
  have hl : l.Prime := Fact.out
  classical
  obtain ⟨k₁, hk₁⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (hK₀o.mem_nhds K₀.one_mem)
  set K := max (S.sup fun w => kk b π hb w) k₁ with hK
  have hKw : ∀ w ∈ S, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m K ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m (kk b π hb w) := fun w hw =>
    congruenceSubgroup_antitone ((Finset.le_sup (f := fun w => kk b π hb w) hw).trans (le_max_left _ _))
  have hK₁ : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ m K ≤ K₀ := fun g hg => hk₁ g (by
    rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL] at hg; exact SymplecticTransfer.principalCongruenceSubgroupGL_anti (le_max_right _ _) hg)
  have hmS := mem_iff_mem_SB hS
  have hlS : ∀ w ∈ UnitaryTraceFormula.ovP L l, w ∈ S := fun w hw => (hmS w).2 ⟨l, hlB, hl, hw⟩
  have hlev : ∀ w, IsOpen (principalLevelOnSet (m := m) l S K w : Set (GL (Fin m) (Fv L w))) ∧ principalLevelOnSet l S K w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin m) := by
    intro w; unfold principalLevelOnSet; split_ifs
    · exact ⟨SymplecticTransfer.integralGLSubgroup_open, le_rfl⟩
    · rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL]; exact ⟨SymplecticTransfer.principalCongruenceSubgroupGL_open _, SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _⟩
    · exact ⟨SymplecticTransfer.integralGLSubgroup_open, le_rfl⟩
  have hfinJ : {w | principalLevelOnSet (m := m) l S K w ≠ SymplecticTransfer.IntegralGLSubgroup w (Fin m)} ⊆ S := fun w hw => by
    by_contra h; rw [Finset.mem_coe] at h; exact hw (by simp [principalLevelOnSet, h])
  obtain ⟨wb, hwb⟩ := ex_over_p (L := L) hb
  have hwbS : wb ∈ S := (hmS wb).2 ⟨b, hbB, hb, hwb⟩
  have hwbl : wb ∉ UnitaryTraceFormula.ovP L l := not_both hb hl hbl hwb
  have hwb0 : wb ≠ w₀ := fun h => hbw₀ (h ▸ hwb)
  have hJwb : principalLevelOnSet (m := m) l S K wb = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ wb m K := by simp [principalLevelOnSet, hwbl, hwbS]
  have hfJ : NormFunctor.HasLocalFixedVectors π (principalLevelOnSet l S K) := by
    intro w
    obtain ⟨P, hov⟩ := exists_prime_over_place w
    by_cases h1 : w ∈ UnitaryTraceFormula.ovP L l
    · obtain ⟨y, hy, hk⟩ := sph_at hov (hsph P hov.1 (Or.inr ((natCast_mem_iff_of_liesOver₂ hov l).2 h1)))
      exact ⟨y, hy, fun z hz => hk z (by simpa [principalLevelOnSet, h1] using hz)⟩
    by_cases h2 : w ∈ S
    · obtain ⟨y, hy, hk⟩ := (congruenceDepth_spec b π hb w).1
      exact ⟨y, hy, fun z hz => hk z (hKw w h2 (by simpa [principalLevelOnSet, h1, h2] using hz))⟩
    · obtain ⟨y, hy, hk⟩ := sph_at hov (hsph P hov.1 (Or.inl ((hS w P hov).2 h2)))
      exact ⟨y, hy, fun z hz => hk z (by simpa [principalLevelOnSet, h1, h2] using hz)⟩
  have hoff : ∀ w ∉ S, principalLevelOnSet (m := m) l S K w = SymplecticTransfer.IntegralGLSubgroup w (Fin m) := fun w hw => by
    simp [principalLevelOnSet, hw, show w ∉ UnitaryTraceFormula.ovP L l from fun h => hw (hlS w h)]
  have hne : ∀ w ∉ S, w ≠ w₀ := fun w hw h => hw (h ▸ hw₀S)
  refine ⟨principalLevelOnSet l S K, principalLevelOnSetUpdate l S K w₀ K₀,
    ⟨⟨hlev, S.finite_toSet.subset hfinJ⟩, neat_of_le_small_level π hb _ wb hwb (by rw [hJwb]; exact hKw wb hwbS), hoff, hlS⟩,
    ⟨⟨fun w => ?_, S.finite_toSet.subset fun w hw => ?_⟩,
      neat_of_le_small_level π hb _ wb hwb (by rw [levJ'_ne _ _ _ _ hwb0, hJwb]; exact hKw wb hwbS),
      fun w hw => by rw [levJ'_ne _ _ _ _ (hne w hw)]; exact hoff w hw, hlS⟩,
    hfJ, fun w => ?_, ⟨fun w => if w ∈ S then K else 0, fun w => by simp only [hmS, cP_mem_SB_iff], fun w hw => ?_⟩,
    levJ'_self .., fun w => ?_, fun w hw => ?_⟩
  · by_cases h : w = w₀
    · rw [h, levJ'_self]; exact ⟨hK₀o, hK₀le⟩
    · rw [levJ'_ne _ _ _ _ h]; exact hlev w
  · by_cases h : w = w₀
    · exact h ▸ hw₀S
    · rw [Set.mem_ofPred_eq, levJ'_ne _ _ _ _ h] at hw; exact hfinJ hw
  · by_cases h : w = w₀
    · rw [h]; exact ⟨y₀, hy₀, by rw [levJ'_self]; exact hfix₀⟩
    · rw [levJ'_ne _ _ _ _ h]; exact hfJ w
  · by_cases h : w ∈ S
    · simp [principalLevelOnSet, hw, h]
    · simp [principalLevelOnSet, hw, h, Km_zero_eq_integralGL]
  · by_cases h : w = w₀
    · have hJ0 : principalLevelOnSet (m := m) l S K w₀ = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ m K := by simp [principalLevelOnSet, hw₀l, hw₀S]
      rw [h, levJ'_self, hJ0]
      refine ⟨hK₁, fun g hg k hk => ?_⟩
      rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL] at hk ⊢
      exact SymplecticTransfer.principalCongruenceSubgroupGL_conj (hK₀le hg) hk
    · rw [levJ'_ne _ _ _ _ h]; exact ⟨le_rfl, fun g hg k hk => mul_mem (mul_mem hg hk) (inv_mem hg)⟩
  · have : w ≠ w₀ := fun h => hw₀l (h ▸ hw)
    rw [levJ'_ne _ _ _ _ this]; simp [principalLevelOnSet, hw]

end NormFunctor.ModifiedLevelStructure
end
end
section

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL IsLev)
open NormFunctor.SphericalLevelExistence SemistableCompatibility.IwahoriLevelExistence
set_option linter.unusedVariables false

noncomputable section
namespace SemistableCompatibility
namespace NeatIwahoriLevel
variable {L : CharactersWithLocalConditions.Fld} [NumberField L]
set_option linter.unusedSectionVars false

theorem isLev_levH {m l : ℕ} {J : NormFunctor.LvJ L m} (h : IsLev J) : IsLev (ReciprocityAssembly.A.hyperspecialAtResidueCharLevel l J) := by
  refine ⟨fun w => ?_, h.2.subset fun w hw => ?_⟩
  · unfold ReciprocityAssembly.A.hyperspecialAtResidueCharLevel; split_ifs
    · exact ⟨Subgroup.isOpen_mono (h.1 w).2 (h.1 w).1, le_rfl⟩
    · exact h.1 w
  · intro e; apply hw; unfold ReciprocityAssembly.A.hyperspecialAtResidueCharLevel; split_ifs
    · rfl
    · exact e

section lev
variable {m : ℕ} {l p : ℕ} {B : Finset ℕ} {π : Cusp L (Fin m)} {hp : p.Prime}
variable [IsCMField L]

theorem neat_prodGL_levH_JI (hl : l.Prime) (hpl : p ≠ l) (hpB : p ∈ B) :
    ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicGL₅ L m) (prodGL (ReciprocityAssembly.A.hyperspecialAtResidueCharLevel l (IwahoriPrincipalLevel₄ l p B π hp))) := by
  intro g γ hg hγ
  obtain ⟨w, hw⟩ := ex_over_p (L := L) hp
  have hwl : w ∉ UnitaryTraceFormula.ovP L l := not_both hp hl hpl hw
  have hJ : ReciprocityAssembly.A.hyperspecialAtResidueCharLevel l (IwahoriPrincipalLevel₄ l p B π hp) w = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m (k0 p B π hp w) := by simp [ReciprocityAssembly.A.hyperspecialAtResidueCharLevel, IwahoriPrincipalLevel₄, hwl]
  have hmem : localComponentGL w (g⁻¹ * rationalToAdelicGL₅ L m γ * g) ∈ ReciprocityAssembly.A.hyperspecialAtResidueCharLevel l (IwahoriPrincipalLevel₄ l p B π hp) w := by
    simp only [prodGL, Subgroup.mem_iInf, Subgroup.mem_comap] at hg; exact hg w
  rw [hJ] at hmem
  replace hmem := congruenceSubgroup_antitone (k0_ge (show w ∈ PlacesOverPrimes₂ L B from ⟨p, hpB, hp, hw⟩)) hmem
  have hx : (localComponentGL w g)⁻¹ * localComponentGL w (rationalToAdelicGL₅ L m γ) * localComponentGL w g = localComponentGL w (g⁻¹ * rationalToAdelicGL₅ L m γ * g) := by
    simp only [map_mul, map_inv]
  have hfin : IsOfFinOrder (localComponentGL w (g⁻¹ * rationalToAdelicGL₅ L m γ * g)) := by
    have := MonoidHom.isOfFinOrder ((MulAut.conj (localComponentGL w g)⁻¹).toMonoidHom.comp ((localComponentGL w).comp (rationalToAdelicGL₅ L m))) hγ
    rw [← hx]; simpa [MulAut.conj_apply] using this
  have h1 := UnitaryCusps.UnitarySymmetricSpace₂.congruenceTorsionFree_holds₃ L (Fin m) w p _ hp hw ((congruenceDepth_spec p π hp w).2 _ hmem) hfin
  rw [← hx] at h1
  have h2 : localComponentGL w (rationalToAdelicGL₅ L m γ) = 1 := by
    have := congrArg (fun x => localComponentGL w g * x * (localComponentGL w g)⁻¹) h1
    simpa [mul_assoc] using this
  refine Units.ext (Matrix.ext fun i j => ?_)
  have h3 := congrArg (fun x : GL (Fin m) (Fv L w) => x.val i j) h2
  change AdelicSymplecticBasics.toV w (γ.val i j) = (1 : Matrix (Fin m) (Fin m) (Fv L w)) i j at h3
  apply (AdelicSymplecticBasics.toV w).injective
  rw [h3, Units.val_one, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

end lev

theorem levExI2 {m : ℕ} (l : ℕ) [Fact l.Prime] [IsCMField L] (π : Cusp L (Fin m)) (B : Finset ℕ) (hlB : l ∈ B)
    (hpB : ∃ p ∈ B, p.Prime ∧ p ≠ l)
    (hsph : ∀ P : Ideal CharactersWithLocalConditions.Zb, P.IsMaximal → AutomorphyLiftingStatement.Off B P → PolarisedDeformation.Sph π P)
    (hiw : ∀ P : Ideal CharactersWithLocalConditions.Zb, P.IsMaximal → (l : CharactersWithLocalConditions.Zb) ∈ P → PolarisedDeformation.HasIwahoriFixedVector π P) :
    ∃ (J : NormFunctor.LvJ L m) (S : Finset (Pl L)), NormFunctor.IsHyperspecialOutsideLevel l J S ∧ NormFunctor.HasLocalFixedVectors π J ∧
      (∀ w P, TameTaylorWilesSystems.Ov w P → (AutomorphyLiftingStatement.Off B P ↔ w ∉ S)) ∧ (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w m) ∧ NormFunctor.IsPrincipalCongruenceLevel l J ∧
      NormFunctor.IsHyperspecialOutsideLevel l (ReciprocityAssembly.A.hyperspecialAtResidueCharLevel l J) S := by
  obtain ⟨p, hpB', hp, hpl⟩ := hpB
  have hl : l.Prime := Fact.out
  refine ⟨IwahoriPrincipalLevel₄ l p B π hp, (finite_SB B).toFinset, ⟨isLev_JI hl, neat_prodGL_JI hl hpl hpB', fun w hw => ?_, fun w hw => ?_⟩,
    fixJ_JI_of_spherical_iwahori hsph hiw, fun w P h => ?_, fun w hw => by simp [IwahoriPrincipalLevel₄, hw],
    ⟨k0 p B π hp, level_conjugatePlace_eq, fun w hw => by simp [IwahoriPrincipalLevel₄, hw]⟩,
    ⟨isLev_levH (isLev_JI hl), neat_prodGL_levH_JI hl hpl hpB', fun w hw => ?_, fun w hw => ?_⟩⟩
  · have : w ∉ PlacesOverPrimes₂ L B := by simpa using hw
    have h2 : w ∉ UnitaryTraceFormula.ovP L l := fun h => this ⟨l, hlB, hl, h⟩
    simp [IwahoriPrincipalLevel₄, h2, k0_off this, Km_zero_eq_integralGL]
  · have : w ∈ PlacesOverPrimes₂ L B := ⟨l, hlB, hl, hw⟩
    simpa using this
  · rw [off_iff B h]; simp
  · have : w ∉ PlacesOverPrimes₂ L B := by simpa using hw
    have h2 : w ∉ UnitaryTraceFormula.ovP L l := fun h => this ⟨l, hlB, hl, h⟩
    simp [ReciprocityAssembly.A.hyperspecialAtResidueCharLevel, IwahoriPrincipalLevel₄, h2, k0_off this, Km_zero_eq_integralGL]
  · have : w ∈ PlacesOverPrimes₂ L B := ⟨l, hlB, hl, hw⟩
    simpa using this

end NeatIwahoriLevel
end SemistableCompatibility
end
end
section

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL IsLev)
set_option linter.unusedVariables false

noncomputable section
namespace SemistableCompatibility.IwahoriPrincipalLevel
open NormFunctor.SphericalLevelExistence NormFunctor.ModifiedLevelStructure
variable {L : CharactersWithLocalConditions.Fld} [NumberField L]
set_option linter.unusedSectionVars false

section lev
open Classical in
def iwahoriOverPrincipalOnSetLevel {m : ℕ} (l : ℕ) (S : Finset (Pl L)) (K : ℕ) : NormFunctor.LvJ L m := fun w =>
  if w ∈ UnitaryTraceFormula.ovP L l then AutomorphicRepresentationsGL.Iw w m else if w ∈ S then UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m K else SymplecticTransfer.IntegralGLSubgroup w (Fin m)
open Classical in
def iwahoriPrincipalLevelUpdate {m : ℕ} (l : ℕ) (S : Finset (Pl L)) (K : ℕ) (w₀ : Pl L) (K₀ : Subgroup (GL (Fin m) (Fv L w₀))) :
    NormFunctor.LvJ L m := fun w => if h : w = w₀ then h ▸ K₀ else iwahoriOverPrincipalOnSetLevel l S K w

theorem iwahoriOverPrincipalOnSetLevel'_self {m : ℕ} (l : ℕ) (S : Finset (Pl L)) (K : ℕ) (w₀ : Pl L) (K₀ : Subgroup (GL (Fin m) (Fv L w₀))) :
    iwahoriPrincipalLevelUpdate l S K w₀ K₀ w₀ = K₀ := by simp [iwahoriPrincipalLevelUpdate]
theorem iwahoriOverPrincipalOnSetLevel'_ne {m : ℕ} (l : ℕ) (S : Finset (Pl L)) (K : ℕ) {w₀ : Pl L} (K₀ : Subgroup (GL (Fin m) (Fv L w₀)))
    {w : Pl L} (h : w ≠ w₀) : iwahoriPrincipalLevelUpdate l S K w₀ K₀ w = iwahoriOverPrincipalOnSetLevel l S K w := by simp [iwahoriPrincipalLevelUpdate, h]
end lev

theorem exists_good_level_iwahori {m l : ℕ} [Fact l.Prime] [IsCMField L] (π : Cusp L (Fin m)) (B : Finset ℕ) (S : Finset (Pl L))
    (w₀ : Pl L) (K₀ : Subgroup (GL (Fin m) (Fv L w₀))) (hlB : l ∈ B)
    (hbB' : ∃ b ∈ B, b.Prime ∧ b ≠ l ∧ (b : 𝓞 L) ∉ w₀.asIdeal)
    (hsph : ∀ P : Ideal CharactersWithLocalConditions.Zb, P.IsMaximal → AutomorphyLiftingStatement.Off B P → PolarisedDeformation.Sph π P)
    (hiw : ∀ P : Ideal CharactersWithLocalConditions.Zb, P.IsMaximal → (l : CharactersWithLocalConditions.Zb) ∈ P → PolarisedDeformation.HasIwahoriFixedVector π P)
    (hS : ∀ w P, TameTaylorWilesSystems.Ov w P → (AutomorphyLiftingStatement.Off B P ↔ w ∉ S)) (hw₀S : w₀ ∈ S) (hw₀l : w₀ ∉ UnitaryTraceFormula.ovP L l)
    (hK₀o : IsOpen (K₀ : Set (GL (Fin m) (Fv L w₀)))) (hK₀le : K₀ ≤ SymplecticTransfer.IntegralGLSubgroup w₀ (Fin m))
    (hy : ∃ y : (π.loc w₀).Y, y ≠ 0 ∧ ∀ z ∈ K₀, (π.loc w₀).π z y = y) :
    ∃ J J' : NormFunctor.LvJ L m, NormFunctor.IsHyperspecialOutsideLevel l J S ∧ NormFunctor.IsHyperspecialOutsideLevel l J' S ∧ NormFunctor.HasLocalFixedVectors π J ∧ NormFunctor.HasLocalFixedVectors π J' ∧ NormFunctor.IsPrincipalCongruenceLevel l J ∧ J' w₀ = K₀ ∧
      (∀ w, J w ≤ J' w ∧ ∀ g ∈ J' w, ∀ k ∈ J w, g * k * g⁻¹ ∈ J w) ∧
      (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w m ∧ J' w = AutomorphicRepresentationsGL.Iw w m) ∧ NormFunctor.IsHyperspecialOutsideLevel l (ReciprocityAssembly.A.hyperspecialAtResidueCharLevel l J') S := by
  obtain ⟨b, hbB, hb, hbl, hbw₀⟩ := hbB'
  obtain ⟨y₀, hy₀, hfix₀⟩ := hy
  have hl : l.Prime := Fact.out
  classical
  obtain ⟨k₁, hk₁⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (hK₀o.mem_nhds K₀.one_mem)
  set K := max (S.sup fun w => kk b π hb w) k₁ with hK
  have hKw : ∀ w ∈ S, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m K ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m (kk b π hb w) := fun w hw =>
    congruenceSubgroup_antitone ((Finset.le_sup (f := fun w => kk b π hb w) hw).trans (le_max_left _ _))
  have hK₁ : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ m K ≤ K₀ := fun g hg => hk₁ g (by
    rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL] at hg; exact SymplecticTransfer.principalCongruenceSubgroupGL_anti (le_max_right _ _) hg)
  have hmS := mem_iff_mem_SB hS
  have hlS : ∀ w ∈ UnitaryTraceFormula.ovP L l, w ∈ S := fun w hw => (hmS w).2 ⟨l, hlB, hl, hw⟩
  have hlev : ∀ w, IsOpen (iwahoriOverPrincipalOnSetLevel (m := m) l S K w : Set (GL (Fin m) (Fv L w))) ∧
      iwahoriOverPrincipalOnSetLevel l S K w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin m) := by
    intro w; unfold iwahoriOverPrincipalOnSetLevel; split_ifs
    · exact ⟨SimpleTraceFormula.Iw.I_open, SimpleTraceFormula.SpectralComparison.iwahoriSubgroup_le_integralGL w⟩
    · rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL]; exact ⟨SymplecticTransfer.principalCongruenceSubgroupGL_open _, SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _⟩
    · exact ⟨SymplecticTransfer.integralGLSubgroup_open, le_rfl⟩
  have hfinJ : {w | iwahoriOverPrincipalOnSetLevel (m := m) l S K w ≠ SymplecticTransfer.IntegralGLSubgroup w (Fin m)} ⊆ S := fun w hw => by
    by_contra h; rw [Finset.mem_coe] at h
    exact hw (by simp [iwahoriOverPrincipalOnSetLevel, h, show w ∉ UnitaryTraceFormula.ovP L l from fun h' => h (hlS w h')])
  obtain ⟨wb, hwb⟩ := ex_over_p (L := L) hb
  have hwbS : wb ∈ S := (hmS wb).2 ⟨b, hbB, hb, hwb⟩
  have hwbl : wb ∉ UnitaryTraceFormula.ovP L l := not_both hb hl hbl hwb
  have hwb0 : wb ≠ w₀ := fun h => hbw₀ (h ▸ hwb)
  have hJwb : iwahoriOverPrincipalOnSetLevel (m := m) l S K wb = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ wb m K := by simp [iwahoriOverPrincipalOnSetLevel, hwbl, hwbS]
  have hfJ : NormFunctor.HasLocalFixedVectors π (iwahoriOverPrincipalOnSetLevel l S K) := by
    intro w
    obtain ⟨P, hov⟩ := exists_prime_over_place w
    by_cases h1 : w ∈ UnitaryTraceFormula.ovP L l
    · obtain ⟨y, hy, hk⟩ := SemistableCompatibility.IwahoriLevelExistence.fixes_iwahori_of_over hov (hiw P hov.1 ((natCast_mem_iff_of_liesOver₂ hov l).2 h1))
      exact ⟨y, hy, fun z hz => hk z (by simpa [iwahoriOverPrincipalOnSetLevel, h1] using hz)⟩
    by_cases h2 : w ∈ S
    · obtain ⟨y, hy, hk⟩ := (congruenceDepth_spec b π hb w).1
      exact ⟨y, hy, fun z hz => hk z (hKw w h2 (by simpa [iwahoriOverPrincipalOnSetLevel, h1, h2] using hz))⟩
    · obtain ⟨y, hy, hk⟩ := sph_at hov (hsph P hov.1 ((hS w P hov).2 h2))
      exact ⟨y, hy, fun z hz => hk z (by simpa [iwahoriOverPrincipalOnSetLevel, h1, h2] using hz)⟩
  have hoff : ∀ w ∉ S, iwahoriOverPrincipalOnSetLevel (m := m) l S K w = SymplecticTransfer.IntegralGLSubgroup w (Fin m) := fun w hw => by
    simp [iwahoriOverPrincipalOnSetLevel, hw, show w ∉ UnitaryTraceFormula.ovP L l from fun h => hw (hlS w h)]
  have hne : ∀ w ∉ S, w ≠ w₀ := fun w hw h => hw (h ▸ hw₀S)
  have hlev' : ∀ w, IsOpen (iwahoriPrincipalLevelUpdate (m := m) l S K w₀ K₀ w : Set (GL (Fin m) (Fv L w))) ∧
      iwahoriPrincipalLevelUpdate l S K w₀ K₀ w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin m) := fun w => by
    by_cases h : w = w₀
    · subst h; rw [iwahoriOverPrincipalOnSetLevel'_self]; exact ⟨hK₀o, hK₀le⟩
    · rw [iwahoriOverPrincipalOnSetLevel'_ne _ _ _ _ h]; exact hlev w
  have hfin' : {w | iwahoriPrincipalLevelUpdate (m := m) l S K w₀ K₀ w ≠ SymplecticTransfer.IntegralGLSubgroup w (Fin m)} ⊆ S := fun w hw => by
    by_cases h : w = w₀
    · exact h ▸ hw₀S
    · rw [Set.mem_ofPred_eq, iwahoriOverPrincipalOnSetLevel'_ne _ _ _ _ h] at hw; exact hfinJ hw
  have good' : NormFunctor.IsHyperspecialOutsideLevel l (iwahoriPrincipalLevelUpdate l S K w₀ K₀) S :=
    ⟨⟨hlev', S.finite_toSet.subset hfin'⟩,
      neat_of_le_small_level π hb _ wb hwb (by rw [iwahoriOverPrincipalOnSetLevel'_ne _ _ _ _ hwb0, hJwb]; exact hKw wb hwbS),
      fun w hw => by rw [iwahoriOverPrincipalOnSetLevel'_ne _ _ _ _ (hne w hw)]; exact hoff w hw, hlS⟩
  refine ⟨iwahoriOverPrincipalOnSetLevel l S K, iwahoriPrincipalLevelUpdate l S K w₀ K₀,
    ⟨⟨hlev, S.finite_toSet.subset hfinJ⟩, neat_of_le_small_level π hb _ wb hwb (by rw [hJwb]; exact hKw wb hwbS), hoff, hlS⟩,
    good', hfJ, fun w => ?_, ⟨fun w => if w ∈ S then K else 0, fun w => by simp only [hmS, cP_mem_SB_iff], fun w hw => ?_⟩,
    iwahoriOverPrincipalOnSetLevel'_self .., fun w => ?_, fun w hw => ?_, ?_⟩
  · by_cases h : w = w₀
    · subst h; exact ⟨y₀, hy₀, by rw [iwahoriOverPrincipalOnSetLevel'_self]; exact hfix₀⟩
    · rw [iwahoriOverPrincipalOnSetLevel'_ne _ _ _ _ h]; exact hfJ w
  · by_cases h : w ∈ S
    · simp [iwahoriOverPrincipalOnSetLevel, hw, h]
    · simp [iwahoriOverPrincipalOnSetLevel, hw, h, Km_zero_eq_integralGL]
  · by_cases h : w = w₀
    · have hJ0 : iwahoriOverPrincipalOnSetLevel (m := m) l S K w₀ = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ m K := by simp [iwahoriOverPrincipalOnSetLevel, hw₀l, hw₀S]
      subst h
      rw [iwahoriOverPrincipalOnSetLevel'_self, hJ0]
      refine ⟨hK₁, fun g hg k hk => ?_⟩
      rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL] at hk ⊢
      exact SymplecticTransfer.principalCongruenceSubgroupGL_conj (hK₀le hg) hk
    · rw [iwahoriOverPrincipalOnSetLevel'_ne _ _ _ _ h]; exact ⟨le_rfl, fun g hg k hk => mul_mem (mul_mem hg hk) (inv_mem hg)⟩
  · have : w ≠ w₀ := fun h => hw₀l (h ▸ hw)
    rw [iwahoriOverPrincipalOnSetLevel'_ne _ _ _ _ this]; simp [iwahoriOverPrincipalOnSetLevel, hw]
  · refine ⟨⟨fun w => ?_, S.finite_toSet.subset fun w hw => ?_⟩, neat_of_le_small_level π hb _ wb hwb ?_, fun w hw => ?_, hlS⟩
    · unfold ReciprocityAssembly.A.hyperspecialAtResidueCharLevel; split_ifs
      · exact ⟨SymplecticTransfer.integralGLSubgroup_open, le_rfl⟩
      · exact hlev' w
    · by_cases h : w ∈ UnitaryTraceFormula.ovP L l
      · exact hlS w h
      · apply hfin'; intro e; apply hw; simp [ReciprocityAssembly.A.hyperspecialAtResidueCharLevel, h, e]
    · have : ReciprocityAssembly.A.hyperspecialAtResidueCharLevel l (iwahoriPrincipalLevelUpdate (m := m) l S K w₀ K₀) wb = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ wb m K := by
        rw [← hJwb, ← iwahoriOverPrincipalOnSetLevel'_ne l S K K₀ hwb0]; simp [ReciprocityAssembly.A.hyperspecialAtResidueCharLevel, hwbl]
      rw [this]; exact hKw wb hwbS
    · have h : w ∉ UnitaryTraceFormula.ovP L l := fun h => hw (hlS w h)
      simp only [ReciprocityAssembly.A.hyperspecialAtResidueCharLevel, h, if_false]; exact good'.off w hw

end SemistableCompatibility.IwahoriPrincipalLevel
end
end
section
open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation (CyclotomicTowerGroup)
open NormFunctor
set_option linter.unusedVariables false

noncomputable section
namespace SemistableCompatibility
namespace InitialHodgeTateWeights

theorem weightMatchesHodgeTate_seed {p N : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {L : Fld} [NumberField L] {μ' : HodgeTateWeightFamily p}
    {R' : Rep N (Ol p)} {π₂ : Cusp L (Fin N)} (A : DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L ι (hf N) μ' R' π₂)
    {wt : (L →+* ℂ) → Fin N → ℤ} (hw : π₂.Wt wt) : ChangeOfWeight.T.WeightMatchesHodgeTate ι L (hf N) μ' wt := by
  intro π hπ j
  rw [← A.inf j, (hπ _).2, (hw _).2]

theorem seed (l3 : RegularReciprocity.St.GaloisRepExistsConjUnramified) {p N : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {L : Fld} [NumberField L] (fL : Fd L)
    (n1 : 1 < N) {μ μ' : HodgeTateWeightFamily p} {R' : Rep N (Ol p)} {πL : Cusp L (Fin N)}
    (autL : DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L ι (hf N) μ' R' πL) {B : Finset ℕ} (pB : p ∈ B)
    (smallB : ∀ q ≤ (2 * N + 1) ^ 2, q.Prime → q ∈ B) (otherB : ∃ q ∈ B, q.Prime ∧ q ≠ p)
    (sphB : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Sph πL P) {NL : Fld}
    (hNL : ∀ (K' : Fld) [NumberField K'] (π' : Cusp K' (Fin N)), FieldTower₃ L K' → π'.Unitary → IsWeakBaseChangeOf πL π' →
      ∀ P : Ideal Zb, P.IsMaximal → loc K' P ≤ Gal NL → HasIwahoriFixedVector π' P)
    {E₀ k₀ : Fld} (base : UnitarySimilitudeShimura.Base L E₀) (rk : 2 * N + 2 ≤ Module.finrank ℚ (kp L))
    (decE : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → Dec P ≤ Gal E₀) (k₀le : k₀ ≤ kp L)
    (k₀2 : Module.finrank ℚ k₀ = 2) (deck : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal k₀)
    (mu : ∀ z : Qb, z ^ p = 1 → z ∈ L)
    (deg : ∀ L' : Fld, L ≤ L' → FiniteDimensional ℚ L' → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
      2 * N ≤ PerfectRingCohomology.deg p L' P)
    {Y₂ : Fld} {a : ℕ} (gram : ∀ L' : Fld, FieldTower₃ L L' → Fd L' → LinearlyDisjointFromGalois (kp L) (kp L') Y₂ → ChangeOfWeight.CyclotomicGramBound L' a R')
    {lo hi : ℕ → ℤ} {rad : ℕ → ℝ → ℝ → ℝ}
    (hDS : ∀ (L : Fld) [NumberField L] [IsCMField L] (ι : Ql p ≃+* ℂ) (J : LvJ L N) (S : Finset (Pl L)) (E₀ : Fld)
      (R' : Rep N (Ol p)) (a : ℕ) (δ₀ : ℝ), AdmissibleFieldData p N L E₀ S → (∀ z : Qb, z ^ p = 1 → z ∈ L) → IsHyperspecialOutsideLevel p J S →
      (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → 2 * N ≤ PerfectRingCohomology.deg p L P) →
      (∀ w ∈ UnitaryTraceFormula.ovP L p, J w = AutomorphicRepresentationsGL.Iw w N) → IsPrincipalCongruenceLevel p J → IsRep (Gal L) R' →
      (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → Unram L P R') → ChangeOfWeight.CyclotomicGramBound L a R' → 0 < δ₀ →
      ChangeOfWeight.DegreeShiftingAllWeights ι J S E₀ (fun A => torBoxS p N (lo A) (hi A)) R' δ₀ (rad a δ₀))
    {C A₀ : ℕ} (hC : ∀ j, ∀ x ∈ μ' j, |x| ≤ C) (hA₀ : C + N ≤ A₀)
    (L' : Fld) [NumberField L'] [IsCMField L'] (tw : FieldTower₃ L L') (fL' : Fd L')
    (spanL' : Submodule.span (Ql p) ((fun g => (gen R' g).val) '' CyclotomicTowerGroup p L') = ⊤) (dj : LinearlyDisjointFromGalois (kp L) (kp L') Y₂)
    {Z : Fld} (hZN : Gal Z ≤ Gal NL) (splB : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → AutomorphyLiftingStatement.loc (kp L') P ≤ Gal L' ⊓ Gal Z)
    (hPure : ∀ (π : Cusp L' (Fin N)) (S : Finset (Pl L')), DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L' ι (hf N) μ' R' π →
      (∀ w ∉ S, (π.loc w).Sph) → (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → (p : Zb) ∉ P) →
      (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L' P R' (UnitaryTraceFormula.NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (π.loc w)))) → ChangeOfWeight.SeedPure ι L' S R')
    (hSP : (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → AutomorphyLiftingStatement.loc L' P ≤ Gal Z) →
      ∃ E₃ : Cf p, FiniteDimensional ℚ_[p] E₃ ∧ ChangeOfWeight.IsSemistableInitialPoint L' R' True E₃) :
    ∃ wt' π' J S, SeedAt ι wt' π' J S R' ∧ ChangeOfWeight.T.WeightMatchesHodgeTate ι L' (hf N) μ' wt' ∧ AdmissibleFieldData p N L' E₀ S ∧
      IsHyperspecialOutsideLevel p (fun w => if w ∈ UnitaryTraceFormula.ovP L' p then SymplecticTransfer.IntegralGLSubgroup w (Fin N) else J w) S ∧ ChangeOfWeight.SeedPure ι L' S R' ∧
      (∃ E₃ : Cf p, FiniteDimensional ℚ_[p] E₃ ∧ ChangeOfWeight.IsSemistableInitialPoint L' R' True E₃) ∧
      (∀ τ i, |wt' τ i| ≤ A₀) ∧ (∀ w ∈ UnitaryTraceFormula.ovP L' p, J w = WeightedShifting.iwahoriOrHyperspecialLevel₂ True N w) ∧
      (∀ w P, TameTaylorWilesSystems.Ov w P → (Off B P ↔ w ∉ S)) ∧
      (∀ δ₀ : ℝ, 0 < δ₀ → ChangeOfWeight.DegreeShiftingAllWeights ι J S E₀ (fun A => torBoxS p N (lo A) (hi A)) R' δ₀ (rad a δ₀)) ∧
      ∀ (wt : (L' →+* ℂ) → Fin N → ℤ), ChangeOfWeight.T.WeightMatchesHodgeTate ι L' (hf N) μ wt →
        ∀ π : Cusp L' (Fin N), π.Wt wt → HasLocalFixedVectors π J → True := by
  have LL' : L ≤ L' := FramedDeformation.TowerRegularityDescent.le_of_fieldTower tw
  have irrL' : Irr (Gal L') (gen R') :=
    FramedDeformation.IrreducibleOfSpan.irr_of_span (S := CyclotomicTowerGroup p L') (fun x hx => (Subgroup.mem_inf.1 hx).1) spanL'
  obtain ⟨π₂, aut2, U2, bc2, sph2'⟩ := DeRhamWeightBounds.exists_unitary_baseChange_spherical n1 fL autL tw irrL'
  obtain ⟨⟨wt, wtπ⟩, frob⟩ := NormFunctor.C.autWtN_holds l3 p N ι μ' L' R' π₂ n1 aut2 irrL'
  have sph2 : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Sph π₂ P := fun P hP o => sph2' P hP (sphB P hP o)
  have iw2 : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → HasIwahoriFixedVector π₂ P := fun P hP hp =>
    hNL L' π₂ tw U2 bc2 P hP ((SemistableBoxRestriction.loc_le_Z (splB P hP fun o => o p pB Fact.out hp)).trans hZN)
  obtain ⟨J, S, good, fix, hS, hJ, prin, goodH⟩ := NeatIwahoriLevel.levExI2 p π₂ B pB otherB sph2 iw2
  have fok := NormFunctor.C.fldUpM L L' E₀ k₀ B p N S Fact.out pB smallB fL LL' fL' base rk decE k₀le k₀2 deck hS
  have mat : ∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L' P R' (UnitaryTraceFormula.NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (π₂.loc w))) := by
    intro w hw P ov
    have o : Off B P := (hS w P ov).2 hw
    obtain ⟨P', ov'⟩ := TameTaylorWilesSystems.A2.exists_prime_over_place₂ (UnitaryLift.cP w)
    have o' : Off B P' := (NormFunctor.SphericalLevelExistence.off_iff B ov').2 (by rw [NormFunctor.SphericalLevelExistence.cP_mem_SB_iff]; exact (NormFunctor.SphericalLevelExistence.off_iff B ov).1 o)
    exact frob w P ov (o p pB Fact.out) (DeRhamWeightBounds.sph_at ov (sph2 P ov.1 o)) (DeRhamWeightBounds.sph_at ov' (sph2 P' ov'.1 o'))
  have sphW : ∀ w ∉ S, (π₂.loc w).Sph := fun w hw => by
    obtain ⟨P, ov⟩ := TameTaylorWilesSystems.A2.exists_prime_over_place₂ w
    exact DeRhamWeightBounds.sph_at ov (sph2 P ov.1 ((hS w P ov).2 hw))
  have offW : ∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → (p : Zb) ∉ P := fun w hw P ov => (hS w P ov).2 hw p pB Fact.out
  refine ⟨wt, π₂, J, S, ⟨wtπ, good, fix, aut2.att.1, mat⟩, weightMatchesHodgeTate_seed aut2 wtπ, fok, goodH,
    hPure π₂ S aut2 sphW offW mat, hSP fun P hP hp => SemistableBoxRestriction.loc_le_Z (splB P hP fun o => o p pB Fact.out hp), fun τ i => ?_, fun w hw => by rw [hJ w hw]; simp [WeightedShifting.iwahoriOrHyperspecialLevel₂],
    hS, fun δ₀ hδ => hDS L' ι J S E₀ R' a δ₀ fok (fun z hz => LL' (mu z hz)) good
      (fun P hP hp => deg L' LL' fL'.1.fd P hP hp) hJ prin aut2.att.1 (fun w hw P ov => (mat w hw P ov).1)
      (gram L' tw fL' dj) hδ, fun _ _ _ _ _ => trivial⟩
  exact (NormFunctor.HodgeTateWeightBound.wt_bound (by omega) aut2 wtπ hC τ i).trans (by exact_mod_cast hA₀)

end InitialHodgeTateWeights
end SemistableCompatibility
end
end
section
open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation (CyclotomicTowerGroup)
open NormFunctor
set_option linter.unusedVariables false

noncomputable section
namespace SemistableCompatibility
namespace SemistableLiftingCore

theorem core (hP : ChangeOfWeight.T.LiftingWithWeightChange) (hA : SemistableCompatibility.T.SemistableLocalConditionsAtP) (l3 : RegularReciprocity.St.GaloisRepExistsConjUnramified) (iwP : AutomorphyLifting.T.PotentiallyIwahoriLevel) (bsl : SemistableCompatibility.T.BoxSLaw)
    (algB : SemistableCompatibility.CrystallineLimits.AlgBox) (hB : ChangeOfWeight.T.BcY) (b2 : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) (b3 : DeRhamReciprocity.AvoidFieldsAndWitnesses)
    (p n₀ m : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) [NumberField K] (μ μ' : HodgeTateWeightFamily p)
    (R R' : Rep (n₀ * m) (Ol p)) (π' : Cusp K (Fin (n₀ * m))) (lo hi : ℕ → ℤ) (lohi : ∀ A, lo A ≤ hi A)
    (rad : ℕ → ℝ → ℝ → ℝ) (radp : ∀ a δ₀ ε, 0 < δ₀ → 0 < ε → 0 < rad a δ₀ ε)
    (hDS : ∀ (L : Fld) [NumberField L] [IsCMField L] (ι : Ql p ≃+* ℂ) (J : LvJ L (n₀ * m)) (S : Finset (Pl L))
      (E₀ : Fld) (R' : Rep (n₀ * m) (Ol p)) (a : ℕ) (δ₀ : ℝ), AdmissibleFieldData p (n₀ * m) L E₀ S →
      (∀ z : Qb, z ^ p = 1 → z ∈ L) → IsHyperspecialOutsideLevel p J S →
      (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → 2 * (n₀ * m) ≤ PerfectRingCohomology.deg p L P) →
      (∀ w ∈ UnitaryTraceFormula.ovP L p, J w = AutomorphicRepresentationsGL.Iw w (n₀ * m)) → IsPrincipalCongruenceLevel p J → IsRep (Gal L) R' →
      (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → Unram L P R') → ChangeOfWeight.CyclotomicGramBound L a R' → 0 < δ₀ →
      ChangeOfWeight.DegreeShiftingAllWeights ι J S E₀ (fun A => torBoxS p (n₀ * m) (lo A) (hi A)) R' δ₀ (rad a δ₀))
    (n1 : 1 < n₀ * m) (fK : Fd K) (mu : DeRhamReciprocity.ContainsTwoPRootsOfUnity p K) (fY : FiniteDimensional ℚ Y) (rep : IsRep (Gal K) R)
    (unr : AutomorphyLifting.UnrAe K R) (aut : DeRhamReciprocity.IsAttachedToUnitaryCuspForm False K ι (hf (n₀ * m)) μ' R' π')
    (cg : ∀ g ∈ Gal K, red R g = red R' g) (span : DeRhamReciprocity.RegularElementsSpan₂ K R R')
    (off : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → DeRhamReciprocity.MonEq K P R R' ∧ DeRhamReciprocity.IsPotentiallyGenericAt K P R')
    (drR : DrW K μ R) (reg : DworkFamily.IsRegularHodgeTate (n₀ * m) μ) (drR' : DrW K μ' R')
    (pure : ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
      ∃ H w, IsWeilDelignePure ι w H (PadicHodge.localPullbackRep j R')) (stb : StBase R' R)
    (deg : ∀ L' : Fld, K ≤ L' → FiniteDimensional ℚ L' → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
      2 * (n₀ * m) ≤ PerfectRingCohomology.deg p L' P)
    (hPure : ∀ (L : Fld) [NumberField L] [IsCMField L] (π : Cusp L (Fin (n₀ * m))) (S : Finset (Pl L)),
      DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L ι (hf (n₀ * m)) μ' R' π → (∀ w ∉ S, (π.loc w).Sph) → (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → (p : Zb) ∉ P) →
      (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L P R' (UnitaryTraceFormula.NormalizedHeckePolynomial (n₀ * m) w (AutomorphicTensorProduct.sat (π.loc w)))) → ChangeOfWeight.SeedPure ι L S R')
    (hSP : ∃ (Z' : Fld) (E₃ : Cf p), FiniteDimensional ℚ Z' ∧ FiniteDimensional ℚ_[p] E₃ ∧
      ∀ L' : Fld, K ≤ L' → FiniteDimensional ℚ L' →
        (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → AutomorphyLiftingStatement.loc L' P ≤ Gal Z') → ChangeOfWeight.IsSemistableInitialPoint L' R' True E₃) :
    ∃ (L : Fld) (_ : NumberField L) (π : Cusp L (Fin (n₀ * m))) (wt : (L →+* ℂ) → Fin (n₀ * m) → ℤ),
      DeRhamReciprocity.Ext K L Y ∧ IsAttachedHalfExponent π ι (hf (n₀ * m)) R ∧ π.Wt wt ∧ ChangeOfWeight.T.WeightMatchesHodgeTate ι L (hf (n₀ * m)) μ wt := by
  have : FiniteDimensional ℚ K := fK.1.fd
  have irrK : Irr (Gal K) (gen R') := FramedDeformation.IrreducibleOfSpan.irr_of_span (S := DeRhamReciprocity.RegularElements K R') (fun x hx => hx.1.1) span.2
  obtain ⟨repR', BA, hBA⟩ := aut.att
  obtain ⟨Cμ, hCμ⟩ := DeRhamWeightBounds.mu_bdd rep drR
  obtain ⟨Cμ', hCμ'⟩ := DeRhamWeightBounds.mu_bdd repR' drR'
  set A₀ : ℕ := Cμ + Cμ' + n₀ * m with hA₀
  have irrH : DeRhamReciprocity.IsIrreducibleOnCyclotomicTower K R' := top_le_iff.1 (span.2 ▸ Submodule.span_mono (Set.image_mono fun x hx => hx.1))
  obtain ⟨a, Y₃, av3, gram⟩ := NormFunctor.C.gramU_holds b2 p (n₀ * m) K R' fK repR' irrH
  obtain ⟨BR, hBR⟩ := unr
  set B : Finset ℕ := insert p (insert (if p = 2 then 3 else 2)
    ((Finset.range ((2 * (n₀ * m) + 1) ^ 2 + 1)).filter Nat.Prime ∪ BR ∪ BA)) with hB'
  have pB : p ∈ B := Finset.mem_insert_self _ _
  have smallB : ∀ q ≤ (2 * (n₀ * m) + 1) ^ 2, q.Prime → q ∈ B := fun q hq pq =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), pq⟩))))
  have otherB : ∃ q ∈ B, q.Prime ∧ q ≠ p :=
    ⟨if p = 2 then 3 else 2, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      by split_ifs <;> norm_num, by split_ifs with h <;> omega⟩
  have offR : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram K P R := fun P hP o =>
    hBR P hP fun q hq pr => o q (by simp [hB', hq]) pr
  have offA : ∀ P : Ideal Zb, ∀ hP : P.IsMaximal, Off B P → _ := fun P hP o =>
    hBA P hP fun q hq pr => o q (by simp [hB', hq]) pr
  have := av3.fin
  obtain ⟨Y₁, av1, YY1, keep⟩ := b2 p K Bool (fun _ => n₀ * m) (fun b => if b then R else R') (Y ⊔ Y₃) fK
    (fun b => by cases b <;> simpa using ‹_›) inferInstance
  obtain ⟨L, E₀, k₀, k₁, ext1, -, base, rk, decE, k₀le, k₀2, deck, k₁le, k₁rk, deck₁⟩ :=
    NormFunctor.C.preFld2M K Y₁ B p ((n₀ * m) ^ 2 + 14 + 2 * (n₀ * m) + 2) Fact.out fK av1
  have fL : Fd L := ext1.fd
  have KL : K ≤ L := b3.2.2.2.1 K L Y₁ ext1
  have : FiniteDimensional ℚ L := fL.1.fd
  have : NumberField L := @NumberField.mk _ _ inferInstance fL.1.fd
  have gLK : Gal L ≤ Gal K := NormFunctor.ConjugateBoxCondition.gal_anti KL
  have keepL : ∀ x ∈ Gal K, ∃ h ∈ Gal L, eps p h = eps p x ∧ R h = R x ∧ R' h = R' x := fun x hx => by
    obtain ⟨h, hh, he, -, hρ⟩ := keep L KL inferInstance ext1.disj x hx
    exact ⟨h, hh, he, by simpa using hρ true, by simpa using hρ false⟩
  have spanL := NormFunctor.ConjugateBoxCondition.span_of_forall_exists_eq keepL span
  have irrL : Irr (Gal L) (gen R') := FramedDeformation.IrreducibleOfSpan.irr_of_span (S := DeRhamReciprocity.RegularElements L R') (fun x hx => hx.1.1) spanL.2
  obtain ⟨πL, autL, sphL, -⟩ := hB p (n₀ * m) ι K L (hf (n₀ * m)) μ' R' π' (by omega) fK fL KL aut irrL
  obtain ⟨NL, fNL, hNL⟩ := iwP (n₀ * m) L πL (by omega) fL autL.uni
  obtain ⟨c, hc⟩ := NormFunctor.ConjugateBoxCondition.conj_ex
  obtain ⟨r, r', pr, offp, er, er', -, -, -, -⟩ := NormFunctor.C.grExM p (n₀ * m) L B R R' c (by omega) fL pB hc
    (NormFunctor.ConjugateBoxCondition.isRep_mono gLK rep) (NormFunctor.ConjugateBoxCondition.isRep_mono gLK repR') (fun x hx => cg x (gLK hx)) spanL
    (fun P hP o => ⟨NormFunctor.ConjugateBoxCondition.unram_mono gLK (offR P hP o), NormFunctor.ConjugateBoxCondition.unram_mono gLK (offA P hP o).2.1⟩)
    (fun P hP hp => ⟨NormFunctor.ConjugateBoxCondition.monEq_mono gLK (off P hP hp).1, NormFunctor.ConjugateBoxCondition.generic_mono₂ fL.1.fd KL (off P hP hp).2⟩)
  have lohi₀ := lohi A₀
  set lo' : ℤ := min (lo A₀) (-A₀) with hlo'
  set hi' : ℤ := max (hi A₀) A₀ with hhi'
  have lohi' : lo' ≤ hi' := (min_le_left _ _).trans (lohi₀.trans (le_max_left _ _))
  have bnd : ∀ j, ∀ x ∈ μ j + μ' j, lo' ≤ x ∧ x ≤ hi' := fun j x hx => by
    have hb : |x| ≤ (A₀ : ℤ) := by
      rcases Multiset.mem_add.1 hx with h | h
      · exact (hCμ j x h).trans (by rw [hA₀]; push_cast; omega)
      · exact (hCμ' j x h).trans (by rw [hA₀]; push_cast; omega)
    rw [abs_le] at hb
    exact ⟨(min_le_right _ _).trans hb.1, hb.2.trans (le_max_right _ _)⟩
  have atp := hA p n₀ m ι L μ μ' R R' lo' hi' n1 inferInstance (NormFunctor.ConjugateBoxCondition.isRep_mono gLK rep)
    (NormFunctor.ConjugateBoxCondition.isRep_mono gLK repR') (DeRhamWeightBounds.drW_of_le inferInstance KL drR) (DeRhamWeightBounds.drW_of_le inferInstance KL drR')
    pure stb bnd
  have := av1.fin
  obtain ⟨Y₂, av2, le2⟩ := b3.1 L (Y₁ ⊔ L) fL inferInstance
  have Y12 : Y₁ ≤ Y₂ := le_sup_left.trans le2
  have gramL : ∀ L' : Fld, FieldTower₃ L L' → Fd L' → LinearlyDisjointFromGalois (kp L) (kp L') Y₂ → ChangeOfWeight.CyclotomicGramBound L' a R' := fun L' tw fL' dj => by
    have LL' := FramedDeformation.TowerRegularityDescent.le_of_fieldTower tw
    have e2 : DeRhamReciprocity.Ext L L' Y₂ := b3.2.2.1 L L' Y₂ fL tw (NormFunctor.ConjugateBoxCondition.disjoint_of_disjoint_realSubfield fL fL' LL' av2.le dj)
    have e3 := b3.2.1 K L L' Y₁ Y₂ ext1 e2 Y12
    exact gram L' (KL.trans LL') fL'.1.fd (b3.2.2.2.2.1 K L' Y₃ Y₁ e3.disj (le_sup_right.trans YY1))
  obtain ⟨Z', E₃, fZ', fE₃, hE₃⟩ := hSP
  have := fNL
  have := fZ'
  have repL := NormFunctor.ConjugateBoxCondition.isRep_mono gLK rep
  have repL' := NormFunctor.ConjugateBoxCondition.isRep_mono gLK repR'
  have drL := DeRhamWeightBounds.drW_of_le inferInstance KL drR
  have drL' := DeRhamWeightBounds.drW_of_le inferInstance KL drR'
  have muL : ∀ z : Qb, z ^ p = 1 → z ∈ L := fun z hz => KL (mu z (by rw [mul_comm, pow_mul, hz, one_pow]))
  have closA := fun A => SemistableBoxClosure.closed_semistableBox algB p (n₀ * m) (lohi A) le_rfl le_rfl
  have clos0 := SemistableBoxClosure.closed_semistableBox algB p (n₀ * m) lohi₀ (min_le_left (lo A₀) (-A₀)) (le_max_left (hi A₀) A₀)
  obtain ⟨L', _, π, wt, tw, fL', dj, att, wtπ, wtH, -⟩ := hP p n₀ m ι L B 1 r r' R R' μ μ'
    (semistableBox p (n₀ * m) lo' hi') (fun A => torBoxS p (n₀ * m) (lo A) (hi A))
    (fun A => semistableBox p (n₀ * m) (lo A) (hi A)) True (rad a) A₀ Y₂ (NL ⊔ Z') E₀ (fun _ _ _ => True)
    pr offp er er' repL (SemistableBoxPlaceTransport.box_inv p _ lo' hi') atp reg aut.reg (fun j g hg => DeRhamWeightBounds.dep repL drL j hg)
    (fun j g hg => DeRhamWeightBounds.dep repL' drL' j hg) (SemistableBoxPlaceTransport.box_tr p _ lo' hi') (bsl p _ lo' hi' lohi').2.2.1
    (fun k P σ j fk hj h => DeRhamWeightBounds.deRham_of_semistableBox hj h) (fun h => (h trivial).elim)
    (fun A k P σ j fk hj h => DeRhamWeightBounds.deRham_of_semistableBox hj h) av2.fin av2.gal inferInstance base.iq base.le
    (fun A => (closA A).1) (fun δ ε hδ hε => radp a δ ε hδ hε) (fun A => ⟨SemistableBoxPlaceTransport.box_inv p _ (lo A) (hi A), SemistableBoxPlaceTransport.box_tr p _ (lo A) (hi A),
      (bsl p _ (lo A) (hi A) (lohi A)).2.2.1⟩) ⟨a, gramL⟩
    (fun A L' tw f => (closA A).2.2 (kp L') L' 1 f.1.fd inf_le_left)
    (fun L' tw f => clos0.2.2 (kp L') L' 1 f.1.fd inf_le_left)
    n1 (fun z hz => KL (mu z hz)) ⟨k₁, k₁le, by linarith, deck₁⟩
    (fun j x hx => by have := hCμ j x hx; rw [hA₀]; push_cast; omega)
    (fun j x hx => by have := hCμ' j x hx; rw [hA₀]; push_cast; omega)
    (fun L' _ _ tw fL' spanL' dj' splB => InitialHodgeTateWeights.seed l3 ι fL n1 autL pB smallB otherB
      (fun P hP o => sphL P hP (offA P hP o).1) hNL base (by omega) decE k₀le k₀2 deck muL
      (fun L' h f => deg L' (KL.trans h) f) gramL hDS hCμ' (by omega) L' tw fL' spanL' dj' (NormFunctor.ConjugateBoxCondition.gal_anti le_sup_left) splB (hPure L')
      fun h => ⟨E₃, fE₃, hE₃ L' (KL.trans (FramedDeformation.TowerRegularityDescent.le_of_fieldTower tw)) fL'.1.fd
        fun P hP hp => (h P hP hp).trans (NormFunctor.ConjugateBoxCondition.gal_anti le_sup_right)⟩)
  have LL' : L ≤ L' := FramedDeformation.TowerRegularityDescent.le_of_fieldTower tw
  have e2 : DeRhamReciprocity.Ext L L' Y₂ := b3.2.2.1 L L' Y₂ fL tw (NormFunctor.ConjugateBoxCondition.disjoint_of_disjoint_realSubfield fL fL' LL' av2.le dj)
  have e3 := b3.2.1 K L L' Y₁ Y₂ ext1 e2 Y12
  exact ⟨L', inferInstance, π, wt, ⟨e3.fd, e3.chain, b3.2.2.2.2.1 K L' Y Y₁ e3.disj (le_sup_left.trans YY1)⟩,
    att, wtπ, wtH⟩

end SemistableLiftingCore
end SemistableCompatibility
end
end
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation (CyclotomicTowerGroup)
open NormFunctor
set_option linter.unusedVariables false

noncomputable section
namespace SemistableCompatibility
namespace InitialIwahoriLevel

def Supp (p N : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Z₀ : Fld) (B₀ : Finset ℕ) (μ' : HodgeTateWeightFamily p) (R' : Rep N (Ol p))
    (lo hi : ℕ → ℤ) (rad : ℕ → ℝ → ℝ → ℝ) (Φ : ∀ (L' : Fld) [NumberField L'], Cusp L' (Fin N) → Prop) : Prop :=
  ∀ (L' : Fld) [NumberField L'] [IsCMField L'] (E₀ : Fld) (B : Finset ℕ) (π₁ : Cusp L' (Fin N))
    (wt : (L' →+* ℂ) → Fin N → ℤ) (S : Finset (Pl L')) (a : ℕ), K ≤ L' → B₀ ⊆ B → p ∈ B →
    (∃ b ∈ B, b.Prime ∧ b ≠ p ∧ b ∉ B₀) → DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L' ι (hf N) μ' R' π₁ →
    (∀ P : Ideal Zb, P.IsMaximal → Off B P → Sph π₁ P) → (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → HasIwahoriFixedVector π₁ P) →
    π₁.Wt wt → Irr (Gal L') (gen R') →
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → AutomorphyLiftingStatement.loc (kp L') P ≤ Gal L' ⊓ Gal Z₀) →
    (∀ w P, TameTaylorWilesSystems.Ov w P → (Off B P ↔ w ∉ S)) → AdmissibleFieldData p N L' E₀ S →
    (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → 2 * N ≤ PerfectRingCohomology.deg p L' P) →
    (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L' P R' (UnitaryTraceFormula.NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (π₁.loc w)))) → ChangeOfWeight.CyclotomicGramBound L' a R' →
    ∃ J : LvJ L' N, IsHyperspecialOutsideLevel p J S ∧ HasLocalFixedVectors π₁ J ∧ (∀ w ∈ UnitaryTraceFormula.ovP L' p, J w = AutomorphicRepresentationsGL.Iw w N) ∧ IsHyperspecialOutsideLevel p (ReciprocityAssembly.A.hyperspecialAtResidueCharLevel p J) S ∧
      (∀ δ₀ : ℝ, 0 < δ₀ → ChangeOfWeight.DegreeShiftingAllWeights ι J S E₀ (fun A => torBoxS p N (lo A) (hi A)) R' δ₀ (rad a δ₀)) ∧
      ∀ π : Cusp L' (Fin N), HasLocalFixedVectors π J → Φ L' π

theorem seedPhi (l3 : RegularReciprocity.St.GaloisRepExistsConjUnramified) {p N : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {K L : Fld} [NumberField L] (fL : Fd L)
    (KL : K ≤ L) (n1 : 1 < N) {μ μ' : HodgeTateWeightFamily p} {R' : Rep N (Ol p)} {πL : Cusp L (Fin N)}
    (autL : DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L ι (hf N) μ' R' πL) {B B₀ : Finset ℕ} (pB : p ∈ B) (B0B : B₀ ⊆ B)
    (auxB : ∃ b ∈ B, b.Prime ∧ b ≠ p ∧ b ∉ B₀)
    (smallB : ∀ q ≤ (2 * N + 1) ^ 2, q.Prime → q ∈ B)
    (sphB : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Sph πL P) {NL Z₀ : Fld}
    (hNL : ∀ (K' : Fld) [NumberField K'] (π' : Cusp K' (Fin N)), FieldTower₃ L K' → π'.Unitary → IsWeakBaseChangeOf πL π' →
      ∀ P : Ideal Zb, P.IsMaximal → loc K' P ≤ Gal NL → HasIwahoriFixedVector π' P)
    {E₀ k₀ : Fld} (base : UnitarySimilitudeShimura.Base L E₀) (rk : 2 * N + 2 ≤ Module.finrank ℚ (kp L))
    (decE : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → Dec P ≤ Gal E₀) (k₀le : k₀ ≤ kp L)
    (k₀2 : Module.finrank ℚ k₀ = 2) (deck : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal k₀)
    (deg : ∀ L' : Fld, L ≤ L' → FiniteDimensional ℚ L' → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
      2 * N ≤ PerfectRingCohomology.deg p L' P)
    {Y₂ : Fld} {a : ℕ} (gram : ∀ L' : Fld, FieldTower₃ L L' → Fd L' → LinearlyDisjointFromGalois (kp L) (kp L') Y₂ → ChangeOfWeight.CyclotomicGramBound L' a R')
    {lo hi : ℕ → ℤ} {rad : ℕ → ℝ → ℝ → ℝ} {Φ : ∀ (L' : Fld) [NumberField L'], Cusp L' (Fin N) → Prop}
    (hH : Supp p N ι K Z₀ B₀ μ' R' lo hi rad Φ)
    {C A₀ : ℕ} (hC : ∀ j, ∀ x ∈ μ' j, |x| ≤ C) (hA₀ : C + N ≤ A₀)
    (L' : Fld) [NumberField L'] [IsCMField L'] (tw : FieldTower₃ L L') (fL' : Fd L')
    (spanL' : Submodule.span (Ql p) ((fun g => (gen R' g).val) '' CyclotomicTowerGroup p L') = ⊤) (dj : LinearlyDisjointFromGalois (kp L) (kp L') Y₂)
    {Z : Fld} (hZN : Gal Z ≤ Gal NL) (hZ0 : Gal Z ≤ Gal Z₀)
    (splB : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → AutomorphyLiftingStatement.loc (kp L') P ≤ Gal L' ⊓ Gal Z)
    (hPure : ∀ (π : Cusp L' (Fin N)) (S : Finset (Pl L')), DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L' ι (hf N) μ' R' π →
      (∀ w ∉ S, (π.loc w).Sph) → (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → (p : Zb) ∉ P) →
      (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L' P R' (UnitaryTraceFormula.NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (π.loc w)))) → ChangeOfWeight.SeedPure ι L' S R')
    (hSP : (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → AutomorphyLiftingStatement.loc L' P ≤ Gal Z) →
      ∃ E₃ : Cf p, FiniteDimensional ℚ_[p] E₃ ∧ ChangeOfWeight.IsSemistableInitialPoint L' R' True E₃) :
    ∃ wt' π' J S, SeedAt ι wt' π' J S R' ∧ ChangeOfWeight.T.WeightMatchesHodgeTate ι L' (hf N) μ' wt' ∧ AdmissibleFieldData p N L' E₀ S ∧
      IsHyperspecialOutsideLevel p (fun w => if w ∈ UnitaryTraceFormula.ovP L' p then SymplecticTransfer.IntegralGLSubgroup w (Fin N) else J w) S ∧ ChangeOfWeight.SeedPure ι L' S R' ∧
      (∃ E₃ : Cf p, FiniteDimensional ℚ_[p] E₃ ∧ ChangeOfWeight.IsSemistableInitialPoint L' R' True E₃) ∧
      (∀ τ i, |wt' τ i| ≤ A₀) ∧ (∀ w ∈ UnitaryTraceFormula.ovP L' p, J w = WeightedShifting.iwahoriOrHyperspecialLevel₂ True N w) ∧
      (∀ w P, TameTaylorWilesSystems.Ov w P → (Off B P ↔ w ∉ S)) ∧
      (∀ δ₀ : ℝ, 0 < δ₀ → ChangeOfWeight.DegreeShiftingAllWeights ι J S E₀ (fun A => torBoxS p N (lo A) (hi A)) R' δ₀ (rad a δ₀)) ∧
      ∀ (wt : (L' →+* ℂ) → Fin N → ℤ), ChangeOfWeight.T.WeightMatchesHodgeTate ι L' (hf N) μ wt →
        ∀ π : Cusp L' (Fin N), π.Wt wt → HasLocalFixedVectors π J → Φ L' π := by
  have LL' : L ≤ L' := FramedDeformation.TowerRegularityDescent.le_of_fieldTower tw
  have irrL' : Irr (Gal L') (gen R') :=
    FramedDeformation.IrreducibleOfSpan.irr_of_span (S := CyclotomicTowerGroup p L') (fun x hx => (Subgroup.mem_inf.1 hx).1) spanL'
  obtain ⟨π₂, aut2, U2, bc2, sph2'⟩ := DeRhamWeightBounds.exists_unitary_baseChange_spherical n1 fL autL tw irrL'
  obtain ⟨⟨wt, wtπ⟩, frob⟩ := NormFunctor.C.autWtN_holds l3 p N ι μ' L' R' π₂ n1 aut2 irrL'
  have sph2 : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Sph π₂ P := fun P hP o => sph2' P hP (sphB P hP o)
  have iw2 : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → HasIwahoriFixedVector π₂ P := fun P hP hp =>
    hNL L' π₂ tw U2 bc2 P hP ((SemistableBoxRestriction.loc_le_Z (splB P hP fun o => o p pB Fact.out hp)).trans hZN)
  set S : Finset (Pl L') := (NormFunctor.SphericalLevelExistence.finite_SB (L := L') B).toFinset with hSdef
  have hS : ∀ w P, TameTaylorWilesSystems.Ov w P → (Off B P ↔ w ∉ S) := fun w P h => by
    rw [NormFunctor.SphericalLevelExistence.off_iff B h]; simp [hSdef]
  have fok := NormFunctor.C.fldUpM L L' E₀ k₀ B p N S Fact.out pB smallB fL LL' fL' base rk decE k₀le k₀2 deck hS
  have mat : ∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L' P R' (UnitaryTraceFormula.NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (π₂.loc w))) := by
    intro w hw P ov
    have o : Off B P := (hS w P ov).2 hw
    obtain ⟨P', ov'⟩ := TameTaylorWilesSystems.A2.exists_prime_over_place₂ (UnitaryLift.cP w)
    have o' : Off B P' := (NormFunctor.SphericalLevelExistence.off_iff B ov').2 (by rw [NormFunctor.SphericalLevelExistence.cP_mem_SB_iff]; exact (NormFunctor.SphericalLevelExistence.off_iff B ov).1 o)
    exact frob w P ov (o p pB Fact.out) (DeRhamWeightBounds.sph_at ov (sph2 P ov.1 o)) (DeRhamWeightBounds.sph_at ov' (sph2 P' ov'.1 o'))
  have sphW : ∀ w ∉ S, (π₂.loc w).Sph := fun w hw => by
    obtain ⟨P, ov⟩ := TameTaylorWilesSystems.A2.exists_prime_over_place₂ w
    exact DeRhamWeightBounds.sph_at ov (sph2 P ov.1 ((hS w P ov).2 hw))
  have offW : ∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → (p : Zb) ∉ P := fun w hw P ov => (hS w P ov).2 hw p pB Fact.out
  have splZ : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → AutomorphyLiftingStatement.loc (kp L') P ≤ Gal L' ⊓ Gal Z₀ :=
    fun P hP h => (splB P hP h).trans (inf_le_inf_left _ hZ0)
  obtain ⟨J, good, fix, hJ, goodH, ds, hJΦ⟩ := hH L' E₀ B π₂ wt S a (KL.trans LL') B0B pB auxB aut2 sph2 iw2 wtπ
    irrL' splZ hS fok (fun P hP hp => deg L' LL' fL'.1.fd P hP hp) mat (gram L' tw fL' dj)
  refine ⟨wt, π₂, J, S, ⟨wtπ, good, fix, aut2.att.1, mat⟩, InitialHodgeTateWeights.weightMatchesHodgeTate_seed aut2 wtπ, fok, goodH,
    hPure π₂ S aut2 sphW offW mat, hSP fun P hP hp => SemistableBoxRestriction.loc_le_Z (splB P hP fun o => o p pB Fact.out hp),
    fun τ i => ?_, fun w hw => by rw [hJ w hw]; simp [WeightedShifting.iwahoriOrHyperspecialLevel₂], hS, ds, fun _ _ π _ fixπ => hJΦ π fixπ⟩
  exact (NormFunctor.HodgeTateWeightBound.wt_bound (by omega) aut2 wtπ hC τ i).trans (by exact_mod_cast hA₀)

end InitialIwahoriLevel
end SemistableCompatibility
end
end
section
open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation (CyclotomicTowerGroup)
open NormFunctor
set_option linter.unusedVariables false

noncomputable section
namespace SemistableCompatibility
namespace AutomorphyLiftingCore

theorem corePhi (hP : ChangeOfWeight.T.LiftingWithWeightChange) (hA : SemistableCompatibility.T.SemistableLocalConditionsAtP) (l3 : RegularReciprocity.St.GaloisRepExistsConjUnramified) (iwP : AutomorphyLifting.T.PotentiallyIwahoriLevel) (bsl : SemistableCompatibility.T.BoxSLaw)
    (algB : SemistableCompatibility.CrystallineLimits.AlgBox) (hB : ChangeOfWeight.T.BcY) (b2 : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) (b3 : DeRhamReciprocity.AvoidFieldsAndWitnesses)
    (p n₀ m : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) [NumberField K] (μ μ' : HodgeTateWeightFamily p)
    (R R' : Rep (n₀ * m) (Ol p)) (π' : Cusp K (Fin (n₀ * m))) (lo hi : ℕ → ℤ) (lohi : ∀ A, lo A ≤ hi A)
    (rad : ℕ → ℝ → ℝ → ℝ) (radp : ∀ a δ₀ ε, 0 < δ₀ → 0 < ε → 0 < rad a δ₀ ε)
    (B₀ : Finset ℕ) (Z₀ : Fld) (fZ : FiniteDimensional ℚ Z₀) (Φ : ∀ (L' : Fld) [NumberField L'], Cusp L' (Fin (n₀ * m)) → Prop)
    (hH : InitialIwahoriLevel.Supp p (n₀ * m) ι K Z₀ B₀ μ' R' lo hi rad Φ)
    (n1 : 1 < n₀ * m) (fK : Fd K) (mu : DeRhamReciprocity.ContainsTwoPRootsOfUnity p K) (fY : FiniteDimensional ℚ Y) (rep : IsRep (Gal K) R)
    (unr : AutomorphyLifting.UnrAe K R) (aut : DeRhamReciprocity.IsAttachedToUnitaryCuspForm False K ι (hf (n₀ * m)) μ' R' π')
    (cg : ∀ g ∈ Gal K, red R g = red R' g) (span : DeRhamReciprocity.RegularElementsSpan₂ K R R')
    (off : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → DeRhamReciprocity.MonEq K P R R' ∧ DeRhamReciprocity.IsPotentiallyGenericAt K P R')
    (drR : DrW K μ R) (reg : DworkFamily.IsRegularHodgeTate (n₀ * m) μ) (drR' : DrW K μ' R')
    (pure : ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
      ∃ H w, IsWeilDelignePure ι w H (PadicHodge.localPullbackRep j R')) (stb : StBase R' R)
    (deg : ∀ L' : Fld, K ≤ L' → FiniteDimensional ℚ L' → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
      2 * (n₀ * m) ≤ PerfectRingCohomology.deg p L' P)
    (hPure : ∀ (L : Fld) [NumberField L] [IsCMField L] (π : Cusp L (Fin (n₀ * m))) (S : Finset (Pl L)),
      DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L ι (hf (n₀ * m)) μ' R' π → (∀ w ∉ S, (π.loc w).Sph) → (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → (p : Zb) ∉ P) →
      (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L P R' (UnitaryTraceFormula.NormalizedHeckePolynomial (n₀ * m) w (AutomorphicTensorProduct.sat (π.loc w)))) → ChangeOfWeight.SeedPure ι L S R')
    (hSP : ∃ (Z' : Fld) (E₃ : Cf p), FiniteDimensional ℚ Z' ∧ FiniteDimensional ℚ_[p] E₃ ∧
      ∀ L' : Fld, K ≤ L' → FiniteDimensional ℚ L' →
        (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → AutomorphyLiftingStatement.loc L' P ≤ Gal Z') → ChangeOfWeight.IsSemistableInitialPoint L' R' True E₃) :
    ∃ (L : Fld) (_ : NumberField L) (π : Cusp L (Fin (n₀ * m))) (wt : (L →+* ℂ) → Fin (n₀ * m) → ℤ),
      DeRhamReciprocity.Ext K L Y ∧ IsAttachedHalfExponent π ι (hf (n₀ * m)) R ∧ π.Wt wt ∧ ChangeOfWeight.T.WeightMatchesHodgeTate ι L (hf (n₀ * m)) μ wt ∧ Φ L π := by
  have : FiniteDimensional ℚ K := fK.1.fd
  have irrK : Irr (Gal K) (gen R') := FramedDeformation.IrreducibleOfSpan.irr_of_span (S := DeRhamReciprocity.RegularElements K R') (fun x hx => hx.1.1) span.2
  obtain ⟨repR', BA, hBA⟩ := aut.att
  obtain ⟨Cμ, hCμ⟩ := DeRhamWeightBounds.mu_bdd rep drR
  obtain ⟨Cμ', hCμ'⟩ := DeRhamWeightBounds.mu_bdd repR' drR'
  set A₀ : ℕ := Cμ + Cμ' + n₀ * m with hA₀
  have irrH : DeRhamReciprocity.IsIrreducibleOnCyclotomicTower K R' := top_le_iff.1 (span.2 ▸ Submodule.span_mono (Set.image_mono fun x hx => hx.1))
  obtain ⟨a, Y₃, av3, gram⟩ := NormFunctor.C.gramU_holds b2 p (n₀ * m) K R' fK repR' irrH
  obtain ⟨BR, hBR⟩ := unr
  obtain ⟨q, hq0, hq⟩ := Nat.exists_infinite_primes (B₀.sup id + p + 1)
  set B : Finset ℕ := insert p (insert q
    ((Finset.range ((2 * (n₀ * m) + 1) ^ 2 + 1)).filter Nat.Prime ∪ BR ∪ BA ∪ B₀)) with hB'
  have pB : p ∈ B := Finset.mem_insert_self _ _
  have smallB : ∀ x ≤ (2 * (n₀ * m) + 1) ^ 2, x.Prime → x ∈ B := fun x hx px =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), px⟩)))))
  have qp : q ≠ p := by omega
  have qB₀ : q ∉ B₀ := fun h => by
    have := Finset.le_sup (f := id) h
    simp only [id] at this; omega
  have B0B : B₀ ⊆ B := fun x hx => by simp [hB', hx]
  have auxB : ∃ b ∈ B, b.Prime ∧ b ≠ p ∧ b ∉ B₀ := ⟨q, by simp [hB'], hq, qp, qB₀⟩
  have offR : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram K P R := fun P hP o =>
    hBR P hP fun q hq pr => o q (by simp [hB', hq]) pr
  have offA : ∀ P : Ideal Zb, ∀ hP : P.IsMaximal, Off B P → _ := fun P hP o =>
    hBA P hP fun q hq pr => o q (by simp [hB', hq]) pr
  have := av3.fin
  obtain ⟨Y₁, av1, YY1, keep⟩ := b2 p K Bool (fun _ => n₀ * m) (fun b => if b then R else R') (Y ⊔ Y₃) fK
    (fun b => by cases b <;> simpa using ‹_›) inferInstance
  obtain ⟨L, E₀, k₀, k₁, ext1, -, base, rk, decE, k₀le, k₀2, deck, k₁le, k₁rk, deck₁⟩ :=
    NormFunctor.C.preFld2M K Y₁ B p ((n₀ * m) ^ 2 + 14 + 2 * (n₀ * m) + 2) Fact.out fK av1
  have fL : Fd L := ext1.fd
  have KL : K ≤ L := b3.2.2.2.1 K L Y₁ ext1
  have : FiniteDimensional ℚ L := fL.1.fd
  have : NumberField L := @NumberField.mk _ _ inferInstance fL.1.fd
  have gLK : Gal L ≤ Gal K := NormFunctor.ConjugateBoxCondition.gal_anti KL
  have keepL : ∀ x ∈ Gal K, ∃ h ∈ Gal L, eps p h = eps p x ∧ R h = R x ∧ R' h = R' x := fun x hx => by
    obtain ⟨h, hh, he, -, hρ⟩ := keep L KL inferInstance ext1.disj x hx
    exact ⟨h, hh, he, by simpa using hρ true, by simpa using hρ false⟩
  have spanL := NormFunctor.ConjugateBoxCondition.span_of_forall_exists_eq keepL span
  have irrL : Irr (Gal L) (gen R') := FramedDeformation.IrreducibleOfSpan.irr_of_span (S := DeRhamReciprocity.RegularElements L R') (fun x hx => hx.1.1) spanL.2
  obtain ⟨πL, autL, sphL, -⟩ := hB p (n₀ * m) ι K L (hf (n₀ * m)) μ' R' π' (by omega) fK fL KL aut irrL
  obtain ⟨NL, fNL, hNL⟩ := iwP (n₀ * m) L πL (by omega) fL autL.uni
  obtain ⟨c, hc⟩ := NormFunctor.ConjugateBoxCondition.conj_ex
  obtain ⟨r, r', pr, offp, er, er', -, -, -, -⟩ := NormFunctor.C.grExM p (n₀ * m) L B R R' c (by omega) fL pB hc
    (NormFunctor.ConjugateBoxCondition.isRep_mono gLK rep) (NormFunctor.ConjugateBoxCondition.isRep_mono gLK repR') (fun x hx => cg x (gLK hx)) spanL
    (fun P hP o => ⟨NormFunctor.ConjugateBoxCondition.unram_mono gLK (offR P hP o), NormFunctor.ConjugateBoxCondition.unram_mono gLK (offA P hP o).2.1⟩)
    (fun P hP hp => ⟨NormFunctor.ConjugateBoxCondition.monEq_mono gLK (off P hP hp).1, NormFunctor.ConjugateBoxCondition.generic_mono₂ fL.1.fd KL (off P hP hp).2⟩)
  have lohi₀ := lohi A₀
  set lo' : ℤ := min (lo A₀) (-A₀) with hlo'
  set hi' : ℤ := max (hi A₀) A₀ with hhi'
  have lohi' : lo' ≤ hi' := (min_le_left _ _).trans (lohi₀.trans (le_max_left _ _))
  have bnd : ∀ j, ∀ x ∈ μ j + μ' j, lo' ≤ x ∧ x ≤ hi' := fun j x hx => by
    have hb : |x| ≤ (A₀ : ℤ) := by
      rcases Multiset.mem_add.1 hx with h | h
      · exact (hCμ j x h).trans (by rw [hA₀]; push_cast; omega)
      · exact (hCμ' j x h).trans (by rw [hA₀]; push_cast; omega)
    rw [abs_le] at hb
    exact ⟨(min_le_right _ _).trans hb.1, hb.2.trans (le_max_right _ _)⟩
  have atp := hA p n₀ m ι L μ μ' R R' lo' hi' n1 inferInstance (NormFunctor.ConjugateBoxCondition.isRep_mono gLK rep)
    (NormFunctor.ConjugateBoxCondition.isRep_mono gLK repR') (DeRhamWeightBounds.drW_of_le inferInstance KL drR) (DeRhamWeightBounds.drW_of_le inferInstance KL drR')
    pure stb bnd
  have := av1.fin
  obtain ⟨Y₂, av2, le2⟩ := b3.1 L (Y₁ ⊔ L) fL inferInstance
  have Y12 : Y₁ ≤ Y₂ := le_sup_left.trans le2
  have gramL : ∀ L' : Fld, FieldTower₃ L L' → Fd L' → LinearlyDisjointFromGalois (kp L) (kp L') Y₂ → ChangeOfWeight.CyclotomicGramBound L' a R' := fun L' tw fL' dj => by
    have LL' := FramedDeformation.TowerRegularityDescent.le_of_fieldTower tw
    have e2 : DeRhamReciprocity.Ext L L' Y₂ := b3.2.2.1 L L' Y₂ fL tw (NormFunctor.ConjugateBoxCondition.disjoint_of_disjoint_realSubfield fL fL' LL' av2.le dj)
    have e3 := b3.2.1 K L L' Y₁ Y₂ ext1 e2 Y12
    exact gram L' (KL.trans LL') fL'.1.fd (b3.2.2.2.2.1 K L' Y₃ Y₁ e3.disj (le_sup_right.trans YY1))
  obtain ⟨Z', E₃, fZ', fE₃, hE₃⟩ := hSP
  have := fNL
  have := fZ'
  have repL := NormFunctor.ConjugateBoxCondition.isRep_mono gLK rep
  have repL' := NormFunctor.ConjugateBoxCondition.isRep_mono gLK repR'
  have drL := DeRhamWeightBounds.drW_of_le inferInstance KL drR
  have drL' := DeRhamWeightBounds.drW_of_le inferInstance KL drR'
  have fZZ : FiniteDimensional ℚ ↥(NL ⊔ Z' ⊔ Z₀ : Fld) := by
    have := fZ; infer_instance
  have closA := fun A => SemistableBoxClosure.closed_semistableBox algB p (n₀ * m) (lohi A) le_rfl le_rfl
  have clos0 := SemistableBoxClosure.closed_semistableBox algB p (n₀ * m) lohi₀ (min_le_left (lo A₀) (-A₀)) (le_max_left (hi A₀) A₀)
  obtain ⟨L', _, π, wt, tw, fL', dj, att, wtπ, wtH, hΦ⟩ := hP p n₀ m ι L B 1 r r' R R' μ μ'
    (semistableBox p (n₀ * m) lo' hi') (fun A => torBoxS p (n₀ * m) (lo A) (hi A))
    (fun A => semistableBox p (n₀ * m) (lo A) (hi A)) True (rad a) A₀ Y₂ (NL ⊔ Z' ⊔ Z₀) E₀ Φ
    pr offp er er' repL (SemistableBoxPlaceTransport.box_inv p _ lo' hi') atp reg aut.reg (fun j g hg => DeRhamWeightBounds.dep repL drL j hg)
    (fun j g hg => DeRhamWeightBounds.dep repL' drL' j hg) (SemistableBoxPlaceTransport.box_tr p _ lo' hi') (bsl p _ lo' hi' lohi').2.2.1
    (fun k P σ j fk hj h => DeRhamWeightBounds.deRham_of_semistableBox hj h) (fun h => (h trivial).elim)
    (fun A k P σ j fk hj h => DeRhamWeightBounds.deRham_of_semistableBox hj h) av2.fin av2.gal inferInstance base.iq base.le
    (fun A => (closA A).1) (fun δ ε hδ hε => radp a δ ε hδ hε) (fun A => ⟨SemistableBoxPlaceTransport.box_inv p _ (lo A) (hi A), SemistableBoxPlaceTransport.box_tr p _ (lo A) (hi A),
      (bsl p _ (lo A) (hi A) (lohi A)).2.2.1⟩) ⟨a, gramL⟩
    (fun A L' tw f => (closA A).2.2 (kp L') L' 1 f.1.fd inf_le_left)
    (fun L' tw f => clos0.2.2 (kp L') L' 1 f.1.fd inf_le_left)
    n1 (fun z hz => KL (mu z hz)) ⟨k₁, k₁le, by linarith, deck₁⟩
    (fun j x hx => by have := hCμ j x hx; rw [hA₀]; push_cast; omega)
    (fun j x hx => by have := hCμ' j x hx; rw [hA₀]; push_cast; omega)
    (fun L' _ _ tw fL' spanL' dj' splB => InitialIwahoriLevel.seedPhi l3 ι fL KL n1 autL pB B0B auxB smallB
      (fun P hP o => sphL P hP (offA P hP o).1) hNL base (by omega) decE k₀le k₀2 deck
      (fun L' h f => deg L' (KL.trans h) f) gramL hH hCμ' (by omega) L' tw fL' spanL' dj'
      (NormFunctor.ConjugateBoxCondition.gal_anti (le_sup_left.trans le_sup_left)) (NormFunctor.ConjugateBoxCondition.gal_anti le_sup_right) splB (hPure L')
      fun h => ⟨E₃, fE₃, hE₃ L' (KL.trans (FramedDeformation.TowerRegularityDescent.le_of_fieldTower tw)) fL'.1.fd
        fun P hP hp => (h P hP hp).trans (NormFunctor.ConjugateBoxCondition.gal_anti (le_sup_right.trans le_sup_left))⟩)
  have LL' : L ≤ L' := FramedDeformation.TowerRegularityDescent.le_of_fieldTower tw
  have e2 : DeRhamReciprocity.Ext L L' Y₂ := b3.2.2.1 L L' Y₂ fL tw (NormFunctor.ConjugateBoxCondition.disjoint_of_disjoint_realSubfield fL fL' LL' av2.le dj)
  have e3 := b3.2.1 K L L' Y₁ Y₂ ext1 e2 Y12
  exact ⟨L', inferInstance, π, wt, ⟨e3.fd, e3.chain, b3.2.2.2.2.1 K L' Y Y₁ e3.disj (le_sup_left.trans YY1)⟩,
    att, wtπ, wtH, hΦ⟩

end AutomorphyLiftingCore
end SemistableCompatibility
end
end
