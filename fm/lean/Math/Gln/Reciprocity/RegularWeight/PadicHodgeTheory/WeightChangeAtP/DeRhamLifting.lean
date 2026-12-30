import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.NonpolarisedIwahoriLifting
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.BaseFieldSide
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.CMFieldStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.BlockFrameInvariance
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineRings.WeightRangeLaw
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.TorsionPointLimits
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.IsomorphismInvariance
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PreliminaryField.QuadraticStep
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.HodgeTateWeightComparison
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.CrystallineLifting
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineRings.LiftingStatements
section

noncomputable section
namespace SemistableCompatibility
open RegularReciprocity (W0)
theorem potentialAutomorphyAvoiding_pst {𝒞 : RegularReciprocity.Cls} (h : W0.PotentialAutomorphyAvoiding .dR 𝒞) : W0.PotentialAutomorphyAvoiding .pst 𝒞 := by
  intro p n _ F ι μ ρ Fav a b c g i k e1 e2 e3
  obtain ⟨L, l1, l2, l3, π, w, m1, m2, -⟩ := h p n F ι μ ρ Fav a b c
    ⟨g.rep, g.unr, fun P hP hp => ⟨trivial, (g.loc P hP hp).2⟩, g.reg⟩ i k e1 e2 e3
  exact ⟨L, l1, l2, l3, π, w, m1, m2, fun hk => by cases hk⟩
theorem pa0_deRham_and_potentiallySemistable (t : DeRhamReciprocity.SharedTransferHypotheses) (x : DeRhamReciprocity.Parts) (c : RegularReciprocity.World.ClsUp) (seed : DeRhamReciprocity.InitialAutomorphicRepExists False) (laws : locSt.Laws)
    (lift : DeRhamReciprocity.AutomorphyLiftingStatement₂ locSt True False) (fil : DeRhamReciprocity.FilC .dR RegularReciprocity.clsPol locSt True) : W0.PotentialAutomorphyPolarised .dR ∧ W0.PotentialAutomorphyPolarised .pst :=
  have h : W0.PotentialAutomorphyAvoiding .dR RegularReciprocity.clsPol := DeRhamReciprocity.core_of t x .dR RegularReciprocity.clsPol locSt True False laws t.win.laws.gal c.1
    (fun hk => by cases hk) seed lift fil
  ⟨h, potentialAutomorphyAvoiding_pst h⟩
theorem potentialAutomorphy_deRham_and_potSemistable (t : DeRhamReciprocity.SharedTransferHypotheses) (x : DeRhamReciprocity.Parts) (c : RegularReciprocity.World.ClsUp) (gal : W0.GaloisRepOfForms False) (seed : DeRhamReciprocity.InitialAutomorphicRepExists False)
    (laws : locSt.Laws) (lift : DeRhamReciprocity.AutomorphyLiftingStatement₂ locSt False False) (fil : DeRhamReciprocity.FilC .dR RegularReciprocity.clsExt locSt False) : W0.PAe .dR ∧ W0.PAe .pst :=
  have h : W0.PotentialAutomorphyAvoiding .dR RegularReciprocity.clsExt := DeRhamReciprocity.core_of t x .dR RegularReciprocity.clsExt locSt False False laws gal c.2.2.2.1
    (fun hk => by cases hk) seed lift fil
  ⟨h, potentialAutomorphyAvoiding_pst h⟩
end SemistableCompatibility
end
end
section

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL IsLev)
open NormFunctor.SphericalLevelExistence
set_option linter.unusedVariables false

noncomputable section
namespace SemistableCompatibility
namespace IwahoriLevelExistence
variable {L : CharactersWithLocalConditions.Fld} [NumberField L]
set_option linter.unusedSectionVars false

theorem fixes_iwahori_of_over {m : ℕ} {π : Cusp L (Fin m)} {w : Pl L} {P : Ideal CharactersWithLocalConditions.Zb} (h : TameTaylorWilesSystems.Ov w P) (hs : PolarisedDeformation.HasIwahoriFixedVector π P) :
    AutomorphicRepresentationsGL.Fixes (π.loc w) (AutomorphicRepresentationsGL.Iw w m) := by
  obtain ⟨hP, hs⟩ := hs
  rwa [pt_v h hP] at hs

section lev
variable {m : ℕ} (l p : ℕ) (B : Finset ℕ) (π : Cusp L (Fin m)) (hp : p.Prime)
variable [IsCMField L]
open Classical in
def IwahoriPrincipalLevel₄ : NormFunctor.LvJ L m := fun w => if w ∈ UnitaryTraceFormula.ovP L l then AutomorphicRepresentationsGL.Iw w m else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m (k0 p B π hp w)
variable {l p B π hp}

theorem isLev_JI (hl : l.Prime) : IsLev (IwahoriPrincipalLevel₄ l p B π hp) := by
  refine ⟨fun w => ?_, ?_⟩
  · unfold IwahoriPrincipalLevel₄; split_ifs
    · exact ⟨SimpleTraceFormula.Iw.I_open, SimpleTraceFormula.SpectralComparison.iwahoriSubgroup_le_integralGL w⟩
    · rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL]; exact ⟨SymplecticTransfer.principalCongruenceSubgroupGL_open _, SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _⟩
  · refine ((finite_SB (L := L) B).union (fin_over (L := L) l hl)).subset fun w hw => ?_
    by_contra h
    simp only [Set.mem_union, not_or] at h
    exact hw (by simp [IwahoriPrincipalLevel₄, show w ∉ UnitaryTraceFormula.ovP L l from h.2, k0_off h.1, Km_zero_eq_integralGL])

theorem neat_prodGL_JI (hl : l.Prime) (hpl : p ≠ l) (hpB : p ∈ B) : ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicGL₅ L m) (prodGL (IwahoriPrincipalLevel₄ l p B π hp)) := by
  intro g γ hg hγ
  obtain ⟨w, hw⟩ := ex_over_p (L := L) hp
  have hwl : w ∉ UnitaryTraceFormula.ovP L l := not_both hp hl hpl hw
  have hJ : IwahoriPrincipalLevel₄ l p B π hp w = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m (k0 p B π hp w) := by simp [IwahoriPrincipalLevel₄, hwl]
  have hmem : localComponentGL w (g⁻¹ * rationalToAdelicGL₅ L m γ * g) ∈ IwahoriPrincipalLevel₄ l p B π hp w := by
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

theorem fixJ_JI_of_spherical_iwahori (hsph : ∀ P : Ideal CharactersWithLocalConditions.Zb, P.IsMaximal → AutomorphyLiftingStatement.Off B P → PolarisedDeformation.Sph π P)
    (hiw : ∀ P : Ideal CharactersWithLocalConditions.Zb, P.IsMaximal → (l : CharactersWithLocalConditions.Zb) ∈ P → PolarisedDeformation.HasIwahoriFixedVector π P) :
    NormFunctor.HasLocalFixedVectors π (IwahoriPrincipalLevel₄ l p B π hp) := by
  intro w
  obtain ⟨P, hPm, hPw⟩ := WeilDeligneTheory.exists_over L w
  have hov : TameTaylorWilesSystems.Ov w P := ⟨hPm, hPw⟩
  by_cases h1 : w ∈ UnitaryTraceFormula.ovP L l
  · obtain ⟨y, hy, hk⟩ := fixes_iwahori_of_over hov (hiw P hPm ((natCast_mem_iff_of_liesOver₂ hov l).2 h1))
    exact ⟨y, hy, fun z hz => hk z (by simpa [IwahoriPrincipalLevel₄, h1] using hz)⟩
  by_cases h2 : w ∈ PlacesOverPrimes₂ L B
  · obtain ⟨y, hy, hk⟩ := (congruenceDepth_spec p π hp w).1
    refine ⟨y, hy, fun z hz => hk z (congruenceSubgroup_antitone (k0_ge h2) ?_)⟩
    simpa [IwahoriPrincipalLevel₄, h1] using hz
  · obtain ⟨y, hy, hk⟩ := sph_at hov (hsph P hPm ((off_iff B hov).2 h2))
    exact ⟨y, hy, fun z hz => hk z (by simpa [IwahoriPrincipalLevel₄, h1, k0_off h2, Km_zero_eq_integralGL] using hz)⟩

end lev

theorem levExI {m : ℕ} (l : ℕ) [Fact l.Prime] [IsCMField L] (π : Cusp L (Fin m)) (B : Finset ℕ) (hlB : l ∈ B)
    (hpB : ∃ p ∈ B, p.Prime ∧ p ≠ l)
    (hsph : ∀ P : Ideal CharactersWithLocalConditions.Zb, P.IsMaximal → AutomorphyLiftingStatement.Off B P → PolarisedDeformation.Sph π P)
    (hiw : ∀ P : Ideal CharactersWithLocalConditions.Zb, P.IsMaximal → (l : CharactersWithLocalConditions.Zb) ∈ P → PolarisedDeformation.HasIwahoriFixedVector π P) :
    ∃ (J : NormFunctor.LvJ L m) (S : Finset (Pl L)), NormFunctor.IsHyperspecialOutsideLevel l J S ∧ NormFunctor.HasLocalFixedVectors π J ∧
      (∀ w P, TameTaylorWilesSystems.Ov w P → (AutomorphyLiftingStatement.Off B P ↔ w ∉ S)) ∧ (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w m) ∧ NormFunctor.IsPrincipalCongruenceLevel l J := by
  obtain ⟨p, hpB, hp, hpl⟩ := hpB
  have hl : l.Prime := Fact.out
  refine ⟨IwahoriPrincipalLevel₄ l p B π hp, (finite_SB B).toFinset, ⟨isLev_JI hl, neat_prodGL_JI hl hpl hpB, fun w hw => ?_, fun w hw => ?_⟩,
    fixJ_JI_of_spherical_iwahori hsph hiw, fun w P h => ?_, fun w hw => by simp [IwahoriPrincipalLevel₄, hw],
    ⟨k0 p B π hp, level_conjugatePlace_eq, fun w hw => by simp [IwahoriPrincipalLevel₄, hw]⟩⟩
  · have : w ∉ PlacesOverPrimes₂ L B := by simpa using hw
    have h2 : w ∉ UnitaryTraceFormula.ovP L l := fun h => this ⟨l, hlB, hl, h⟩
    simp [IwahoriPrincipalLevel₄, h2, k0_off this, Km_zero_eq_integralGL]
  · have : w ∈ PlacesOverPrimes₂ L B := ⟨l, hlB, hl, hw⟩
    simpa using this
  · rw [off_iff B h]; simp
end IwahoriLevelExistence
end SemistableCompatibility
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedVariables false

noncomputable section
namespace SemistableCompatibility
namespace SemistableBoxPlaceTransport

theorem semistable_of_iso {p n : ℕ} [Fact p.Prime] {k : Fld} {P : Ideal Zb} {σ σ' : Rep n (Ol p)}
    (e : Iso (loc k P) (gen σ) (gen σ')) (c : PadicHodge.sst n p k P σ) : PadicHodge.sst n p k P σ' := by
  have := c.1.1
  have r := fun j (hj : PadicHodge.Ind j P) => (PadicHodge.local_properties_restrict_iso (PadicHodge.local_admissibility_laws p) (LarsenPink.isOpen_localGaloisSubgroup hj k) (H := PadicHodge.localGaloisComap j k P)
    (ρ := PadicHodge.localPullbackRep j σ) (ρ' := PadicHodge.localPullbackRep j σ') le_rfl fun _ a => e.choose_spec _ a).2.1 (c.2 j hj)
  exact ⟨PadicHodge.loc_of c.1.at fun j hj => (r j hj).1, r⟩

theorem box_inv (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) : (semistableBox l m lo hi).Inv := by
  intro k P σ σ' e hb
  obtain ⟨hs, M, hd, hw⟩ := hb
  exact ⟨semistable_of_iso e hs, M, PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) hs.1.1 le_rfl e hd, hw⟩

theorem semistable_conj_smul {p n : ℕ} [Fact p.Prime] {k k' : Fld} {P : Ideal Zb} {s : G} (a : LocalLiftingRing.At p k' (s • P))
    (le : ∀ g ∈ loc k' (s • P), s⁻¹ * g * s ∈ loc k P) (σ : Rep n (Ol p)) (c : PadicHodge.sst n p k P σ) :
    PadicHodge.sst n p k' (s • P) fun g => σ (s⁻¹ * g * s) := by
  have := a.1
  have r := fun j (hj : PadicHodge.Ind j (s • P)) => (PadicHodge.local_properties_restrict_iso (PadicHodge.local_admissibility_laws p) (LarsenPink.isOpen_localGaloisSubgroup hj k')
    (H := PadicHodge.localGaloisComap (j.comp (s : Qb →+* Qb)) k P) (ρ := PadicHodge.localPullbackRep (j.comp (s : Qb →+* Qb)) σ)
    (ρ' := PadicHodge.localPullbackRep j fun g => σ (s⁻¹ * g * s)) (X := 1)
    (fun g a => by have := le _ a; rwa [← PadicHodge.res_comp] at this)
    fun g _ => by simp [PadicHodge.localPullbackRep, gen, PadicHodge.res_comp]).2.1 (c.2 _ hj.smul)
  exact ⟨PadicHodge.loc_of a fun j hj => (r j hj).1, r⟩

theorem box_tr (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) : (semistableBox l m lo hi).Tr := by
  intro γ k k' P σ σ' _ fk' hg hσ hb
  obtain ⟨hc, M, hd, hw⟩ := hb
  have le : ∀ g ∈ loc k' (γ • P), γ⁻¹ * g * γ ∈ loc k P := fun g hg' =>
    ⟨mem_Dec_smul.1 hg'.1, (hg _).2 (by simpa [mul_assoc] using hg'.2)⟩
  have a : LocalLiftingRing.At l k' (γ • P) := FramedDeformation.BoxLawProofs.at_smul γ ⟨hc.1.1, hc.1.2.1, hc.1.2.2.1⟩ fk'
  have mv := PadicHodge.move (PadicHodge.local_admissibility_laws l) a le σ
  have e : Iso (loc k' (γ • P)) (gen fun g => σ (γ⁻¹ * g * γ)) (gen σ') := ⟨1, fun g hg' => by
    have h2 : σ' g = σ (γ⁻¹ * g * γ) := by
      rw [← hσ _ (le g hg')]; simp [mul_assoc]
    simp [gen, h2]⟩
  exact ⟨semistable_of_iso e (semistable_conj_smul a le σ hc), _, PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) fk' le_rfl e (mv.2 M hd),
    fun j hj x hx => hw _ (PadicHodge.Ind.smul hj) x hx⟩

end SemistableBoxPlaceTransport
end SemistableCompatibility
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation NumberField NormFunctor
open FramedDeformation (BlockMatrix₃ Trc LocalRepCondition)
set_option linter.unusedVariables false

noncomputable section
namespace SemistableCompatibility
namespace SemistableBoxClosure
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem trT_torBoxS {lo hi : ℤ} : TrT (torBoxS l m lo hi) := by
  intro k γ P E' K B C ρ ρ₂ fk hγ hBC hρ₂ h𝒯
  obtain ⟨κ, hκ, nn, σ, D, hD, hcl, hbox, hrel⟩ := h𝒯
  have sub : (fun g => γ * g * γ⁻¹) ⁻¹' D ⊆ AutomorphyLiftingStatement.loc k P := fun g hg => (NormFunctor.LocalConjugationBoxTransport.loc_conj hγ g).2 (hD hg)
  refine ⟨κ, hκ, nn, fun j g => σ j (γ * g * γ⁻¹), (fun g => γ * g * γ⁻¹) ⁻¹' D, sub, ?_, ?_, ?_⟩
  · intro g hg
    let h : G ≃ₜ G := (Homeomorph.mulLeft γ).trans (Homeomorph.mulRight γ⁻¹)
    show g ∈ closure (h ⁻¹' D)
    rw [← h.preimage_closure]
    exact hcl ((NormFunctor.LocalConjugationBoxTransport.loc_conj hγ g).1 hg)
  · intro j
    have hTr := SemistableBoxPlaceTransport.box_tr l (nn j) lo hi
    have := hTr γ⁻¹ k k (γ • P) (σ j) (fun g => σ j (γ * g * γ⁻¹)) fk fk (fun g => by
        rw [inv_inv]
        have := hγ (γ⁻¹ * g * γ)
        rw [show γ * (γ⁻¹ * g * γ) * γ⁻¹ = g by group] at this
        exact this.symm) (fun g _ => by
        rw [show γ * (γ⁻¹ * g * γ⁻¹⁻¹) * γ⁻¹ = g by group]) (hbox j)
    rw [inv_smul_smul] at this
    exact this
  · intro cc hsupp hrel' ρ' hρ'
    have hf : Function.Injective fun g : G => γ * g * γ⁻¹ := fun a b h => by simpa using h
    let cc' := cc.mapDomain fun g => γ * g * γ⁻¹
    have hsupp' : ∀ g ∈ cc'.support, g ∈ D := by
      intro g hg
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hg)
      exact hsupp a ha
    have hrel'' : ∀ j, (cc'.sum fun g a => a • (gen (σ j) g).val) = 0 := fun j => by
      rw [Finsupp.sum_mapDomain_index_inj hf]
      exact hrel' j
    have hs := hrel cc' hsupp' hrel'' (fun g => NormFunctor.LocalConjugationBoxTransport.lift (ρ g)) (fun g _ => NormFunctor.LocalConjugationBoxTransport.lift_map _)
    rw [Finsupp.sum_mapDomain_index_inj hf] at hs
    let U := (NormFunctor.LocalConjugationBoxTransport.lift C).map ((↑) : OE E' → Ql l)
    let V := (NormFunctor.LocalConjugationBoxTransport.lift B).map ((↑) : OE E' → Ql l)
    let M : G → Matrix (Fin m) (Fin m) (Ql l) := fun g => (NormFunctor.LocalConjugationBoxTransport.lift (ρ (γ * g * γ⁻¹))).map ((↑) : OE E' → Ql l)
    let Er : G → Matrix (Fin m) (Fin m) (Ql l) := fun g => (ρ' g).map ((↑) : OE E' → Ql l) - U * M g * V
    have hsum : (cc.sum fun g a => a • (ρ' g).map ((↑) : OE E' → Ql l)) =
        U * (cc.sum fun g a => a • M g) * V + cc.sum fun g a => a • Er g := by
      rw [← NormFunctor.CongruenceCloseness.sum_conj, ← NormFunctor.CongruenceCloseness.sum_add]
      exact NormFunctor.CongruenceCloseness.sum_congr _ _ _ fun g _ => by simp only [Er]; abel
    have hEr : ∀ g ∈ cc.support, FramedDeformation.CrystallineBox.Small K (Er g) := by
      intro g hg
      have hloc := sub (hsupp g hg)
      have e1 : (ρ' g).map (mkT E' K) = (NormFunctor.LocalConjugationBoxTransport.lift C * NormFunctor.LocalConjugationBoxTransport.lift (ρ (γ * g * γ⁻¹)) * NormFunctor.LocalConjugationBoxTransport.lift B).map (mkT E' K) := by
        rw [hρ' g (hsupp g hg), hρ₂ g hloc, Matrix.map_mul, Matrix.map_mul, NormFunctor.LocalConjugationBoxTransport.lift_map, NormFunctor.LocalConjugationBoxTransport.lift_map, NormFunctor.LocalConjugationBoxTransport.lift_map]
      have e2 : U * M g * V = (NormFunctor.LocalConjugationBoxTransport.lift C * NormFunctor.LocalConjugationBoxTransport.lift (ρ (γ * g * γ⁻¹)) * NormFunctor.LocalConjugationBoxTransport.lift B).map (OE E').subtype := by
        rw [Matrix.map_mul, Matrix.map_mul]
        rfl
      intro i j
      simp only [Er, e2, Matrix.sub_apply]
      exact NormFunctor.CongruenceCloseness.mk_close _ _ (congrFun (congrFun e1 i) j)
    rw [hsum]
    refine NormFunctor.CongruenceCloseness.small_add (fun i j => NormFunctor.ConjugationIntegrality.norm_mul_mul_apply_le₅ (by positivity) _ _ _ (fun a b => NormFunctor.ConjugationIntegrality.norm_coe_integers_le_one₅ _)
      (fun a b => NormFunctor.ConjugationIntegrality.norm_coe_integers_le_one₅ _) hs i j) (NormFunctor.CongruenceCloseness.small_sum cc Er hEr)


theorem box_mono {n : ℕ} {lo hi lo' hi' : ℤ} (hlo : lo' ≤ lo) (hhi : hi ≤ hi') {k : Fld} {P : Ideal Zb}
    {ρ : Rep n (Ol l)} (h : IsSemistableWeightsInRange n lo hi k P ρ) : IsSemistableWeightsInRange n lo' hi' k P ρ := by
  obtain ⟨hc, M, hdR, hM⟩ := h
  exact ⟨hc, M, hdR, fun j hj x hx => ⟨hlo.trans (hM j hj x hx).1, (hM j hj x hx).2.trans hhi⟩⟩

theorem blk_box (hAB : SemistableCompatibility.CrystallineLimits.AlgBox) {lo hi lo' hi' : ℤ} (hle : lo ≤ hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi')
    {L : Fld} (fL : FiniteDimensional ℚ L) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) {E' : Cf l}
    (τ : G → Matrix (Fin m) (Fin m) (OE E'))
    (hhom : ∀ g ∈ AutomorphyLiftingStatement.loc L P, ∀ h ∈ AutomorphyLiftingStatement.loc L P,
      (τ (g * h)).map ((↑) : OE E' → Ql l) = (τ g).map (↑) * (τ h).map (↑))
    (hone : (τ 1).map ((↑) : OE E' → Ql l) = 1)
    (hcont : ContinuousOn (fun g => (τ g).map ((↑) : OE E' → Ql l)) (AutomorphyLiftingStatement.loc L P))
    (htor : ∀ K, ∃ K' ≥ K, ∃ r : G → Matrix (Fin m) (Fin m) (Trc E' K'), torBoxS l m lo hi L P E' K' r ∧
      ∀ g ∈ AutomorphyLiftingStatement.loc L P, ∀ i j, Cmn (r g i j) (mkT E' K (τ g i j))) :
    ∃ ρ1 : Rep m (Ol l), (∀ g ∈ AutomorphyLiftingStatement.loc L P, (gen ρ1 g).val = (τ g).map ((↑) : OE E' → Ql l)) ∧
      IsSemistableWeightsInRange m lo' hi' L P ρ1 := by
  let N : G → Matrix (Fin m) (Fin m) (Ol l) := fun g => Matrix.of fun i j =>
    ⟨(τ g i j : Ql l), NormFunctor.ConjugationIntegrality.mem_integers_iff_norm_le_one₇.2 (NormFunctor.ConjugationIntegrality.norm_coe_integers_le_one₅ _)⟩
  have hN : ∀ g, (N g).map (algebraMap (Ol l) (Ql l)) = (τ g).map ((↑) : OE E' → Ql l) := fun g => by
    ext i j; rfl
  have hinj : Function.Injective fun X : Matrix (Fin m) (Fin m) (Ol l) => X.map (algebraMap (Ol l) (Ql l)) :=
    Matrix.map_injective Subtype.val_injective
  have hmul : ∀ g ∈ AutomorphyLiftingStatement.loc L P, ∀ h ∈ AutomorphyLiftingStatement.loc L P, N (g * h) = N g * N h := fun g hg h hh => hinj (by
    simp only [Matrix.map_mul, hN]; exact hhom g hg h hh)
  have h1 : ∀ g ∈ AutomorphyLiftingStatement.loc L P, N g * N g⁻¹ = 1 := fun g hg => hinj (by
    simp only [Matrix.map_mul, hN, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [← hhom g hg _ (inv_mem hg), mul_inv_cancel, hone])
  have h2 : ∀ g ∈ AutomorphyLiftingStatement.loc L P, N g⁻¹ * N g = 1 := fun g hg => hinj (by
    simp only [Matrix.map_mul, hN, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [← hhom _ (inv_mem hg) g hg, inv_mul_cancel, hone])
  let ρ1 : Rep m (Ol l) := fun g => if hg : g ∈ AutomorphyLiftingStatement.loc L P then ⟨N g, N g⁻¹, h1 g hg, h2 g hg⟩ else 1
  have hgen : ∀ g ∈ AutomorphyLiftingStatement.loc L P, (gen ρ1 g).val = (τ g).map ((↑) : OE E' → Ql l) := fun g hg => by
    rw [← hN g]
    simp only [gen, ρ1, dif_pos hg]
    rfl
  have hrep : IsRep (AutomorphyLiftingStatement.loc L P) ρ1 := by
    refine ⟨fun g hg h hh => Units.ext ?_, hcont.congr fun g hg => hgen g hg⟩
    simp only [ρ1, dif_pos hg, dif_pos hh, dif_pos (mul_mem hg hh), Units.val_mul]
    exact hmul g hg h hh
  refine ⟨ρ1, hgen, box_mono hlo hhi (hAB l m lo hi L P ρ1 1 hle ⟨fL, hP, hl⟩ hrep one_ne_zero fun m' => ?_)⟩
  obtain ⟨K', hK', r, hr, hc⟩ := htor m'
  obtain ⟨κ, hκ, n, σ, D, hD, hcl, hbox, hrel⟩ := hr
  refine ⟨κ, hκ, n, σ, D, hD, hcl, hbox, fun c hcs hcr => ?_⟩
  have hc' : ∀ g ∈ AutomorphyLiftingStatement.loc L P, ∀ i j, ∃ o : OE E', mkT E' K' o = r g i j ∧ mkT E' m' o = mkT E' m' (τ g i j) := hc
  choose! o ho1 ho2 using hc'
  have hs := hrel c hcs hcr (fun g => Matrix.of (o g)) (fun g hg => by ext i j; exact ho1 g (hD hg) i j)
  rw [one_smul]
  have hsum : (c.sum fun g a => a • (gen ρ1 g).val) =
      (c.sum fun g a => a • (Matrix.of (o g)).map ((↑) : OE E' → Ql l)) +
        c.sum fun g a => a • ((τ g).map ((↑) : OE E' → Ql l) - (Matrix.of (o g)).map ((↑) : OE E' → Ql l)) := by
    rw [← NormFunctor.CongruenceCloseness.sum_add]
    exact NormFunctor.CongruenceCloseness.sum_congr _ _ _ fun g hg => by rw [hgen g (hD (hcs g hg))]; abel
  rw [hsum]
  refine NormFunctor.CongruenceCloseness.small_add (NormFunctor.CongruenceCloseness.small_mono hK' hs) (NormFunctor.CongruenceCloseness.small_sum c _ fun g hg i j => ?_)
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply]
  rw [norm_sub_rev]
  exact NormFunctor.CongruenceCloseness.mk_close _ _ (ho2 g (hD (hcs g hg)) i j)


theorem clos_torBoxS_semistableBox (hAB : SemistableCompatibility.CrystallineLimits.AlgBox) {lo hi lo' hi' : ℤ} (hle : lo ≤ hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi')
    (F L : Fld) (a : G → Ql l) (fL : FiniteDimensional ℚ L) (hFL : F ≤ L) :
    LimitClosureCondition (bothBlocksCondition (torBoxS l m lo hi)) (semistableBox l m lo' hi').up2 False F L a := by
  intro P E' σ fE hP hl hloc hgh hcont htor
  have hEq : AutomorphyLiftingStatement.loc F P = AutomorphyLiftingStatement.loc L P :=
    le_antisymm (fun g hg => ⟨hg.1, hloc hg⟩) (fun g hg => ⟨hg.1, NormFunctor.ComplexConjugationBasics.gal_le hFL hg.2⟩)
  rw [hEq] at hgh hcont htor
  have hev : ∀ g ∈ AutomorphyLiftingStatement.loc L P, ((σ g).map ((↑) : OE E' → Ql l)).toBlocks₁₂ = 0 ∧
      ((σ g).map ((↑) : OE E' → Ql l)).toBlocks₂₁ = 0 := fun g hg => hgh.ev g hg hg.2
  have hone := hgh.one
  refine ⟨blk_box hAB hle hlo hhi fL hP hl (fun g => (σ g).toBlocks₁₁) (fun g hg h hh => ?_) ?_
      ((NormFunctor.BoxClosureContinuity.cont11.comp_continuousOn hcont)) fun K => ?_,
    blk_box hAB hle hlo hhi fL hP hl (fun g => (σ g).toBlocks₂₂) (fun g hg h hh => ?_) ?_
      ((NormFunctor.BoxClosureContinuity.cont22.comp_continuousOn hcont)) fun K => ?_⟩
  · show ((σ (g * h)).map ((↑) : OE E' → Ql l)).toBlocks₁₁ = ((σ g).map (↑)).toBlocks₁₁ * ((σ h).map (↑)).toBlocks₁₁
    have e : (σ (g * h)).map ((↑) : OE E' → Ql l) = (σ g).map (↑) * (σ h).map (↑) := hgh.hom g hg h hh
    rw [e, FramedDeformation.IntegralGeneralLinearLift.blk_mul_right _ _ (hev h hh).2]
  · show ((σ 1).map ((↑) : OE E' → Ql l)).toBlocks₁₁ = 1
    rw [hone, ← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₁₁]
  · obtain ⟨K', hK', r, hr, hc⟩ := htor K
    exact ⟨K', hK', fun g => (r g).toBlocks₁₁, hr.1, fun g hg i j => hc g hg (Sum.inl i) (Sum.inl j)⟩
  · show ((σ (g * h)).map ((↑) : OE E' → Ql l)).toBlocks₂₂ = ((σ g).map (↑)).toBlocks₂₂ * ((σ h).map (↑)).toBlocks₂₂
    have e : (σ (g * h)).map ((↑) : OE E' → Ql l) = (σ g).map (↑) * (σ h).map (↑) := hgh.hom g hg h hh
    rw [e, NormFunctor.BlockFrameInvariance.blk_mul_right _ _ (hev h hh).1]
  · show ((σ 1).map ((↑) : OE E' → Ql l)).toBlocks₂₂ = 1
    rw [hone, ← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₂₂]
  · obtain ⟨K', hK', r, hr, hc⟩ := htor K
    exact ⟨K', hK', fun g => (r g).toBlocks₂₂, hr.2, fun g hg i j => hc g hg (Sum.inr i) (Sum.inr j)⟩


theorem closed_semistableBox (hAB : SemistableCompatibility.CrystallineLimits.AlgBox) (l : ℕ) [Fact l.Prime] (m : ℕ) {lo hi lo' hi' : ℤ} (hle : lo ≤ hi)
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    TrT (torBoxS l m lo hi) ∧ ((semistableBox l m lo' hi').up2).Inv False ∧ ∀ (F L : Fld) (a : G → Ql l),
      FiniteDimensional ℚ L → F ≤ L → LimitClosureCondition (bothBlocksCondition (torBoxS l m lo hi)) (semistableBox l m lo' hi').up2 False F L a :=
  ⟨trT_torBoxS, NormFunctor.BlockFrameInvariance.bothBlocks_invariant False _ (SemistableBoxPlaceTransport.box_inv l m lo' hi'), fun F L a fL hFL => clos_torBoxS_semistableBox hAB hle hlo hhi F L a fL hFL⟩

end SemistableBoxClosure
end SemistableCompatibility
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
set_option linter.unusedVariables false

noncomputable section
namespace SemistableCompatibility
namespace SemistableBoxRestriction
variable {p n : ℕ} [Fact p.Prime]

theorem semistable_restrict {k k' : Fld} {P : Ideal Zb} {σ : Rep n (Ol p)} (fd : FiniteDimensional ℚ k')
    (le : loc k' P ≤ loc k P) (c : PadicHodge.sst n p k P σ) : PadicHodge.sst n p k' P σ := by
  have := fd
  have r := fun j (hj : PadicHodge.Ind j P) => (PadicHodge.local_properties_restrict_iso (PadicHodge.local_admissibility_laws p) (LarsenPink.isOpen_localGaloisSubgroup hj k') (H := PadicHodge.localGaloisComap j k P)
    (ρ := PadicHodge.localPullbackRep j σ) (ρ' := PadicHodge.localPullbackRep j σ) (X := 1) (fun _ a => le a) fun _ _ => by simp).2.1 (c.2 j hj)
  exact ⟨PadicHodge.loc_of ⟨fd, c.1.2.1, c.1.2.2.1⟩ fun j hj => (r j hj).1, r⟩

theorem boxS_restrict {k k' : Fld} {P : Ideal Zb} {σ : Rep n (Ol p)} {lo hi : ℤ} (fd : FiniteDimensional ℚ k')
    (h : k ≤ k') (b : IsSemistableWeightsInRange n lo hi k P σ) : IsSemistableWeightsInRange n lo hi k' P σ := by
  obtain ⟨hs, M, hd, hw⟩ := b
  have le : loc k' P ≤ loc k P := fun g hg => ⟨hg.1, NormFunctor.ConjugateBoxCondition.gal_anti h hg.2⟩
  exact ⟨semistable_restrict fd le hs, M, PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws p) fd le ⟨1, fun g _ => by simp⟩ hd, hw⟩

theorem boxS_conjugate {L : Fld} {c : G} {lo hi : ℤ} {R' : Rep n (Ol p)} (hL : Fd L)
    (hc : GreenbergWilesCohomology.Conj c) (hb : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → IsSemistableWeightsInRange n lo hi L P R')
    (P : Ideal Zb) (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) : IsSemistableWeightsInRange n lo hi L P (NormFunctor.cjR c R') := by
  have mx : (c • P).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb c)
  have fix : c • (p : Zb) = p := map_natCast (MulSemiringAction.toRingHom G Zb c) p
  have hp' : (p : Zb) ∈ c • P := fix ▸ Ideal.smul_mem_pointwise_smul c _ _ hp
  have := SemistableBoxPlaceTransport.box_tr p n lo hi c L L (c • P) R' (NormFunctor.cjR c R') hL.1.fd hL.1.fd (NormFunctor.ConjugateBoxCondition.norm_iff hL hc)
    (fun g _ => by
      simp only [NormFunctor.cjR]; congr 1
      have := NormFunctor.ConjugateBoxCondition.conj_cancel hc g; rwa [NormFunctor.ConjugateBoxCondition.conj_inv hc] at this ⊢) (hb _ mx hp')
  rwa [smul_smul, NormFunctor.ConjugateBoxCondition.conj_sq hc, one_smul] at this

theorem pullL_conjugate {c : G} (hc : GreenbergWilesCohomology.Conj c) (j : Qb →+* Ql p) (R : Rep n (Ol p)) :
    PadicHodge.localPullbackRep j (NormFunctor.cjR c R) = PadicHodge.localPullbackRep (j.comp (c : Qb →+* Qb)) R := by
  funext γ
  simp only [PadicHodge.localPullbackRep, PadicHodge.res_comp, NormFunctor.ConjugateBoxCondition.conj_inv hc]
  rfl

theorem relAtS_conjugate {ι : Ql p ≃+* ℂ} {c : G} (hc : GreenbergWilesCohomology.Conj c) {R R' : Rep n (Ol p)}
    (rel : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → RelAtS ι P R' R)
    (P : Ideal Zb) (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) : RelAtS ι P (NormFunctor.cjR c R') (NormFunctor.cjR c R) := by
  have mx : (c • P).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb c)
  have fix : c • (p : Zb) = p := map_natCast (MulSemiringAction.toRingHom G Zb c) p
  have hp' : (p : Zb) ∈ c • P := fix ▸ Ideal.smul_mem_pointwise_smul c _ _ hp
  intro j hj
  have hj' : PadicHodge.Ind (j.comp (c : Qb →+* Qb)) (c • P) :=
    PadicHodge.Ind.smul (s := c) (by rwa [smul_smul, NormFunctor.ConjugateBoxCondition.conj_sq hc, one_smul])
  obtain ⟨J, H, w, a1, a2, a3, a4⟩ := rel (c • P) mx hp' _ hj'
  refine ⟨J, H, w, ?_⟩
  rw [pullL_conjugate hc, pullL_conjugate hc]
  exact ⟨a1, a2, a3, a4⟩

theorem loc_le_Z {L' Z : Fld} {P : Ideal Zb} (h : loc (kp L') P ≤ Gal L' ⊓ Gal Z) : loc L' P ≤ Gal Z :=
  fun g hg => (h ⟨hg.1, NormFunctor.ConjugateBoxCondition.gal_anti inf_le_left hg.2⟩).2

end SemistableBoxRestriction
end SemistableCompatibility
end
end
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup BlockMatrix₃ GlobalLiftingData BlockLocalCondition OPt)
open NormFunctor
set_option linter.unusedVariables false

noncomputable section
namespace SemistableCompatibility
namespace SemistableAutomorphyLifting

theorem core (tools : DeRhamReciprocity.SharedTransferHypotheses) (iwP : AutomorphyLifting.T.PotentiallyIwahoriLevel) (hP : NormFunctor.C.POneC) (hD : T.IwahoriSemistableGaloisRep) (algB : SemistableCompatibility.CrystallineLimits.AlgBox)
    (atPS : T.SemistableLinksAtPRefined) (g : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) [NumberField K]
    (μ : HodgeTateWeightFamily p) (R R' : Rep n (Ol p)) (π' : Cusp K (Fin n)) (lo₀ hi₀ : ℤ) (n1 : 1 < n) (fK : Fd K)
    (mu : ∀ z : Qb, z ^ p = 1 → z ∈ K)
    (fY : FiniteDimensional ℚ Y) (rep : IsRep (Gal K) R) (unr : AutomorphyLifting.UnrAe K R)
    (aut : DeRhamReciprocity.Aut K ι (AutomorphyLifting.E.hf n) μ R' π') (cg : ∀ g ∈ Gal K, red R g = red R' g) (span : DeRhamReciprocity.RegularElementsSpan₂ K R R')
    (off : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → DeRhamReciprocity.MonEq K P R R' ∧ DeRhamReciprocity.IsPotentiallyGenericAt K P R')
    (rel : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → RelAtS ι P R' R)
    (box : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → IsSemistableWeightsInRange n lo₀ hi₀ K P R')
    (deg : ∀ L' : Fld, K ≤ L' → FiniteDimensional ℚ L' → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
      2 * n ≤ PerfectRingCohomology.deg p L' P) :
    ∃ (L : Fld) (_ : NumberField L) (π : Cusp L (Fin n)), DeRhamReciprocity.Ext K L Y ∧ DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L ι (AutomorphyLifting.E.hf n) μ R π := by
  have irrK : Irr (Gal K) (gen R') := FramedDeformation.IrreducibleOfSpan.irr_of_span (S := DeRhamReciprocity.RegularElements K R') (fun x hx => hx.1.1) span.2
  obtain ⟨A, hA⟩ := NormFunctor.C.autWtM g p n ι μ n1
  obtain ⟨lo, hi, lohi, hDS⟩ := hD n A
  obtain ⟨BR, hBR⟩ := unr
  obtain ⟨repR', BA, hBA⟩ := aut.att
  set B : Finset ℕ := insert p (insert (if p = 2 then 3 else 2)
    ((Finset.range ((2 * n + 1) ^ 2 + 1)).filter Nat.Prime ∪ BR ∪ BA)) with hB
  have pB : p ∈ B := Finset.mem_insert_self _ _
  have smallB : ∀ q ≤ (2 * n + 1) ^ 2, q.Prime → q ∈ B := fun q hq pq =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), pq⟩))))
  have otherB : ∃ q ∈ B, q.Prime ∧ q ≠ p :=
    ⟨if p = 2 then 3 else 2, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      by split_ifs <;> norm_num, by split_ifs with h <;> omega⟩
  have offR : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram K P R := fun P hP o =>
    hBR P hP fun q hq pr => o q (by simp [hB, hq]) pr
  have offA : ∀ P : Ideal Zb, ∀ hP : P.IsMaximal, Off B P → _ := fun P hP o =>
    hBA P hP fun q hq pr => o q (by simp [hB, hq]) pr
  obtain ⟨Y₁, av1, YY1, keep⟩ := tools.frattiniAvoidField₂ p K Bool (fun _ => n) (fun b => if b then R else R') Y fK
    (fun b => by cases b <;> simpa using ‹_›) fY
  obtain ⟨L, E₀, k₀, ext1, -, base, rk, decE, k₀le, k₀2, deck⟩ :=
    NormFunctor.C.preFldM K Y₁ B p (2 * n + 2) Fact.out fK av1
  have fL : Fd L := ext1.fd
  have KL : K ≤ L := tools.avoidFieldsTransfer.2.2.2.1 K L Y₁ ext1
  have : FiniteDimensional ℚ L := fL.1.fd
  have : NumberField L := @NumberField.mk _ _ inferInstance fL.1.fd
  have gLK : Gal L ≤ Gal K := NormFunctor.ConjugateBoxCondition.gal_anti KL
  have keepL : ∀ x ∈ Gal K, ∃ h ∈ Gal L, eps p h = eps p x ∧ R h = R x ∧ R' h = R' x := fun x hx => by
    obtain ⟨h, hh, he, -, hρ⟩ := keep L KL inferInstance ext1.disj x hx
    exact ⟨h, hh, he, by simpa using hρ true, by simpa using hρ false⟩
  have spanL := NormFunctor.ConjugateBoxCondition.span_of_forall_exists_eq keepL span
  have irrL : Irr (Gal L) (gen R') := FramedDeformation.IrreducibleOfSpan.irr_of_span (S := DeRhamReciprocity.RegularElements L R') (fun x hx => hx.1.1) spanL.2
  obtain ⟨πL, autL, sphL⟩ := tools.bc p n ι K L (AutomorphyLifting.E.hf n) μ R' π' (by omega) fK fL KL aut irrL
  obtain ⟨NL, fNL, hNL⟩ := iwP n L πL (by omega) fL autL.conjSelfDual₂.1
  have boxCrystallineQuotientExists_holds : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → IsSemistableWeightsInRange n (min lo lo₀) (max hi hi₀) L P R' :=
    fun P hP hp => SemistableBoxClosure.box_mono (min_le_right _ _) (le_max_right _ _) (SemistableBoxRestriction.boxS_restrict fL.1.fd KL (box P hP hp))
  obtain ⟨c, hc⟩ := NormFunctor.ConjugateBoxCondition.conj_ex
  obtain ⟨r, r', pr, offp, er, er', blk, repS, repS', -⟩ := NormFunctor.C.grExM p n L B R R' c (by omega) fL pB hc
    (NormFunctor.ConjugateBoxCondition.isRep_mono gLK rep) (NormFunctor.ConjugateBoxCondition.isRep_mono gLK repR') (fun x hx => cg x (gLK hx)) spanL
    (fun P hP o => ⟨NormFunctor.ConjugateBoxCondition.unram_mono gLK (offR P hP o), NormFunctor.ConjugateBoxCondition.unram_mono gLK (offA P hP o).2.1⟩)
    (fun P hP hp => ⟨NormFunctor.ConjugateBoxCondition.monEq_mono gLK (off P hP hp).1, NormFunctor.ConjugateBoxCondition.generic_mono₂ fL.1.fd KL (off P hP hp).2⟩)
  have lohi' : min lo lo₀ ≤ max hi hi₀ := (min_le_left _ _).trans (lohi.trans (le_max_left _ _))
  obtain ⟨trT, inv0, clos⟩ := SemistableBoxClosure.closed_semistableBox algB p n lohi (min_le_left lo lo₀) (le_max_left hi hi₀)
  obtain ⟨tp, atp, tpb⟩ := atPS p n False L 1 ι r r' R R' (NormFunctor.cjR c R) (NormFunctor.cjR c R') (min lo lo₀) (max hi hi₀) fL
    (by omega) lohi' (fun P hP hp => NormFunctor.ConjugateBoxCondition.spl_of fL base.iq base.le (decE P hP fun o => o p pB Fact.out hp))
    pr.gh pr.gh' er er' blk (NormFunctor.ConjugateBoxCondition.isRep_mono gLK rep) (NormFunctor.ConjugateBoxCondition.isRep_mono gLK repR') repS repS'
    (fun x hx => ⟨cg x (gLK hx), cg _ (gLK (by simpa [NormFunctor.ConjugateBoxCondition.conj_inv hc] using NormFunctor.ConjugateBoxCondition.norm_conj fL hc hx))⟩)
    (fun h => h.elim)
    (fun P hP hp => ⟨rel P hP hp, boxCrystallineQuotientExists_holds P hP hp, fun _ =>
      ⟨SemistableBoxRestriction.relAtS_conjugate hc rel P hP hp, SemistableBoxRestriction.boxS_conjugate fL hc boxCrystallineQuotientExists_holds P hP hp⟩⟩)
  have := av1.fin
  obtain ⟨Y₂, av2, le2⟩ := tools.avoidFieldsTransfer.1 L (Y₁ ⊔ L) fL inferInstance
  have Y12 : Y₁ ≤ Y₂ := le_sup_left.trans le2
  obtain ⟨L', _, π, tw, fL', dj, att, hΦ⟩ := hP p n ι L B 1 r r' R R' ((semistableBox p n (min lo lo₀) (max hi hi₀)).up2)
    (torBoxS p n lo hi) tp Y₂ NL E₀
    (fun L' _ π => ∀ R₁, IsAttachedHalfExponent π ι (hf n) R₁ → DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L' ι (hf n) μ R₁ π)
    pr offp er er' (NormFunctor.ConjugateBoxCondition.isRep_mono gLK rep) inv0 (by simpa using atp) (fun L' tw f => by simpa using (tpb L' tw f).1)
    av2.fin av2.gal fNL base.iq base.le trT (fun L' tw f => clos (kp L') L' 1 f.1.fd inf_le_left) (by
      intro L' _ _ tw fL' spanL' dj' splB
      have LL' : L ≤ L' := FramedDeformation.TowerRegularityDescent.le_of_fieldTower tw
      have KL' : K ≤ L' := KL.trans LL'
      have irrL' : Irr (Gal L') (gen R') :=
        FramedDeformation.IrreducibleOfSpan.irr_of_span (S := CyclotomicTowerGroup p L') (fun x hx => (Subgroup.mem_inf.1 hx).1) spanL'
      obtain ⟨π₂, aut2, U2, bc2⟩ := SemistableIsoInvariance.base n1 fL autL tw irrL'
      obtain ⟨-, wt, wtπ, wtA, frob, autB⟩ := hA L' R' π₂ aut2 irrL'
      have up := AutomorphicTensorProduct.TensorProductFromCohomology.lifting_auxiliary_third_holds n L L' πL π₂ fL tw autL.conjSelfDual₂.1 U2 bc2
      have sph2 : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Sph π₂ P := fun P hP o =>
        (up.2.2.2.2.2.2 P).2.1 (sphL P hP (offA P hP o).1)
      have iw2 : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → HasIwahoriFixedVector π₂ P := fun P hP hp =>
        hNL L' π₂ tw U2 bc2 P hP (SemistableBoxRestriction.loc_le_Z (splB P hP fun o => o p pB Fact.out hp))
      obtain ⟨J, S, good, fix, hS, hJ, prin⟩ := IwahoriLevelExistence.levExI p π₂ B pB otherB sph2 iw2
      have fok := NormFunctor.C.fldUpM L L' E₀ k₀ B p n S Fact.out pB smallB fL LL' fL' base rk decE k₀le k₀2 deck hS
      have mat : ∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L' P R' (UnitaryTraceFormula.NormalizedHeckePolynomial n w (AutomorphicTensorProduct.sat (π₂.loc w))) :=
        fun w hw P ov => frob w P ov (((hS w P ov).2 hw) p pB Fact.out) (sph2 P ov.1 ((hS w P ov).2 hw))
      have ds := hDS L' p ι wt J S E₀ R' π₂ n1 (fun z hz => KL' (mu z hz)) wtA fok good (fun P hP hp => deg L' KL' fL'.1.fd P hP hp) hJ wtπ
        aut2.conjSelfDual₂ aut2.att spanL' prin fix mat
      exact ⟨wt, π₂, J, S, ⟨wtπ, good, fix, NormFunctor.ConjugateBoxCondition.isRep_mono (NormFunctor.ConjugateBoxCondition.gal_anti KL') repR', mat⟩, hS, ds,
        fun π wtπ' fixπ R₁ att₁ => autB π R₁ wtπ' att₁⟩)
  have LL' : L ≤ L' := FramedDeformation.TowerRegularityDescent.le_of_fieldTower tw
  have e2 : DeRhamReciprocity.Ext L L' Y₂ := tools.avoidFieldsTransfer.2.2.1 L L' Y₂ fL tw (NormFunctor.ConjugateBoxCondition.disjoint_of_disjoint_realSubfield fL fL' LL' av2.le dj)
  have e3 := tools.avoidFieldsTransfer.2.1 K L L' Y₁ Y₂ ext1 e2 Y12
  exact ⟨L', inferInstance, π, ⟨e3.fd, e3.chain, tools.avoidFieldsTransfer.2.2.2.2.1 K L' Y Y₁ e3.disj YY1⟩, hΦ R att⟩

end SemistableAutomorphyLifting
end SemistableCompatibility
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false

noncomputable section
namespace SemistableCompatibility
namespace FieldTowerExistence

theorem tower {p n : ℕ} [Fact p.Prime] {K Y N : Fld} {R R' : Rep n (Ol p)} (kit : DeRhamReciprocity.AvoidFieldsAndWitnesses) (frat : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage)
    (d : ℕ) (fd : Fd K) (av : DeRhamReciprocity.IsAvoidField K Y) (rep : IsRep (Gal K) R) (rep' : IsRep (Gal K) R')
    (fN : FiniteDimensional ℚ N) :
    ∃ L : Fld, DeRhamReciprocity.Ext K L Y ∧ FieldTower₃ K L ∧ AutomorphyLifting.IsDefiniteUnitaryBaseField p n L ∧ FramedDeformation.IsBracketStable.Keeps K L R R' ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc L P ≤ Gal N ∧
        ∀ K'' : Fld, L ≤ K'' → FiniteDimensional ℚ K'' → d ≤ GaloisComparison.qq K'' P := by
  obtain ⟨Y₁, av1, hY1, keep⟩ := frat p K Bool (fun _ => n) (fun b => cond b R R') Y fd
    (fun b => by cases b <;> assumption) av.fin
  obtain ⟨L, tw, bf, dj, hB, -⟩ := DeRhamReciprocity.W.auxiliaryTowerImplication_holds PolarisedDeformation.flMain p n d K N Y₁ {p} ∅ (Fact.out) fd fN av1
    (Finset.disjoint_empty_right _) (Finset.mem_singleton_self p)
    (fun P _ o => (o fun q hq => absurd hq (Finset.notMem_empty q)).elim)
  have fL : FiniteDimensional ℚ L := bf.fd.1.fd
  have dY : LinearlyDisjointFromGalois K L Y := kit.2.2.2.2.1 K L Y Y₁ dj hY1
  refine ⟨L, kit.2.2.1 K L Y fd tw dY, tw, bf, fun g hg => ?_, fun P hP hl => ?_⟩
  · obtain ⟨h, hL, he, -, hρ⟩ := keep L (FramedDeformation.TowerRegularityDescent.le_of_fieldTower tw) fL dj g hg
    exact ⟨h, hL, he, hρ true, hρ false⟩
  · obtain ⟨-, hN, hq⟩ := hB P hP fun o => o p (Finset.mem_singleton_self p) Fact.out hl
    exact ⟨hN, hq⟩

end FieldTowerExistence

theorem liftOf1 (tools : DeRhamReciprocity.SharedTransferHypotheses) (locS : T.SemistableLocalLaws) (iwP : AutomorphyLifting.T.PotentiallyIwahoriLevel) (bfF : AutomorphyLifting.T.BfF) (hP : NormFunctor.C.POneC)
    (hD : T.IwahoriSemistableGaloisRep) (hN : IntegralDuality.CongruenceTorsionFree) (algB : SemistableCompatibility.CrystallineLimits.AlgBox) (autS : T.AutS) (atPS : T.SemistableLinksAtPRefined) (g : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) :
    DeRhamReciprocity.AutomorphyLiftingStatement₂ locSt False False := by
  intro p n _ ι K Y _ μ R R' π' n1 fK mu av rep unr aut sph pol cg span off rel geo
  have rel' : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → RelAtS ι P R' R := rel
  obtain ⟨Ni, fNi, hNi⟩ := iwP n K π' (by omega) fK aut.conjSelfDual₂.1
  obtain ⟨K₁, ext0, tw0, bf0, kp0, hT⟩ := FieldTowerExistence.tower tools.avoidFieldsTransfer tools.frattiniAvoidField₂ (p ^ (2 * n)) fK av rep aut.att.1 fNi
  have fK₁ : Fd K₁ := bf0.fd
  have : FiniteDimensional ℚ K₁ := fK₁.1.fd
  have : NumberField K₁ := ⟨⟩
  have KK : K ≤ K₁ := FramedDeformation.TowerRegularityDescent.le_of_fieldTower tw0
  have gKK : Gal K₁ ≤ Gal K := NormFunctor.ConjugateBoxCondition.gal_anti KK
  have span₁ := NormFunctor.ConjugateBoxCondition.span_of_forall_exists_eq kp0 span
  have irr₁ : Irr (Gal K₁) (gen R') := FramedDeformation.IrreducibleOfSpan.irr_of_span (S := DeRhamReciprocity.RegularElements K₁ R') (fun x hx => hx.1.1) span₁.2
  obtain ⟨π'', A, U, hbc⟩ := SemistableIsoInvariance.base n1 fK aut tw0 irr₁
  have iw : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → HasIwahoriFixedVector π'' P := fun P hP hl =>
    hNi K₁ π'' tw0 U hbc P hP (hT P hP hl).1
  have deg : ∀ L' : Fld, K₁ ≤ L' → FiniteDimensional ℚ L' → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
      2 * n ≤ PerfectRingCohomology.deg p L' P := fun L' h fd P hP hl =>
    (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1
      (((hT P hP hl).2 L' h fd).trans (ResidueCardinalityBound.qqDeg p L' P fd hP hl))
  have deg₁ : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → n ≤ PerfectRingCohomology.deg p K₁ P := fun P hP hl =>
    le_trans (by omega) (deg K₁ le_rfl inferInstance P hP hl)
  obtain ⟨wt, hwt⟩ := FramedDeformation.CrystallineLiftingExtension.ra n1 ι A
  obtain ⟨lo, hlo⟩ := (Set.finite_range fun q : (K₁ →+* ℂ) × Fin n => wt q.1 q.2).bddBelow
  obtain ⟨hi, hhi⟩ := (Set.finite_range fun q : (K₁ →+* ℂ) × Fin n => wt q.1 q.2).bddAbove
  have hb : ∀ τ i, lo ≤ wt τ i ∧ wt τ i + n ≤ hi + n := fun τ i =>
    ⟨hlo ⟨(τ, i), rfl⟩, by have := hhi ⟨(τ, i), rfl⟩; simp only at this; omega⟩
  have autC : (semistableBox p n lo (hi + n)).Aut True K₁ ι wt := autS p n K₁ ι wt lo (hi + n) n1 bf0 deg₁ hb
  have wt0 : (fun φ : K₁ →+* ℂ => wt (φ.comp (IntermediateField.inclusion (le_refl K₁)).toRingHom)) = wt :=
    funext fun φ => rfl
  have boxCrystallineQuotientExists_holds : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → IsSemistableWeightsInRange n lo (hi + n) K₁ P R' := fun P hP hl =>
    autC K₁ (le_refl K₁) π'' R' Relation.ReflTransGen.refl A.conjSelfDual₂ (by rw [wt0]; exact hwt) A.att irr₁
      (fun P hP hl => by simpa [FramedDeformation.Lvl] using iw P hP hl) P hP hl
  obtain ⟨BR, hBR⟩ := unr
  obtain ⟨L, _, π, ext1, hab⟩ := SemistableAutomorphyLifting.core tools iwP hP hD algB atPS g p n ι K₁ Y μ R R' π'' lo (hi + n) n1 fK₁
    (fun z hz => KK (mu z (by rw [mul_comm, pow_mul, hz, one_pow]))) av.fin (NormFunctor.ConjugateBoxCondition.isRep_mono gKK rep) ⟨BR, fun P hP o => NormFunctor.ConjugateBoxCondition.unram_mono gKK (hBR P hP o)⟩ A
    (fun x hx => cg.1 x (gKK hx)) span₁
    (fun P hP hp => ⟨NormFunctor.ConjugateBoxCondition.monEq_mono gKK (off P hP hp).1, NormFunctor.ConjugateBoxCondition.generic_mono₂ fK₁.1.fd KK (off P hP hp).2⟩)
    rel' boxCrystallineQuotientExists_holds deg
  exact ⟨L, inferInstance, π, tools.avoidFieldsTransfer.2.1 K K₁ L Y Y ext0 ext1 le_rfl, hab, fun h => h.elim⟩

end SemistableCompatibility
end
end
