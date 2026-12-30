import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.PurityStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineRings.LiftingStatements
import Gln.Reciprocity.RegularWeight.NumberFields.CyclicTowers.ResidueBoundSplitField
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.LiftingTheorems
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.LocalKummerTheory
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false

noncomputable section
namespace SemistableCompatibility
namespace SemistableIsoInvariance

def ResidueCardLePowDegree : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb), FiniteDimensional ℚ k → P.IsMaximal →
  (l : Zb) ∈ P → GaloisComparison.qq k P ≤ l ^ PerfectRingCohomology.deg l k P

theorem semistable_of_iso₂ {p n : ℕ} [Fact p.Prime] {k : Fld} {P : Ideal Zb} {σ σ' : Rep n (Ol p)}
    (e : Iso (loc k P) (gen σ) (gen σ')) (c : PadicHodge.sst n p k P σ) : PadicHodge.sst n p k P σ' := by
  have := c.1.1
  have r := fun j (hj : PadicHodge.Ind j P) => (PadicHodge.local_properties_restrict_iso (PadicHodge.local_admissibility_laws p) (LarsenPink.isOpen_localGaloisSubgroup hj k) (H := PadicHodge.localGaloisComap j k P)
    (ρ := PadicHodge.localPullbackRep j σ) (ρ' := PadicHodge.localPullbackRep j σ') le_rfl fun _ a => e.choose_spec _ a).2.1 (c.2 j hj)
  exact ⟨PadicHodge.loc_of c.1.at fun j hj => (r j hj).1, r⟩

theorem box_inv (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) : (semistableBox l m lo hi).Inv := by
  intro k P σ σ' e hb
  obtain ⟨hs, M, hd, hw⟩ := hb
  exact ⟨semistable_of_iso₂ e hs, M, PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) hs.1.1 le_rfl e hd, hw⟩

theorem pol0_of_keeps {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K L : Fld} [NumberField K] {μ : HodgeTateWeightFamily p}
    {R R' : Rep n (Ol p)} {π' : Cusp K (Fin n)} (rep : IsRep (Gal K) R) (unr : AutomorphyLifting.UnrAe K R)
    (aut : DeRhamReciprocity.Aut K ι (AutomorphyLifting.E.hf n) μ R' π') (cg : DeRhamReciprocity.ResiduallyCongruentWithPairings True K (AutomorphyLifting.E.hf n) R R') (span : DeRhamReciprocity.RegularElementsSpan₂ K R R')
    (off : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → DeRhamReciprocity.MonEq K P R R' ∧ DeRhamReciprocity.IsPotentiallyGenericAt K P R')
    (hKL : K ≤ L) (fdL : FiniteDimensional ℚ L) (kp : FramedDeformation.IsBracketStable.Keeps K L R R') : FramedDeformation.PolarisedHypothesesAwayFromEll L R R' := by
  have hLK : Gal L ≤ Gal K := AutomorphicRepresentationsGL.gal_anti hKL
  obtain ⟨c, X, X', cc, ip, ip', hres⟩ := cg.2 trivial
  refine ⟨FramedDeformation.RepresentationMonotone.rep_mono rep hLK, FramedDeformation.RepresentationMonotone.rep_mono aut.att.1 hLK, ?_, fun g hg => cg.1 g (hLK hg),
    ⟨c, X⁻¹, X'⁻¹, cc, FramedDeformation.InversePolarization.isSymmetricPerfectPairing_inv hLK ip, FramedDeformation.InversePolarization.isSymmetricPerfectPairing_inv hLK ip', fun i j => by
      exact FramedDeformation.InversePolarization.close_inv hres i j⟩, ?_, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := unr
    exact ⟨B, fun P hP hO g hg => hB P hP hO g
      (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, hLK (Subgroup.mem_inf.1 hg).2⟩)⟩
  · rw [eq_top_iff, ← span.1]
    apply Submodule.span_mono
    rintro _ ⟨g, ⟨⟨hgK, he⟩, hsep⟩, rfl⟩
    obtain ⟨h, hL, heps, hR, hR'⟩ := kp g hgK
    refine ⟨h, ⟨FramedDeformation.CyclotomicMembership.mem_cyclotomicTowerGroup hL (heps.trans he), ?_⟩, ?_⟩
    · simp only [gen, hR']; exact hsep
    · simp only [gen, hR]
  · rw [eq_top_iff, ← span.2]
    apply Submodule.span_mono
    rintro _ ⟨g, ⟨⟨hgK, he⟩, hsep⟩, rfl⟩
    obtain ⟨h, hL, heps, hR, hR'⟩ := kp g hgK
    refine ⟨h, ⟨FramedDeformation.CyclotomicMembership.mem_cyclotomicTowerGroup hL (heps.trans he), ?_⟩, ?_⟩
    · simp only [gen, hR']; exact hsep
    · simp only [gen, hR']
  · intro P hP hl
    obtain ⟨hM, hG⟩ := off P hP hl
    refine ⟨?_, fun N fN T hT => ?_⟩
    · obtain ⟨N, X, fN, hX⟩ := hM
      refine ⟨X, N, fN, fun g hg => ?_⟩
      obtain ⟨h1, hN⟩ := Subgroup.mem_inf.1 hg
      obtain ⟨hI, hLg⟩ := Subgroup.mem_inf.1 h1
      have e := hX g (Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨hI, hLK hLg⟩, hN⟩)
      rw [e]
      simp only [Units.val_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    · have := fN
      have := fdL
      refine hG (N ⊔ L) T inferInstance fun g hg => hT g ?_
      obtain ⟨hloc, hNL⟩ := Subgroup.mem_inf.1 hg
      obtain ⟨hD, -⟩ := Subgroup.mem_inf.1 hloc
      exact Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨hD, AutomorphicRepresentationsGL.gal_anti le_sup_right hNL⟩,
        AutomorphicRepresentationsGL.gal_anti le_sup_left hNL⟩

theorem base {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K L : Fld} [NumberField K] [NumberField L]
    {μ : HodgeTateWeightFamily p} {R' : Rep n (Ol p)} {π' : Cusp K (Fin n)} (hn : 1 < n) (fd : Fd K)
    (hA : DeRhamReciprocity.Aut K ι (AutomorphyLifting.E.hf n) μ R' π') (twr : FieldTower₃ K L) (irr : Irr (Gal L) (gen R')) :
    ∃ π'' : Cusp L (Fin n), DeRhamReciprocity.Aut L ι (AutomorphyLifting.E.hf n) μ R' π'' ∧ π''.Unitary ∧ IsWeakBaseChangeOf π' π'' := by
  have hU : π'.Unitary := hA.conjSelfDual₂.1
  obtain ⟨hbc, -, -, -, -, -, hex⟩ := (AutomorphyLifting.E.at' p n K ι π' (AutomorphyLifting.E.hf n) R').2 (by omega) hU hA.att
  obtain ⟨π'', hU'', bc⟩ := hex L twr irr
  obtain ⟨-, hcsd, hinf, -⟩ := AutomorphicTensorProduct.TensorProductFromCohomology.lifting_auxiliary_third_holds n K L π' π'' fd twr hU hU'' bc
  refine ⟨π'', ⟨hcsd hA.conjSelfDual₂, (hbc L π'' (FramedDeformation.TowerRegularityDescent.le_of_fieldTower twr)).1 bc, hA.reg, fun j => ?_⟩, hU'', bc⟩
  rw [hinf]; exact hA.inf j

theorem tower {p n : ℕ} [Fact p.Prime] {K Y N : Fld} {R R' : Rep n (Ol p)} (kit : DeRhamReciprocity.AvoidFieldsAndWitnesses) (frat : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage)
    (d : ℕ) (fd : Fd K) (av : DeRhamReciprocity.IsAvoidField K Y) (rep : IsRep (Gal K) R) (rep' : IsRep (Gal K) R')
    (fN : FiniteDimensional ℚ N) :
    ∃ L : Fld, DeRhamReciprocity.Ext K L Y ∧ FieldTower₃ K L ∧ AutomorphyLifting.IsDefiniteUnitaryBaseField p n L ∧ FramedDeformation.IsBracketStable.Keeps K L R R' ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc L P ≤ Gal N ∧ d ≤ GaloisComparison.qq L P := by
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
    exact ⟨hN, hq L le_rfl fL⟩

end SemistableIsoInvariance
end SemistableCompatibility
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace SemistableCompatibility
namespace ResidueCardinalityBound

theorem absNorm_place_eq (k : Fld) (fk : FiniteDimensional ℚ k) (P : Ideal Zb) (hP : P.IsMaximal) :
    Ideal.absNorm (WeilDeligneTheory.ptP k fk P hP).v.asIdeal = GaloisComparison.qq k P := by
  rw [← (WeilDeligneTheory.ptP k fk P hP).ov]
  simp [GaloisComparison.qq, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rfl

theorem qqDeg : SemistableIsoInvariance.ResidueCardLePowDegree := by
  intro l _ k P fk hP hl
  have h1 := TotallyRealModularity.H.qb.q_deg (l := l) (x := WeilDeligneTheory.ptP k fk P hP) hl
  have h0 := TotallyRealModularity.H.qb.ord_pos_of_mem (l := l) (x := WeilDeligneTheory.ptP k fk P hP) hl
  rw [absNorm_place_eq k fk P hP] at h1
  refine le_trans (Nat.le_self_pow ?_ _) h1
  omega

end ResidueCardinalityBound
end SemistableCompatibility
end
end
