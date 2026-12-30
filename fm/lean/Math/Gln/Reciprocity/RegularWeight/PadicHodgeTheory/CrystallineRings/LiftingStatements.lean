import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.Recognition
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTheorems.TowerPrescribedCompletion
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.RegularFunctions
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.ModuleForm
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.FamiliesAwayFromEll
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.IsBracketStable

structure Hyp (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) [NumberField K] (μ : HodgeTateWeightFamily p)
    (R R' : Rep n (Ol p)) (π' : Cusp K (Fin n)) : Prop where
  one : 1 < n
  fd : Fd K
  mu : DeRhamReciprocity.ContainsTwoPRootsOfUnity p K
  av : DeRhamReciprocity.IsAvoidField K Y
  rep : IsRep (Gal K) R
  unr : AutomorphyLifting.UnrAe K R
  aut : DeRhamReciprocity.Aut K ι (AutomorphyLifting.E.hf n) μ R' π'
  sph : DeRhamReciprocity.IsSphericalOverP p π'
  pol : DeRhamReciprocity.IsSymmetricallyPolarised K (AutomorphyLifting.E.hf n) R'
  cg : DeRhamReciprocity.ResiduallyCongruentWithPairings True K (AutomorphyLifting.E.hf n) R R'
  span : DeRhamReciprocity.RegularElementsSpan₂ K R R'
  off : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → DeRhamReciprocity.MonEq K P R R' ∧ DeRhamReciprocity.IsPotentiallyGenericAt K P R'
  rel : DeRhamReciprocity.IsConnectedOverP R' R
  geo : ∃ ν, DeRhamReciprocity.IsPotCrystallineWithWeights K ν R ∧ DeRhamReciprocity.IsPotCrystallineWithWeights K ν R'

def Keeps {p n : ℕ} [Fact p.Prime] (K L : Fld) (R R' : Rep n (Ol p)) : Prop :=
  ∀ g ∈ Gal K, ∃ h ∈ Gal L, eps p h = eps p g ∧ R h = R g ∧ R' h = R' g

namespace T
def AllowedTowerExists : Prop := DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage → PolarisedDeformation.K.Fl → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) [NumberField K]
  (μ : HodgeTateWeightFamily p) (R R' : Rep n (Ol p)) (π' : Cusp K (Fin n)), Hyp p n ι K Y μ R R' π' →
  ∃ (L : Fld) (_ : NumberField L), DeRhamReciprocity.Ext K L Y ∧ FieldTower₃ K L ∧ AutomorphyLifting.IsDefiniteUnitaryBaseField p n L ∧ Keeps K L R R'
def PolarizedGaloisHypotheses : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y L : Fld) [NumberField K]
  (μ : HodgeTateWeightFamily p) (R R' : Rep n (Ol p)) (π' : Cusp K (Fin n)), Hyp p n ι K Y μ R R' π' → K ≤ L →
  FiniteDimensional ℚ L → Keeps K L R R' → PolarisedHypothesesAwayFromEll L R R'
def BaseChangeToTowerField : Prop := AutomorphyLifting.E.At → PolarisedDeformation.K.Up → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y L : Fld)
  [NumberField K] [NumberField L] (μ : HodgeTateWeightFamily p) (R R' : Rep n (Ol p)) (π' : Cusp K (Fin n)),
  Hyp p n ι K Y μ R R' π' → FieldTower₃ K L → Fd L → Irr (Gal L) (gen R') →
  ∃ π'' : Cusp L (Fin n), DeRhamReciprocity.Aut L ι (AutomorphyLifting.E.hf n) μ R' π'' ∧ DeRhamReciprocity.IsSphericalOverP p π''
def LiftingConclusionOverTower : Prop := AutomorphyLifting.E.At → PolarisedDeformation.K.Up → PolarisedDeformation.K.Fl → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y L : Fld)
  [NumberField L] (μ : HodgeTateWeightFamily p) (R : Rep n (Ol p)) (wt : (L →+* ℂ) → Fin n → ℤ), 1 < n → Fd K →
  DeRhamReciprocity.IsAvoidField K Y → DeRhamReciprocity.Ext K L Y → FieldTower₃ K L → DworkFamily.IsRegularHodgeTate n μ → IsRep (Gal L) R →
  (∀ j : Qb →+* Ql p, (Finset.univ.val.map fun i : Fin n => -((wt (rsC L (ι.toRingHom.comp j)) i : ℂ) + AutomorphicRepresentationsGL.rhoB n i)) =
    (μ j).map fun a : ℤ => ((AutomorphyLifting.E.hf n : ℤ) : ℂ) / 2 - (a : ℂ)) →
  Concl False L ι wt R →
  ∃ (L' : Fld) (_ : NumberField L') (π : Cusp L' (Fin n)), DeRhamReciprocity.Ext K L' Y ∧
    DeRhamReciprocity.IsAttachedToUnitaryCuspForm True L' ι (AutomorphyLifting.E.hf n) μ R π ∧ DeRhamReciprocity.IsSphericalOverP p π
end T
end FramedDeformation.IsBracketStable
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
set_option linter.unusedVariables false

noncomputable section
namespace FramedDeformation.TowerRegularityDescent
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem le_of_fieldTower {K K' : Fld} (h : FieldTower₃ K K') : K ≤ K' := by
  induction h with
  | refl => exact le_rfl
  | tail _ s ih => exact ih.trans s.choose_spec.2.2.2.1

theorem isRep_loc {L : Fld} {P : Ideal Zb} {R : Rep m (Ol l)} (h : IsRep (Gal L) R) : IsRep (loc L P) R :=
  ⟨fun a ha b hb => h.1 a (Subgroup.mem_inf.1 ha).2 b (Subgroup.mem_inf.1 hb).2,
    h.2.mono fun x hx => (Subgroup.mem_inf.1 hx).2⟩

theorem regAt_desc {L L' : Fld} (fd : FiniteDimensional ℚ L) (tw : FieldTower₃ L L') {R' : Rep m (Ol l)}
    (hR : IsRep (Gal L) R') (h : RegAt L' R') : RegAt L R' := by
  intro P hP hl
  obtain ⟨M, d, g⟩ := h P hP hl
  exact ⟨M, PadicHodge.dR_descent_of_le (PadicHodge.local_admissibility_laws l) ⟨fd, hP, hl⟩ (le_of_fieldTower tw) (isRep_loc hR) d, g⟩

theorem localConditionAtPrime_mono {pol : Prop} {L : Fld} {a : G → Ql l} {r r' : G → BlockMatrix₃ m (Ql l)} {C : BlockLocalCondition l m}
    {tp tp' : Fld → ℕ} (h : LocalConditionAtPrime pol L a r r' C tp) (hle : ∀ L', FieldTower₃ L L' → Fd L' → tp L' ≤ tp' L') :
    LocalConditionAtPrime pol L a r r' C tp' := by
  intro c
  obtain ⟨N, fN, H⟩ := h c
  refine ⟨N, fN, fun L' tw fd => ?_⟩
  obtain ⟨E₁, f1, H2⟩ := H L' tw fd
  refine ⟨E₁, f1, ?_⟩
  intro E hE fE ι _ P a₀ r0 r0' Rp ρ y₀ y₁ h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨J, hJ, hT, rest⟩ := H2 E hE fE ι P a₀ r0 r0' Rp ρ y₀ y₁ h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨J, hJ, le_trans hT (Nat.add_le_add_left (hle L' tw fd) _), rest⟩

end FramedDeformation.TowerRegularityDescent
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
set_option linter.unusedVariables false

noncomputable section
namespace FramedDeformation.CyclotomicMembership
variable {l : ℕ} [Fact l.Prime]

theorem fix_root {g : G} (h : eps l g = 1) (n : ℕ) {z : Qb} (hz : z ^ l ^ n = 1) : g z = z := by
  have h1 : ((cyclotomicCharacter Qb l g.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) = 1 := by
    have h2 : ((((cyclotomicCharacter Qb l g.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l])) = 1 :=
      (algebraMap ℚ_[l] (Ql l)).injective (by rw [map_one]; exact h)
    exact Subtype.ext (h2.trans PadicInt.coe_one.symm)
  have e := cyclotomicCharacter.spec l g.toRingEquiv z hz
  rw [h1] at e
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, pow_one] at hz
    rw [hz]; exact map_one g
  · have : Fact (1 < l ^ n) := ⟨Nat.one_lt_pow hn.ne' (Fact.out : l.Prime).one_lt⟩
    rw [map_one, ZMod.val_one, pow_one] at e
    exact e

theorem mem_cyc {g : G} (h : eps l g = 1) (n : ℕ) : g ∈ Gal (cyc (l ^ n)) := by
  rw [Gal, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem z hz => exact fix_root h n hz
  | algebraMap q => exact g.commutes q
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]

theorem mem_cyclotomicTowerGroup {L : Fld} {h : G} (hL : h ∈ Gal L) (he : eps l h = 1) : h ∈ CyclotomicTowerGroup l L :=
  Subgroup.mem_inf.2 ⟨hL, Subgroup.mem_iInf.2 fun n => mem_cyc he n⟩

end FramedDeformation.CyclotomicMembership
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
set_option linter.unusedVariables false

noncomputable section
namespace FramedDeformation.InversePolarization
variable {l n : ℕ} [Fact l.Prime]

theorem inv_eq {s : Ql l} {T Ti W Wi V : Matrix (Fin n) (Fin n) (Ql l)} (hTiT : Ti * T = 1)
    (hWiW : Wi * W = 1) (hWWi : W * Wi = 1) (h : s • (T * W * V) = W) : s • (V * Wi * T) = Wi := by
  have e1 : s • (W * V) = Ti * W := by
    calc s • (W * V) = Ti * (s • (T * W * V)) := by
          rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hTiT, Matrix.one_mul]
      _ = Ti * W := by rw [h]
  calc s • (V * Wi * T) = Wi * (s • (W * V)) * Wi * T := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_assoc Wi W V, hWiW,
          Matrix.one_mul]
    _ = Wi * (Ti * W) * Wi * T := by rw [e1]
    _ = Wi * (Ti * (W * Wi) * T) := by simp only [Matrix.mul_assoc]
    _ = Wi := by rw [hWWi, Matrix.mul_one, hTiT, Matrix.mul_one]

theorem isSymmetricPerfectPairing_inv {K L : Fld} (hLK : Gal L ≤ Gal K) {c : G} {r : Rep n (Ol l)} {X : GL (Fin n) (Ol l)}
    (h : DeRhamReciprocity.IsSymmetricUnimodularPairing K (AutomorphyLifting.E.hf n) c r X) : IsSymmetricPerfectPairing L c r X⁻¹ := by
  obtain ⟨hs, hp⟩ := h
  refine ⟨?_, fun g hg => ?_⟩
  · calc (X⁻¹).valᵀ = (X⁻¹).val * X.val * (X⁻¹).valᵀ := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      _ = (X⁻¹).val * (X⁻¹ * X).valᵀ := by rw [Matrix.mul_assoc, Units.val_mul, Matrix.transpose_mul, hs]
      _ = (X⁻¹).val := by rw [inv_mul_cancel, Units.val_one, Matrix.transpose_one, Matrix.mul_one]
  · have e := hp g (hLK hg)
    simp only [AutomorphyLifting.E.hf, zpow_natCast] at e
    have mW : (X.val.map (algebraMap (Ol l) (Ql l))) * (X⁻¹).val.map (algebraMap (Ol l) (Ql l)) = 1 := by
      rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.map_one _ (map_zero _) (map_one _)]
    have mWi : (X⁻¹).val.map (algebraMap (Ol l) (Ql l)) * (X.val.map (algebraMap (Ol l) (Ql l))) = 1 := by
      rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.map_one _ (map_zero _) (map_one _)]
    have mT : ((gen r g)⁻¹).valᵀ * (gen r g).valᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one]
    exact inv_eq mT mWi mW e

theorem close_inv {X X' : GL (Fin n) (Ol l)}
    (h : X.val.map (residue (Ol l)) = X'.val.map (residue (Ol l))) (i j : Fin n) :
    ‖(((X⁻¹).val i j : Ol l) : Ql l) - (((X'⁻¹).val i j : Ol l) : Ql l)‖ < 1 := by
  have hm : Matrix.GeneralLinearGroup.map (residue (Ol l)) X = Matrix.GeneralLinearGroup.map (residue (Ol l)) X' :=
    Units.ext h
  have hi := congrArg (fun U => (U⁻¹ : GL (Fin n) (ResidueField (Ol l))).val i j) hm
  simp only [← map_inv] at hi
  have h0 : residue (Ol l) ((X⁻¹).val i j - (X'⁻¹).val i j) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hi
  simpa using (LocalLiftingRing.res_eq_zero.1 h0)

end FramedDeformation.InversePolarization
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
set_option linter.unusedVariables false

noncomputable section
namespace FramedDeformation.RepresentationMonotone
variable {l n : ℕ} [Fact l.Prime]

theorem rep_mono {K L : Fld} {R : Rep n (Ol l)} (h : IsRep (Gal K) R) (le : Gal L ≤ Gal K) : IsRep (Gal L) R :=
  ⟨fun a ha b hb => h.1 a (le ha) b (le hb), h.2.mono le⟩

end FramedDeformation.RepresentationMonotone

namespace FramedDeformation
open FramedDeformation.IsBracketStable

theorem polarizedGaloisHypotheses_holds : IsBracketStable.T.PolarizedGaloisHypotheses := by
  intro p n _ ι K Y L _ μ R R' π' H hKL fdL kp
  have hLK : Gal L ≤ Gal K := AutomorphicRepresentationsGL.gal_anti hKL
  obtain ⟨c, X, X', cc, ip, ip', hres⟩ := H.cg.2 trivial
  refine ⟨RepresentationMonotone.rep_mono H.rep hLK, RepresentationMonotone.rep_mono H.aut.att.1 hLK, ?_, fun g hg => H.cg.1 g (hLK hg),
    ⟨c, X⁻¹, X'⁻¹, cc, InversePolarization.isSymmetricPerfectPairing_inv hLK ip, InversePolarization.isSymmetricPerfectPairing_inv hLK ip', fun i j => by
      exact InversePolarization.close_inv hres i j⟩, ?_, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := H.unr
    exact ⟨B, fun P hP hO g hg => hB P hP hO g
      (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, hLK (Subgroup.mem_inf.1 hg).2⟩)⟩
  · rw [eq_top_iff, ← H.span.1]
    apply Submodule.span_mono
    rintro _ ⟨g, ⟨⟨hgK, he⟩, hsep⟩, rfl⟩
    obtain ⟨h, hL, heps, hR, hR'⟩ := kp g hgK
    refine ⟨h, ⟨CyclotomicMembership.mem_cyclotomicTowerGroup hL (heps.trans he), ?_⟩, ?_⟩
    · simp only [gen, hR']; exact hsep
    · simp only [gen, hR]
  · rw [eq_top_iff, ← H.span.2]
    apply Submodule.span_mono
    rintro _ ⟨g, ⟨⟨hgK, he⟩, hsep⟩, rfl⟩
    obtain ⟨h, hL, heps, hR, hR'⟩ := kp g hgK
    refine ⟨h, ⟨CyclotomicMembership.mem_cyclotomicTowerGroup hL (heps.trans he), ?_⟩, ?_⟩
    · simp only [gen, hR']; exact hsep
    · simp only [gen, hR']
  · intro P hP hl
    obtain ⟨hM, hG⟩ := H.off P hP hl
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

end FramedDeformation

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.BaseChangeUpTower

theorem fieldTower_le {K K' : Fld} (h : FieldTower₃ K K') : K ≤ K' := by
  induction h with
  | refl => exact le_rfl
  | tail _ s ih => obtain ⟨d, s⟩ := s; exact ih.trans s.2.2.2.1

theorem brBase : FramedDeformation.IsBracketStable.T.BaseChangeToTowerField := by
  intro hAt hUp p n _ ι K Y L _ _ μ R R' π' H twr fdL irr
  have hA := H.aut
  have hU : π'.Unitary := hA.conjSelfDual₂.1
  have hn : 0 < n := by have := H.one; omega
  obtain ⟨hbc, -, -, -, -, -, hex⟩ := (hAt p n K ι π' (AutomorphyLifting.E.hf n) R').2 hn hU hA.att
  obtain ⟨π'', hU'', bc⟩ := hex L twr irr
  obtain ⟨-, hcsd, hinf, -, -, -, hP⟩ := hUp n K L π' π'' H.fd twr hU hU'' bc
  refine ⟨π'', ⟨hcsd hA.conjSelfDual₂, (hbc L π'' (fieldTower_le twr)).1 bc, hA.reg, fun j => ?_⟩, fun P hP1 hP2 => ?_⟩
  · rw [hinf]; exact hA.inf j
  · exact (hP P).2.1 (H.sph P hP1 hP2)

end FramedDeformation.BaseChangeUpTower
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.TowerConclusionProof

theorem chain_of_tower₃ {K L : Fld} (h : FieldTower₃ K L) : DeRhamReciprocity.Chain K L := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ s ih => obtain ⟨d, s⟩ := s; exact ih.tail ⟨s.2.2.2.1, PolarisedDeformation.ke.gal_norm_step s⟩

theorem galOver_sup {K L Y : Fld} (av : DeRhamReciprocity.IsAvoidField K Y) (fdL : Fd L) (hKL : K ≤ L) :
    GalOver (kp L) (Y ⊔ L) :=
  ⟨fdL.1.le.trans le_sup_right, fun g hg h hh => mem_Gal_sup.2
    ⟨av.gal.2 g (Gal_anti (DworkFamily.BrauerDescentCMFields.maximalRealSubfield_mono₂ hKL) hg) h (mem_Gal_sup.1 hh).1,
      PolarisedDeformation.ke.gal_conj_mem_of_maximalReal fdL.1 g hg h (mem_Gal_sup.1 hh).2⟩⟩

theorem disj_up {K L L' Y : Fld} (fdL : Fd L) (fdL' : Fd L') (hLL' : L ≤ L') (d : LinearlyDisjointFromGalois K L Y)
    (d' : LinearlyDisjointFromGalois (kp L) (kp L') (Y ⊔ L)) : LinearlyDisjointFromGalois K L' Y := by
  intro g hg
  obtain ⟨h, hh, e⟩ := d g hg
  obtain ⟨h', hh', e'⟩ := d' h (Gal_anti fdL.1.le hh)
  have e1 := mem_Gal_sup.1 e'
  have hL : h' ∈ Gal L := by
    have := mul_mem hh (inv_mem e1.2)
    simpa using this
  refine ⟨h', DworkFamily.BrauerDescentCMFields.cm_key fdL fdL' hLL' (Subgroup.mem_inf.2 ⟨hh', hL⟩), ?_⟩
  have := mul_mem e1.1 e
  simpa [mul_assoc] using this

theorem brEnd : FramedDeformation.IsBracketStable.T.LiftingConclusionOverTower := by
  intro hAt hUp _ p n _ ι K Y L _ μ R wt hn _ av ext twr reg _ hwt concl
  obtain ⟨π, conjSelfDual₂, hW, att, hY⟩ := concl
  have fdL : Fd L := ext.fd
  have hKL : K ≤ L := DworkFamily.BrauerDescentCMFields.le_of_tower₁₃ twr
  have : FiniteDimensional ℚ Y := av.fin
  have : FiniteDimensional ℚ L := fdL.1.fd
  obtain ⟨L', _, π₁, secondTower, disj', csd₁, bc, lvl⟩ := hY (Y ⊔ L) inferInstance (galOver_sup av fdL hKL)
  obtain ⟨fdL', -, hinf, -⟩ := hUp n L L' π π₁ fdL secondTower conjSelfDual₂.1 csd₁.1 bc
  have hLL' : L ≤ L' := DworkFamily.BrauerDescentCMFields.le_of_tower₁₃ secondTower
  have hn0 : 0 < n := by omega
  have att₁ := (((hAt p n L ι π (AutomorphyLifting.E.hf n) R).2 hn0 conjSelfDual₂.1 att).1 L' π₁ hLL').1 bc
  refine ⟨L', inferInstance, π₁, ⟨fdL', ext.chain.trans (chain_of_tower₃ secondTower),
    disj_up fdL fdL' hLL' ext.disj disj'⟩, ⟨csd₁.1, fun _ => csd₁, att₁, reg, fun j => ?_⟩, fun P h1 h2 => ?_⟩
  · rw [hinf, (hW _).2]; exact hwt j
  · have := lvl P h1 h2
    rw [FramedDeformation.Lvl, if_neg not_false] at this
    exact this

end FramedDeformation.TowerConclusionProof
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.AllowedTowerProof

theorem brTower : FramedDeformation.IsBracketStable.T.AllowedTowerExists := by
  intro hF hFl p n _ ι K Y _ μ R R' π' H
  have reps : ∀ b : Bool, IsRep (Gal K) (bif b then R else R') := by
    intro b; cases b
    · exact H.aut.att.1
    · exact H.rep
  obtain ⟨Y₀, av₀, hY, keep⟩ := hF p K Bool (fun _ => n) (fun b => bif b then R else R') Y H.fd reps H.av.fin
  obtain ⟨L, twr, -, dj, bf, -⟩ := (AutomorphyLifting.T.bfF hFl p n K Fact.out).2.2 Y₀ H.fd av₀.fin av₀.gal
  have fL : FiniteDimensional ℚ L := bf.fd.1.fd
  have nf : NumberField L := ⟨⟩
  have hKL : K ≤ L := DworkFamily.BrauerDescentCMFields.le_of_tower₁₃ twr
  refine ⟨L, nf, ⟨bf.fd, FramedDeformation.TowerConclusionProof.chain_of_tower₃ twr, fun g hg => ?_⟩, twr, bf, fun g hg => ?_⟩
  · obtain ⟨h, hh, e⟩ := dj g hg
    exact ⟨h, hh, Gal_anti hY e⟩
  · obtain ⟨h, hh, he, -, hρ⟩ := keep L hKL fL dj g hg
    exact ⟨h, hh, he, by simpa using hρ true, by simpa using hρ false⟩

end FramedDeformation.AllowedTowerProof
end
end
section

namespace FramedDeformation.IsBracketStable

theorem brTower_holds : FramedDeformation.IsBracketStable.T.AllowedTowerExists := FramedDeformation.AllowedTowerProof.brTower

theorem brBase_holds : FramedDeformation.IsBracketStable.T.BaseChangeToTowerField := FramedDeformation.BaseChangeUpTower.brBase

theorem brEnd_holds : FramedDeformation.IsBracketStable.T.LiftingConclusionOverTower := FramedDeformation.TowerConclusionProof.brEnd

end FramedDeformation.IsBracketStable

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace CrystallineJoinStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

def JoinedByFamily (C : LocalRepCondition l m) (c : ℕ) {ι : Type} (k : ι → Fld) (Q : ι → Ideal Zb) (x y : ι → Rep m (Ol l)) : Prop :=
  ∃ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ ∧ ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E →
    ∃ (B : CompleteNoetherianLocalAlgebra E) (b b' : OPt B) (s : ι → Rep m B.R), IsDomain B.R ∧ ∀ i,
      IsHom (loc (k i) (Q i)) (s i) ∧ Cont (loc (k i) (Q i)) (maximalIdeal B.R) (s i) ∧
      (∀ g ∈ loc (k i) (Q i), ∀ a a', ((s i g).val - 1) a a' ∈ Ideal.span {(l : B.R) ^ c}) ∧
      IsPt (loc (k i) (Q i)) (s i) (b.pt : B.R →+* Ql l) (x i) ∧
      IsPt (loc (k i) (Q i)) (s i) (b'.pt : B.R →+* Ql l) (y i) ∧
      ∀ (z : Pt B) σ, IsPt (loc (k i) (Q i)) (s i) (z : B.R →+* Ql l) σ → C (k i) (Q i) σ
def IsGoodWeightRangePoint (lo hi : ℤ) (c : ℕ) (k : Fld) (Q : Ideal Zb) (σ : Rep m (Ol l)) : Prop :=
  LocalLiftingRing.At l k Q ∧ IsRep (loc k Q) σ ∧ crystallineBoxCondition l m lo hi k Q σ ∧
    ∀ g ∈ loc k Q, ∀ a a', ((σ g).val - 1) a a' ∈ Ideal.span {(l : Ol l) ^ (c + 1)}
def Gd (lo hi : ℤ) (c : ℕ) {ι : Type} (k : ι → Fld) (Q : ι → Ideal Zb) (x : ι → Rep m (Ol l)) : Prop :=
  ∀ i, IsGoodWeightRangePoint lo hi c (k i) (Q i) (x i)
def JoinedBySingleFamily (lo hi : ℤ) (c : ℕ) (k : Fld) (Q : Ideal Zb) (σ τ : Rep m (Ol l)) : Prop :=
  JoinedByFamily (crystallineBoxCondition l m lo hi) c (fun _ : Unit => k) (fun _ => Q) (fun _ => σ) (fun _ => τ)
def GoodPointStep (lo hi : ℤ) (c : ℕ) (k : Fld) (Q : Ideal Zb) (σ τ : Rep m (Ol l)) : Prop :=
  IsGoodWeightRangePoint lo hi c k Q σ ∧ IsGoodWeightRangePoint lo hi c k Q τ ∧ JoinedBySingleFamily lo hi c k Q σ τ
def GoodTupleStep (lo hi : ℤ) (c : ℕ) {ι : Type} (k : ι → Fld) (Q : ι → Ideal Zb) (x y : ι → Rep m (Ol l)) : Prop :=
  Gd lo hi c k Q x ∧ Gd lo hi c k Q y ∧ JoinedByFamily (crystallineBoxCondition l m lo hi) c k Q x y

def Glue : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) (c : ℕ) (ι : Type) [Fintype ι]
  (k : ι → Fld) (Q : ι → Ideal Zb) (x y z : ι → Rep m (Ol l)), lo ≤ hi → Gd lo hi c k Q y →
  JoinedByFamily (crystallineBoxCondition l m lo hi) c k Q x y → JoinedByFamily (crystallineBoxCondition l m lo hi) c k Q y z → JoinedByFamily (crystallineBoxCondition l m lo hi) c k Q x z
def Refl : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) (c : ℕ) (ι : Type) [Fintype ι]
  (k : ι → Fld) (Q : ι → Ideal Zb) (x : ι → Rep m (Ol l)), lo ≤ hi → Gd lo hi c k Q x →
  JoinedByFamily (crystallineBoxCondition l m lo hi) c k Q x x
def SingleIndexFamilyExtension : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) (c : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
  (k : ι → Fld) (Q : ι → Ideal Zb) (x : ι → Rep m (Ol l)) (i₀ : ι) (σ : Rep m (Ol l)), lo ≤ hi →
  Gd lo hi c k Q x → IsGoodWeightRangePoint lo hi c (k i₀) (Q i₀) σ → JoinedBySingleFamily lo hi c (k i₀) (Q i₀) (x i₀) σ →
  JoinedByFamily (crystallineBoxCondition l m lo hi) c k Q x (Function.update x i₀ σ)
def ChainAt : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) (W : Type) [Fintype W] (k₀ : Fld)
  (P : W → Ideal Zb) (r' r : W → Rep m (Ol l)), lo ≤ hi →
  (∀ w, IsRep (loc k₀ (P w)) (r w) ∧ AutomorphyLifting.X.IsCrystallineWeightsIn m lo hi k₀ (P w) (r' w) ∧ LocalLiftingRing.At l k₀ (P w) ∧
    IsRep (loc k₀ (P w)) (r' w) ∧ RelAt (P w) (r w) (r' w)) →
  ∀ c : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ (w : W) (k : Fld), FiniteDimensional ℚ k →
    loc k (P w) ≤ Gal N → Relation.ReflTransGen (GoodPointStep lo hi c k (P w)) (r' w) (r w) ∧
      IsGoodWeightRangePoint lo hi c k (P w) (r' w) ∧ IsGoodWeightRangePoint lo hi c k (P w) (r w)

end CrystallineJoinStatements
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace CrystallineFamilyAssembly
open CrystallineJoinStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem joined_of_reflTransGen_goodTupleStep {lo hi : ℤ} (hlh : lo ≤ hi) {c : ℕ} {ι : Type} [Fintype ι] {k : ι → Fld}
    {Q : ι → Ideal Zb} (hG : Glue) (hR : Refl) {x y : ι → Rep m (Ol l)}
    (h : Relation.ReflTransGen (GoodTupleStep lo hi c k Q) x y) (hx : Gd lo hi c k Q x) :
    JoinedByFamily (crystallineBoxCondition l m lo hi) c k Q x y := by
  induction h with
  | refl => exact hR l m lo hi c ι k Q x hlh hx
  | tail _ hbc ih => exact hG l m lo hi c ι k Q _ _ _ hlh hbc.1 ih hbc.2.2

theorem goodTuple_update {lo hi : ℤ} {c : ℕ} {ι : Type} [DecidableEq ι] {k : ι → Fld} {Q : ι → Ideal Zb}
    {z : ι → Rep m (Ol l)} (hz : Gd lo hi c k Q z) {i₀ : ι} {a : Rep m (Ol l)}
    (ha : IsGoodWeightRangePoint lo hi c (k i₀) (Q i₀) a) : Gd lo hi c k Q (Function.update z i₀ a) := by
  intro i
  by_cases h : i = i₀
  · subst h; simpa using ha
  · simpa [Function.update_of_ne h] using hz i

theorem update_reflTransGen {lo hi : ℤ} (hlh : lo ≤ hi) {c : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : ι → Fld} {Q : ι → Ideal Zb} (hT : SingleIndexFamilyExtension) {z : ι → Rep m (Ol l)} (hz : Gd lo hi c k Q z)
    {i₀ : ι} {a b : Rep m (Ol l)} (h : Relation.ReflTransGen (GoodPointStep lo hi c (k i₀) (Q i₀)) a b) :
    Relation.ReflTransGen (GoodTupleStep lo hi c k Q) (Function.update z i₀ a) (Function.update z i₀ b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b' c' _ hbc ih =>
    refine ih.tail ⟨goodTuple_update hz hbc.1, goodTuple_update hz hbc.2.1, ?_⟩
    have := hT l m lo hi c ι k Q (Function.update z i₀ b') i₀ c' hlh (goodTuple_update hz hbc.1) hbc.2.1
      (by simpa using hbc.2.2)
    simpa using this

theorem reflTransGen_goodTupleStep_of_forall {lo hi : ℤ} (hlh : lo ≤ hi) {c : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : ι → Fld} {Q : ι → Ideal Zb} (hT : SingleIndexFamilyExtension) {x y : ι → Rep m (Ol l)} (hx : Gd lo hi c k Q x)
    (hy : Gd lo hi c k Q y) (hch : ∀ i, Relation.ReflTransGen (GoodPointStep lo hi c (k i) (Q i)) (x i) (y i)) :
    Relation.ReflTransGen (GoodTupleStep lo hi c k Q) x y := by
  have key : ∀ S : Finset ι, Relation.ReflTransGen (GoodTupleStep lo hi c k Q) x
      (fun i => if i ∈ S then y i else x i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using (Relation.ReflTransGen.refl : Relation.ReflTransGen (GoodTupleStep lo hi c k Q) x x)
    | @insert i S hiS ih =>
      have hgd : CrystallineJoinStatements.Gd lo hi c k Q (fun j => if j ∈ S then y j else x j) := fun j => by
        by_cases hj : j ∈ S <;> simp [hj, hx j, hy j]
      have h1 := update_reflTransGen hlh hT hgd (hch i)
      have e1 : Function.update (fun j => if j ∈ S then y j else x j) i (x i) =
          fun j => if j ∈ S then y j else x j := by
        funext j; by_cases hj : j = i
        · subst hj; simp [hiS]
        · simp [Function.update_of_ne hj]
      have e2 : Function.update (fun j => if j ∈ S then y j else x j) i (y i) =
          fun j => if j ∈ insert i S then y j else x j := by
        funext j; by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj, hj]
      rw [e1, e2] at h1
      exact ih.trans h1
  simpa using key Finset.univ

theorem famCr_of (hG : Glue) (hR : Refl) (hT : SingleIndexFamilyExtension) (hC : ChainAt) : T.CrystallineFamilies := by
  intro l _ m lo hi W _ k₀ P r' r hlh hw c
  obtain ⟨N, hN, hch⟩ := hC l m lo hi W k₀ P r' r hlh hw c
  refine ⟨N, hN, fun ι _ v k hk => ?_⟩
  classical
  have hx : Gd lo hi c k (fun i => P (v i)) (fun i => r' (v i)) := fun i =>
    (hch (v i) (k i) (hk i).1 (hk i).2).2.1
  have hy : Gd lo hi c k (fun i => P (v i)) (fun i => r (v i)) := fun i =>
    (hch (v i) (k i) (hk i).1 (hk i).2).2.2
  exact joined_of_reflTransGen_goodTupleStep hlh hG hR (reflTransGen_goodTupleStep_of_forall hlh hT hx hy fun i => (hch (v i) (k i) (hk i).1 (hk i).2).1) hx

end CrystallineFamilyAssembly
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace JoinReflexivity
open CrystallineJoinStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem mem_span_prime_pow_of_mem_span_succ {E : Cf l} {c : ℕ} {e : OE E} (h : coefficientRingInclusion₂ E e ∈ Ideal.span {(l : Ol l) ^ (c + 1)}) :
    e ∈ Ideal.span {(l : OE E) ^ c} := by
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h
  have hl : (l : Ql l) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have he : (e : Ql l) = (t : Ql l) * (l : Ql l) ^ (c + 1) := by
    have h2 := congrArg (fun x : Ol l => (x : Ql l)) ht
    rw [show ((coefficientRingInclusion₂ E e : Ol l) : Ql l) = (e : Ql l) from rfl] at h2
    push_cast at h2
    exact h2.symm
  have heq : (l : Ql l) * t = (e : Ql l) / (l : Ql l) ^ c := by
    rw [he]; field_simp; ring
  have hmE : (l : Ql l) * t ∈ E.toSubring := by
    rw [heq]
    have h1 : (e : Ql l) ∈ E := (Subring.mem_inf.1 e.2).1
    have h3 : (e : Ql l) / (l : Ql l) ^ c ∈ E := div_mem h1 (pow_mem (natCast_mem E l) c)
    exact h3
  have hmO : (l : Ql l) * t ∈ (Ol l).toSubring := by
    have := ((l : Ol l) * t).2
    simpa using this
  refine Ideal.mem_span_singleton'.2 ⟨⟨(l : Ql l) * t, Subring.mem_inf.2 ⟨hmE, hmO⟩⟩, Subtype.ext ?_⟩
  push_cast
  rw [heq]; field_simp

theorem exists_finite_coeffField_of_goodPoint {k : Fld} {Q : Ideal Zb} {lo hi : ℤ} {c : ℕ} {σ : Rep m (Ol l)}
    (hσ : IsGoodWeightRangePoint lo hi c k Q σ) :
    ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ ∀ g ∈ loc k Q, ∀ i j, (gen σ g).val i j ∈ E₀ :=
  LocalLiftingRing.A.alg.defFld l m (loc k Q) σ (LocalLiftingRing.goodLoc l k Q (Fact.out) hσ.1.1 hσ.1.2.1) hσ.2.1

theorem const {lo hi : ℤ} (hL : T.BoxLaw) (hlh : lo ≤ hi) {c : ℕ} {k : Fld} {Q : Ideal Zb}
    {σ : Rep m (Ol l)} (hσ : IsGoodWeightRangePoint lo hi c k Q σ) {E : Cf l} (fd : FiniteDimensional ℚ_[l] E)
    (hE : ∀ g ∈ loc k Q, ∀ i j, (gen σ g).val i j ∈ E) (B : CompleteNoetherianLocalAlgebra E) :
    ∃ s : Rep m B.R, IsHom (loc k Q) s ∧ Cont (loc k Q) (maximalIdeal B.R) s ∧
      (∀ g ∈ loc k Q, ∀ a a', ((s g).val - 1) a a' ∈ Ideal.span {(l : B.R) ^ c}) ∧
      (∀ z : B.R →ₐ[OE E] Ql l, IsPt (loc k Q) s (z : B.R →+* Ql l) σ) ∧
      ∀ (z : B.R →ₐ[OE E] Ql l) τ, IsPt (loc k Q) s (z : B.R →+* Ql l) τ → crystallineBoxCondition l m lo hi k Q τ := by
  obtain ⟨σE, p, h, cE⟩ := LocalLiftingRing.A.alg.lift_self fd hσ.2.1 hE
  let f : OE E →+* B.R := algebraMap (OE E) B.R
  have hpt : ∀ z : B.R →ₐ[OE E] Ql l, IsPt (loc k Q) (push f σE) (z : B.R →+* Ql l) σ := by
    intro z g hg
    ext a a'
    have e1 := congrArg (fun M : GL (Fin m) (Ol l) => ((M.val a a' : Ol l) : Ql l)) (p g hg)
    change z (f ((σE g).val a a')) = _
    rw [AlgHom.commutes]
    exact e1
  refine ⟨push f σE, LocalLiftingRing.IsHom.isHom_push₂ f h, LocalLiftingRing.Cont.push f (fun a ha => B.lam a
    ((LocalLiftingRing.A.alg.self_mem fd a).1 ha)) cE, fun g hg a a' => ?_, hpt, fun z τ hτ => ?_⟩
  · have e2 : ((push f σE g).val - 1) a a' = f (((σE g).val - 1) a a') := by
      simp only [Matrix.sub_apply, Matrix.one_apply, push_val_apply, map_sub]
      split_ifs <;> simp
    rw [e2]
    have e1' : coefficientRingInclusion₂ E ((σE g).val a a') = (σ g).val a a' := by
      rw [← push_val_apply]; exact congrArg (fun M : GL (Fin m) (Ol l) => M.val a a') (p g hg)
    have e3 : coefficientRingInclusion₂ E (((σE g).val - 1) a a') = ((σ g).val - 1) a a' := by
      rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, e1']
      congr 1
      rw [Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    have h4 := Ideal.mem_map_of_mem f (mem_span_prime_pow_of_mem_span_succ (c := c) (e3 ▸ hσ.2.2.2 g hg a a'))
    rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast] at h4
    exact h4
  · refine (hL l m lo hi hlh).1 k Q σ τ ⟨1, fun g hg => ?_⟩ hσ.2.2.1
    rw [← hτ g hg, hpt z g hg]; simp

theorem refl_holds (hL : T.BoxLaw) : Refl := by
  intro l _ m lo hi c ι _ k Q x hlh hx
  choose E₀ fd₀ hE₀ using fun i => exists_finite_coeffField_of_goodPoint (hx i)
  haveI : ∀ i, FiniteDimensional ℚ_[l] (E₀ i) := fd₀
  refine ⟨⨆ i, E₀ i, IntermediateField.finiteDimensional_iSup_of_finite, fun E hE fd => ?_⟩
  have hsub : ∀ i, E₀ i ≤ E := fun i => (le_iSup E₀ i).trans hE
  choose s hs using fun i => const hL hlh (hx i) fd (fun g hg a a' => hsub i (hE₀ i g hg a a'))
    (LocalLiftingRing.A.alg.self E fd)
  refine ⟨LocalLiftingRing.A.alg.self E fd, AlgHom.id _ _, AlgHom.id _ _, s, ?_, fun i => ?_⟩
  · show IsDomain (OE E); infer_instance
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hs i
    exact ⟨h1, h2, h3, h4 _, h4 _, fun z τ hz => h5 z τ hz⟩

end JoinReflexivity
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace TupleJoinProof
open CrystallineJoinStatements JoinReflexivity
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem tup_of_boxLaw (hL : T.BoxLaw) : SingleIndexFamilyExtension := by
  intro l _ m lo hi c ι _ _ k Q x i₀ σ hlh hx hσ hJ
  choose E₀ fd₀ hE₀ using fun i => exists_finite_coeffField_of_goodPoint (hx i)
  have : ∀ i, FiniteDimensional ℚ_[l] (E₀ i) := fd₀
  obtain ⟨E₁, fd₁, hJ⟩ := hJ
  have fdS : FiniteDimensional ℚ_[l] ((⨆ i, E₀ i : Cf l)) := IntermediateField.finiteDimensional_iSup_of_finite
  refine ⟨E₁ ⊔ (⨆ i, E₀ i : Cf l), IntermediateField.finiteDimensional_sup _ _, fun E hE fd => ?_⟩
  have hsub : ∀ i, E₀ i ≤ E := fun i => ((le_iSup E₀ i).trans le_sup_right).trans hE
  obtain ⟨B, b, b', s₀, hdom, hs₀⟩ := hJ E (le_sup_left.trans hE) fd
  choose t ht using fun i => const hL hlh (hx i) fd (fun g hg a a' => hsub i (hE₀ i g hg a a')) B
  refine ⟨B, b, b', Function.update t i₀ (s₀ ()), hdom, fun i => ?_⟩
  by_cases hi : i = i₀
  · subst hi
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs₀ ()
    simp only [Function.update_self]
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := ht i
    simp only [Function.update_of_ne hi]
    exact ⟨h1, h2, h3, h4 _, h4 _, fun z τ hz => h5 z τ hz⟩

end TupleJoinProof
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace ChainStepStatements
open CrystallineJoinStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

def Inv (lo hi : ℤ) (ρ : PadicHodge.LRep l m) : Prop :=
  ∃ H : Subgroup (PadicHodge.Γ l), IsOpen (H : Set (PadicHodge.Γ l)) ∧ PerfectRingCohomology.IsCrystallineWithWeights H ρ (Set.Icc lo hi) ∧ PadicHodge.IsIntegralRepOn H ρ
def LocalRepChainStep (lo hi : ℤ) (a b : PadicHodge.LRep l m) : Prop :=
  (PadicHodge.ConjStep a b ∨ PadicHodge.FamStep a b) ∧ Inv lo hi a ∧ Inv lo hi b
def Deep (lo hi : ℤ) (c : ℕ) (j : Qb →+* Ql l) (P : Ideal Zb) (ρ : PadicHodge.LRep l m) (σ : Rep m (Ol l)) : Prop :=
  ∃ U : Subgroup (PadicHodge.Γ l), IsOpen (U : Set (PadicHodge.Γ l)) ∧ ∀ k : Fld, FiniteDimensional ℚ k →
    PadicHodge.localGaloisComap j k P ≤ U → IsGoodWeightRangePoint lo hi c k P σ ∧ ∀ g ∈ PadicHodge.localGaloisComap j k P, PadicHodge.localPullbackRep j σ g = ρ g
def JoinedOverDeepFields (lo hi : ℤ) (c : ℕ) (j : Qb →+* Ql l) (P : Ideal Zb) (σ τ : Rep m (Ol l)) : Prop :=
  ∃ U : Subgroup (PadicHodge.Γ l), IsOpen (U : Set (PadicHodge.Γ l)) ∧ ∀ k : Fld, FiniteDimensional ℚ k →
    PadicHodge.localGaloisComap j k P ≤ U → JoinedBySingleFamily lo hi c k P σ τ

def RelLoc : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) (a b : PadicHodge.LRep l m),
  PadicHodge.Rel a b → Inv lo hi a → Relation.ReflTransGen (LocalRepChainStep lo hi) a b
def BoxInv : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) (k₀ : Fld) (P : Ideal Zb)
  (j : Qb →+* Ql l) (σ : Rep m (Ol l)), LocalLiftingRing.At l k₀ P → PadicHodge.Ind j P → IsRep (loc k₀ P) σ →
  AutomorphyLifting.X.IsCrystallineWeightsIn m lo hi k₀ P σ → Inv lo hi (PadicHodge.localPullbackRep j σ)
def Ends : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) (c : ℕ) (k₀ : Fld) (P : Ideal Zb)
  (j : Qb →+* Ql l) (σ : Rep m (Ol l)), LocalLiftingRing.At l k₀ P → PadicHodge.Ind j P → IsRep (loc k₀ P) σ →
  Inv lo hi (PadicHodge.localPullbackRep j σ) → Deep lo hi c j P (PadicHodge.localPullbackRep j σ) σ
def Lift : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) (c : ℕ) (P : Ideal Zb)
  (j : Qb →+* Ql l) (ρ : PadicHodge.LRep l m), P.IsMaximal → (l : Zb) ∈ P → PadicHodge.Ind j P → Inv lo hi ρ →
  ∃ σ : Rep m (Ol l), Deep lo hi c j P ρ σ
def StepEq : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) (c : ℕ) (P : Ideal Zb)
  (j : Qb →+* Ql l) (a : PadicHodge.LRep l m) (σ τ : Rep m (Ol l)), lo ≤ hi → P.IsMaximal → (l : Zb) ∈ P →
  PadicHodge.Ind j P → Inv lo hi a → Deep lo hi c j P a σ → Deep lo hi c j P a τ → JoinedOverDeepFields lo hi c j P σ τ
def ConjugationStepJoined : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) (c : ℕ) (P : Ideal Zb)
  (j : Qb →+* Ql l) (a b : PadicHodge.LRep l m) (σ τ : Rep m (Ol l)), lo ≤ hi → P.IsMaximal → (l : Zb) ∈ P →
  PadicHodge.Ind j P → PadicHodge.ConjStep a b → Inv lo hi a → Inv lo hi b → Deep lo hi c j P a σ →
  Deep lo hi c j P b τ → JoinedOverDeepFields lo hi c j P σ τ
def FamilyStepJoined : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) (c : ℕ) (P : Ideal Zb)
  (j : Qb →+* Ql l) (a b : PadicHodge.LRep l m) (σ τ : Rep m (Ol l)), lo ≤ hi → P.IsMaximal → (l : Zb) ∈ P →
  PadicHodge.Ind j P → PadicHodge.FamStep a b → Inv lo hi a → Inv lo hi b → Deep lo hi c j P a σ →
  Deep lo hi c j P b τ → JoinedOverDeepFields lo hi c j P σ τ

end ChainStepStatements
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace ChainAtPlaceAssembly
open CrystallineJoinStatements ChainStepStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem loc_le {j : Qb →+* Ql l} {P : Ideal Zb} {k k' : Fld} (h : loc k P ≤ Gal k') :
    PadicHodge.localGaloisComap j k P ≤ PadicHodge.localGaloisComap j k' P := fun _ hγ => ⟨hγ.1, h hγ⟩

theorem fld_of {j : Qb →+* Ql l} {P : Ideal Zb} {k₀ : Fld} (hj : PadicHodge.Ind j P)
    (hk : FiniteDimensional ℚ k₀) {U : Subgroup (PadicHodge.Γ l)} (hU : IsOpen (U : Set (PadicHodge.Γ l))) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ k : Fld, loc k P ≤ Gal N → PadicHodge.localGaloisComap j k P ≤ U := by
  obtain ⟨k', -, hk', hle⟩ := ((PadicHodge.trans l).op P j k₀ hj hk).2.2 U hU
  exact ⟨k', hk', fun k h => (loc_le h).trans hle⟩

theorem op3 {U V W : Subgroup (PadicHodge.Γ l)} (hU : IsOpen (U : Set (PadicHodge.Γ l))) (hV : IsOpen (V : Set (PadicHodge.Γ l)))
    (hW : IsOpen (W : Set (PadicHodge.Γ l))) : IsOpen ((U ⊓ V ⊓ W : Subgroup (PadicHodge.Γ l)) : Set (PadicHodge.Γ l)) := by
  rw [Subgroup.coe_inf, Subgroup.coe_inf]
  exact (hU.inter hV).inter hW

theorem chain {lo hi : ℤ} (hlh : lo ≤ hi) {c : ℕ} {P : Ideal Zb} {j : Qb →+* Ql l}
    (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) (hj : PadicHodge.Ind j P) (hLi : Lift) (hEq : StepEq)
    (hC : ConjugationStepJoined) (hF : FamilyStepJoined) {a : PadicHodge.LRep l m} {σ₀ : Rep m (Ol l)} (ha : Inv lo hi a)
    (h₀ : Deep lo hi c j P a σ₀) {b : PadicHodge.LRep l m} (h : Relation.ReflTransGen (LocalRepChainStep lo hi) a b) :
    Inv lo hi b ∧ ∀ τ, Deep lo hi c j P b τ → ∃ U : Subgroup (PadicHodge.Γ l), IsOpen (U : Set (PadicHodge.Γ l)) ∧
      ∀ k : Fld, FiniteDimensional ℚ k → PadicHodge.localGaloisComap j k P ≤ U →
        Relation.ReflTransGen (GoodPointStep lo hi c k P) σ₀ τ := by
  induction h with
  | refl =>
    refine ⟨ha, fun τ hτ => ?_⟩
    obtain ⟨U3, o3, h3⟩ := hEq l m lo hi c P j a σ₀ τ hlh hP hl hj ha h₀ hτ
    obtain ⟨U1, o1, h1⟩ := h₀
    obtain ⟨U2, o2, h2⟩ := hτ
    exact ⟨U1 ⊓ U2 ⊓ U3, op3 o1 o2 o3, fun k hk hU => Relation.ReflTransGen.single
      ⟨(h1 k hk (hU.trans (inf_le_left.trans inf_le_left))).1,
        (h2 k hk (hU.trans (inf_le_left.trans inf_le_right))).1, h3 k hk (hU.trans inf_le_right)⟩⟩
  | @tail b b' _ hs ih =>
    refine ⟨hs.2.2, fun τ hτ => ?_⟩
    obtain ⟨σ, hσ⟩ := hLi l m lo hi c P j b hP hl hj ih.1
    obtain ⟨U1, o1, h1⟩ := ih.2 σ hσ
    have hJ : JoinedOverDeepFields lo hi c j P σ τ := by
      rcases hs.1 with hc | hf
      · exact hC l m lo hi c P j b b' σ τ hlh hP hl hj hc hs.2.1 hs.2.2 hσ hτ
      · exact hF l m lo hi c P j b b' σ τ hlh hP hl hj hf hs.2.1 hs.2.2 hσ hτ
    obtain ⟨U2, o2, h2⟩ := hJ
    obtain ⟨U3, o3, h3⟩ := hσ
    obtain ⟨U4, o4, h4⟩ := hτ
    have o34 : IsOpen ((U3 ⊓ U4 : Subgroup (PadicHodge.Γ l)) : Set (PadicHodge.Γ l)) := by
      rw [Subgroup.coe_inf]; exact o3.inter o4
    exact ⟨U1 ⊓ U2 ⊓ (U3 ⊓ U4), op3 o1 o2 o34, fun k hk hU =>
      (h1 k hk (hU.trans (inf_le_left.trans inf_le_left))).tail
        ⟨(h3 k hk (hU.trans (inf_le_right.trans inf_le_left))).1,
          (h4 k hk (hU.trans (inf_le_right.trans inf_le_right))).1,
          h2 k hk (hU.trans (inf_le_left.trans inf_le_right))⟩⟩

theorem one (hBI : BoxInv) (hEn : Ends) (hRL : RelLoc) (hLi : Lift) (hEq : StepEq) (hC : ConjugationStepJoined)
    (hF : FamilyStepJoined) {lo hi : ℤ} (hlh : lo ≤ hi) {k₀ : Fld} {P : Ideal Zb} {r' r : Rep m (Ol l)}
    (hr : IsRep (loc k₀ P) r) (hb : AutomorphyLifting.X.IsCrystallineWeightsIn m lo hi k₀ P r') (hA : LocalLiftingRing.At l k₀ P)
    (hr' : IsRep (loc k₀ P) r') (hR : RelAt P r r') (c : ℕ) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ k : Fld, FiniteDimensional ℚ k → loc k P ≤ Gal N →
      Relation.ReflTransGen (GoodPointStep lo hi c k P) r' r ∧ IsGoodWeightRangePoint lo hi c k P r' ∧ IsGoodWeightRangePoint lo hi c k P r := by
  obtain ⟨j, hj, hrel⟩ := hR
  have ha := hBI l m lo hi k₀ P j r' hA hj hr' hb
  have hch := hRL l m lo hi _ _ hrel ha
  have hd' := hEn l m lo hi c k₀ P j r' hA hj hr' ha
  obtain ⟨hib, hfin⟩ := chain hlh hA.2.1 hA.2.2 hj hLi hEq hC hF ha hd' hch
  have hd := hEn l m lo hi c k₀ P j r hA hj hr hib
  obtain ⟨U1, o1, h1⟩ := hfin r hd
  obtain ⟨U2, o2, h2⟩ := hd'
  obtain ⟨U3, o3, h3⟩ := hd
  obtain ⟨N, hN, hNU⟩ := fld_of hj hA.1 (op3 o1 o2 o3)
  exact ⟨N, hN, fun k hk hkN =>
    ⟨h1 k hk ((hNU k hkN).trans (inf_le_left.trans inf_le_left)),
      (h2 k hk ((hNU k hkN).trans (inf_le_left.trans inf_le_right))).1,
      (h3 k hk ((hNU k hkN).trans inf_le_right)).1⟩⟩

theorem chainAt (hBI : BoxInv) (hEn : Ends) (hRL : RelLoc) (hLi : Lift) (hEq : StepEq) (hC : ConjugationStepJoined)
    (hF : FamilyStepJoined) : ChainAt := by
  intro l _ m lo hi W _ k₀ P r' r hlh hw c
  choose N hN hNk using fun w => one hBI hEn hRL hLi hEq hC hF hlh (hw w).1 (hw w).2.1
    (hw w).2.2.1 (hw w).2.2.2.1 (hw w).2.2.2.2 c
  have : ∀ w, FiniteDimensional ℚ (N w) := hN
  refine ⟨⨆ w, N w, inferInstance, fun w k hk hkN => hNk w k hk (hkN.trans ?_)⟩
  exact IntermediateField.fixingSubgroup_antitone (le_iSup N w)

end ChainAtPlaceAssembly
end FramedDeformation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation
namespace WeightBoxInvariance
open ChainStepStatements
variable {l : ℕ} [Fact l.Prime]

theorem norm_le (x : Ol l) : ‖(x : Ql l)‖ ≤ 1 := by
  have h := x.2
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe] at h
  simpa using h

theorem boxInv_holds : BoxInv := by
  intro l _ m lo hi k₀ P j σ hA hj hr hb
  refine ⟨PadicHodge.localGaloisComap j k₀ P, ((PadicHodge.trans l).op P j k₀ hj hA.1).1,
    (FramedDeformation.CrystallineBox.placeBoxAndLocalBox_holds l m lo hi k₀ P σ hA hr j hj).1 hb, fun g _ a b => ?_⟩
  exact norm_le ((σ (PadicHodge.res j g)).val a b)

end WeightBoxInvariance
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation
namespace ChainEndsLifting
open CrystallineJoinStatements ChainStepStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem mem_integers_of_norm_le_one₅ {y : Ql l} (h : ‖y‖ ≤ 1) : y ∈ Ol l := by
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
  simpa using h

theorem dvd_of_norm {x : Ol l} {c : ℕ} (h : ‖(x : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ c) :
    x ∈ Ideal.span {(l : Ol l) ^ c} := by
  have hl : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hy : (x : Ql l) / (l : Ql l) ^ c ∈ Ol l := mem_integers_of_norm_le_one₅ (by
    rw [norm_div, norm_pow]; exact div_le_one_of_le₀ (by simpa using h) (by positivity))
  refine Ideal.mem_span_singleton.2 ⟨⟨_, hy⟩, Subtype.ext ?_⟩
  show (x : Ql l) = (((l : Ol l) ^ c : Ol l) : Ql l) * ((x : Ql l) / (l : Ql l) ^ c)
  rw [show (((l : Ol l) ^ c : Ol l) : Ql l) = (l : Ql l) ^ c by simp]
  field_simp

theorem one_eq {n : ℕ} {H : Subgroup (PadicHodge.Γ l)} {ρ : PadicHodge.LRep l n} (h : PadicHodge.IsRepL H ρ) : ρ 1 = 1 := by
  have e := h.2.1 1 H.one_mem 1 H.one_mem
  rw [mul_one] at e
  exact mul_left_cancel (a := ρ 1) (by rw [mul_one]; exact e.symm)

theorem open_small {n : ℕ} {H : Subgroup (PadicHodge.Γ l)} {ρ : PadicHodge.LRep l n} (h : PadicHodge.IsRepL H ρ) (k : ℕ) :
    ∃ U : Subgroup (PadicHodge.Γ l), IsOpen (U : Set (PadicHodge.Γ l)) ∧ U ≤ H ∧ ∀ g ∈ U, ∀ i j,
      ‖((ρ g).val - 1) i j‖ < ‖(l : Ql l)‖ ^ k := by
  have o : IsOpen {M : Matrix (Fin n) (Fin n) (PadicHodge.Qp l) | ∀ i j, ‖(M - 1) i j‖ < ‖(l : Ql l)‖ ^ k} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (by simp only [Matrix.sub_apply]; fun_prop) continuous_const
  have hS := h.2.2.isOpen_inter_preimage h.1 o
  have hp : (0 : ℝ) < ‖(l : Ql l)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have h1 : (1 : PadicHodge.Γ l) ∈ (H : Set (PadicHodge.Γ l)) ∩ (fun g => (ρ g).val) ⁻¹'
      {M : Matrix (Fin n) (Fin n) (PadicHodge.Qp l) | ∀ i j, ‖(M - 1) i j‖ < ‖(l : Ql l)‖ ^ k} :=
    ⟨H.one_mem, fun i j => by simpa [one_eq h] using pow_pos hp k⟩
  obtain ⟨E, fd, hE⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (hS.mem_nhds h1)
  exact ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen, fun g hg => (hE hg).1,
    fun g hg => (hE hg).2⟩

theorem isRepL_mono₂ {n : ℕ} {H H' : Subgroup (PadicHodge.Γ l)} {ρ ρ' : PadicHodge.LRep l n} (h : PadicHodge.IsRepL H ρ)
    (o : IsOpen (H' : Set (PadicHodge.Γ l))) (le : H' ≤ H) (e : ∀ g ∈ H', ρ' g = ρ g) : PadicHodge.IsRepL H' ρ' :=
  ⟨o, fun a ha b hb => by rw [e a ha, e b hb, e _ (mul_mem ha hb), h.2.1 a (le ha) b (le hb)],
    (h.2.2.mono le).congr fun g hg => by simp only [e g hg]⟩

theorem crystallineWeights_mono {n : ℕ} {S : Set ℤ} {H H' : Subgroup (PadicHodge.Γ l)} {ρ ρ' : PadicHodge.LRep l n} (h : PerfectRingCohomology.IsCrystallineWithWeights H ρ S)
    (o : IsOpen (H' : Set (PadicHodge.Γ l))) (le : H' ≤ H) (e : ∀ g ∈ H', ρ' g = ρ g) : PerfectRingCohomology.IsCrystallineWithWeights H' ρ' S := by
  have r := (PadicHodge.local_admissibility_laws l).res n H H' ρ ρ' 1 1 o (fun g hg => by simpa using le hg)
    (fun g hg => by simp [e g hg])
  refine ⟨r.1 h.1, fun γ i hi => ?_⟩
  have htl := (PadicHodge.local_admissibility_laws l).hodgeTateOfDeRham _ _ _ ((PadicHodge.local_admissibility_laws l).cris_dR _ _ _ h.1)
  obtain ⟨htl', hiff⟩ := r.2.2.2.1 htl
  obtain ⟨M, -, hM⟩ := htl'.2 γ
  have hM1 := (hiff γ M).2 hM
  exact h.2 (γ * 1) i (by rw [← hM1 i, hM i]; exact hi)

theorem deep_core {lo hi : ℤ} {c : ℕ} {j : Qb →+* Ql l} {P : Ideal Zb} {ρ : PadicHodge.LRep l m}
    {σ : Rep m (Ol l)} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) (hj : PadicHodge.Ind j P) {H : Subgroup (PadicHodge.Γ l)}
    (hcw : PerfectRingCohomology.IsCrystallineWithWeights H ρ (Set.Icc lo hi)) (he : ∀ g ∈ H, PadicHodge.localPullbackRep j σ g = ρ g) :
    Deep lo hi c j P ρ σ := by
  obtain ⟨U, oU, hUH, hU⟩ := open_small hcw.1.1 (c + 1)
  refine ⟨U, oU, fun k hk hkU => ?_⟩
  have hT := PadicHodge.trans l
  have oK : IsOpen (PadicHodge.localGaloisComap j k P : Set (PadicHodge.Γ l)) := (hT.op P j k hj hk).1
  have hKH : PadicHodge.localGaloisComap j k P ≤ H := hkU.trans hUH
  have eK : ∀ g ∈ PadicHodge.localGaloisComap j k P, PadicHodge.localPullbackRep j σ g = ρ g := fun g hg => he g (hKH hg)
  have hA : LocalLiftingRing.At l k P := ⟨hk, hP, hl⟩
  have hrep : IsRep (loc k P) σ := (hT.rep m P j k σ hj hk).2 (isRepL_mono₂ hcw.1.1 oK hKH eK)
  refine ⟨⟨hA, hrep, (FramedDeformation.CrystallineBox.placeBoxAndLocalBox_holds l m lo hi k P σ hA hrep j hj).2 (crystallineWeights_mono hcw oK hKH eK), ?_⟩, eK⟩
  intro g hg a a'
  have hr : g ∈ (PadicHodge.res j).range := by rw [hT.range P j hj]; exact hg.1
  obtain ⟨γ, rfl⟩ := hr
  have hγ : γ ∈ PadicHodge.localGaloisComap j k P := hg
  refine dvd_of_norm (le_of_lt ?_)
  have := hU γ (hkU hγ) a a'
  rw [← eK γ hγ] at this
  have e : ((((σ (PadicHodge.res j γ)).val - 1) a a' : Ol l) : Ql l) = ((PadicHodge.localPullbackRep j σ γ).val - 1) a a' := by
    show _ = ((gen σ (PadicHodge.res j γ)).val - 1) a a'
    by_cases h : a = a' <;> simp [gen, h]
  rw [e]; exact this

theorem ends_holds : Ends := by
  intro l _ m lo hi c k₀ P j σ hA hj _ hI
  obtain ⟨H, -, hcw, -⟩ := hI
  exact deep_core hA.2.1 hA.2.2 hj hcw fun _ _ => rfl

theorem lift_holds : Lift := by
  intro l _ m lo hi c P j ρ hP hl hj hI
  obtain ⟨H, -, hcw, hint⟩ := hI
  obtain ⟨σ, hσ⟩ := (PadicHodge.trans l).push m P j H ρ hj hcw.1.1 hint
  exact ⟨σ, deep_core hP hl hj hcw hσ⟩

end ChainEndsLifting
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace LocalFamilyStatements

def FamAt {l : ℕ} [Fact l.Prime] {m : ℕ} (lo hi : ℤ) (c : ℕ) {E : Cf l} (A : CompleteNoetherianLocalAlgebra E) (k : Fld)
    (Q : Ideal Zb) (s : Rep m A.R) : Prop :=
  IsHom (loc k Q) s ∧ Cont (loc k Q) (maximalIdeal A.R) s ∧
    (∀ g ∈ loc k Q, ∀ a a', ((s g).val - 1) a a' ∈ Ideal.span {(l : A.R) ^ c}) ∧
    ∀ (z : Pt A) σ, IsPt (loc k Q) s (z : A.R →+* Ql l) σ → crystallineBoxCondition l m lo hi k Q σ

def Loc : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) (c : ℕ) (ι : Type) [Fintype ι]
  (k : ι → Fld) (Q : ι → Ideal Zb) (y : ι → Rep m (Ol l)), lo ≤ hi → CrystallineJoinStatements.Gd lo hi c k Q y →
  ∃ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ ∧ ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E →
    ∃ (A : CompleteNoetherianLocalAlgebra E) (s : ι → Rep m A.R) (yA : OPt A),
      (∀ i, FamAt lo hi c A (k i) (Q i) (s i) ∧ IsPt (loc (k i) (Q i)) (s i) (yA.pt : A.R →+* Ql l) (y i)) ∧
      (∀ a b : A.R, a * b = 0 → ∃ e, yA e ≠ 0 ∧ (e * a = 0 ∨ e * b = 0)) ∧
      ∀ (B : CompleteNoetherianLocalAlgebra E) (b' : OPt B) (s' : ι → Rep m B.R), IsDomain B.R →
        (∀ i, FamAt lo hi c B (k i) (Q i) (s' i) ∧
          IsPt (loc (k i) (Q i)) (s' i) (b'.pt : B.R →+* Ql l) (y i)) →
        ∃ φ : A.R →ₐ[OE E] B.R, b'.comp φ = yA ∧
          ∀ i, ∀ g ∈ loc (k i) (Q i), push (φ : A.R →+* B.R) (s i) g = s' i g

end LocalFamilyStatements
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace DilationGlobalStatements
open CrystallineJoinStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

def Dil : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) (c : ℕ) (k : Fld) (P : Ideal Zb),
  lo ≤ hi → LocalLiftingRing.At l k P → ∃ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ ∧
  ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E → ∃ (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep m R.R), LocalFamilyStatements.FamAt lo hi c R k P ρ ∧
    (∀ (z z' : Pt R) (τ : Rep m (Ol l)), IsPt (loc k P) ρ (z : R.R →+* Ql l) τ →
      IsPt (loc k P) ρ (z' : R.R →+* Ql l) τ → z = z') ∧
    (∀ τ : Rep m (Ol l), IsGoodWeightRangePoint lo hi c k P τ → ∃ z : Pt R, IsPt (loc k P) ρ (z : R.R →+* Ql l) τ) ∧
    (∀ τ : Rep m (Ol l), IsGoodWeightRangePoint lo hi c k P τ → (∀ g ∈ loc k P, ∀ a a', (gen τ g).val a a' ∈ E) →
      ∃ y : OPt R, IsPt (loc k P) ρ (y.pt : R.R →+* Ql l) τ) ∧
    ∀ (X : Type) (𝒜 : Subalgebra (Ql l) (X → ℂ_[l])) (τ : X → Rep m (Ol l)) (z : X → Pt R),
      LocalLiftingRing.Closed 𝒜 → (∀ x, IsGoodWeightRangePoint lo hi c k P (τ x) ∧ IsPt (loc k P) ρ (z x : R.R →+* Ql l) (τ x)) →
      (∀ g ∈ loc k P, ∀ a a', (fun x => (((gen (τ x) g).val a a' : Ql l) : ℂ_[l])) ∈ 𝒜) →
      ∀ f : R.R, (fun x => ((z x f : Ql l) : ℂ_[l])) ∈ 𝒜
def Glob : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) (c : ℕ) (P : Ideal Zb)
  (j : Qb →+* Ql l) (a b : PadicHodge.LRep l m) (σ τ : Rep m (Ol l)), lo ≤ hi → P.IsMaximal → (l : Zb) ∈ P →
  PadicHodge.Ind j P → PadicHodge.FamStep a b → ChainStepStatements.Inv lo hi a → ChainStepStatements.Inv lo hi b → ChainStepStatements.Deep lo hi c j P a σ →
  ChainStepStatements.Deep lo hi c j P b τ →
  ∃ U : Subgroup (PadicHodge.Γ l), IsOpen (U : Set (PadicHodge.Γ l)) ∧ ∀ k : Fld, FiniteDimensional ℚ k →
    PadicHodge.localGaloisComap j k P ≤ U → IsGoodWeightRangePoint lo hi c k P σ ∧ IsGoodWeightRangePoint lo hi c k P τ ∧
    ∃ (X : Type) (𝒜 : Subalgebra (Ql l) (X → ℂ_[l])) (t : X → Rep m (Ol l)) (x₀ y₀ : X),
      IsDomain 𝒜 ∧ LocalLiftingRing.Closed 𝒜 ∧ (∀ x, IsGoodWeightRangePoint lo hi c k P (t x)) ∧
      (∀ g ∈ loc k P, ∀ a a', (fun x => (((gen (t x) g).val a a' : Ql l) : ℂ_[l])) ∈ 𝒜) ∧
      (∀ g ∈ loc k P, t x₀ g = σ g) ∧ ∀ g ∈ loc k P, t y₀ g = τ g

end DilationGlobalStatements
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation
namespace GlobalWeightTransfer
open CrystallineJoinStatements ChainStepStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem integral_of_norm_sub_one_le {n : ℕ} {H : Subgroup (PadicHodge.Γ l)} {ρ : PadicHodge.LRep l n}
    (h : ∀ g ∈ H, ∀ i j, ‖((ρ g).val - 1) i j‖ ≤ ‖(l : Ql l)‖) : PadicHodge.IsIntegralRepOn H ρ := by
  intro g hg i j
  have hl1 : ‖(l : Ql l)‖ ≤ 1 := by simpa using WeightBoxInvariance.norm_le (l : Ol l)
  rw [show (ρ g).val i j = ((ρ g).val - 1) i j + (1 : Matrix (Fin n) (Fin n) (Ql l)) i j by simp]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((h g hg i j).trans hl1) ?_)
  by_cases e : i = j <;> simp [Matrix.one_apply, e]

theorem wt_move {n : ℕ} {S : Set ℤ} {H H' : Subgroup (PadicHodge.Γ l)} {ρ : PadicHodge.LRep l n}
    (h : PadicHodge.IsHodgeTateLocal H ρ) (h' : PadicHodge.IsHodgeTateLocal H' ρ) (o : IsOpen (H : Set (PadicHodge.Γ l)))
    (o' : IsOpen (H' : Set (PadicHodge.Γ l))) (hW : PerfectRingCohomology.Wt H' ρ S) : PerfectRingCohomology.Wt H ρ S := by
  have oK : IsOpen ((H ⊓ H' : Subgroup (PadicHodge.Γ l)) : Set (PadicHodge.Γ l)) := by
    rw [Subgroup.coe_inf]; exact o.inter o'
  have r1 := ((PadicHodge.local_admissibility_laws l).res n H (H ⊓ H') ρ ρ 1 1 oK (fun g hg => by simpa using hg.1)
    (fun g _ => by simp)).2.2.2.1 h
  have r2 := ((PadicHodge.local_admissibility_laws l).res n H' (H ⊓ H') ρ ρ 1 1 oK (fun g hg => by simpa using hg.2)
    (fun g _ => by simp)).2.2.2.1 h'
  intro γ i hi
  obtain ⟨M, -, hM⟩ := r1.1.2 γ
  have a1 := (r1.2 γ M).2 hM
  have a2 := (r2.2 γ M).2 hM
  rw [mul_one] at a1 a2
  exact hW γ i (by rw [← a2 i, a1 i]; exact hi)

theorem weights_of_same_hodgeTate {n : ℕ} {S : Set ℤ} {H : Subgroup (PadicHodge.Γ l)} {ρ ρ' : PadicHodge.LRep l n} {M : PadicHodge.Γ l → Multiset ℤ}
    (h1 : ∀ γ, PadicHodge.HasHT H ρ γ (M γ)) (h2 : ∀ γ, PadicHodge.HasHT H ρ' γ (M γ)) (hW : PerfectRingCohomology.Wt H ρ S) :
    PerfectRingCohomology.Wt H ρ' S := fun γ i hi => hW γ i (by rw [← h1 γ i, h2 γ i]; exact hi)

theorem pre {j : Qb →+* Ql l} {P : Ideal Zb} {k : Fld} (hj : PadicHodge.Ind j P) {g : G} (hg : g ∈ loc k P) :
    ∃ γ ∈ PadicHodge.localGaloisComap j k P, PadicHodge.res j γ = g := by
  have : g ∈ (PadicHodge.res j).range := by rw [(PadicHodge.trans l).range P j hj]; exact hg.1
  obtain ⟨γ, rfl⟩ := this
  exact ⟨γ, hg, rfl⟩

theorem gen_inj {σ τ : Rep m (Ol l)} {g : G} (h : gen σ g = gen τ g) : σ g = τ g :=
  Matrix.GeneralLinearGroup.ext fun i j =>
    Subtype.ext (by simpa [gen] using congrArg (fun A : GL (Fin m) (Ql l) => A.val i j) h)

theorem coe_entry (j : Qb →+* Ql l) (σ : Rep m (Ol l)) (γ : PadicHodge.Γ l) (a a' : Fin m) :
    ((((σ (PadicHodge.res j γ)).val - 1) a a' : Ol l) : Ql l) = ((PadicHodge.localPullbackRep j σ γ).val - 1) a a' := by
  show _ = ((gen σ (PadicHodge.res j γ)).val - 1) a a'
  by_cases h : a = a' <;> simp [gen, h]

theorem glob_holds : DilationGlobalStatements.Glob := by
  intro l _ m lo hi c P j a b σ τ hlh hP hl hj hF hIa hIb hσ hτ
  obtain ⟨H, X, 𝒜, r, M, x₀, y₀, hdom, hcl, hent, hnorm, hequ, hcr, hx, hy⟩ := hF
  subst hx hy
  obtain ⟨Ha, oa, cwa, -⟩ := hIa
  have hT := PadicHodge.trans l
  have hrep : ∀ x, PadicHodge.IsRepL H (r x) := fun x => (hcr x).1.1
  have hint : ∀ x, PadicHodge.IsIntegralRepOn H (r x) := fun x => integral_of_norm_sub_one_le fun g hg i j => hnorm x g hg i j
  choose t ht using fun x => hT.push m P j H (r x) hj (hrep x) (hint x)
  have htl : ∀ x, PadicHodge.IsHodgeTateLocal H (r x) := fun x => (PadicHodge.local_admissibility_laws l).hodgeTateOfDeRham _ _ _ (hcr x).2.1
  have htla := (PadicHodge.local_admissibility_laws l).hodgeTateOfDeRham _ _ _ ((PadicHodge.local_admissibility_laws l).cris_dR _ _ _ cwa.1)
  have hw0 : PerfectRingCohomology.Wt H (r x₀) (Set.Icc lo hi) := wt_move (htl x₀) htla (hrep x₀).1 oa cwa.2
  have hcw : ∀ x, PerfectRingCohomology.IsCrystallineWithWeights H (r x) (Set.Icc lo hi) := fun x =>
    ⟨(hcr x).1, weights_of_same_hodgeTate (fun γ => (hcr x₀).2.2 γ) (fun γ => (hcr x).2.2 γ) hw0⟩
  have hp : (0 : ℝ) < ‖(l : Ql l)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  obtain ⟨Ue, oe, he⟩ := hequ (‖(l : Ql l)‖ ^ (c + 1)) (pow_pos hp _)
  obtain ⟨Uσ, oσ, hσ'⟩ := hσ
  obtain ⟨Uτ, oτ, hτ'⟩ := hτ
  have oU : IsOpen ((H ⊓ Ue ⊓ (Uσ ⊓ Uτ) : Subgroup (PadicHodge.Γ l)) : Set (PadicHodge.Γ l)) := by
    simp only [Subgroup.coe_inf]; exact ((hrep x₀).1.inter oe).inter (oσ.inter oτ)
  refine ⟨_, oU, fun k hk hkU => ?_⟩
  have hkH : PadicHodge.localGaloisComap j k P ≤ H := hkU.trans (inf_le_left.trans inf_le_left)
  have hke : PadicHodge.localGaloisComap j k P ≤ Ue := hkU.trans (inf_le_left.trans inf_le_right)
  have gσ := hσ' k hk (hkU.trans (inf_le_right.trans inf_le_left))
  have gτ := hτ' k hk (hkU.trans (inf_le_right.trans inf_le_right))
  have oK : IsOpen (PadicHodge.localGaloisComap j k P : Set (PadicHodge.Γ l)) := (hT.op P j k hj hk).1
  have hA : LocalLiftingRing.At l k P := ⟨hk, hP, hl⟩
  refine ⟨gσ.1, gτ.1, X, 𝒜, t, x₀, y₀, hdom, hcl, fun x => ?_, fun g hg a a' => ?_,
    fun g hg => ?_, fun g hg => ?_⟩
  · have eK : ∀ g ∈ PadicHodge.localGaloisComap j k P, PadicHodge.localPullbackRep j (t x) g = r x g := fun g hg => ht x g (hkH hg)
    have hrep' : IsRep (loc k P) (t x) :=
      (hT.rep m P j k (t x) hj hk).2 (ChainEndsLifting.isRepL_mono₂ (hrep x) oK hkH eK)
    refine ⟨hA, hrep', (FramedDeformation.CrystallineBox.placeBoxAndLocalBox_holds l m lo hi k P (t x) hA hrep' j hj).2
      (ChainEndsLifting.crystallineWeights_mono (hcw x) oK hkH eK), fun g hg a a' => ?_⟩
    obtain ⟨γ, hγ, rfl⟩ := pre hj hg
    refine ChainEndsLifting.dvd_of_norm ?_
    have := he γ (hke hγ) (hkH hγ) x a a'
    rw [← eK γ hγ] at this
    rw [coe_entry]; exact this
  · obtain ⟨γ, hγ, rfl⟩ := pre hj hg
    have e : (fun x => (((gen (t x) (PadicHodge.res j γ)).val a a' : Ql l) : ℂ_[l])) =
        fun x => (((r x γ).val a a' : Ql l) : ℂ_[l]) := funext fun x => by
      rw [← ht x γ (hkH hγ)]; rfl
    rw [e]; exact hent γ (hkH hγ) a a'
  · obtain ⟨γ, hγ, rfl⟩ := pre hj hg
    exact gen_inj (show PadicHodge.localPullbackRep j (t x₀) γ = PadicHodge.localPullbackRep j σ γ by rw [ht x₀ γ (hkH hγ), gσ.2 γ hγ])
  · obtain ⟨γ, hγ, rfl⟩ := pre hj hg
    exact gen_inj (show PadicHodge.localPullbackRep j (t y₀) γ = PadicHodge.localPullbackRep j τ γ by rw [ht y₀ γ (hkH hγ), gτ.2 γ hγ])

end GlobalWeightTransfer
end FramedDeformation
end
end
section

open scoped Matrix Classical

noncomputable section
namespace FramedDeformation
namespace OfR1
open ChainStepStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem tr (H H' : Subgroup (PadicHodge.Γ l)) (ρ ρ' : PadicHodge.LRep l m) (X : GL (Fin m) (PadicHodge.Qp l))
    (o : IsOpen (H' : Set (PadicHodge.Γ l))) (le : H' ≤ H) (e : ∀ g ∈ H', ρ' g = X * ρ g * X⁻¹)
    (hC : PadicHodge.Crys H ρ) : PadicHodge.Crys H' ρ' ∧ ∀ γ i,
      Module.finrank (PadicHodge.Qp l) (PadicHodge.HodgeTateSpace H' ρ' γ i) = Module.finrank (PadicHodge.Qp l) (PadicHodge.HodgeTateSpace H ρ γ i) := by
  have hL := PadicHodge.local_admissibility_laws l
  have r := PadicHodge.local_properties_restrict_iso hL o le e
  have hHT := hL.hodgeTateOfDeRham _ _ _ (hL.cris_dR _ _ _ hC)
  refine ⟨r.1 hC, fun γ i => ?_⟩
  obtain ⟨M, -, hM⟩ := hHT.2 γ
  have h2 := ((r.2.2.2.1 hHT).2 γ M).1 hM
  rw [← h2 i, ← hM i]

theorem open_inf {H H' : Subgroup (PadicHodge.Γ l)} (o : IsOpen (H : Set (PadicHodge.Γ l))) (o' : IsOpen (H' : Set (PadicHodge.Γ l))) :
    IsOpen ((H ⊓ H' : Subgroup (PadicHodge.Γ l)) : Set (PadicHodge.Γ l)) := by
  rw [Subgroup.coe_inf]; exact o.inter o'

theorem inv_conj {lo hi : ℤ} {a b : PadicHodge.LRep l m} (h : PadicHodge.ConjStep a b) (ha : Inv lo hi a) : Inv lo hi b := by
  obtain ⟨H', X, hC', -, hI', hb'⟩ := h
  obtain ⟨H0, o0, ⟨hC0, hW0⟩, -⟩ := ha
  have oK := open_inf o0 hC'.1.1
  have t := tr H0 (H0 ⊓ H') a b X oK inf_le_left (fun g hg => hb' g hg.2) hC0
  exact ⟨H0 ⊓ H', oK, ⟨t.1, fun γ i hi => hW0 γ i (by rwa [← t.2 γ i])⟩, fun g hg => hI' g hg.2⟩

theorem norm_le {M : Matrix (Fin m) (Fin m) (PadicHodge.Qp l)} {i j : Fin m}
    (h : ‖(M - 1) i j‖ ≤ ‖(l : PadicHodge.Qp l)‖) : ‖M i j‖ ≤ 1 := by
  have hl : ‖(l : PadicHodge.Qp l)‖ ≤ 1 := by
    have : (l : PadicHodge.Qp l) = ((l : ℚ_[l]) : PadicHodge.Qp l) := by simp
    rw [this, PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one.le
  have h1 : ‖(1 : Matrix (Fin m) (Fin m) (PadicHodge.Qp l)) i j‖ ≤ 1 := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  have : M i j = (M - 1) i j + (1 : Matrix (Fin m) (Fin m) (PadicHodge.Qp l)) i j := by simp
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h.trans hl) h1)

theorem inv_fam {lo hi : ℤ} {a b : PadicHodge.LRep l m} (h : PadicHodge.FamStep a b) (ha : Inv lo hi a) : Inv lo hi b := by
  obtain ⟨H, X, 𝒜, r, M, x, y, h1, h2, h3, hn, h5, hcr, hx, hy⟩ := h
  obtain ⟨H0, o0, ⟨hC0, hW0⟩, -⟩ := ha
  subst hx hy
  have oK := open_inf o0 (hcr x).1.1.1
  have t1 := tr H0 (H0 ⊓ H) (r x) (r x) 1 oK inf_le_left (fun g _ => by simp) hC0
  have t2 := tr H (H0 ⊓ H) (r y) (r y) 1 oK inf_le_right (fun g _ => by simp) (hcr y).1
  have t3 := tr H (H0 ⊓ H) (r x) (r x) 1 oK inf_le_right (fun g _ => by simp) (hcr x).1
  refine ⟨H0 ⊓ H, oK, ⟨t2.1, fun γ i hi => hW0 γ i ?_⟩, fun g hg i j => norm_le (hn y g hg.2 i j)⟩
  rw [← t1.2, t3.2, ← (hcr x).2.2 γ i, (hcr y).2.2 γ i, ← t2.2]; exact hi

theorem relLoc_holds : RelLoc := by
  intro l _ m lo hi a b hr ha
  have key : ∀ b, PadicHodge.Rel a b → Relation.ReflTransGen (LocalRepChainStep lo hi) a b ∧ Inv lo hi b := by
    intro b h
    induction h with
    | refl => exact ⟨Relation.ReflTransGen.refl, ha⟩
    | tail _ hst ih =>
      have hc : Inv lo hi _ := hst.elim (fun h => inv_conj h ih.2) (fun h => inv_fam h ih.2)
      exact ⟨ih.1.tail ⟨hst, ih.2, hc⟩, hc⟩
  exact (key b hr).1

end OfR1
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace OfR2
open CrystallineJoinStatements ChainStepStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem gen_inj {σ τ : Rep m (Ol l)} {g : G} (h : gen σ g = gen τ g) : σ g = τ g :=
  Units.ext (Matrix.ext fun i j => Subtype.ext (by
    have := congrArg (fun x : GL (Fin m) (Ql l) => (x : Matrix (Fin m) (Fin m) (Ql l)) i j) h
    simpa [gen] using this))

theorem pull_eq {j : Qb →+* Ql l} {k : Fld} {P : Ideal Zb} {σ σ' : Rep m (Ol l)}
    (h : ∀ g ∈ loc k P, σ' g = σ g) : ∀ γ ∈ PadicHodge.localGaloisComap j k P, PadicHodge.localPullbackRep j σ' γ = PadicHodge.localPullbackRep j σ γ := by
  intro γ hγ; simp only [PadicHodge.localPullbackRep, gen]; rw [h _ hγ]

theorem hodgeTate_deRham_congr_of_isOpen {H : Subgroup (PadicHodge.Γ l)} {ρ ρ' : PadicHodge.LRep l m} (o : IsOpen (H : Set (PadicHodge.Γ l)))
    (e : ∀ g ∈ H, ρ' g = ρ g) : (PadicHodge.Crys H ρ → PadicHodge.Crys H ρ') ∧ (PadicHodge.SSt H ρ → PadicHodge.SSt H ρ') ∧
      (PadicHodge.DeR H ρ → PadicHodge.DeR H ρ') ∧ (PadicHodge.IsHodgeTateLocal H ρ → PadicHodge.IsHodgeTateLocal H ρ' ∧ ∀ γ M, PadicHodge.HasHT H ρ γ M ↔ PadicHodge.HasHT H ρ' γ M) :=
  let r := PadicHodge.local_properties_restrict_iso (PadicHodge.local_admissibility_laws l) o le_rfl (X := 1) (fun g hg => by rw [e g hg]; simp)
  ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1⟩

theorem isRep_congr {H : Subgroup G} {σ σ' : Rep m (Ol l)} (h : ∀ g ∈ H, σ' g = σ g) (hr : IsRep H σ) :
    IsRep H σ' := by
  refine ⟨fun a ha b hb => ?_, hr.2.congr fun g hg => ?_⟩
  · rw [h a ha, h b hb, h (a * b) (H.mul_mem ha hb)]; exact hr.1 a ha b hb
  · simp only [gen]; rw [h g hg]

theorem box_congr {lo hi : ℤ} {k : Fld} {P : Ideal Zb} {σ σ' : Rep m (Ol l)}
    (h : ∀ g ∈ loc k P, σ' g = σ g) (hb : crystallineBoxCondition l m lo hi k P σ) : crystallineBoxCondition l m lo hi k P σ' := by
  obtain ⟨⟨hLoc, hc⟩, M, ⟨-, hd⟩, hw⟩ := hb
  have hLoc' : PadicHodge.Loc l k P σ' := ⟨hLoc.1, hLoc.2.1, hLoc.2.2.1, isRep_congr h hLoc.2.2.2⟩
  refine ⟨⟨hLoc', fun j hj => (hodgeTate_deRham_congr_of_isOpen (hc j hj).1.1 (pull_eq h)).1 (hc j hj)⟩, M, ⟨hLoc', fun j hj => ?_⟩, hw⟩
  obtain ⟨hD, hH⟩ := hd j hj
  have r := hodgeTate_deRham_congr_of_isOpen hD.1.1 (pull_eq (j := j) h)
  have hT := (PadicHodge.local_admissibility_laws l).hodgeTateOfDeRham _ _ _ hD
  exact ⟨r.2.2.1 hD, ((r.2.2.2 hT).2 1 (M j)).1 hH⟩


theorem z_val {E : Cf l} (hEf : FiniteDimensional ℚ_[l] E) (z : (integersCompleteLocal E hEf).R →ₐ[OE E] Ql l) (o : OE E) :
    z o = (o : Ql l) := z.commutes o


theorem norm_le_pow_of_mem_span_prime_pow {x : Ol l} {k : ℕ} (h : x ∈ Ideal.span {(l : Ol l) ^ k}) : ‖(x : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ k := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 h
  have hy : ‖(y : Ql l)‖ ≤ 1 := mem_padicClosureIntegers_iff_norm_le_one₂.1 y.2
  have e : ((y * (l : Ol l) ^ k : Ol l) : Ql l) = (y : Ql l) * (l : Ql l) ^ k := by push_cast; rfl
  rw [e, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) k) hy

theorem coe_sub_one_apply_eq_map (M : Matrix (Fin m) (Fin m) (Ol l)) (i j : Fin m) :
    (((M - 1) i j : Ol l) : Ql l) = (M.map ((↑) : Ol l → Ql l) - 1) i j := by
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply]
  split_ifs <;> simp

theorem joined_of_eqOn_loc {lo hi : ℤ} {c : ℕ} {k : Fld} {P : Ideal Zb} {σ τ : Rep m (Ol l)}
    (hg : IsGoodWeightRangePoint lo hi c k P σ) (heq : ∀ g ∈ loc k P, τ g = σ g) : JoinedBySingleFamily lo hi c k P σ τ := by
  obtain ⟨hAt, hrep, hbox, hc⟩ := hg
  obtain ⟨E₁, hE₁, hin⟩ := LocalLiftingRing.defFld l m (loc k P) σ (LocalLiftingRing.goodLoc l k P (Fact.out) hAt.1 hAt.2.1) hrep
  refine ⟨E₁, hE₁, fun E hE hEf => ?_⟩
  have hone : σ 1 = 1 := by
    have := hrep.1 1 (one_mem _) 1 (one_mem _); simp only [mul_one] at this; simpa using this
  have hinv : ∀ g ∈ loc k P, σ g⁻¹ = (σ g)⁻¹ := fun g hg =>
    eq_inv_of_mul_eq_one_left (by rw [← hrep.1 _ (inv_mem hg) _ hg, inv_mul_cancel, hone])
  let M : ∀ g ∈ loc k P, Matrix (Fin m) (Fin m) (OE E) := fun g hg =>
    Matrix.of fun i j => ⟨((σ g).val i j : Ql l), mem_coefficientRing_iff.2 ⟨hE (hin g hg i j), mem_padicClosureIntegers_iff_norm_le_one₂.1 ((σ g).val i j).2⟩⟩
  have hM : ∀ g (hg : g ∈ loc k P), (M g hg).map ((↑) : OE E → Ql l) = (gen σ g).val := fun g hg => rfl
  have hgi : ∀ g ∈ loc k P, (gen σ g).val * (gen σ g⁻¹).val = 1 ∧ (gen σ g⁻¹).val * (gen σ g).val = 1 :=
    fun g hg => by
      rw [show gen σ g⁻¹ = (gen σ g)⁻¹ by simp only [gen, hinv g hg, map_inv]]
      exact ⟨Units.mul_inv _, Units.inv_mul _⟩
  let s0 : ∀ g ∈ loc k P, GL (Fin m) (OE E) := fun g hg =>
    ⟨M g hg, M g⁻¹ (inv_mem hg), OfAsm.mapInj (by rw [OfAsm.map_coe_matrix_mul₂, hM g hg, hM g⁻¹ (inv_mem hg), (hgi g hg).1]; simp),
      OfAsm.mapInj (by rw [OfAsm.map_coe_matrix_mul₂, hM g hg, hM g⁻¹ (inv_mem hg), (hgi g hg).2]; simp)⟩
  let s : Rep m (OE E) := fun g => if hg : g ∈ loc k P then s0 g hg else 1
  have hs : ∀ g (hg : g ∈ loc k P), (s g).val.map ((↑) : OE E → Ql l) = (gen σ g).val := by
    intro g hg; simp only [s, dif_pos hg]; exact hM g hg
  have hpush : ∀ (z : (integersCompleteLocal E hEf).R →ₐ[OE E] Ql l), ∀ g ∈ loc k P,
      push (z : (integersCompleteLocal E hEf).R →+* Ql l) s g = gen σ g := by
    intro z g hg; apply Units.ext; ext i j
    have := congrFun (congrFun (hs g hg) i) j
    simp only [Matrix.map_apply] at this
    show z ((s g).val i j) = (gen σ g).val i j
    rw [z_val hEf z]; exact this
  refine ⟨integersCompleteLocal E hEf, AlgHom.id _ _, AlgHom.id _ _, fun _ => s, inferInstanceAs (IsDomain (OE E)),
    fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a ha b hb; show s (a * b) = s a * s b; apply Units.ext; apply OfAsm.mapInj
    rw [Units.val_mul, OfAsm.map_coe_matrix_mul₂, hs _ ha, hs _ hb, hs _ (mul_mem ha hb),
      show gen σ (a * b) = gen σ a * gen σ b by simp only [gen]; rw [hrep.1 a ha b hb, map_mul], Units.val_mul]
  · intro N
    have hl : ((l : OE E)) ∈ maximalIdeal (integersCompleteLocal E hEf).R := by
      exact (integersCompleteLocal E hEf).lam (l : OE E) norm_natCast_coefficientRing_lt_one
    have hpow := Ideal.pow_mem_pow hl N
    have h1 : (gen σ 1).val = 1 := by simp [gen, hone]
    have hev : ∀ᶠ g in nhdsWithin (1 : G) (loc k P : Set G), ∀ p : Fin m × Fin m,
        ‖(gen σ g).val p.1 p.2 - (1 : Matrix (Fin m) (Fin m) (Ql l)) p.1 p.2‖ < ‖(l : Ql l)‖ ^ N := by
      rw [Filter.eventually_all]; intro p
      have t := (((continuous_apply p.2).comp (continuous_apply p.1)).tendsto ((gen σ 1).val)).comp
        (hrep.2 1 (one_mem _))
      rw [h1] at t
      have := (Metric.tendsto_nhds.1 t) _ (pow_pos (norm_pos_iff.2 (l_ne (l := l))) N)
      exact this.mono fun x hx => by rw [dist_eq_norm] at hx; exact hx
    rw [eventually_nhdsWithin_iff] at hev
    refine ⟨_, hev, fun g hgU hgH i j => ?_⟩
    have hn := hgU hgH (i, j)
    have e : ((((s g).val - 1) i j : OE E) : Ql l) = (gen σ g).val i j - (1 : Matrix (Fin m) (Fin m) (Ql l)) i j := by
      rw [OfAsm.cm, hs g hgH]; rfl
    exact (Ideal.span_singleton_le_iff_mem _).2 hpow (OfAsm.span_of_norm (((s g).val - 1) i j) N ((congrArg norm e).le.trans hn.le))
  · intro g hg a a'
    have hb := norm_le_pow_of_mem_span_prime_pow (hc g hg a a')
    have e : ((((s g).val - 1) a a' : OE E) : Ql l) = ((((σ g).val - 1) a a' : Ol l) : Ql l) := by
      rw [OfAsm.cm, hs g hg, coe_sub_one_apply_eq_map]; rfl
    exact OfAsm.span_of_norm (((s g).val - 1) a a') c ((congrArg norm e).le.trans
      (hb.trans (pow_le_pow_of_le_one (norm_nonneg _) norm_l.le (Nat.le_succ c))))
  · exact fun g hg => hpush _ g hg
  · exact fun g hg => by rw [hpush _ g hg]; simp only [gen]; rw [heq g hg]
  · intro z σ' hz
    exact box_congr (fun g hg => gen_inj ((hz g hg).symm.trans (hpush z g hg))) hbox

theorem stepEq_holds : StepEq := by
  intro l _ m lo hi c P j a σ τ _ _ _ hInd _ hσ hτ
  obtain ⟨Uσ, oσ, hσ⟩ := hσ
  obtain ⟨Uτ, oτ, hτ⟩ := hτ
  refine ⟨Uσ ⊓ Uτ, OfR1.open_inf oσ oτ, fun k hk hle => ?_⟩
  have g1 := hσ k hk (hle.trans inf_le_left)
  have g2 := hτ k hk (hle.trans inf_le_right)
  refine joined_of_eqOn_loc g1.1 (fun g hg => ?_)
  obtain ⟨γ, rfl⟩ : g ∈ (PadicHodge.res j).range := by rw [(PadicHodge.res_homeo hInd).2]; exact hg.1
  have hγ : γ ∈ PadicHodge.localGaloisComap j k P := hg
  exact gen_inj ((g2.2 γ hγ).trans (g1.2 γ hγ).symm)

end OfR2
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.CrystallineStepStatements
open CrystallineJoinStatements ChainStepStatements

namespace T
def Fam : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (E : Cf l) (k : Fld) (P : Ideal Zb) (e c : ℕ)
  (u v : Matrix (Fin m) (Fin m) (Polynomial (Ql l))) (σ : Rep m (Ol l)),
  FiniteDimensional ℚ_[l] E → u * v = 1 → u.map (Polynomial.eval 0) = 1 →
  (∀ i j n, (l : Ql l) ^ e * (u i j).coeff n ∈ OE E ∧ (l : Ql l) ^ e * (v i j).coeff n ∈ OE E) →
  IsRep (loc k P) σ → (∀ g ∈ loc k P, ∀ i j, (((σ g).val i j : Ol l) : Ql l) ∈ E) →
  (∀ g ∈ loc k P, ∀ i j, ((σ g).val - 1) i j ∈ Ideal.span {(l : Ol l) ^ (2 * e + c)}) →
  ∃ (B : CompleteNoetherianLocalAlgebra E) (b b' : OPt B) (s : Rep m B.R), IsDomain B.R ∧
    IsHom (loc k P) s ∧ Cont (loc k P) (maximalIdeal B.R) s ∧
    (∀ g ∈ loc k P, ∀ a a', ((s g).val - 1) a a' ∈ Ideal.span {(l : B.R) ^ c}) ∧
    IsPt (loc k P) s (b.pt : B.R →+* Ql l) σ ∧
    (∀ τ : Rep m (Ol l), (∀ g ∈ loc k P, (gen τ g).val =
      u.map (Polynomial.eval (l : Ql l)) * (gen σ g).val * v.map (Polynomial.eval (l : Ql l))) →
      IsPt (loc k P) s (b'.pt : B.R →+* Ql l) τ) ∧
    ∀ (z : Pt B) τ, IsPt (loc k P) s (z : B.R →+* Ql l) τ → Iso (loc k P) (gen σ) (gen τ)
def FldOf : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (k : Fld) (P : Ideal Zb) (σ : Rep m (Ol l)),
  FiniteDimensional ℚ k → P.IsMaximal → (l : Zb) ∈ P → IsRep (loc k P) σ →
  ∀ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ → ∃ E : Cf l, E₀ ≤ E ∧ FiniteDimensional ℚ_[l] E ∧
    ∀ g ∈ loc k P, ∀ i j, (((σ g).val i j : Ol l) : Ql l) ∈ E
def EventuallyCongruentOne : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (k₀ : Fld) (P : Ideal Zb) (j : Qb →+* Ql l)
  (σ : Rep m (Ol l)), FiniteDimensional ℚ k₀ → P.IsMaximal → (l : Zb) ∈ P → PadicHodge.Ind j P →
  IsRep (loc k₀ P) σ → ∀ N : ℕ, ∃ U : Subgroup (PadicHodge.Γ l), IsOpen (U : Set (PadicHodge.Γ l)) ∧
    ∀ k : Fld, FiniteDimensional ℚ k → PadicHodge.localGaloisComap j k P ≤ U →
      ∀ g ∈ loc k P, ∀ a a', ((σ g).val - 1) a a' ∈ Ideal.span {(l : Ol l) ^ N}
def Conj : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) (c : ℕ) (P : Ideal Zb)
  (j : Qb →+* Ql l) (a b : PadicHodge.LRep l m) (σ τ : Rep m (Ol l)), P.IsMaximal → (l : Zb) ∈ P →
  PadicHodge.Ind j P → PadicHodge.ConjStep a b → Deep lo hi c j P a σ → Deep lo hi c j P b τ →
  ∃ (X : Matrix (Fin m) (Fin m) (Ql l)) (E₀ : Cf l) (U : Subgroup (PadicHodge.Γ l)), FiniteDimensional ℚ_[l] E₀ ∧
    (∀ i i', X i i' ∈ E₀) ∧ X.det = 1 ∧ IsOpen (U : Set (PadicHodge.Γ l)) ∧
    ∀ k : Fld, FiniteDimensional ℚ k → PadicHodge.localGaloisComap j k P ≤ U →
      ∀ g ∈ loc k P, (gen τ g).val = X * (gen σ g).val * X⁻¹
end T
end FramedDeformation.CrystallineStepStatements
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation
namespace FieldOfDefinitionProof
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem eventuallyCongruentOne_holds : CrystallineStepStatements.T.EventuallyCongruentOne := by
  intro l _ m k₀ P j σ hk₀ hP hl hj hσ N
  have hT := PadicHodge.trans l
  obtain ⟨U, oU, hUK, hU⟩ := ChainEndsLifting.open_small ((hT.rep m P j k₀ σ hj hk₀).1 hσ) N
  refine ⟨U, oU, fun k hk hkU g hg a a' => ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := GlobalWeightTransfer.pre hj hg
  refine ChainEndsLifting.dvd_of_norm (le_of_lt ?_)
  rw [GlobalWeightTransfer.coe_entry]
  exact hU γ (hkU hγ) a a'

theorem fldOf_holds : CrystallineStepStatements.T.FldOf := by
  intro l _ m k P σ hk hP hl hσ E₀ fd
  have hT := PadicHodge.trans l
  obtain ⟨j, hj⟩ := hT.ex P hP hl
  have hr := (hT.rep m P j k σ hj hk).1 hσ
  have hi : PadicHodge.IsIntegralRepOn (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j σ) := fun g _ a b =>
    WeightBoxInvariance.norm_le ((σ (PadicHodge.res j g)).val a b)
  obtain ⟨E, ρ', hle, hfd, hρ'⟩ := hT.fld m _ _ hr hi E₀ fd
  refine ⟨E, hle, hfd, fun g hg a b => ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := GlobalWeightTransfer.pre hj hg
  have e : (((σ (PadicHodge.res j γ)).val a b : Ol l) : Ql l) = (PadicHodge.localPullbackRep j σ γ).val a b := by
    simp [PadicHodge.localPullbackRep, gen]
  rw [e, ← hρ' γ hγ]
  exact ((ρ' γ).val a b).2.1

end FieldOfDefinitionProof
end FramedDeformation
end
end
