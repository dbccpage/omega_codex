import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.InducedData
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.SymmetricPowerBases
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.CyclotomicSubfield
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.InducedMonodromy
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.InducedWeights
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.MonodromyEquality
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.FibreLabels
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.AvoidedField
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.Main
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)
open DeRhamReciprocity.N.InducedRepProperties.SymTensorMatrix
namespace DeRhamPairWeights
variable {p : ℕ} [Fact p.Prime]

theorem isRep_le {m : ℕ} {H H' : Subgroup G} {r : Rep m (Ol p)} (h : IsRep H r) (hle : H' ≤ H) : IsRep H' r :=
  ⟨fun a ha b hb => h.1 a (hle ha) b (hle hb), h.2.mono hle⟩

theorem sumset_map_add_const (s t : Multiset ℤ) (c : ℤ) : multisetSumset s (t.map (· + c)) = (multisetSumset s t).map (· + c) := by
  simp only [multisetSumset, Multiset.map_bind, Multiset.map_map]
  congr 1
  funext a
  congr 1
  funext y
  simp [add_assoc]

theorem symPowerProductWeights₂_shift {s : ℕ} (w : (Qb →+* Ql p) → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ) (k : Fin s → ℕ)
    (j : Qb →+* Ql p) : symPowerProductWeights₂ w a b k j = (symPowerProductWeights₂ (fun _ => 0) a b k j).map (· + w j) := by
  simp only [symPowerProductWeights₂, Multiset.map_map, Function.comp_def]
  congr 1
  funext x
  ring

theorem drW_symmetricProductWeights {ι : Ql p ≃+* ℂ} {M : Fld} [NumberField M] {s D : ℕ} {θ : G → (Ol p)ˣ} {aθ : (Qb →+* Ql p) → ℤ}
    {Y : Fin s → Rep 2 (Ol p)} {k : Fin s → ℕ} {e : Fin D ≃ ∀ t, Fin (k t + 1)} {Z : Rep D (Ol p)}
    {U : Fin s → Set (Ideal Zb)} {a b : Fin s → ℤ} {π : Fin s → Cusp M (Fin 2)}
    (hpcr : IsPotCrystallineWithWeights M (fun j => {aθ j}) (c1 θ)) (hblk : ∀ t, RankTwoBlockWithMonodromy ι M (U t) (a t) (b t) (Y t) (π t))
    (hZ : IsRep (Gal M) Z) (hPr : IsPrd (Gal M) θ Y k e Z) :
    DrW M (symPowerProductWeights₂ aθ (fun t _ => a t) (fun t _ => b t) k) Z := by
  intro P hP hpP
  have hdθ := (hpcr P hP hpP).2
  have e' : ∀ (j : Qb →+* Ql p), ∀ g ∈ PadicHodge.localGaloisComap j M P, (PadicHodge.localPullbackRep j Z g).val =
      (PadicHodge.localPullbackRep j (PolarisedDeformation.c1 θ) g).val 0 0 • prM k e (fun t => (PadicHodge.localPullbackRep j (Y t) g).val) :=
    fun j g hg => InducedRepProperties.SymProductWeights.generic_product_val_eq_smul hPr hg.2
  refine PadicHodge.dR_of_forall_deR_hasHT hdθ.1.at fun j hj => ?_
  have hZL := InducedRepProperties.SymPowerLocalRep.isRepL_loc hj hdθ.1.1 le_rfl hZ
  have hdY : ∀ t, PadicHodge.deRhamWithHodgeTateWeights 2 p M P (Y t) fun _ => {a t, b t} := fun t => (hblk t).dr P hP hpP
  refine ⟨⟨hZL, InducedRepProperties.SymProductAdmissibleBasis.admissible_twisted_symProduct k e _ (e' j) (fun t => ((hdY t).2 j hj).1.2) (hdθ.2 j hj).1.2⟩, ?_⟩
  choose d hd0 hd1 hdb using fun t => InducedRepProperties.SymProductWeights.exists_hodgeTateBasis_of_weights_pair ((hdY t).2 j hj).1 ((hdY t).2 j hj).2
  obtain ⟨c', hc', hb'⟩ := PadicHodge.W.exists_hodgeTateBasis_of_isHodgeTateLocal ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ (hdθ.2 j hj).1) (hdθ.2 j hj).2
  rw [InducedRepProperties.TwistEigenbasis.one_cases hc'] at hb'
  have := (InducedRepProperties.SymProductAdmissibleBasis.hodgeTateBasis_twisted_symProduct k e hZL.1 (e' j) hdb hb').has hZL
  simp only [hd0, hd1] at this
  rwa [InducedRepProperties.SymProductWeights.weights_eq_symmetricProductWeights] at this

theorem tensor_twist_right {m d : ℕ} (σ : Rep d (Ol p)) (r : Rep m (Ol p)) (θ : G → (Ol p)ˣ) :
    tn σ (TensorProductLifting.tw r θ) = TensorProductLifting.tw (tn σ r) θ := funext fun g => TwistedTensorRep.tensor_twist_apply σ r θ g

end DeRhamPairWeights
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)
namespace LocalWeightComparison
open DeRhamInducedPairSetup

theorem isMaximal_galois_smul (s : G) {P : Ideal Zb} (hP : P.IsMaximal) : (s • P).IsMaximal := by
  have := hP
  exact Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb s)

theorem nat_mem_smull (s : G) {P : Ideal Zb} {q : ℕ} (h : (q : Zb) ∈ P) : (q : Zb) ∈ s • P := by
  have h2 := Ideal.smul_mem_pointwise_smul s (q : Zb) P h
  have e : s • (q : Zb) = q := map_natCast (MulSemiringAction.toRingHom G Zb s) q
  rwa [e] at h2

theorem hasWeightsAtP_of_hasMonodromyCharacter {p m : ℕ} [Fact p.Prime] {K : Fld} {P : Ideal Zb} {r : Rep m (Ol p)} {x : Multiset ℤ}
    (hp : (p : Zb) ∈ P) (h : HasMonodromyCharacter K P r x) : HasWp K P r x := by
  unfold HasMonodromyCharacter at h
  rwa [if_pos hp] at h

theorem of_hasWp {p m : ℕ} [Fact p.Prime] {K : Fld} {P : Ideal Zb} {r : Rep m (Ol p)} {x : Multiset ℤ}
    (hp : (p : Zb) ∈ P) (h : HasWp K P r x) : HasMonodromyCharacter K P r x := by
  unfold HasMonodromyCharacter
  rwa [if_pos hp]

end LocalWeightComparison
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)
namespace DeRhamPairBase
open DeRhamInducedPairSetup

theorem inducedPairNodupBase_aux : InducedPairNodupBase := by
  intro p n _ ι K Y Y' μ r D L M₁ M _ _ σ₁ σ₂ κ J _ e τ Q _ _ _ _ _ _ S
  have tl := S.inn.old.sharedTransfer
  have fF : FiniteDimensional ℚ (M₁ ⊔ Q.L₂ : Fld) := inferInstance
  have fX : FiniteDimensional ℚ (M₁ ⊔ Q.L₁ : Fld) := inferInstance
  have fK : FiniteDimensional ℚ K := S.hr.fd.1.fd
  have fL : FiniteDimensional ℚ Q.L₂ := S.fd₂
  have hKL : K ≤ Q.L₂ := tl.avoidFieldsTransfer.2.2.2.1 K Q.L₂ Y S.fr₂.extL
  have hKF : K ≤ (M₁ ⊔ Q.L₂ : Fld) := le_trans hKL le_sup_right
  have h11 : (M₁ ⊔ Q.L₁ : Fld) ≤ M₁ ⊔ Q.L₂ := sup_le_sup_left S.le₂ M₁
  have rF : IsRep (Gal (M₁ ⊔ Q.L₂)) r := S.hr.rep.mono (CharactersWithLocalConditions.Gal_anti hKF)
  have xF : IsRep (Gal (M₁ ⊔ Q.L₂)) Q.X₀ := S.repX.mono (CharactersWithLocalConditions.Gal_anti h11)
  have zF : IsRep (Gal (M₁ ⊔ Q.L₂)) Q.Z₀ := S.Z₀.2.mono (CharactersWithLocalConditions.Gal_anti h11)
  have tF : IsRep (Gal (M₁ ⊔ Q.L₂)) (tn r Q.X₀) := PolarisedDeformation.kf.isRep_tensorRep_of_isRep rF xF
  have : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := fK }
  have drF : DrW (M₁ ⊔ Q.L₂) μ r :=
    (((S.inn.drL p ι K S.hr.fd).1 n r μ S.hr.rep S.hr.dr).1 _ hKF S.fr₂.fl1.fdM).1
  have dxF : DrW (M₁ ⊔ Q.L₂) (fun _ => Q.ν₀) Q.X₀ :=
    (((S.inn.drL p ι (M₁ ⊔ Q.L₁) S.fr₁.fl1.fdM).1 _ Q.X₀ _ S.repX S.xp.dr).1 _ h11 S.fr₂.fl1.fdM).1
  have dtF : DrW (M₁ ⊔ Q.L₂) (fun j => multisetSumset (μ j) Q.ν₀) (tn r Q.X₀) :=
    (((S.inn.drL p ι (M₁ ⊔ Q.L₂) S.fr₂.fl1.fdM).1 n r μ rF drF).2.2.1 _ Q.X₀ _ xF dxF).1
  choose π hπ using fun t => (S.fr₂.blk t).2
  have hPr : IsPrd (Gal (M₁ ⊔ Q.L₂)) TrivialCharacterWeightsZeroOne.th1 D.Yb (curveFirstExponents n D.k) Q.eZ Q.Z₀ :=
    fun g hg u v => S.Z₀.1 g (CharactersWithLocalConditions.Gal_anti h11 hg) u v
  have dzF : DrW (M₁ ⊔ Q.L₂) (symPowerProductWeights₂ (fun _ => 0) (fun t _ => D.ab t) (fun t _ => D.bb t) (curveFirstExponents n D.k)) Q.Z₀ :=
    DeRhamPairWeights.drW_symmetricProductWeights (aθ := fun _ => 0) (TrivialCharacterProperties.isPotCrystallineWithWeights_th1 _ fF) hπ zF hPr
  obtain ⟨α, hsd⟩ := S.sd
  have rA : IsRep (Gal Q.L₂) Q.A := hsd.aut.att.1
  obtain ⟨ν', pA, hν'⟩ := hsd.pcr
  obtain rfl : ν' = Q.νA := hν' trivial
  have w0 : thetaCharacterWeight D 0 0 0 = fun _ => 0 := by funext j; simp [thetaCharacterWeight]
  have ez : muZ D 0 0 0 = symPowerProductWeights₂ (fun _ => 0) (fun t _ => D.ab t) (fun t _ => D.bb t) (curveFirstExponents n D.k) := by
    unfold muZ; rw [w0]
  have hnod : ∀ j j', (multisetSumset (multisetSumset (μ j) Q.ν₀) (Q.νA j')).Nodup ∧
      (multisetSumset (symPowerProductWeights₂ (fun _ => 0) (fun t _ => D.ab t) (fun t _ => D.bb t) (curveFirstExponents n D.k) j) (Q.νA j')).Nodup :=
    fun j j' => ⟨(S.nS j j').1, by rw [← ez]; exact (S.nS j j').2⟩
  have hPc : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ x x' : Fin D.c → Multiset ℤ,
      (∀ i, HasWp (M₁ ⊔ Q.L₂) ((Q.σ₁₂ i)⁻¹ • P) (tn r Q.X₀) (x i) ∧
        HasWp (M₁ ⊔ Q.L₂) ((Q.σ₁₂ i)⁻¹ • P) Q.Z₀ (x' i)) ∧ ∑ i, x i = ∑ i, x' i := by
    intro P hP hpP
    have jK := (S.inn.jordanTypeAtP p K P fK hP hpP).1 n r S.hr.rep
    obtain ⟨β, -, -, hβ⟩ := jK.1 μ S.hr.dr
    have hσK : ∀ i, Q.σ₁₂ i ∈ Gal K := fun i => CharactersWithLocalConditions.Gal_anti hKL (S.fr₂.fl1.cosetRepresentatives.1 i)
    have hPi : ∀ i, ((Q.σ₁₂ i)⁻¹ • P).IsMaximal := fun i => LocalWeightComparison.isMaximal_galois_smul _ hP
    have hpPi : ∀ i, (p : Zb) ∈ (Q.σ₁₂ i)⁻¹ • P := fun i => LocalWeightComparison.nat_mem_smull _ hpP
    refine ⟨fun i => multisetSumset (blockWeights₃ β) (wz D.Uw D.k ((Q.σ₁₂ i)⁻¹ • P)),
      fun i => wz D.Ub (curveFirstExponents n D.k) ((Q.σ₁₂ i)⁻¹ • P), fun i => ⟨?_, ?_⟩, ?_⟩
    · have h1 : HasWp K ((Q.σ₁₂ i)⁻¹ • P) r (blockWeights₃ β) := (jK.2.2.2.1 _ (inv_mem (hσK i)) _).2 hβ
      have jKi := (S.inn.jordanTypeAtP p K _ fK (hPi i) (hpPi i)).1 n r S.hr.rep
      have h2 : HasWp (M₁ ⊔ Q.L₂) ((Q.σ₁₂ i)⁻¹ • P) r (blockWeights₃ β) := (jKi.2.2.1 _ hKF fF _).1 h1
      have jXi := (S.inn.jordanTypeAtP p (M₁ ⊔ Q.L₁) _ fX (hPi i) (hpPi i)).1 _ Q.X₀ S.repX
      have h3 : HasWp (M₁ ⊔ Q.L₁) ((Q.σ₁₂ i)⁻¹ • P) Q.X₀ (wz D.Uw D.k ((Q.σ₁₂ i)⁻¹ • P)) :=
        LocalWeightComparison.hasWeightsAtP_of_hasMonodromyCharacter (hpPi i) (S.xp.jw _ (hPi i))
      have h4 := (jXi.2.2.1 _ h11 fF _).1 h3
      exact ((S.inn.jordanTypeAtP p (M₁ ⊔ Q.L₂) _ fF (hPi i) (hpPi i)).1 n r rF).2.2.2.2.2.2 _ Q.X₀ _ _ xF h2 h4
    · exact (S.inn.jordanTypeAtP p (M₁ ⊔ Q.L₂) _ fF (hPi i) (hpPi i)).2.2 ι (D.s + 1) D.rk TrivialCharacterWeightsZeroOne.th1 (fun _ => 0) D.Yb
        (curveFirstExponents n D.k) Q.eZ Q.Z₀ D.Ub D.ab D.bb π (TrivialCharacterProperties.isRep_trivialCharacter _) (TrivialCharacterProperties.isPotCrystallineWithWeights_th1 _ fF) hπ zF hPr
    · have hWa : HasMonodromyCharacter Q.L₂ P r (blockWeights₃ β) := LocalWeightComparison.of_hasWp hpP ((jK.2.2.1 _ hKL fL _).1 hβ)
      exact S.fr₂.lab.tc P hP _ hWa
  have hc : 0 < D.c := by have := S.fr.c1; omega
  have hN : 0 < D.rk := by
    have := S.hr.one
    exact Nat.mul_pos (by omega) (Finset.prod_pos fun t _ => Nat.succ_pos _)
  have hm : 0 < Q.m := by have := S.mb.1; omega
  obtain ⟨a, b, e, hb, norms_le_uniformBound, H⟩ := S.inn.stG p D.c D.rk Q.m ι Q.L₂ (M₁ ⊔ Q.L₂) (M ⊔ Q.L₂) Q.σ₁₂ Q.σ₂₂ D.B₀
    D.bu D.bg D.bd D.t D.θ (tn r Q.X₀) Q.Z₀ Q.A (fun j => multisetSumset (μ j) Q.ν₀)
    (symPowerProductWeights₂ (fun _ => 0) (fun t _ => D.ab t) (fun t _ => D.bb t) (curveFirstExponents n D.k)) Q.νA hc hN hm S.fr₂.fl1 S.fr₂.le
    S.fr₂.cosetRepresentatives S.fr₂.fl2 S.fr₂.wts S.fr₂.residuallyTrivialCharacters₂ tF zF dtF dzF rA pA hnod hPc
  have e1 : tn r (xTw Q a b e) = TensorProductLifting.tw (tn r Q.X₀) (D.θ a b e) := DeRhamPairWeights.tensor_twist_right r Q.X₀ (D.θ a b e)
  refine ⟨a, b, e, ⟨hb, norms_le_uniformBound⟩, ?_, fun ρ B hρ hB rρ rB h => (H (nN D) Q.eN ρ B (e1 ▸ hρ) hB rρ rB).2 h⟩
  obtain ⟨χ, hχ, -⟩ := S.fr₂.residuallyTrivialCharacters₂.aut a b e
  have hθ : IsRep (Gal (M ⊔ Q.L₂)) (c1 (D.θ a b e)) := hχ.att.1
  have hMF : (M₁ ⊔ Q.L₂ : Fld) ≤ M ⊔ Q.L₂ := S.fr₂.le
  have rM : IsRep (Gal (M ⊔ Q.L₂)) r := rF.mono (CharactersWithLocalConditions.Gal_anti hMF)
  have xM : IsRep (Gal (M ⊔ Q.L₂)) (xTw Q a b e) := InducedRepProperties.TwistCrystalline.isRep_tw (xF.mono (CharactersWithLocalConditions.Gal_anti hMF)) hθ
  have zM : IsRep (Gal (M ⊔ Q.L₂)) (zTw Q a b e) := InducedRepProperties.TwistCrystalline.isRep_tw (zF.mono (CharactersWithLocalConditions.Gal_anti hMF)) hθ
  obtain ⟨ρ, hρ, rρ⟩ := (S.inn.old.indL tl.win.basic tl.win.hodge tl.brG tl.relT p (nN D) D.rk Q.L₂ (M ⊔ Q.L₂)
    (DeRhamInducedPairPreparation.InductionIndex D) (prG Q.σ₁₂ Q.σ₂₂) D.B₀ Q.eN (tn r (xTw Q a b e)) S.fr₂.fl2 (PolarisedDeformation.kf.isRep_tensorRep_of_isRep rM xM)).1
  obtain ⟨B, hB, rB⟩ := (S.inn.old.indL tl.win.basic tl.win.hodge tl.brG tl.relT p (nN D) D.rk Q.L₂ (M ⊔ Q.L₂)
    (DeRhamInducedPairPreparation.InductionIndex D) (prG Q.σ₁₂ Q.σ₂₂) D.B₀ Q.eN (zTw Q a b e) S.fr₂.fl2 zM).1
  have eR : muRho μ Q a b e = inducedWeights (prG Q.σ₁₂ Q.σ₂₂) (fun j => (multisetSumset (μ j) Q.ν₀).map (· + thetaCharacterWeight D a b e j)) := by
    unfold muRho nuTw; congr 1; funext j; exact DeRhamPairWeights.sumset_map_add_const _ _ _
  have eB : deRhamBlockWeights Q a b e = inducedWeights (prG Q.σ₁₂ Q.σ₂₂) (fun j =>
      (symPowerProductWeights₂ (fun _ => 0) (fun t _ => D.ab t) (fun t _ => D.bb t) (curveFirstExponents n D.k) j).map (· + thetaCharacterWeight D a b e j)) := by
    unfold deRhamBlockWeights muZ; congr 1; funext j; exact DeRhamPairWeights.symPowerProductWeights₂_shift _ _ _ _ j
  intro j
  rw [eR, eB]
  exact (H (nN D) Q.eN ρ B (e1 ▸ hρ) hB rρ rB).1 j

end DeRhamPairBase
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

namespace DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamInducedPairSetup

theorem inducedPairNodupBase_holds : InducedPairNodupBase := DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamPairBase.inducedPairNodupBase_aux

end DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamInducedPairSetup

end
section

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace DeRhamInducedPairFinal

theorem oneFillerPreparation_of (hf : DeRhamInducedPairSetup.InducedPairFieldsExist) (hs : DeRhamInducedPairSetup.InducedPairNodupBase) (hR : DeRhamInducedPairSetup.DeRhamInducedRep) (hB : DeRhamInducedPairSetup.DeRhamInducedBlock)
    (hc : DeRhamInducedPairSetup.DeRhamInducedCongruence) : DeRhamInducedPairPreparation.OneFillerPreparation :=
  DeRhamInducedPairAssembly.oneFillerPreparation_of hf hs hR hB DeRhamPairMonodromy.ioMon_holds hc DeRhamPairWeightGap.deRhamInducedWeights_holds

theorem oneFillerPreparation_of_three (hs : DeRhamInducedPairSetup.InducedPairNodupBase) (hR : DeRhamInducedPairSetup.DeRhamInducedRep) (hc : DeRhamInducedPairSetup.DeRhamInducedCongruence) : DeRhamInducedPairPreparation.OneFillerPreparation :=
  oneFillerPreparation_of DeRhamOneStepFields.inducedPairFieldsExist_holds₂ hs hR DeRhamInducedPairSetup.ioBlk_holds hc

end DeRhamInducedPairFinal
namespace DeRhamInducedPairPreparation

theorem oneFillerPreparation_holds : OneFillerPreparation :=
  DeRhamInducedPairFinal.oneFillerPreparation_of_three DeRhamInducedPairSetup.inducedPairNodupBase_holds DeRhamInducedPairSetup.ioRho_holds DeRhamInducedPairSetup.ioCong_holds

end DeRhamInducedPairPreparation

theorem oneOf_holds : OneOf := DeRhamOneStepAssembly.conclusion_of_preparation_beta DeRhamInducedPairPreparation.oneFillerPreparation_holds DeRhamInducedPairPreparation.deRhamAuxiliaryFormFromTensorForm_holds

end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
