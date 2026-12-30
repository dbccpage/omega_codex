import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.PurityStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.CrystallineTensorChain
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace PhiModuleTheory.G.RestrictionConjugationLocal
variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

theorem localProperties_conj_restrict (hP : SemistableCompatibility.T.PurityLaws p) {H H' : Subgroup (Γ p)} {a b : LRep p n} (Y : GL (Fin n) (Qp p))
    (hH : H' ≤ H) (ho : IsOpen (H' : Set (Γ p))) (e : ∀ g ∈ H', b g = Y * a g * Y⁻¹) :
    (SSt H a → SSt H' b) ∧ (Crys H a → Crys H' b) ∧ (∀ J, SemistableCompatibility.TyL J H a → SemistableCompatibility.TyL J H' b) ∧
      (∀ ι w, SemistableCompatibility.IsWeilDelignePure ι w H a → SemistableCompatibility.IsWeilDelignePure ι w H' b) ∧ (∀ ι w, SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι w H a → SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι w H' b) := by
  have hs : ∀ g ∈ H', (1 : Γ p)⁻¹ * g * 1 ∈ H := fun g hg => by simpa using hH hg
  have he : ∀ g ∈ H', b g = Y * a ((1 : Γ p)⁻¹ * g * 1) * Y⁻¹ := fun g hg => by simpa using e g hg
  have L := (local_admissibility_laws p).res n H H' a b Y 1 ho hs he
  refine ⟨L.2.1, L.1, fun J h => ?_, fun ι w => (hP.res ι w n H H' a b Y 1 ho hs he).1,
    fun ι w => (hP.res ι w n H H' a b Y 1 ho hs he).2.1⟩
  obtain ⟨r, hr⟩ := h
  exact ⟨_, L.2.2.2.2 r _ hr⟩

theorem localProperties_restrict (hP : SemistableCompatibility.T.PurityLaws p) {H H' : Subgroup (Γ p)} {a : LRep p n}
    (hH : H' ≤ H) (ho : IsOpen (H' : Set (Γ p))) :
    (SSt H a → SSt H' a) ∧ (Crys H a → Crys H' a) ∧ (∀ J, SemistableCompatibility.TyL J H a → SemistableCompatibility.TyL J H' a) ∧
      (∀ ι w, SemistableCompatibility.IsWeilDelignePure ι w H a → SemistableCompatibility.IsWeilDelignePure ι w H' a) ∧ (∀ ι w, SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι w H a → SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι w H' a) :=
  localProperties_conj_restrict hP 1 hH ho fun g _ => by simp

theorem integral_pullback₃ (H : Subgroup (Γ p)) (j : Qb →+* Ql p) (r : Rep n (Ol p)) : IsIntegralRepOn H (localPullbackRep j r) :=
  fun _ _ _ _ => mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subtype.prop _)

theorem isOpen_decompositionSubgroup_of_deRham {K : Fld} {P : Ideal Zb} {r : Rep n (Ol p)} {μ : LocalLiftingRing.HodgeTateWeightFamily p} (h : PadicHodge.deRhamWithHodgeTateWeights n p K P r μ)
    {j : Qb →+* Ql p} (hj : Ind j P) : IsOpen ((localGaloisComap j K P : Subgroup (Γ p)) : Set (Γ p)) :=
  (h.2 j hj).1.1.1

theorem isOpen_of_semistable {H : Subgroup (Γ p)} {a : LRep p n} (h : SSt H a) : IsOpen (H : Set (Γ p)) := h.1.1

theorem deRhamWithWeights_restrict {K L : Fld} {μ : LocalLiftingRing.HodgeTateWeightFamily p} {ρ : Rep n (Ol p)} (fK : FiniteDimensional ℚ K)
    (fL : FiniteDimensional ℚ L) (KL : K ≤ L) (hρ : IsRep (Gal K) ρ) (h : SemistableCompatibility.DrW K μ ρ) : SemistableCompatibility.DrW L μ ρ :=
  fun P hP hp => (PadicHodge.laws'.res n p K L P ρ ρ ⟨fK, hP, hp⟩ ⟨fL, hP, hp⟩ (DeRhamReciprocity.CrystallineTensorStep.loc_mono KL)
    (DeRhamReciprocity.CrystallineTensorStep.isRep_mono hρ (DeRhamReciprocity.CrystallineTensorStep.loc_le le_rfl)) (DeRhamReciprocity.CrystallineTensorStep.isRep_mono hρ (DeRhamReciprocity.CrystallineTensorStep.loc_le KL))
    (DeRhamReciprocity.CrystallineTensorStep.iso_refl ρ)).2 μ (h P hP hp)

theorem deRhamWithWeights_of_iso {K : Fld} {μ : LocalLiftingRing.HodgeTateWeightFamily p} {ρ ρ' : Rep n (Ol p)} (fK : FiniteDimensional ℚ K)
    (hρ : IsRep (Gal K) ρ) (hρ' : IsRep (Gal K) ρ') (hX : Iso (Gal K) (gen ρ) (gen ρ')) (h : SemistableCompatibility.DrW K μ ρ) :
    SemistableCompatibility.DrW K μ ρ' := fun P hP hp => by
  obtain ⟨X, e⟩ := hX
  exact (PadicHodge.laws'.res n p K K P ρ ρ' ⟨fK, hP, hp⟩ ⟨fK, hP, hp⟩ le_rfl
    (DeRhamReciprocity.CrystallineTensorStep.isRep_mono hρ (DeRhamReciprocity.CrystallineTensorStep.loc_le le_rfl))
    (DeRhamReciprocity.CrystallineTensorStep.isRep_mono hρ' (DeRhamReciprocity.CrystallineTensorStep.loc_le le_rfl))
    ⟨X, fun g hg => e g (DeRhamReciprocity.CrystallineTensorStep.loc_le le_rfl hg)⟩).2 μ (h P hP hp)

theorem deRhamWithWeights_tensor {K : Fld} {μ ν : LocalLiftingRing.HodgeTateWeightFamily p} {ρ : Rep n (Ol p)} {A : Rep m (Ol p)} (h : SemistableCompatibility.DrW K μ ρ)
    (h' : DeRhamReciprocity.IsPotCrystallineWithWeights K ν A) : SemistableCompatibility.DrW K (fun j => PolarisedDeformation.multisetSumset (μ j) (ν j)) (PolarisedDeformation.tn ρ A) :=
  fun P hP hp => PolarisedDeformation.kf.deRham_tensor (h P hP hp) (h' P hP hp).2

theorem isTen_pull (j : Qb →+* Ql p) (r : Rep n (Ol p)) (w : Rep m (Ol p)) :
    SemistableCompatibility.IsTensorOn Set.univ (localPullbackRep j r) (localPullbackRep j w) (localPullbackRep j (PolarisedDeformation.tn r w)) := fun g _ => by
  rw [DeRhamReciprocity.LocalRelationTensor.pullback_tensor_eq_localTensor]; rfl

theorem map_kronecker_one_add_one_kronecker_zero (J : Matrix (Fin n) (Fin n) ℤ) :
    (SemistableCompatibility.reindexedKronecker₂ J 1 + SemistableCompatibility.reindexedKronecker₂ 1 (0 : Matrix (Fin m) (Fin m) ℤ)).map (Int.castRingHom (Qp p)) =
      SemistableCompatibility.reindexedKronecker₂ (J.map (Int.castRingHom (Qp p))) 1 + SemistableCompatibility.reindexedKronecker₂ 1 ((0 : Matrix (Fin m) (Fin m) ℤ).map (Int.castRingHom (Qp p))) := by
  ext u v
  simp [SemistableCompatibility.reindexedKronecker₂, Matrix.one_apply]

theorem pureZeroMonodromy_dim_zero (hW : SemistableCompatibility.T.WeilDeligneLaws p) (ι : Qp p ≃+* ℂ) (e : ℤ) {H : Subgroup (Γ p)} {a : LRep p 0}
    (h : SSt H a) : SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι e H a := by
  obtain ⟨r, J, hr⟩ := hW.ex 0 H H a h.1 le_rfl h
  refine ⟨r, by rwa [Subsingleton.elim (0 : Matrix (Fin 0) (Fin 0) (Qp p)) (J.map _)], fun g _ f _ _ α hα => ?_⟩
  exfalso
  rw [Matrix.charpoly, Matrix.det_isEmpty] at hα
  simp at hα

end PhiModuleTheory.G.RestrictionConjugationLocal
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace PhiModuleTheory.G.PurityAtPlace
variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

theorem exists_isOpen_pureZeroMonodromy_pullback (hN : SemistableCompatibility.T.SemistableRepLaws p) (hW : SemistableCompatibility.T.WeilDeligneLaws p) (hM : SemistableCompatibility.T.SphericalCrystallinePure) {ι : Ql p ≃+* ℂ} {K : Fld}
    [NumberField K] {A : Rep m (Ol p)} {ν' : LocalLiftingRing.HodgeTateWeightFamily p} {e : ℤ} {α : AutomorphicRepresentationsGL.Cusp K (Fin m)} (hK : PolarisedDeformation.Fd K)
    (aA : DeRhamReciprocity.Aut K ι e ν' A α) (sA : DeRhamReciprocity.IsSphericalOverP p α) (iA : Irr (Gal K) (gen A)) {P : Ideal Zb}
    (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) {j : Qb →+* Ql p} (hj : Ind j P) {H₀ : Subgroup (Γ p)}
    (cA : Crys H₀ (localPullbackRep j A)) :
    ∃ H₁ : Subgroup (Γ p), IsOpen (H₁ : Set (Γ p)) ∧ SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι e H₁ (localPullbackRep j A) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨_, cA.1.1, RestrictionConjugationLocal.pureZeroMonodromy_dim_zero hW ι e (hN.cris _ _ _ cA)⟩
  · obtain ⟨H₁, -, z⟩ := hM p m ι K e ν' A α hm hK aA iA P hP hp (sA P hP hp) j hj
    exact ⟨H₁, z.choose_spec.1.1.1, z⟩

theorem relAt_tensor (hN : SemistableCompatibility.T.SemistableRepLaws p) (hW : SemistableCompatibility.T.WeilDeligneLaws p) (hR : SemistableCompatibility.T.OrbitConnectedBasicLaws p) (hU : SemistableCompatibility.T.PurityLaws p)
    (hM : SemistableCompatibility.T.SphericalCrystallinePure) {ι : Ql p ≃+* ℂ} {K : Fld} [NumberField K] {ρ B : Rep n (Ol p)} {A : Rep m (Ol p)}
    {ν ν' : LocalLiftingRing.HodgeTateWeightFamily p} {e : ℤ} {α : AutomorphicRepresentationsGL.Cusp K (Fin m)} (hK : PolarisedDeformation.Fd K) (pA : DeRhamReciprocity.IsPotCrystallineWithWeights K ν A)
    (aA : DeRhamReciprocity.Aut K ι e ν' A α) (sA : DeRhamReciprocity.IsSphericalOverP p α) (iA : Irr (Gal K) (gen A))
    (rel : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → SemistableCompatibility.RelAtS ι P B ρ) :
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → SemistableCompatibility.RelAtS ι P (PolarisedDeformation.tn B A) (PolarisedDeformation.tn ρ A) := by
  intro P hP hp j hj
  obtain ⟨J, H, w, s1, t1, u1, v1⟩ := rel P hP hp j hj
  obtain ⟨⟨k, -, -, c⟩, -⟩ := pA P hP hp
  have cA : Crys (localGaloisComap j k P) (localPullbackRep j A) := c.2 j hj
  obtain ⟨H₁, o₁, z₁⟩ := exists_isOpen_pureZeroMonodromy_pullback hN hW hM hK aA sA iA hP hp hj cA
  have o₂ : IsOpen ((H ⊓ localGaloisComap j k P ⊓ H₁ : Subgroup (Γ p)) : Set (Γ p)) := by
    simp only [Subgroup.coe_inf]; exact ((RestrictionConjugationLocal.isOpen_of_semistable s1).inter cA.1.1).inter o₁
  have l1 : H ⊓ localGaloisComap j k P ⊓ H₁ ≤ H := inf_le_left.trans inf_le_left
  have l2 : H ⊓ localGaloisComap j k P ⊓ H₁ ≤ localGaloisComap j k P := inf_le_left.trans inf_le_right
  have l3 : H ⊓ localGaloisComap j k P ⊓ H₁ ≤ H₁ := inf_le_right
  have RB := RestrictionConjugationLocal.localProperties_restrict hU l1 o₂ (a := localPullbackRep j B)
  have sA2 := hN.cris _ _ _ ((RestrictionConjugationLocal.localProperties_restrict hU l2 o₂).2.1 cA)
  have zA2 := (RestrictionConjugationLocal.localProperties_restrict hU l3 o₂).2.2.2.2 ι e z₁
  have hr' := zA2.choose_spec.1
  have tA2 : SemistableCompatibility.TyL 0 (H ⊓ localGaloisComap j k P ⊓ H₁) (localPullbackRep j A) :=
    ⟨_, by rw [Matrix.map_zero _ (map_zero _)]; exact hr'⟩
  have T := RestrictionConjugationLocal.isTen_pull j B A
  have T' := RestrictionConjugationLocal.isTen_pull j ρ A
  obtain ⟨rB, hrB⟩ := RB.2.2.1 J t1
  refine ⟨SemistableCompatibility.reindexedKronecker₂ J 1 + SemistableCompatibility.reindexedKronecker₂ 1 0, H ⊓ localGaloisComap j k P ⊓ H₁, w + e,
    hN.tens n m _ _ _ _ (fun g _ => T g trivial) (RB.1 s1) sA2, ⟨fun g => SemistableCompatibility.reindexedKronecker₂ (rB g) (zA2.choose g), ?_⟩,
    (hU.tens ι w e n m _ _ _ _ (fun g _ => T g trivial)).1 (RB.2.2.2.1 ι w u1) zA2,
    hR.tens n m J 0 _ _ _ _ _ _ sA2 (RestrictionConjugationLocal.integral_pullback₃ _ j A) tA2 T T' v1⟩
  rw [RestrictionConjugationLocal.map_kronecker_one_add_one_kronecker_zero]
  exact hW.tens n m _ _ _ _ _ _ _ _ (fun g _ => T g trivial) hrB
    (by rw [Matrix.map_zero _ (map_zero _)]; exact hr')

end PhiModuleTheory.G.PurityAtPlace
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace PhiModuleTheory.G.LocalRelationIso
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem relAt_iso (hR : SemistableCompatibility.T.OrbitConnectedBasicLaws p) (hU : SemistableCompatibility.T.PurityLaws p) {ι : Ql p ≃+* ℂ} {K : Fld} {μ : LocalLiftingRing.HodgeTateWeightFamily p}
    {ρ B ρ' B' : Rep n (Ol p)} (gB : SemistableCompatibility.DrW K μ B) (iρ : Iso (Gal K) (gen ρ) (gen ρ'))
    (iB : Iso (Gal K) (gen B) (gen B'))
    (rel : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → SemistableCompatibility.RelAtS ι P B ρ) :
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → SemistableCompatibility.RelAtS ι P B' ρ' := by
  intro P hP hp j hj
  obtain ⟨J, H, w, s1, t1, u1, v1⟩ := rel P hP hp j hj
  obtain ⟨H', lH', sρ, tρ, -, -⟩ := hR.wt n J _ _ H s1 t1 (RestrictionConjugationLocal.integral_pullback₃ H j B) v1
  obtain ⟨XB, eB⟩ := iB
  obtain ⟨Xρ, eρ⟩ := iρ
  have o₂ : IsOpen ((H' ⊓ localGaloisComap j K P : Subgroup (Γ p)) : Set (Γ p)) := by
    rw [Subgroup.coe_inf]; exact (RestrictionConjugationLocal.isOpen_of_semistable sρ).inter (RestrictionConjugationLocal.isOpen_decompositionSubgroup_of_deRham (gB P hP hp) hj)
  have l1 : H' ⊓ localGaloisComap j K P ≤ H' := inf_le_left
  have eB2 : ∀ g ∈ H' ⊓ localGaloisComap j K P, localPullbackRep j B' g = XB * localPullbackRep j B g * XB⁻¹ := fun g hg =>
    eB _ (DeRhamReciprocity.CrystallineTensorStep.loc_le le_rfl (Subgroup.mem_comap.1 hg.2))
  have eρ2 : ∀ g ∈ H' ⊓ localGaloisComap j K P, localPullbackRep j ρ' g = Xρ * localPullbackRep j ρ g * Xρ⁻¹ := fun g hg =>
    eρ _ (DeRhamReciprocity.CrystallineTensorStep.loc_le le_rfl (Subgroup.mem_comap.1 hg.2))
  have CB := RestrictionConjugationLocal.localProperties_conj_restrict hU XB (l1.trans lH') o₂ eB2
  have Rρ := RestrictionConjugationLocal.localProperties_restrict hU l1 o₂ (a := localPullbackRep j ρ)
  have c1 : SemistableCompatibility.AreLatticesInSemistableOfType J (localPullbackRep j B') (localPullbackRep j B) := ⟨_, XB⁻¹, CB.1 s1, CB.2.2.1 J t1,
    RestrictionConjugationLocal.integral_pullback₃ _ j B', RestrictionConjugationLocal.integral_pullback₃ _ j B, fun g hg => by rw [eB2 g hg]; simp [mul_assoc]⟩
  have c2 : SemistableCompatibility.AreLatticesInSemistableOfType J (localPullbackRep j ρ) (localPullbackRep j ρ') := ⟨_, Xρ, Rρ.1 sρ, Rρ.2.2.1 J tρ,
    RestrictionConjugationLocal.integral_pullback₃ _ j ρ, RestrictionConjugationLocal.integral_pullback₃ _ j ρ', eρ2⟩
  exact ⟨J, _, w, CB.1 s1, CB.2.2.1 J t1, CB.2.2.2.1 ι w u1,
    Relation.ReflTransGen.head (Or.inl c1) (v1.tail (Or.inl c2))⟩

end PhiModuleTheory.G.LocalRelationIso
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

namespace PhiModuleTheory.G
theorem lawsOf : SemistableCompatibility.T.LawsOf := by
  intro hS hM p n _ ι K _ ρ B μ hK rρ rB gρ gB rel
  obtain ⟨hN, hW, hR, hU, -⟩ := hS p
  have fK : FiniteDimensional ℚ K := hK.1.fd
  exact ⟨fun L KL hL => ⟨RestrictionConjugationLocal.deRhamWithWeights_restrict fK hL.1.fd KL rρ gρ, RestrictionConjugationLocal.deRhamWithWeights_restrict fK hL.1.fd KL rB gB, rel⟩,
    fun m A ν ν' e α pA aA sA iA => ⟨RestrictionConjugationLocal.deRhamWithWeights_tensor gρ pA, RestrictionConjugationLocal.deRhamWithWeights_tensor gB pA,
      PurityAtPlace.relAt_tensor hN hW hR hU hM hK pA aA sA iA rel⟩,
    fun ρ' B' rρ' rB' iρ iB => ⟨RestrictionConjugationLocal.deRhamWithWeights_of_iso fK rρ rρ' iρ gρ, RestrictionConjugationLocal.deRhamWithWeights_of_iso fK rB rB' iB gB,
      LocalRelationIso.relAt_iso hR hU gB iρ iB rel⟩⟩
end PhiModuleTheory.G

end
