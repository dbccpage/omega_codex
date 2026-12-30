import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightChains.ConjugatedRestriction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.ExtensionContainingConjugates
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.FiniteFieldOfDefinition
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.EndFamilyBlock
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.DualBlock
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightChains.GaloisDatum
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.DiagonalBlocks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightChains.Frames
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightChains.ComplexConjugation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightChains.ChainFromStartPoint
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace LocalFrameLemmas

theorem fdFin_holds : CMFieldGaloisLemmas.FdFin := fun _ hK => hK.1.fd

theorem memMaximalIdealOfNormLtOne_holds : CMFieldGaloisLemmas.MemMaximalIdealOfNormLtOne := fun _ _ _ _ h => LocalLiftingRing.mem_lam.2 h

theorem inducedPlaceLiesOverEll_holds : CMFieldGaloisLemmas.InducedPlaceLiesOverEll := by
  intro l _ j P hj
  refine (hj _).2 ?_
  have e : j ((l : Zb) : Qb) = (l : Ql l) := by simp
  rw [e]; exact LocalLiftingRing.norm_l

theorem smulMax_holds : CMFieldGaloisLemmas.SmulMax := by
  intro l g P hP hl
  refine ⟨LocalLiftingRing.smul_max g hP, ?_⟩
  show (l : Zb) ∈ Ideal.map (MulSemiringAction.toRingHom G Zb g) P
  have h := Ideal.mem_map_of_mem (MulSemiringAction.toRingHom G Zb g) hl
  rwa [map_natCast] at h

theorem conjugateFieldExists_holds : CMFieldGaloisLemmas.ConjugateFieldExists := by
  intro δ L' fL
  refine ⟨L'.map (δ⁻¹ : G).toAlgHom, ?_, fun g => ?_⟩
  · exact LinearEquiv.finiteDimensional (IntermediateField.equivMap L' (δ⁻¹ : G).toAlgHom).toLinearEquiv
  · simp only [Gal, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h x hx
      have h1 := h ((δ⁻¹ : G) x) ⟨x, hx, rfl⟩
      simp only [AlgEquiv.mul_apply]
      rw [h1]; simp
    · rintro h _ ⟨x, hx, rfl⟩
      have h1 := h x hx
      simp only [AlgEquiv.mul_apply] at h1
      have h2 := congrArg (δ⁻¹ : G) h1
      simpa using h2

theorem dec_conj {P Q : Ideal Zb} {δ g : G} (hP : P = δ • Q) (hg : g ∈ Dec P) : δ⁻¹ * g * δ ∈ Dec Q := by
  have h0 : g • P = P := MulAction.mem_stabilizer_iff.1 hg
  show (δ⁻¹ * g * δ) • Q = Q
  rw [mul_smul, mul_smul, ← hP, h0, hP, inv_smul_smul]

theorem dec_conj' {P Q : Ideal Zb} {δ g : G} (hP : P = δ • Q) (hg : g ∈ Dec Q) : δ * g * δ⁻¹ ∈ Dec P := by
  have h0 : g • Q = Q := MulAction.mem_stabilizer_iff.1 hg
  show (δ * g * δ⁻¹) • P = P
  rw [mul_smul, mul_smul, hP, inv_smul_smul, h0]

theorem res_tr {l : ℕ} [Fact l.Prime] (j : Qb →+* Ql l) (δ : G) (γ : PadicHodge.Γ l) :
    PadicHodge.res (j.comp ((δ⁻¹ : G) : Qb →+* Qb)) γ = δ * PadicHodge.res j γ * δ⁻¹ := by
  apply AlgEquiv.ext; intro x
  apply (j.comp ((δ⁻¹ : G) : Qb →+* Qb)).injective
  rw [PadicHodge.res_spec]
  simp [AlgEquiv.mul_apply, PadicHodge.res_spec]

theorem locTr_holds : CMFieldGaloisLemmas.LocTr := by
  intro l _ j δ k k' P hk
  ext γ
  show PadicHodge.res (j.comp ((δ⁻¹ : G) : Qb →+* Qb)) γ ∈ AutomorphyLiftingStatement.loc k' (δ • P) ↔ PadicHodge.res j γ ∈ AutomorphyLiftingStatement.loc k P
  rw [res_tr]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, (hk _).2 h2⟩
    have h3 := dec_conj rfl h1
    simpa [mul_assoc] using h3
  · rintro ⟨h1, h2⟩
    exact ⟨dec_conj' rfl h1, (hk _).1 h2⟩

end LocalFrameLemmas
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace LocalRepresentationContinuity

theorem ex_all {ι : Type} [Finite ι] (Q : ι → Fld → Prop)
    (mono : ∀ i (M M' : Fld), Gal M' ≤ Gal M → Q i M → Q i M')
    (h : ∀ i, ∃ M : Fld, FiniteDimensional ℚ M ∧ Q i M) :
    ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ i, Q i M := by
  choose M fM hM using h
  have : ∀ i, FiniteDimensional ℚ (M i) := fM
  exact ⟨⨆ i, M i, IntermediateField.finiteDimensional_iSup_of_finite,
    fun i => mono i _ _ (Gal_anti (le_iSup M i)) (hM i)⟩

theorem localSubgroup_mono_gal {l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {P : Ideal Zb} {M M' : Fld} (hG : Gal M' ≤ Gal M) :
    PadicHodge.localGaloisComap j M' P ≤ PadicHodge.localGaloisComap j M P :=
  Subgroup.comap_mono (inf_le_inf_left _ hG)

theorem cont_fld {l : ℕ} [Fact l.Prime] {m : ℕ} {N₁ : Fld} {P : Ideal Zb} {σ : Rep m (Ol l)}
    (fN : FiniteDimensional ℚ N₁) (hs : IsRep (loc N₁ P) σ) {r : ℝ} (hr : 0 < r) :
    ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ h ∈ Dec P ⊓ Gal M, ∀ a b, ‖((gen σ h).val - 1) a b‖ ≤ r := by
  have h1 : σ 1 = 1 := by
    have e := hs.1 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at e
    exact (mul_eq_left.1 e.symm)
  have hg1 : (gen σ 1).val = 1 := by simp [gen, h1]
  have hev : ∀ᶠ A in 𝓝 ((gen σ 1).val), ∀ a b, ‖(A - 1) a b‖ < r := by
    rw [hg1]
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    have hf : Continuous fun A : Matrix (Fin m) (Fin m) (Ql l) => ‖(A - 1) a b‖ :=
      ((continuous_id.sub continuous_const).matrix_elem a b).norm
    exact hf.continuousAt.eventually_lt continuousAt_const (by simpa using hr)
  obtain ⟨U, hU, h1U, hUs⟩ := mem_nhdsWithin.1 ((hs.2 1 (one_mem _)).eventually hev)
  obtain ⟨M, fM, hM⟩ := nhds_Gal (hU.mem_nhds h1U)
  refine ⟨N₁ ⊔ M, inferInstance, fun h hh a b => ?_⟩
  rw [Subgroup.mem_inf, Gal_sup, Subgroup.mem_inf] at hh
  exact (hUs ⟨hM hh.2.2, hh.1, hh.2.1⟩ a b).le

theorem normalClosure_finite_normal_le (M : Fld) [FiniteDimensional ℚ M] :
    FiniteDimensional ℚ (IntermediateField.normalClosure ℚ M Qb) ∧
      (Gal (IntermediateField.normalClosure ℚ M Qb)).Normal ∧
      Gal (IntermediateField.normalClosure ℚ M Qb) ≤ Gal M := by
  refine ⟨inferInstance, ?_, Gal_anti (IntermediateField.le_normalClosure M)⟩
  unfold CharactersWithLocalConditions.Gal
  exact (InfiniteGalois.normal_iff_isGalois _).2 (IsGalois.normalClosure ℚ M Qb)

end LocalRepresentationContinuity
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace NumberFieldChoiceExists
open FrameDataStatements

variable {l : ℕ} [Fact l.Prime] {n₀ mC Ks : ℕ}

def LocalStepCondition (D : Dat l n₀ mC Ks) (c₁ : ℕ) (x : D.W × Fin Ks) (M : Fld) : Prop :=
  PadicHodge.localGaloisComap (D.j x.1) M (D.Pw x.1) ≤ D.H x.1 ∧ ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧
    ∀ H' ≤ PadicHodge.localGaloisComap (D.j x.1) M (D.Pw x.1), IsOpen (H' : Set (PadicHodge.Γ l)) → ∀ E : Cf l, FiniteDimensional ℚ_[l] E →
      E₀ ≤ E → PeriodModule.StepCongruentAtDepth (D.S x.1 x.2) (D.C x.1) H' E (c₁ + 2)

def LocalCongruenceToOne (D : Dat l n₀ mC Ks) (c₁ : ℕ) (x : D.W × Fin (Ks + 1)) (M : Fld) : Prop :=
  ∀ h ∈ Dec (D.Pw x.1) ⊓ Gal M, ∀ a b, ‖((gen (D.X x.1 x.2) h).val - 1) a b‖ ≤ ‖(l : Ql l)‖ ^ (c₁ + 1)

def LocalTangentCondition (D : Dat l n₀ mC Ks) (R' : Rep (n₀ * mC) (Ol l)) (𝒞 : LocalRepCondition l (n₀ * mC)) (M : Fld) : Prop :=
  ∀ w (k : Fld), FiniteDimensional ℚ k → loc k (D.Pw w) ≤ Gal M →
    ∀ σ ∈ insert R' (Set.range (D.X w)), IsRep (loc k (D.Pw w)) σ ∧ 𝒞 k (D.Pw w) σ ∧
      𝒞.TanAt k (D.Pw w) σ (PerfectRingCohomology.deg l k (D.Pw w) * (n₀ * mC * (n₀ * mC - 1) / 2))

theorem localStepCondition_mono {D : Dat l n₀ mC Ks} {c₁ : ℕ} (x : D.W × Fin Ks) (M M' : Fld) (hG : Gal M' ≤ Gal M)
    (h : LocalStepCondition D c₁ x M) : LocalStepCondition D c₁ x M' := by
  obtain ⟨h1, E₀, fE, h2⟩ := h
  exact ⟨(LocalRepresentationContinuity.localSubgroup_mono_gal hG).trans h1, E₀, fE, fun H' hH => h2 H' (hH.trans (LocalRepresentationContinuity.localSubgroup_mono_gal hG))⟩

theorem qc_mono {D : Dat l n₀ mC Ks} {c₁ : ℕ} (x : D.W × Fin (Ks + 1)) (M M' : Fld) (hG : Gal M' ≤ Gal M)
    (h : LocalCongruenceToOne D c₁ x M) : LocalCongruenceToOne D c₁ x M' := fun g hg =>
  h g (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, hG (Subgroup.mem_inf.1 hg).2⟩)

theorem localTangentCondition_mono {D : Dat l n₀ mC Ks} {R' : Rep (n₀ * mC) (Ol l)} {𝒞 : LocalRepCondition l (n₀ * mC)} {M M' : Fld}
    (hG : Gal M' ≤ Gal M) (h : LocalTangentCondition D R' 𝒞 M) : LocalTangentCondition D R' 𝒞 M' := fun w k fk hk => h w k fk (hk.trans hG)

theorem familyAtDepth_mono {m : ℕ} {C : LocalRepCondition l m} {W : Type} {P : W → Ideal Zb} {r' r : W → Rep m (Ol l)} {c : ℕ}
    {M M' : Fld} (hG : Gal M' ≤ Gal M) (h : FamilyAtDepth C P r' r c M) : FamilyAtDepth C P r' r c M' := by
  intro ι _ v k hk
  exact h ι v k fun i => ⟨(hk i).1, (hk i).2.trans hG⟩

theorem exists_localStepCondition {D : Dat l n₀ mC Ks} {L : Fld} {R' R : Rep (n₀ * mC) (Ol l)} {ν' ν : HodgeTateWeightFamily l}
    {𝒞 : LocalRepCondition l (n₀ * mC)} {c₁ : ℕ} (hR : @PeriodModule.StepCongruentOnDeepGroups l _) (hD : FrameDataValid D L R' R ν' ν 𝒞 (c₁ + 2))
    (x : D.W × Fin Ks) : ∃ M : Fld, FiniteDimensional ℚ M ∧ LocalStepCondition D c₁ x M := by
  obtain ⟨H₁, hH₁, op, E₀, fE₀, hst⟩ :=
    hR n₀ mC (D.S x.1 x.2) (D.H x.1) (D.C x.1) (c₁ + 2) (c₁ + 2) ((hD.1 x.1).2.2.2.ok x.2)
  obtain ⟨k', -, fk', hk'⟩ := PadicHodge.sub_fld (hD.1 x.1).2.1 ⊥ op
  exact ⟨k', fk', hk'.trans hH₁, E₀, fE₀, fun H' hH op' E fE hE => hst H' (hH.trans hk') op' E fE hE⟩

theorem qc_ex {D : Dat l n₀ mC Ks} {L : Fld} {R' R : Rep (n₀ * mC) (Ol l)} {ν' ν : HodgeTateWeightFamily l}
    {𝒞 : LocalRepCondition l (n₀ * mC)} {c₁ : ℕ} (hD : FrameDataValid D L R' R ν' ν 𝒞 (c₁ + 2))
    (x : D.W × Fin (Ks + 1)) : ∃ M : Fld, FiniteDimensional ℚ M ∧ LocalCongruenceToOne D c₁ x M := by
  obtain ⟨N, fN, hN⟩ := hD.2.2.2.2.2.2.1
  have hr := (hN x.1 N fN inf_le_right (D.X x.1 x.2) (Set.mem_insert_of_mem _ ⟨x.2, rfl⟩)).1
  exact LocalRepresentationContinuity.cont_fld fN hr (pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) _)

theorem nfEx : NfEx := by
  intro l _ n₀ mC Ks D L R' R ν' ν 𝒞 c₁ N₀ hR hD fN₀
  have := D.fW
  obtain ⟨M2, f2, h2⟩ := LocalRepresentationContinuity.ex_all (LocalStepCondition D c₁) localStepCondition_mono (exists_localStepCondition hR hD)
  obtain ⟨M4, f4, h4⟩ := LocalRepresentationContinuity.ex_all (LocalCongruenceToOne D c₁) qc_mono (qc_ex hD)
  obtain ⟨M5, f5, h5⟩ := hD.2.2.2.2.1 (c₁ + 2)
  obtain ⟨M6, f6, h6⟩ := hD.2.2.2.2.2.1 (c₁ + 2)
  obtain ⟨M7, f7, h7⟩ := hD.2.2.2.2.2.2.1
  obtain ⟨M, fM, g0, g2, g4, g5, g6, g7⟩ : ∃ M : Fld, FiniteDimensional ℚ M ∧ Gal M ≤ Gal N₀ ∧ Gal M ≤ Gal M2 ∧
      Gal M ≤ Gal M4 ∧ Gal M ≤ Gal M5 ∧ Gal M ≤ Gal M6 ∧ Gal M ≤ Gal M7 := by
    refine ⟨N₀ ⊔ M2 ⊔ M4 ⊔ M5 ⊔ M6 ⊔ M7, inferInstance, ?_⟩
    simp only [Gal_sup]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro g hg <;> simp only [Subgroup.mem_inf] at hg <;> tauto
  obtain ⟨fNf, nNf, hNM⟩ := LocalRepresentationContinuity.normalClosure_finite_normal_le M
  refine ⟨IntermediateField.normalClosure ℚ M Qb, fNf, hNM.trans g0, nNf, fun w => ?_, fun w k => ?_,
    fun w k => qc_mono (w, k) _ _ (hNM.trans g4) (h4 (w, k)), familyAtDepth_mono (hNM.trans g5) h5,
    familyAtDepth_mono (hNM.trans g6) h6, localTangentCondition_mono (hNM.trans g7) h7⟩
  · exact (localStepCondition_mono (w, ⟨0, (hD.1 w).2.2.2.pos⟩) _ _ (hNM.trans g2) (h2 (w, ⟨0, (hD.1 w).2.2.2.pos⟩))).1
  · exact (localStepCondition_mono (w, k) _ _ (hNM.trans g2) (h2 (w, k))).2

end NumberFieldChoiceExists
end FramedDeformation
end
end
section

namespace FramedDeformation

theorem nfEx_holds : FrameDataStatements.NfEx := NumberFieldChoiceExists.nfEx

end FramedDeformation

end
section

open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation PadicHodge PH

noncomputable section
namespace FramedDeformation
namespace TwWfA

def conjEmb (L' : Fld) (γ : G) : L' →ₐ[ℚ] Qb := (γ⁻¹ : G).toAlgHom.comp L'.val

theorem mem_gal_conjEmb {L' : Fld} {γ g : G} : g ∈ Gal (conjEmb L' γ).fieldRange ↔ γ * g * γ⁻¹ ∈ Gal L' := by
  rw [mem_Gal, mem_Gal]
  constructor
  · intro h x hx
    have h1 := h (conjEmb L' γ ⟨x, hx⟩) ⟨⟨x, hx⟩, rfl⟩
    have h2 : (γ * g * γ⁻¹) x = γ (g (γ⁻¹ x)) := rfl
    rw [h2]
    have h3 : conjEmb L' γ ⟨x, hx⟩ = γ⁻¹ x := rfl
    rw [h3] at h1
    rw [h1]
    exact AlgEquiv.apply_symm_apply γ x
  · rintro h _ ⟨⟨x, hx⟩, rfl⟩
    have h1 := h x hx
    have h2 : (γ * g * γ⁻¹) x = γ (g (γ⁻¹ x)) := rfl
    have h3 : conjEmb L' γ ⟨x, hx⟩ = γ⁻¹ x := rfl
    show g (γ⁻¹ x) = γ⁻¹ x
    rw [h2] at h1
    calc g (γ⁻¹ x) = γ⁻¹ (γ (g (γ⁻¹ x))) := (AlgEquiv.symm_apply_apply γ _).symm
      _ = γ⁻¹ x := by rw [h1]

theorem fld_eq {k k' : Fld} (h : Gal k = Gal k') : k = k' := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup k, ← InfiniteGalois.fixedField_fixingSubgroup k']
  exact congrArg IntermediateField.fixedField h

theorem eq_conjEmb {L' k : Fld} {γ : G} (hk : ∀ g, g ∈ Gal k ↔ γ * g * γ⁻¹ ∈ Gal L') :
    k = (conjEmb L' γ).fieldRange :=
  fld_eq (Subgroup.ext fun g ↦ (hk g).trans mem_gal_conjEmb.symm)

theorem fd_conjEmb {L' : Fld} [FiniteDimensional ℚ L'] (γ : G) : FiniteDimensional ℚ (conjEmb L' γ).fieldRange :=
  LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField (conjEmb L' γ)).toLinearEquiv

theorem smul_max' {P : Ideal Zb} (s : G) (hP : P.IsMaximal) : (s • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb s)

theorem nat_mem_smul {P : Ideal Zb} (s : G) (l : ℕ) (h : (l : Zb) ∈ P) : (l : Zb) ∈ s • P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have e : s⁻¹ • (l : Zb) = l := map_natCast (MulSemiringAction.toRingHom G Zb s⁻¹) l
  rw [e]; exact h

theorem loc_conjEmb {l : ℕ} {L' Nf : Fld} (hN : (Gal Nf).Normal)
    (hNf : ∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → AutomorphyLiftingStatement.loc (kp L') P' ≤ Gal Nf)
    {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) (γ : G) :
    AutomorphyLiftingStatement.loc (conjEmb L' γ).fieldRange P ≤ Gal Nf := by
  intro g hg
  have hd : g • P = P := hg.1
  have h1 : γ * g * γ⁻¹ ∈ AutomorphyLiftingStatement.loc (kp L') (γ • P) := by
    refine ⟨?_, Gal_anti inf_le_left (mem_gal_conjEmb.1 hg.2)⟩
    show (γ * g * γ⁻¹) • γ • P = γ • P
    rw [mul_smul, mul_smul, inv_smul_smul, hd]
  have h2 := hN.conj_mem _ (hNf _ (smul_max' γ hP) (nat_mem_smul γ l hl) h1) γ⁻¹
  simpa [mul_assoc] using h2

end TwWfA
end FramedDeformation
end
end
section

open scoped Pointwise IntermediateField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation
namespace TwWfB

def EventuallyInCoefficientField {l : ℕ} [Fact l.Prime] (Q : Cf l → Prop) : Prop :=
  ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ ∀ E : Cf l, E₀ ≤ E → FiniteDimensional ℚ_[l] E → Q E

section
variable {l : ℕ} [Fact l.Prime]

theorem ev_and {Q₁ Q₂ : Cf l → Prop} (h1 : EventuallyInCoefficientField Q₁) (h2 : EventuallyInCoefficientField Q₂) : EventuallyInCoefficientField (fun E ↦ Q₁ E ∧ Q₂ E) := by
  obtain ⟨E₁, f₁, h₁⟩ := h1
  obtain ⟨E₂, f₂, h₂⟩ := h2
  exact ⟨E₁ ⊔ E₂, inferInstance, fun E hE fE ↦
    ⟨h₁ E (le_sup_left.trans hE) fE, h₂ E (le_sup_right.trans hE) fE⟩⟩

theorem ev_imp {Q Q' : Cf l → Prop} (h : EventuallyInCoefficientField Q) (hq : ∀ E, Q E → Q' E) : EventuallyInCoefficientField Q' := by
  obtain ⟨E₀, f₀, h₀⟩ := h
  exact ⟨E₀, f₀, fun E hE fE ↦ hq E (h₀ E hE fE)⟩

theorem ev_fin {I : Type} [Finite I] {Q : I → Cf l → Prop} (h : ∀ i, EventuallyInCoefficientField (Q i)) : EventuallyInCoefficientField (fun E ↦ ∀ i, Q i E) := by
  choose F hF hQ using h
  have : ∀ i, FiniteDimensional ℚ_[l] (F i) := hF
  exact ⟨⨆ i, F i, inferInstance, fun E hE fE i ↦ hQ i E ((le_iSup F i).trans hE) fE⟩

theorem ev_mem (x : Ql l) : EventuallyInCoefficientField (fun E : Cf l ↦ x ∈ E) :=
  ⟨ℚ_[l]⟮x⟯, IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x),
    fun _ hE _ ↦ hE (IntermediateField.mem_adjoin_simple_self ℚ_[l] x)⟩

theorem ev_ge (E₀ : Cf l) (h : FiniteDimensional ℚ_[l] E₀) : EventuallyInCoefficientField (fun E ↦ E₀ ≤ E) :=
  ⟨E₀, h, fun _ hE _ ↦ hE⟩

end

section
variable {l : ℕ} [Fact l.Prime] {n₀ mC Ks : ℕ} {D : FrameDataStatements.Dat l n₀ mC Ks} {L : Fld}
  {R' R : Rep (n₀ * mC) (Ol l)} {ν' ν : HodgeTateWeightFamily l} {𝒞 : LocalRepCondition l (n₀ * mC)} {c₁ : ℕ} {Nf L' : Fld}

theorem c_big [FiniteDimensional ℚ L'] (hDo : FrameDataStatements.FrameDataValid D L R' R ν' ν 𝒞 (c₁ + 2))
    (hDp : FrameDataStatements.Deep D R' R 𝒞 c₁ Nf)
    (hNf : ∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → AutomorphyLiftingStatement.loc (kp L') P' ≤ Gal Nf) :
    EventuallyInCoefficientField (l := l) (fun E ↦ ∀ w (k : Fld), FiniteDimensional ℚ k → (∃ γ : G, ∀ g, g ∈ Gal k ↔ γ * g * γ⁻¹ ∈ Gal L') →
      PeriodModule.Big (D.H w ⊓ PadicHodge.localGaloisComap (D.j w) k (D.Pw w)) E) := by
  have := D.fW
  have h1 : ∀ i : D.W × (L' →ₐ[ℚ] Qb),
      EventuallyInCoefficientField (l := l) (fun E ↦ ∀ γ : G, i.2 = TwWfA.conjEmb L' γ → PeriodModule.Big (PadicHodge.localGaloisComap (D.j i.1) i.2.fieldRange (D.Pw i.1)) E) := by
    rintro ⟨w, t⟩
    by_cases ht : ∃ γ : G, t = TwWfA.conjEmb L' γ
    · obtain ⟨γ, rfl⟩ := ht
      have := TwWfA.fd_conjEmb (L' := L') γ
      obtain ⟨E, fE, hB⟩ := SemistableCompatibility.FiniteExtContainingConjugates.exists_big (LarsenPink.isOpen_localGaloisSubgroup (hDo.1 w).2.1 (TwWfA.conjEmb L' γ).fieldRange)
      exact ⟨E, fE, fun E' hE' _ _ _ a ha δ ↦ hE' (hB a ha δ)⟩
    · exact ⟨⊥, inferInstance, fun _ _ _ γ e ↦ absurd ⟨γ, e⟩ ht⟩
  refine ev_imp (ev_fin h1) fun E hE w k _ ⟨γ, hk⟩ ↦ ?_
  have e := TwWfA.eq_conjEmb hk
  subst e
  have hb := hE (w, TwWfA.conjEmb L' γ) γ rfl
  have hle : PadicHodge.localGaloisComap (D.j w) (TwWfA.conjEmb L' γ).fieldRange (D.Pw w) ≤ D.H w := by
    refine le_trans ?_ (hDp.2.1 w)
    exact Subgroup.comap_mono (le_inf inf_le_left
      (TwWfA.loc_conjEmb hDp.1 hNf (hDo.1 w).1 (LarsenPink.Ind.mem (hDo.1 w).2.1) γ))
  exact fun a ha δ ↦ hb a (fun h hh ↦ ha h ⟨hle hh, hh⟩) δ

end

end TwWfB
end FramedDeformation
end
end
section

open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation
namespace TwWfC
open TwWfB

variable {l : ℕ} [Fact l.Prime] {n₀ mC Ks : ℕ} {D : FrameDataStatements.Dat l n₀ mC Ks} {L : Fld}
  {R' R : Rep (n₀ * mC) (Ol l)} {ν' ν : HodgeTateWeightFamily l} {𝒞 : LocalRepCondition l (n₀ * mC)} {c₁ : ℕ} {Nf : Fld}

theorem c_th : EventuallyInCoefficientField (l := l) (fun E ↦ ∀ w (k : Fin Ks) a, (D.S w k).bθ a ∈ E) := by
  have := D.fW
  exact ev_imp (ev_fin (I := D.W × Fin Ks × Fin n₀) fun i ↦ ev_mem ((D.S i.1 i.2.1).bθ i.2.2))
    fun _ h w k a ↦ h (w, k, a)

theorem eventually_auxCondition : EventuallyInCoefficientField (l := l) (fun E ↦ ∀ w (k : Fin Ks) i', (D.S w k).β i' ∈ E) := by
  have := D.fW
  exact ev_imp (ev_fin (I := D.W × Fin Ks × Fin (n₀ * mC)) fun i ↦ ev_mem ((D.S i.1 i.2.1).β i.2.2))
    fun _ h w k a ↦ h (w, k, a)

theorem deep_eventually_ready (hDp : FrameDataStatements.Deep D R' R 𝒞 c₁ Nf) :
    EventuallyInCoefficientField (l := l) (fun E ↦ ∀ w (k : Fin Ks), ∀ H' ≤ PadicHodge.localGaloisComap (D.j w) Nf (D.Pw w), IsOpen (H' : Set (PadicHodge.Γ l)) →
      PeriodModule.StepCongruentAtDepth (D.S w k) (D.C w) H' E (c₁ + 2)) := by
  have := D.fW
  refine ev_imp (ev_fin (I := D.W × Fin Ks) (Q := fun i E ↦ ∀ H' ≤ PadicHodge.localGaloisComap (D.j i.1) Nf (D.Pw i.1),
    IsOpen (H' : Set (PadicHodge.Γ l)) → PeriodModule.StepCongruentAtDepth (D.S i.1 i.2) (D.C i.1) H' E (c₁ + 2)) fun i ↦ ?_) fun _ h w k ↦ h (w, k)
  obtain ⟨E₀, f₀, h₀⟩ := hDp.2.2.1 i.1 i.2
  exact ⟨E₀, f₀, fun E hE fE H' hH ho ↦ h₀ H' hH ho E fE hE⟩

theorem c_gen (hDo : FrameDataStatements.FrameDataValid D L R' R ν' ν 𝒞 (c₁ + 2)) (hDp : FrameDataStatements.Deep D R' R 𝒞 c₁ Nf)
    (fNf : FiniteDimensional ℚ Nf) :
    EventuallyInCoefficientField (l := l) (fun E ↦ ∀ w k, ∀ h ∈ Dec (D.Pw w) ⊓ Gal Nf, ∀ a b,
      (gen (D.X w k) h).val a b ∈ Set.range ((↑) : OE E → Ql l)) := by
  have := D.fW
  refine ev_imp (ev_fin (I := D.W × Fin (Ks + 1)) (Q := fun i E ↦ ∀ h ∈ Dec (D.Pw i.1) ⊓ Gal Nf, ∀ a b,
    (gen (D.X i.1 i.2) h).val a b ∈ Set.range ((↑) : OE E → Ql l)) fun i ↦ ?_) fun _ h w k ↦ h (w, k)
  obtain ⟨w, k⟩ := i
  obtain ⟨hM, hI, -, -⟩ := hDo.1 w
  have hR : IsRep (AutomorphyLiftingStatement.loc Nf (D.Pw w)) (D.X w k) :=
    (hDp.2.2.2.2.2.2 w Nf fNf inf_le_right (D.X w k) (Set.mem_insert_of_mem _ ⟨k, rfl⟩)).1
  obtain ⟨hO, hm, hc⟩ := LarsenPink.isRepL hI hR
  obtain ⟨E, fE, hE⟩ := SemistableCompatibility.FiniteFieldOfDefinition.fld_of hO
    (ρ := fun γ ↦ ((PadicHodge.localPullbackRep (D.j w) (D.X w k) γ) : Matrix (Fin (n₀ * mC)) (Fin (n₀ * mC)) (PadicHodge.Qp l)))
    (fun a ha b hb ↦ by rw [hm a ha b hb, Units.val_mul]) hc
  refine ⟨E, fE, fun E' hE' _ h hh a b ↦ ?_⟩
  obtain ⟨γ, rfl⟩ := LarsenPink.res_surj hM hI hh.1
  have hγ : γ ∈ PadicHodge.localGaloisComap (D.j w) Nf (D.Pw w) := (LarsenPink.mem_localGaloisSubgroup_iff hI).2 hh.2
  exact ⟨⟨_, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hE' (hE γ hγ a b),
    AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 ((D.X w k (PadicHodge.res (D.j w) γ)).val a b).2⟩⟩, rfl⟩

theorem c_r {B : Finset ℕ} {a : G → Ql l} {r r' : G → BlockMatrix₃ (n₀ * mC) (Ql l)} (hP : Pair False L B a r r') :
    EventuallyInCoefficientField (l := l) (fun E ↦ ∀ g ∈ Gal (kp L), ∀ a b, r g a b ∈ Set.range ((↑) : OE E → Ql l) ∧
      r' g a b ∈ Set.range ((↑) : OE E → Ql l)) := by
  obtain ⟨E₀, f₀, h₀⟩ := hP.rat
  refine ⟨E₀, f₀, fun E hE _ g hg a b ↦ ?_⟩
  have h1 := ((h₀ g hg).2 a b)
  exact ⟨⟨⟨_, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hE (LocalLiftingRing.mem_coefficientRing_iff.1 h1.1).1, (LocalLiftingRing.mem_coefficientRing_iff.1 h1.1).2⟩⟩, rfl⟩,
    ⟨⟨_, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hE (LocalLiftingRing.mem_coefficientRing_iff.1 h1.2).1, (LocalLiftingRing.mem_coefficientRing_iff.1 h1.2).2⟩⟩, rfl⟩⟩

end TwWfC
end FramedDeformation
end
end
section

open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation
namespace TwWfD
open TwWfB

theorem c_fam {l : ℕ} [Fact l.Prime] {m : ℕ} {C : LocalRepCondition l m} {W : Type} [Finite W] {P : W → Ideal Zb}
    {r' r : W → Rep m (Ol l)} {c : ℕ} {Nf L' : Fld} [FiniteDimensional ℚ L']
    (hloc : ∀ w (γ : G), AutomorphyLiftingStatement.loc (TwWfA.conjEmb L' γ).fieldRange (P w) ≤ Gal Nf)
    (hF : FrameDataStatements.FamilyAtDepth C P r' r c Nf) : EventuallyInCoefficientField (l := l) (fun E ↦ FrameDataStatements.FamiliesOverCoefficientField E C P r' r c L') := by
  let T := {t : L' →ₐ[ℚ] Qb // ∃ γ : G, t = TwWfA.conjEmb L' γ}
  have : Fintype (W × T) := Fintype.ofFinite _
  obtain ⟨E₁, f₁, h₁⟩ := hF (W × T) (fun i ↦ i.1) (fun i ↦ i.2.1.fieldRange) (fun i ↦ by
    obtain ⟨w, t, γ, rfl⟩ := i
    exact ⟨TwWfA.fd_conjEmb γ, hloc w γ⟩)
  refine ⟨E₁, f₁, fun E hE fE ι _ v k hk ↦ ?_⟩
  obtain ⟨B, b, b', s, hD, hs⟩ := h₁ E hE fE
  choose γ hγ using fun i ↦ (hk i).2
  let f : ι → W × T := fun i ↦ (v i, ⟨TwWfA.conjEmb L' (γ i), γ i, rfl⟩)
  refine ⟨B, b, b', fun i ↦ s (f i), hD, fun i ↦ ?_⟩
  have e : k i = (TwWfA.conjEmb L' (γ i)).fieldRange := TwWfA.eq_conjEmb (hγ i)
  rw [e]
  exact hs (f i)

end TwWfD
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace BlockDiagonalFamilyLift
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem ker_max {B : CompleteNoetherianLocalAlgebra E} (bt : OPt B) {x : B.R} (hx : bt x = 0) : x ∈ maximalIdeal B.R := by
  by_contra h
  have hu : IsUnit x := (IsLocalRing.notMem_maximalIdeal).1 h
  have := hu.map bt
  rw [hx] at this
  exact not_isUnit_zero this

theorem pt_max {B : CompleteNoetherianLocalAlgebra E} (bt : OPt B) {x : B.R} (hx : x ∈ maximalIdeal B.R) :
    bt x ∈ maximalIdeal (OE E) := by
  by_contra h
  have hu : IsUnit (bt x) := (IsLocalRing.notMem_maximalIdeal).1 h
  have h1 : algebraMap (OE E) B.R (bt x) - x ∈ maximalIdeal B.R :=
    ker_max bt (by rw [map_sub, AlgHom.commutes]; simp)
  have h2 : algebraMap (OE E) B.R (bt x) ∈ maximalIdeal B.R := by
    simpa using Ideal.add_mem _ h1 hx
  exact (IsLocalRing.notMem_maximalIdeal).2 (hu.map (algebraMap (OE E) B.R)) h2

theorem red_of {B : CompleteNoetherianLocalAlgebra E} (bt : OPt B) (r : B.R) (o : OE E) (h : bt r - o ∈ maximalIdeal (OE E)) :
    r - algebraMap (OE E) B.R o ∈ maximalIdeal B.R := by
  have e : r - algebraMap (OE E) B.R o = (r - algebraMap (OE E) B.R (bt r)) +
      algebraMap (OE E) B.R (bt r - o) := by rw [map_sub]; ring
  rw [e]
  refine Ideal.add_mem _ (ker_max bt (by rw [map_sub, AlgHom.commutes]; simp)) ?_
  exact B.lam _ (mem_lam.1 h)

theorem lft_fromBlocks_diagonal {L' : Fld} {a₀ : G → OE E} {rE' : G → BlockMatrix₃ m (OE E)} {H : Subgroup G} (hH : H ≤ Gal L')
    {B : CompleteNoetherianLocalAlgebra E} (X Y : Rep m B.R) (hX : IsHom H X) (hY : IsHom H Y) (hX1 : X 1 = 1) (hY1 : Y 1 = 1)
    (hXc : Cont H (maximalIdeal B.R) X) (hYc : Cont H (maximalIdeal B.R) Y) (bt : OPt B)
    (hr : ∀ g ∈ H, ∀ i j, bt (Matrix.fromBlocks (X g).val 0 0 (Y g).val i j) - rE' g i j ∈ maximalIdeal (OE E)) :
    IsContinuousLift False L' a₀ rE' H B (fun g => Matrix.fromBlocks (X g).val 0 0 (Y g).val) := by
  refine ⟨⟨fun g hg g' hg' => ?_, ?_, fun g _ _ => ⟨Matrix.toBlocks_fromBlocks₁₂ _ _ _ _,
    Matrix.toBlocks_fromBlocks₂₁ _ _ _ _⟩, fun g hg hn => absurd (hH hg) hn, fun h => h.elim⟩,
    EndFamilyBlockContinuity.fromBlocks_diagonal_sub_one_mem_pow _ H X Y hXc hYc, fun g hg i j => red_of bt _ _ (hr g hg i j)⟩
  · rw [hX g hg g' hg', hY g hg g' hg', Units.val_mul, Units.val_mul, Matrix.fromBlocks_multiply]
    simp
  · rw [hX1, hY1]; simp

theorem blockCondition_congr (C : LocalRepCondition l m) {k : Fld} {P : Ideal Zb} {σ σ' : G → BlockMatrix₃ m (Ql l)}
    (h : ∀ g ∈ AutomorphyLiftingStatement.loc k P, σ g = σ' g) : C.up2 k P σ → C.up2 k P σ' := by
  rintro ⟨⟨ρ₁, h₁, c₁⟩, ρ₂, h₂, c₂⟩
  exact ⟨⟨ρ₁, fun g hg => (h₁ g hg).trans (by rw [h g hg]), c₁⟩, ρ₂, fun g hg => (h₂ g hg).trans (by rw [h g hg]), c₂⟩

theorem familyJoiningPoints_of_lifts (hE : FiniteDimensional ℚ_[l] E) {L' : Fld} {a₀ : G → OE E} {rE' : G → BlockMatrix₃ m (OE E)}
    {ι : Type} {P : ι → Ideal Zb} {Rp : CompleteNoetherianLocalAlgebra E} {ρ : ι → G → BlockMatrix₃ m Rp.R}
    (hloc : IsLoc False L' a₀ rE' (fun i => AutomorphyLiftingStatement.loc L' (P i)) Rp ρ) (C : LocalRepCondition l m) (J : Ideal Rp.R)
    (hJV : ∀ y : Pt Rp, y ∈ V Rp J ↔ ∀ i, C.up2 L' (P i) fun g => (ρ i g).map y) (c₁ : ℕ)
    (B : CompleteNoetherianLocalAlgebra E) (hdom : IsDomain B.R) (σ : ι → G → BlockMatrix₃ m B.R)
    (hσ : ∀ i, IsContinuousLift False L' a₀ rE' (AutomorphyLiftingStatement.loc L' (P i)) B (σ i)) (bt bt' : OPt B) (y y' : OPt Rp)
    (hv : ∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), (σ i g).map bt = (ρ i g).map y ∧ (σ i g).map bt' = (ρ i g).map y')
    (hc : ∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), ∀ s u, (σ i g - 1) s u ∈ Ideal.span {(l : B.R) ^ c₁})
    (hz : ∀ (z : Pt B) i, C.up2 L' (P i) fun g => (σ i g).map z) :
    LiftChainLocalSteps.FamilyJoiningPoints Rp ρ (fun i => AutomorphyLiftingStatement.loc L' (P i)) J c₁ y y' := by
  obtain ⟨φ, hφ, -⟩ := hloc.2 B σ hσ
  have hm : ∀ (w : B.R →ₐ[OE E] Ql l) i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), (ρ i g).map (w.comp φ) = (σ i g).map w := by
    intro w i g hg
    rw [← hφ i g hg, Matrix.map_map]; rfl
  have hmO : ∀ (w : OPt B) i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), (ρ i g).map (w.comp φ) = (σ i g).map w := by
    intro w i g hg
    rw [← hφ i g hg, Matrix.map_map]; rfl
  refine ⟨B, φ, bt, bt', hdom, ?_, fun i g hg s u => ?_, ?_, ?_⟩
  · exact KernelBoundLargeness.kerLe l E Rp B J φ bt hE hdom fun z =>
      (hJV _).2 fun i => blockCondition_congr C (fun g hg => (hm z i g hg).symm) (hz z i)
  · rw [hφ i g hg]; exact hc i g hg s u
  · exact LiftPushforwardPoints.ptEq l m False L' E a₀ rE' ι _ Rp ρ _ _ hE hloc fun i g hg => by
      rw [hmO bt i g hg, (hv i g hg).1]
  · exact LiftPushforwardPoints.ptEq l m False L' E a₀ rE' ι _ Rp ρ _ _ hE hloc fun i g hg => by
      rw [hmO bt' i g hg, (hv i g hg).2]

end BlockDiagonalFamilyLift
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace FamilyBlockModel
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

def bl {A : Type} (s : Bool) (M : BlockMatrix₃ m A) : Matrix (Fin m) (Fin m) A := if s then M.toBlocks₁₁ else M.toBlocks₂₂

def DiagonalBlocksConjugate {ι : Type} (L' : Fld) (P : ι → Ideal Zb) (Rp : CompleteNoetherianLocalAlgebra E) (ρ : ι → G → BlockMatrix₃ m Rp.R) (δ : ι → Bool → G)
    (β : ι → Bool → GL (Fin m) (OE E)) (σ : ι → Bool → Rep m (Ol l)) (y : OPt Rp) : Prop :=
  ∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), ∀ s : Bool,
    (bl s ((ρ i g).map y)).map ((↑) : OE E → Ql l) * (β i s).val.map ((↑) : OE E → Ql l) =
      (β i s).val.map ((↑) : OE E → Ql l) * (gen (σ i s) ((δ i s)⁻¹ * g * δ i s)).val

theorem blk_eq {B' : CompleteNoetherianLocalAlgebra E} (X : Rep m B'.R) (bt : OPt B') (g : G) (T : Matrix (Fin m) (Fin m) (OE E))
    (β : GL (Fin m) (OE E)) (Nm : GL (Fin m) (Ql l))
    (hX : push (((OE E).subtype).comp (bt : B'.R →+* OE E)) X g =
      Matrix.GeneralLinearGroup.map (OE E).subtype β * Nm * (Matrix.GeneralLinearGroup.map (OE E).subtype β)⁻¹)
    (hT : T.map ((↑) : OE E → Ql l) * β.val.map ((↑) : OE E → Ql l) = β.val.map ((↑) : OE E → Ql l) * Nm.val) :
    (X g).val.map bt = T := by
  have hinj : Function.Injective (fun M : Matrix (Fin m) (Fin m) (OE E) => M.map ((↑) : OE E → Ql l)) :=
    fun M N h => by ext i j; exact congrFun (congrFun h i) j
  apply hinj
  have e1 : ((X g).val.map bt).map ((↑) : OE E → Ql l) =
      (push (((OE E).subtype).comp (bt : B'.R →+* OE E)) X g).val := by ext i j; rfl
  have e2 : ((Matrix.GeneralLinearGroup.map (OE E).subtype β : GL (Fin m) (Ql l)) : Matrix (Fin m) (Fin m) (Ql l)) =
      β.val.map ((↑) : OE E → Ql l) := by ext i j; rfl
  show ((X g).val.map bt).map ((↑) : OE E → Ql l) = T.map ((↑) : OE E → Ql l)
  rw [e1, hX, Units.val_mul, Units.val_mul, e2, ← hT, Matrix.mul_assoc, ← e2, Units.mul_inv, Matrix.mul_one]

theorem xf_one_eq_one {B B' : CompleteNoetherianLocalAlgebra E} (A : GL (Fin m) B'.R) (ι : B.R →ₐ[OE E] B'.R) {s : Rep m B.R} {δ : G}
    {H : Subgroup G} (hsH : IsHom H s) : EndFamilyBlock.xf A ι s δ 1 = 1 := by
  unfold EndFamilyBlock.xf
  rw [show δ⁻¹ * 1 * δ = 1 by group, show push (ι : B.R →+* B'.R) s 1 = 1 by
    rw [push, LocalLiftingRing.IsHom.one hsH, map_one]]
  group

end FamilyBlockModel
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace EndFamilySide
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem side {B B' : CompleteNoetherianLocalAlgebra E} (ιB : B.R →ₐ[OE E] B'.R) {ι : Type} {L' : Fld} {P : ι → Ideal Zb} {Rp : CompleteNoetherianLocalAlgebra E}
    {ρ : ι → G → BlockMatrix₃ m Rp.R} {a₀ : G → OE E} {rE' : G → BlockMatrix₃ m (OE E)}
    (hloc : IsLoc False L' a₀ rE' (fun i => AutomorphyLiftingStatement.loc L' (P i)) Rp ρ)
    (kk : ι → Bool → Fld) (Q : ι → Bool → Ideal Zb) (δ : ι → Bool → G) (hP : ∀ i s, P i = δ i s • Q i s)
    (hkk : ∀ i s g, g ∈ Gal (kk i s) ↔ δ i s * g * (δ i s)⁻¹ ∈ Gal L')
    (A : ι → Bool → GL (Fin m) B'.R) (s : ι → Bool → Rep m B.R) (w : OPt B') (bs : OPt B) (hw : w.comp ιB = bs)
    (βw : ι → Bool → GL (Fin m) (OE E)) (σw : ι → Bool → Rep m (Ol l))
    (hpt : ∀ i u, IsPt (AutomorphyLiftingStatement.loc (kk i u) (Q i u)) (s i u) (bs.pt : B.R →+* Ql l) (σw i u))
    (hA : ∀ i u, Matrix.GeneralLinearGroup.map (((OE E).subtype).comp (w : B'.R →+* OE E)) (A i u) =
      Matrix.GeneralLinearGroup.map (OE E).subtype (βw i u))
    (yw : OPt Rp) (hMd : FamilyBlockModel.DiagonalBlocksConjugate L' P Rp ρ δ βw σw yw) :
    ∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), (Matrix.fromBlocks (EndFamilyBlock.xf (A i true) ιB (s i true) (δ i true) g).val 0 0
      (EndFamilyBlock.xf (A i false) ιB (s i false) (δ i false) g).val).map w = (ρ i g).map yw := by
  intro i g hg
  have hev := (hloc.1 i).gh.ev g hg (Subgroup.mem_inf.1 hg).2
  have z12 : ((ρ i g).map yw).toBlocks₁₂ = 0 := by
    ext a b
    have := congrFun (congrFun hev.1 a) b
    simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.zero_apply] at this ⊢
    simp [this]
  have z21 : ((ρ i g).map yw).toBlocks₂₁ = 0 := by
    ext a b
    have := congrFun (congrFun hev.2 a) b
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply] at this ⊢
    simp [this]
  rw [← Matrix.fromBlocks_toBlocks ((ρ i g).map yw), Matrix.fromBlocks_map, z12, z21]
  congr 1
  · exact FamilyBlockModel.blk_eq _ w g _ (βw i true) _
      (EndFamilyBlock.xf_point_eq_conj (A i true) ιB (hP i true) (hkk i true) w bs (σw i true) (βw i true) hw (hpt i true) (hA i true) g hg)
      (by simpa [FamilyBlockModel.bl] using hMd i g hg true)
  · simp
  · simp
  · exact FamilyBlockModel.blk_eq _ w g _ (βw i false) _
      (EndFamilyBlock.xf_point_eq_conj (A i false) ιB (hP i false) (hkk i false) w bs (σw i false) (βw i false) hw (hpt i false) (hA i false) g hg)
      (by simpa [FamilyBlockModel.bl] using hMd i g hg false)

end EndFamilySide
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace EndFamily
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem fam_end (hE : FiniteDimensional ℚ_[l] E) (C : LocalRepCondition l m) (hInv : C.Inv) (hTr : C.Tr) {L' : Fld}
    (hL' : FiniteDimensional ℚ L') {a₀ : G → OE E} {rE' : G → BlockMatrix₃ m (OE E)} {ι : Type} {P : ι → Ideal Zb}
    {Rp : CompleteNoetherianLocalAlgebra E} {ρ : ι → G → BlockMatrix₃ m Rp.R} (hloc : IsLoc False L' a₀ rE' (fun i => AutomorphyLiftingStatement.loc L' (P i)) Rp ρ)
    (J : Ideal Rp.R) (hJV : ∀ y : Pt Rp, y ∈ V Rp J ↔ ∀ i, C.up2 L' (P i) fun g => (ρ i g).map y)
    {c₁ c : ℕ} (hc : c₁ ≤ c) (kk : ι → Bool → Fld) (Q : ι → Bool → Ideal Zb) (δ : ι → Bool → G)
    (hP : ∀ i s, P i = δ i s • Q i s) (hkk : ∀ i s g, g ∈ Gal (kk i s) ↔ δ i s * g * (δ i s)⁻¹ ∈ Gal L')
    (hkf : ∀ i s, FiniteDimensional ℚ (kk i s)) (σ₀ σ₁ : ι → Bool → Rep m (Ol l))
    (hF : TwWSt1.FamAt E C kk Q c σ₀ σ₁) (β β' : ι → Bool → GL (Fin m) (OE E))
    (hββ : ∀ i s a b, ((β' i s).val - (β i s).val) a b ∈ maximalIdeal (OE E))
    (y y' : OPt Rp) (hy : FamilyBlockModel.DiagonalBlocksConjugate L' P Rp ρ δ β σ₀ y) (hy' : FamilyBlockModel.DiagonalBlocksConjugate L' P Rp ρ δ β' σ₁ y') :
    LiftChainLocalSteps.FamilyJoiningPoints Rp ρ (fun i => AutomorphyLiftingStatement.loc L' (P i)) J c₁ y y' := by
  obtain ⟨B, b, b', s, _, hs⟩ := hF
  obtain ⟨x, hx⟩ := (LocalLiftingRing.oEx l E hE).2.1
  obtain ⟨B', ιB, t, hdom', ht, hpt⟩ := ChainStatements.pSer_holds l E B hE ‹_›
  obtain ⟨bt, hbt, hbt0⟩ := hpt b 0 (by simp)
  obtain ⟨bt', hbt', hbtx⟩ := hpt b' x hx.1
  choose D hDe using fun i u => ResidualCongruenceQuotient.exD (U := β i u) (W := β' i u) hx (fun a b => hββ i u a b)
  choose Kt hKt using fun i u => ConjugationIdentities.exK (B' := B') (D i u) ht
  let A : ι → Bool → GL (Fin m) B'.R := fun i u => Kt i u * Matrix.GeneralLinearGroup.map (algebraMap (OE E) B'.R) (β i u)
  have hA0 : ∀ i u, Matrix.GeneralLinearGroup.map (((OE E).subtype).comp (bt : B'.R →+* OE E)) (A i u) =
      Matrix.GeneralLinearGroup.map (OE E).subtype (β i u) := by
    intro i u
    apply Units.ext
    rw [ConjugationIdentities.map_A bt (D i u) (β i u) t (Kt i u) (hKt i u), hbt0]
    ext a b; simp
  have hA1 : ∀ i u, Matrix.GeneralLinearGroup.map (((OE E).subtype).comp (bt' : B'.R →+* OE E)) (A i u) =
      Matrix.GeneralLinearGroup.map (OE E).subtype (β' i u) := by
    intro i u
    apply Units.ext
    have e : (1 + ((x : OE E) : Ql l) • (D i u).map (OE E).subtype) = (1 + x • D i u).map (OE E).subtype := by
      ext a b; by_cases hab : a = b <;> simp [hab]
    rw [ConjugationIdentities.map_A bt' (D i u) (β i u) t (Kt i u) (hKt i u), hbtx, e, ← Matrix.map_mul, ← hDe,
      Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    rfl
  have hv : ∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i),
      (Matrix.fromBlocks (EndFamilyBlock.xf (A i true) ιB (s i true) (δ i true) g).val 0 0
        (EndFamilyBlock.xf (A i false) ιB (s i false) (δ i false) g).val).map bt = (ρ i g).map y ∧
      (Matrix.fromBlocks (EndFamilyBlock.xf (A i true) ιB (s i true) (δ i true) g).val 0 0
        (EndFamilyBlock.xf (A i false) ιB (s i false) (δ i false) g).val).map bt' = (ρ i g).map y' := fun i g hg =>
    ⟨EndFamilySide.side ιB hloc kk Q δ hP hkk A s bt b hbt β σ₀ (fun i u => (hs i u).2.2.2.1) hA0 y hy i g hg,
     EndFamilySide.side ιB hloc kk Q δ hP hkk A s bt' b' hbt' β' σ₁ (fun i u => (hs i u).2.2.2.2.1) hA1 y' hy' i g hg⟩
  refine BlockDiagonalFamilyLift.familyJoiningPoints_of_lifts hE hloc C J hJV c₁ B' hdom' _ (fun i => ?_) bt bt' y y' hv (fun i g hg => ?_) (fun z i => ?_)
  · refine BlockDiagonalFamilyLift.lft_fromBlocks_diagonal (fun g hg => (Subgroup.mem_inf.1 hg).2) _ _
      (EndFamilyBlock.conjugatedBlock_mul _ ιB (hP i true) (hkk i true) (hs i true).1)
      (EndFamilyBlock.conjugatedBlock_mul _ ιB (hP i false) (hkk i false) (hs i false).1)
      (FamilyBlockModel.xf_one_eq_one _ ιB (hs i true).1) (FamilyBlockModel.xf_one_eq_one _ ιB (hs i false).1)
      (EndFamilyBlockContinuity.cont_conjugatedBlock _ ιB (hP i true) (hkk i true) (hs i true).2.1)
      (EndFamilyBlockContinuity.cont_conjugatedBlock _ ιB (hP i false) (hkk i false) (hs i false).2.1) bt (fun g hg a b => ?_)
    have e := congrFun (congrFun (hv i g hg).1 a) b
    rw [Matrix.map_apply] at e
    rw [e, Matrix.map_apply]
    simpa [map_sub] using BlockDiagonalFamilyLift.pt_max y ((hloc.1 i).red g hg a b)
  · intro a b
    rw [EndFamilyBlockContinuity.fromBlocks_diagonal_sub_one₂]
    have hle : Ideal.span {(l : B'.R) ^ c} ≤ Ideal.span {(l : B'.R) ^ c₁} :=
      Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ hc)
    exact EndFamilyBlockContinuity.fromBlocks_diagonal_mem_ideal _ _ _ (fun a b => hle (EndFamilyBlock.xf_sub_one_mem_span_pow _ ιB (hP i true) (hkk i true) (hs i true).2.2.1 g hg a b))
      (fun a b => hle (EndFamilyBlock.xf_sub_one_mem_span_pow _ ιB (hP i false) (hkk i false) (hs i false).2.2.1 g hg a b)) a b
  · obtain ⟨ρ₁, h₁, c₁'⟩ := EndFamilyBlockContinuity.exists_rep_eq_xf_map_point C hInv hTr (A i true) ιB (hP i true) (hkk i true) (hkf i true) hL'
      (hs i true).2.2.2.2.2 z
    obtain ⟨ρ₂, h₂, c₂'⟩ := EndFamilyBlockContinuity.exists_rep_eq_xf_map_point C hInv hTr (A i false) ιB (hP i false) (hkk i false) (hkf i false) hL'
      (hs i false).2.2.2.2.2 z
    refine ⟨⟨ρ₁, fun g hg => ?_, c₁'⟩, ρ₂, fun g hg => ?_, c₂'⟩
    · rw [h₁ g hg]; ext a b; rfl
    · rw [h₂ g hg]; ext a b; rfl

end EndFamily
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace LiftFamilyExists

theorem endFamilies_holds : TwWSt1.EndFamilies := by
  intro l _ n₀ mC ι _ E Ks F L L' B a r r' R R' ν ν' 𝒞 c c₁ P a₀ rE rE' Rp ρ y₀ y₁ hOk J hJV
  obtain ⟨h1, hc, -, -, -, -, -, -, hper, -, hMR', hMR, hββ, hF0, hF1, -, -⟩ := hOk
  obtain ⟨-, -, -, -, hInv, hTr, -, -, -, -, hFd, hE, -, -, -, -, -, -, hloc, hy⟩ := h1
  have hL' : FiniteDimensional ℚ L' := hFd.1.fd
  have hcc : c₁ ≤ c := by omega
  have hP : ∀ i s, P i = F.δ i s • F.Pw (F.w i s) := fun i s => (hper i s).1
  have hkk : ∀ i s g, g ∈ Gal (F.kk i s) ↔ F.δ i s * g * (F.δ i s)⁻¹ ∈ Gal L' :=
    fun i s => (hper i s).2.2.2.2.2.2.2
  have hkf : ∀ i s, FiniteDimensional ℚ (F.kk i s) := fun i s => (hper i s).2.2.2.2.2.2.1
  have hmd : ∀ (k : Fin (Ks + 1)) (y : OPt Rp), TwWSt1.PointDiagonalBlocksConjugate L' P Rp ρ F.δ F.β (fun i s => F.X (F.w i s) k) y →
      FamilyBlockModel.DiagonalBlocksConjugate L' P Rp ρ F.δ F.β (fun i s => F.X (F.w i s) k) y := by
    intro k y h i g hg s
    cases s
    · exact (h i g hg).2
    · exact (h i g hg).1
  refine ⟨fun y hyM => ?_, fun y hyM => ?_⟩
  · refine EndFamily.fam_end hE 𝒞 hInv hTr hL' hloc J hJV hcc F.kk _ F.δ hP hkk hkf _ _ hF0 F.β F.β
      (fun i s a b => by simp) y₀ y (fun i g hg s => ?_) (hmd 0 y hyM)
    rw [(hy i g hg).1]
    cases s
    · exact (hMR' i g hg).2
    · exact (hMR' i g hg).1
  · refine EndFamily.fam_end hE 𝒞 hInv hTr hL' hloc J hJV hcc F.kk _ F.δ hP hkk hkf _ _ hF1 F.β F.β₁
      hββ y y₁ (hmd (Fin.last Ks) y hyM) (fun i g hg s => ?_)
    rw [(hy i g hg).2]
    cases s
    · exact (hMR i g hg).2
    · exact (hMR i g hg).1

end LiftFamilyExists
end FramedDeformation

end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace ContinuousIntegralLift
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem normLt : ‖(l : Ql l)‖ < 1 := by
  have e1 : (l : Ql l) = algebraMap ℚ_[l] (Ql l) (l : ℚ_[l]) := by simp
  rw [e1, PadicAlgCl.norm_extends (p := l) _, Padic.norm_p]
  have : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  exact inv_lt_one_of_one_lt₀ this

theorem contX {K D : Subgroup G} {X : Rep m (Ol l)} (hX : IsRep K X) (δ : G)
    (hK : ∀ g ∈ D, δ⁻¹ * g * δ ∈ K) {ε : ℝ} (hε : 0 < ε) : ∃ N : Fld, FiniteDimensional ℚ N ∧
    ∀ g ∈ D, g ∈ Gal N → ∀ a b, ‖((gen X (δ⁻¹ * g * δ)).val - 1) a b‖ ≤ ε := by
  let S : Set (Matrix (Fin m) (Fin m) (Ql l)) := ⋂ a, ⋂ b, {M | ‖(M - 1) a b‖ < ε}
  have hS : IsOpen S := isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
    isOpen_lt ((continuous_id.sub continuous_const).matrix_elem a b).norm continuous_const
  have h1 : (gen X 1).val ∈ S := by
    rw [DualBlockOrthogonality.genOne hX]; simp only [S, Set.mem_iInter, Set.mem_ofPred_eq, sub_self]; intro a b; simpa using hε
  have hw := (hX.2 1 K.one_mem).preimage_mem_nhdsWithin (hS.mem_nhds h1)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hw
  obtain ⟨N, hN, hg⟩ := ConjugationPushforward.krull_conj δ hu
  refine ⟨N, hN, fun g hgD hgN a b => ?_⟩
  have := hsub ⟨hg g hgN, hK g hgD⟩
  simp only [S, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq] at this
  exact (this a b).le


section
variable {D : Subgroup G} {K : Bool → Subgroup G} {β : Bool → GL (Fin m) (OE E)} {X : Bool → Rep m (Ol l)}
  {δ : Bool → G} {e : ℕ} (hM : FrameBlockSmall.HasIntegralConjugates D β X δ e)

theorem isIntegralLift_of_residually_trivial (hX : ∀ s, IsRep (K s) (X s)) (hK : ∀ s, ∀ g ∈ D, (δ s)⁻¹ * g * δ s ∈ K s) {L' : Fld}
    (hDL : D ≤ Gal L') (he : 0 < e) {a₀ : G → OE E} {r₀ : G → BlockMatrix₃ m (OE E)}
    (hr₀ : ∀ g ∈ D, ∀ a b, ‖(((r₀ g - 1) a b : OE E) : Ql l)‖ < 1) :
    IsIntegralLift False L' a₀ r₀ D (FrameBlockSmall.sg hM) where
  gh :=
    { hom := fun g hg h hh => by
        rw [FrameBlockSmall.sg, FrameBlockSmall.sg, FrameBlockSmall.sg, Matrix.fromBlocks_multiply, FrameBlockSmall.integralConjugate_mul hM hX hK true hg hh,
          FrameBlockSmall.integralConjugate_mul hM hX hK false hg hh]
        simp
      one := by rw [FrameBlockSmall.sg, FrameBlockSmall.integralConjugate_one hM hX, FrameBlockSmall.integralConjugate_one hM hX, Matrix.fromBlocks_one]
      ev := fun g _ _ => by simp [FrameBlockSmall.sg]
      od := fun g hg hn => absurd (hDL hg) hn
      orth := fun h => h.elim }
  cont := fun ε hε => by
    obtain ⟨N₁, f₁, h₁⟩ := contX (hX true) (δ true) (hK true) hε
    obtain ⟨N₂, f₂, h₂⟩ := contX (hX false) (δ false) (hK false) hε
    refine ⟨N₁ ⊔ N₂, IntermediateField.finiteDimensional_sup N₁ N₂, fun g hg hgN i j => ?_⟩
    have g₁ : g ∈ Gal N₁ := ConjugationPushforward.gal_anti le_sup_left hgN
    have g₂ : g ∈ Gal N₂ := ConjugationPushforward.gal_anti le_sup_right hgN
    refine FrameBlockSmall.sg_sub_one_of_bk_sub_one hM (fun x : OE E => ‖(x : Ql l)‖ ≤ ε) g (by simpa using hε.le) ?_ i j
    intro s a b
    cases s
    · exact FrameBlockSmall.norm_integralConjugate_sub_one_le hM false hg hε.le (h₂ g hg g₂) a b
    · exact FrameBlockSmall.norm_integralConjugate_sub_one_le hM true hg hε.le (h₁ g hg g₁) a b
  red := fun g hg i j => by
    have e1 : FrameBlockSmall.sg hM g i j - r₀ g i j = (FrameBlockSmall.sg hM g - 1) i j - (r₀ g - 1) i j := by
      simp only [Matrix.sub_apply]; ring
    have hl : ‖(l : Ql l)‖ ^ e < 1 := pow_lt_one₀ (norm_nonneg _) normLt he.ne'
    have hs : ‖(((FrameBlockSmall.sg hM g - 1) i j : OE E) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ e :=
      FrameBlockSmall.sg_sub_one_of_bk_sub_one hM (fun x : OE E => ‖(x : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ e) g (by simp)
        (fun s a b => IntegralMatrixConjNormBound.spanNorm ((FrameBlockSmall.bk_intertwines_and_sub_one_mem hM s hg).2 a b)) i j
    rw [e1]
    show ‖(OE E).subtype (_ - _)‖ < 1
    rw [map_sub, sub_eq_add_neg]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hs.trans_lt hl) ?_)
    rw [norm_neg]; exact hr₀ g hg i j

end
end ContinuousIntegralLift
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace GenericNearConjugate
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem optSpan {B : CompleteNoetherianLocalAlgebra E} (b : OPt B) {c : ℕ} {x : B.R} (hx : x ∈ Ideal.span {(l : B.R) ^ c}) :
    b x ∈ Ideal.span {(l : OE E) ^ c} := by
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  exact Ideal.mem_span_singleton'.2 ⟨b u, by simp⟩

theorem genNear {B : CompleteNoetherianLocalAlgebra E} (b : OPt B) {H : Subgroup G} {s : Rep m B.R} {R' : Rep m (Ol l)} {c : ℕ}
    (hs : ∀ g ∈ H, ∀ a a', ((s g).val - 1) a a' ∈ Ideal.span {(l : B.R) ^ c})
    (hpt : IsPt H s (b.pt : B.R →+* Ql l) R') {h : G} (hh : h ∈ H) (a a' : Fin m) :
    ‖((gen R' h).val - 1) a a'‖ ≤ ‖(l : Ql l)‖ ^ c := by
  have e1 : (gen R' h).val = (s h).val.map (b.pt : B.R →+* Ql l) := by rw [← hpt h hh]; rfl
  have e2 : ((s h).val.map (b.pt : B.R →+* Ql l) - 1) a a' = ((b (((s h).val - 1) a a') : OE E) : Ql l) := by
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp [OPt.pt] <;> rfl
  rw [e1, e2]
  exact IntegralMatrixConjNormBound.spanNorm (optSpan b (hs h hh a a'))

theorem coe_sub_one_inl_inl (M : BlockMatrix₃ m (OE E)) (a b : Fin m) :
    (((M - 1) (Sum.inl a) (Sum.inl b) : OE E) : Ql l) = (M.toBlocks₁₁.map ((↑) : OE E → Ql l) - 1) a b := by
  rw [← FrameBlockSmall.coeSub1]; simp [Matrix.toBlocks₁₁, Matrix.one_apply]

theorem coe_sub_one_inr_inr (M : BlockMatrix₃ m (OE E)) (a b : Fin m) :
    (((M - 1) (Sum.inr a) (Sum.inr b) : OE E) : Ql l) = (M.toBlocks₂₂.map ((↑) : OE E → Ql l) - 1) a b := by
  rw [← FrameBlockSmall.coeSub1]; simp [Matrix.toBlocks₂₂, Matrix.one_apply]

theorem sub_one_inl_inr (M : BlockMatrix₃ m (OE E)) (a b : Fin m) : (M - 1) (Sum.inl a) (Sum.inr b) = M.toBlocks₁₂ a b := by
  simp [Matrix.toBlocks₁₂]

theorem sub_one_inr_inl (M : BlockMatrix₃ m (OE E)) (a b : Fin m) : (M - 1) (Sum.inr a) (Sum.inl b) = M.toBlocks₂₁ a b := by
  simp [Matrix.toBlocks₂₁]

theorem conjNear {N : Matrix (Fin m) (Fin m) (OE E)} {β : GL (Fin m) (OE E)} {Y : Matrix (Fin m) (Fin m) (Ql l)}
    (h : N.map ((↑) : OE E → Ql l) * FrameBlockSmall.bQ β = FrameBlockSmall.bQ β * Y) {ε : ℝ} (h0 : 0 ≤ ε)
    (hY : ∀ a b, ‖(Y - 1) a b‖ ≤ ε) (a b : Fin m) : ‖(N.map ((↑) : OE E → Ql l) - 1) a b‖ ≤ ε := by
  have e1 : N.map ((↑) : OE E → Ql l) = FrameBlockSmall.bQ β * Y * FrameBlockSmall.invMatrixOverClosure β := by
    rw [← h, Matrix.mul_assoc, FrameBlockSmall.bQ_mul_invMatrixOverClosure, Matrix.mul_one]
  have e2 : N.map ((↑) : OE E → Ql l) - 1 = FrameBlockSmall.bQ β * (Y - 1) * FrameBlockSmall.invMatrixOverClosure β := by
    rw [e1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, FrameBlockSmall.bQ_mul_invMatrixOverClosure]
  rw [e2]
  exact IntegralMatrixConjNormBound.conjSmall h0 (fun i j => IntegralMatrixConjNormBound.mapNorm β.val i j) (fun i j => IntegralMatrixConjNormBound.mapNorm β⁻¹.val i j) hY a b

end GenericNearConjugate
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace MiddleFamilyExists

theorem stepPointsExist_holds : TwWSt1.StepPointsExist := by
  intro l _ n₀ mC ι _ E Ks F L L' B a r r' R R' ν ν' 𝒞 c c₁ P a₀ rE rE' Rp ρ y₀ y₁ hOk k
  obtain ⟨h1, hc, -, -, -, -, -, -, hδ, -, hMR, -, -, hF1, -, hRep, hM⟩ := hOk
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, fE, -, -, -, -, -, -, hloc, hy⟩ := h1
  have hDL : ∀ i, AutomorphyLiftingStatement.loc L' (P i) ≤ Gal L' := fun i => inf_le_right
  have hK : ∀ i s, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), (F.δ i s)⁻¹ * g * F.δ i s ∈ AutomorphyLiftingStatement.loc (F.kk i s) (F.Pw (F.w i s)) :=
    fun i s g hg => ConjugationPushforward.mem_conj (hδ i s).1 (hδ i s).2.2.2.2.2.2.2 hg
  have hX : ∀ i s, IsRep (AutomorphyLiftingStatement.loc (F.kk i s) (F.Pw (F.w i s))) (F.X (F.w i s) k) :=
    fun i s => (hRep i s _ (Set.mem_insert_of_mem _ ⟨k, rfl⟩)).1
  have hMi : ∀ i, FrameBlockSmall.HasIntegralConjugates (AutomorphyLiftingStatement.loc L' (P i)) (F.β i) (fun s => F.X (F.w i s) k) (F.δ i) (c₁ + 1) :=
    fun i s g hg => hM i s k g hg
  have hl2 : ‖(l : Ql l)‖ ^ c < 1 := pow_lt_one₀ (norm_nonneg _) ContinuousIntegralLift.normLt (by omega)
  have hR : ∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), ∀ a b, ‖(((rE' g - 1) a b : OE E) : Ql l)‖ < 1 := by
    intro i g hg a b
    obtain ⟨Bf, bf, bf', sf, hdom, hall⟩ := hF1
    have near : ∀ t a b, ‖((gen R' ((F.δ i t)⁻¹ * g * F.δ i t)).val - 1) a b‖ ≤ ‖(l : Ql l)‖ ^ c :=
      fun t a b => GenericNearConjugate.genNear bf (hall i t).2.2.1 (hall i t).2.2.2.1 (hK i t g hg) a b
    have hev := (hloc.1 i).gh.ev g hg (hDL i hg)
    have hz1 : (rE' g).toBlocks₁₂ = 0 := by
      rw [← (hy i g hg).1]; show ((ρ i g).toBlocks₁₂).map _ = 0; rw [hev.1]; simp
    have hz2 : (rE' g).toBlocks₂₁ = 0 := by
      rw [← (hy i g hg).1]; show ((ρ i g).toBlocks₂₁).map _ = 0; rw [hev.2]; simp
    rcases a with a | a <;> rcases b with b | b
    · rw [GenericNearConjugate.coe_sub_one_inl_inl]
      exact (GenericNearConjugate.conjNear (hMR i g hg).1 (by positivity) (near true) a b).trans_lt hl2
    · rw [GenericNearConjugate.sub_one_inl_inr, hz1]; simp
    · rw [GenericNearConjugate.sub_one_inr_inl, hz2]; simp
    · rw [GenericNearConjugate.coe_sub_one_inr_inr]
      exact (GenericNearConjugate.conjNear (hMR i g hg).2 (by positivity) (near false) a b).trans_lt hl2
  obtain ⟨f, hf, -⟩ := hloc.2 (LocalLiftingRing.integersCompleteLocal E fE) (fun i => FrameBlockSmall.sg (hMi i)) fun i =>
    TangentBoundStatements.integralLiftIsCNLLift_holds l E (n₀ * mC) fE False L' a₀ rE' (AutomorphyLiftingStatement.loc L' (P i)) _
      (ContinuousIntegralLift.isIntegralLift_of_residually_trivial (hMi i) (hX i) (hK i) (hDL i) (by omega) (hR i))
  have hle : Ideal.span {(l : OE E) ^ (c₁ + 1)} ≤ Ideal.span {(l : OE E) ^ c₁} :=
    Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (Nat.le_succ _))
  let y : OPt Rp := f
  have hf' : ∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), (ρ i g).map y = FrameBlockSmall.sg (hMi i) g := hf
  refine ⟨y, fun i g hg => ?_, fun i g hg a b => ?_⟩
  · rw [hf' i g hg]
    simp only [FrameBlockSmall.sg, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂]
    exact ⟨(FrameBlockSmall.bk_intertwines_and_sub_one_mem (hMi i) true hg).1, (FrameBlockSmall.bk_intertwines_and_sub_one_mem (hMi i) false hg).1⟩
  · rw [hf' i g hg]
    exact FrameBlockSmall.sg_sub_one_of_bk_sub_one (hMi i) (fun x => x ∈ Ideal.span {(l : OE E) ^ c₁}) g (zero_mem _)
      (fun s a' b' => hle ((FrameBlockSmall.bk_intertwines_and_sub_one_mem (hMi i) s hg).2 a' b')) a b

end MiddleFamilyExists
end FramedDeformation

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

namespace FramedDeformation

theorem coefficientField_exists_of_frame : FrameDataStatements.EEx := by
  intro l _ n₀ mC Ks D L B a r r' R' R ν' ν 𝒞 c₁ Nf L' hDo hPr fNf hDp _ hFd hNf E₀ fE₀
  have : FiniteDimensional ℚ L' := hFd.1.fd
  have := D.fW
  have hloc : ∀ w (γ : G), AutomorphyLiftingStatement.loc (TwWfA.conjEmb L' γ).fieldRange (D.Pw w) ≤ Gal Nf := fun w γ ↦
    TwWfA.loc_conjEmb hDp.1 hNf (hDo.1 w).1 (LarsenPink.Ind.mem (hDo.1 w).2.1) γ
  obtain ⟨E₁, f₁, h₁⟩ := TwWfB.ev_and (TwWfB.ev_ge E₀ fE₀) (TwWfB.ev_and (TwWfB.c_big hDo hDp hNf)
    (TwWfB.ev_and (TwWfC.c_th (D := D)) (TwWfB.ev_and (TwWfC.eventually_auxCondition (D := D))
    (TwWfB.ev_and (TwWfC.deep_eventually_ready hDp) (TwWfB.ev_and (TwWfC.c_gen hDo hDp fNf)
    (TwWfB.ev_and (TwWfC.c_r hPr) (TwWfB.ev_and (TwWfD.c_fam hloc hDp.2.2.2.2.1)
      (TwWfD.c_fam hloc hDp.2.2.2.2.2.1))))))))
  refine ⟨E₁, f₁, (h₁ E₁ le_rfl f₁).1, fun E hE fE ↦ ?_⟩
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h₁ E hE fE
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

end FramedDeformation

end
section

noncomputable section
namespace FramedDeformation
namespace FrameExists₂

theorem frmEx_of (hN : FrameDataStatements.NfEx) (hE : FrameDataStatements.EEx) (hCw : CMFieldGaloisLemmas.NormalisingElementExists) (hNr : CMFieldGaloisLemmas.GaloisNormalInRealSubfield)
    (hBe : CMFieldGaloisLemmas.BetaEx) (hCg : CMFieldGaloisLemmas.ConjCongruentOne) : TwWSt1.FrmEx :=
  FrameDataStatements.frmEx_of hN hE (FrameOfConjugatedEmbedding.frmOf_of hCw hNr LocalFrameLemmas.conjugateFieldExists_holds LocalFrameLemmas.locTr_holds hBe LocalFrameLemmas.memMaximalIdealOfNormLtOne_holds hCg
    LocalFrameLemmas.fdFin_holds LocalFrameLemmas.smulMax_holds LocalFrameLemmas.inducedPlaceLiesOverEll_holds)

theorem frmEx_holds : TwWSt1.FrmEx :=
  frmEx_of FramedDeformation.nfEx_holds FramedDeformation.coefficientField_exists_of_frame FramedDeformation.exists_complex_conjugation_holds FramedDeformation.galoisNormalInRealSubfield_holds FramedDeformation.betaEx_holds FramedDeformation.conjCongruentOne_holds

end FrameExists₂
end FramedDeformation
end
end
section

noncomputable section
namespace FramedDeformation
namespace TwWMain

theorem localDataOverEll_of_parts (hRdy : ∀ (l : ℕ) [Fact l.Prime], @PeriodModule.StepCongruentOnDeepGroups l _) (hX : TwWSt1.FrmEx) (hM : TwWSt1.StepPointsExist)
    (hS : TwWSt1.LocalStepsAtModelBlocks) : LiftChainLocalSteps.T.LocalDataOverEll :=
  TwWSt.localDataOverEll_of_ideal_of_points LiftChainIdealCut.jCut_holds (TwWSt1.stepPointsAndFamilies_of hRdy hX hM FrameTangentBound.tangentBoundsAtStepPoints_holds LiftFamilyExists.endFamilies_holds hS)

theorem localDataOverEll_of_frame (hRdy : ∀ (l : ℕ) [Fact l.Prime], @PeriodModule.StepCongruentOnDeepGroups l _) (hX : TwWSt1.FrmEx) : LiftChainLocalSteps.T.LocalDataOverEll :=
  localDataOverEll_of_parts hRdy hX MiddleFamilyExists.stepPointsExist_holds FramedDeformation.localStepsAtModelBlocks_holds

end TwWMain

theorem LiftChainLocalSteps.localDataOverEll_holds (hRdy : ∀ (l : ℕ) [Fact l.Prime], @PeriodModule.StepCongruentOnDeepGroups l _) : LiftChainLocalSteps.T.LocalDataOverEll :=
  TwWMain.localDataOverEll_of_frame hRdy FrameExists₂.frmEx_holds
end FramedDeformation

end
end
