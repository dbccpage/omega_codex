import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.JordanTypeAtP
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.LargeSplitPrimes
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnlinkedPrincipalSeries
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.WeightSumAlgebra
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.DataBelowTower
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.LocalStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.ProductPurity
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
namespace DeRhamFieldsAndCharacters
namespace TowerKillingFiniteField
open BaseFrameConstruction

def FieldAscentImplication : Prop := FrattiniAvoidFieldKeepsJointImage → FUp

theorem nf_of_fd {M : Fld} (h : Fd M) : NumberField M := by
  have : FiniteDimensional ℚ M := h.1.fd
  exact NumberField.mk

theorem notOffP {p : ℕ} [Fact p.Prime] {P : Ideal Zb} (hp : (p : Zb) ∈ P) : ¬ Off {p} P :=
  fun o => o p (Finset.mem_singleton_self p) Fact.out hp

theorem tower (hX : FrattiniAvoidFieldKeepsJointImage) (H : CharacterPowerConstruction.Hyp) {p : ℕ} [Fact p.Prime] {L₀ M₀ Y N : Fld} (fL : Fd L₀) (fM : Fd M₀)
    (fY : FiniteDimensional ℚ Y) (fN : FiniteDimensional ℚ N) :
    ∃ (L' Z : Fld), FieldTower₃ L₀ L' ∧ Fd L' ∧ LinearlyDisjointFromGalois L₀ L' Z ∧ IsAvoidField L₀ Z ∧ M₀ ≤ Z ∧ Y ≤ Z ∧
      (∀ L : Fld, L₀ ≤ L → FiniteDimensional ℚ L → LinearlyDisjointFromGalois L₀ L Z →
        ∀ g ∈ Gal L₀, ∃ h ∈ Gal L, eps p h = eps p g ∧ h⁻¹ * g ∈ Gal (M₀ ⊔ Y)) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc L' P ≤ Gal N := by
  have := CosetRepresentativeAscent.fd_fin fM
  have := fY
  have fN0 : FiniteDimensional ℚ (M₀ ⊔ Y : Fld) := inferInstance
  obtain ⟨Z, avZ, hNZ, hZ⟩ := hX p L₀ Empty (fun _ => 0) (fun i => i.elim) (M₀ ⊔ Y) fL (fun i => i.elim) fN0
  have := fN
  obtain ⟨N', hNN', fN', gN'⟩ := PolarisedDeformation.kb.gal_closure N
  let S : Set (Ideal Zb) := {P | P.IsMaximal ∧ (p : Zb) ∈ P}
  have hS : ∀ P ∈ S, P.IsMaximal ∧ ¬ Off {p} P := fun P hP => ⟨hP.1, notOffP hP.2⟩
  obtain ⟨L', t2, fL', -, d2, -, lz⟩ := PolarisedDeformation.mm1.enlarge2 H.2.2.2.2.2.2.1 fL avZ.fin avZ.gal fN' gN' (S := ∅) (Z := S)
    (fun P h => by simp at h) hS (fun P h => by simp at h)
  refine ⟨L', Z, t2, fL', d2, avZ, le_sup_left.trans hNZ, le_sup_right.trans hNZ, fun L h1 h2 h3 g hg => ?_,
    fun P hP hp => (lz P ⟨hP, hp⟩ (by simp)).trans (Gal_anti hNN')⟩
  obtain ⟨h, hh, he, hN, -⟩ := hZ L h1 h2 h3 g hg
  exact ⟨h, hh, he, hN⟩

end TowerKillingFiniteField
end DeRhamFieldsAndCharacters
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
namespace DeRhamFieldsAndCharacters
namespace FieldsAscendTower
open BaseFrameConstruction TowerKillingFiniteField

theorem fUp_main (hX : FrattiniAvoidFieldKeepsJointImage) : FUp := by
  intro H p c m _ L M₁ Y σ₁ B₀ L₀ M₀ σa σb N _ _ hav _ cl fN
  obtain ⟨eL0, eM0, hσa, le0, fl1, cosetRepresentatives, fl2⟩ := cl
  have hyp197 := H.2.2.2.2.2.1
  have hFl := H.2.2.2.2.2.2.1
  have fL := fl2.fdL
  have fM := fl2.fdM
  obtain ⟨L', Z, t2, fL', d2, -, MZ, YZ, hZ, lz⟩ := tower hX H (p := p) fL fM hav.fin fN
  have LL : L₀ ≤ L' := GaloisChainAscent.le_of_tower₇ t2
  have hLL : Ext L₀ L' Z := hyp197.2.2.1 L₀ L' Z fL t2 d2
  have extL' : Ext L L' Y := CosetRepresentativeAscent.ext_L eL0 hLL YZ
  have cyc : ∀ g ∈ Gal L', ∃ h ∈ CyclotomicTowerGalois p L', h⁻¹ * g ∈ Gal (M₀ ⊔ L') := by
    intro g hg
    obtain ⟨h0, ⟨h0L, h0e⟩, hm⟩ := fl2.cyc g (Gal_anti LL hg)
    obtain ⟨h, hh, he, hN⟩ := hZ L' LL (CosetRepresentativeAscent.fd_fin fL') d2 h0 h0L
    refine ⟨h, ⟨hh, he.trans h0e⟩, mem_Gal_sup.2 ⟨?_, mul_mem (inv_mem hh) hg⟩⟩
    simpa [mul_assoc] using mul_mem (Gal_anti le_sup_left hN) hm
  have dsj : ∀ x ∈ Gal L₀, ∃ τ ∈ Gal L', τ⁻¹ * x ∈ Gal M₀ := by
    intro x hx
    obtain ⟨τ, hτ, e⟩ := d2 x hx
    exact ⟨τ, hτ, Gal_anti MZ e⟩
  have fA := fl1.fdM
  have LA : L₀ ≤ M₁ ⊔ L₀ := le_sup_right
  have LM : L₀ ≤ M₀ := GaloisChainAscent.le_of_tower₇ fl2.twr
  have M1M : M₁ ≤ M₀ := le_sup_left.trans le0
  have hL : Gal L' ≤ Gal L₀ := Gal_anti LL
  have gM : Gal M₀ ≤ Gal (M₁ ⊔ L₀) := Gal_anti le0
  have fAL : Fd (M₁ ⊔ L₀ ⊔ L') := PolarisedDeformation.hf.fd_sup fL fA fL' LA LL
  have fML : Fd (M₀ ⊔ L') := PolarisedDeformation.hf.fd_sup fL fM fL' LM LL
  choose τ₁ hτ₁ e₁ using fun i => dsj (σa i) (fl1.cosetRepresentatives.1 i)
  have s2L : ∀ y, σb y ∈ Gal L₀ := fun y => Gal_anti LA (cosetRepresentatives.1 y)
  choose τ₂ hτ₂ e₂ using fun y => dsj (σb y) (s2L y)
  have h1 : ∀ i, (σa i)⁻¹ * τ₁ i ∈ Gal M₀ := fun i => by
    have := inv_mem (e₁ i); rwa [mul_inv_rev, inv_inv] at this
  have h2 : ∀ y, (σb y)⁻¹ * τ₂ y ∈ Gal M₀ := fun y => by
    have := inv_mem (e₂ y); rwa [mul_inv_rev, inv_inv] at this
  have t2' : ∀ y, τ₂ y ∈ Gal (M₁ ⊔ L₀ ⊔ L') := fun y => by
    refine mem_Gal_sup.2 ⟨?_, hτ₂ y⟩
    have e : τ₂ y = σb y * ((σb y)⁻¹ * τ₂ y) := by group
    rw [e]; exact mul_mem (cosetRepresentatives.1 y) (gM (h2 y))
  have hmv : ∀ x, (prG σa σb x)⁻¹ * prG τ₁ τ₂ x ∈ Gal M₀ := by
    rintro ⟨i, y⟩
    show (σa i * σb y)⁻¹ * (τ₁ i * τ₂ y) ∈ Gal M₀
    have hm := fl2.gal.2 _ (inv_mem (s2L y)) _ (h1 i)
    have e : (σa i * σb y)⁻¹ * (τ₁ i * τ₂ y) =
        ((σb y)⁻¹ * ((σa i)⁻¹ * τ₁ i) * (σb y)⁻¹⁻¹) * ((σb y)⁻¹ * τ₂ y) := by group
    rw [e]; exact mul_mem hm (h2 y)
  have rps1 : IsCosetRepresentativeSystem L' (M₁ ⊔ L₀ ⊔ L') τ₁ := rps_sup_of_inv_mul_mem_gal fl1.cosetRepresentatives hL le_rfl hτ₁ (fun i => gM (e₁ i))
  have rps12 : IsCosetRepresentativeSystem (M₁ ⊔ L₀ ⊔ L') (M₀ ⊔ L') τ₂ :=
    rps_sup_of_inv_mul_mem_gal cosetRepresentatives (Gal_anti le_sup_left) (Gal_anti le_sup_right) t2' e₂
  have rps2 : IsCosetRepresentativeSystem L' (M₀ ⊔ L') (prG τ₁ τ₂) := rps_sup_of_inv_mul_mem_gal fl2.cosetRepresentatives hL le_rfl
    (fun x => mul_mem (hτ₁ x.1) (hτ₂ x.2)) (fun x => by
      have := inv_mem (hmv x); rwa [mul_inv_rev, inv_inv] at this)
  have cyc₁ : ∀ g ∈ Gal L', ∃ h ∈ CyclotomicTowerGalois p L', h⁻¹ * g ∈ Gal (M₁ ⊔ L₀ ⊔ L') := fun g hg => by
    obtain ⟨h, hh, e⟩ := cyc g hg
    exact ⟨h, hh, Gal_anti (sup_le_sup_right le0 L') e⟩
  have fl1' := fieldConditions_compositum fl1 fL' LL fAL rps1 cyc₁
  have fl2' := fieldConditions_compositum fl2 fL' LL fML rps2 cyc
  have eA : M₁ ⊔ L₀ ⊔ L' = M₁ ⊔ L' := by rw [sup_assoc, sup_eq_right.2 LL]
  rw [eA] at fl1' rps12
  have twM : FieldTower₃ M₀ (M₀ ⊔ L') := hFl.2.2.2.1 L₀ L' M₀ fL t2 fl2.twr
  have extM : Ext M₁ (M₀ ⊔ L') Y := hyp197.2.1 M₁ M₀ (M₀ ⊔ L') Y Z eM0
    (hyp197.2.2.1 M₀ (M₀ ⊔ L') Z fM twM (hyp197.2.2.2.2.2.1 L₀ M₀ L' Z LM MZ d2)) YZ
  have hσ : ∀ i, (σ₁ i)⁻¹ * τ₁ i ∈ Gal M₁ := fun i => by
    have e : (σ₁ i)⁻¹ * τ₁ i = ((σ₁ i)⁻¹ * σa i) * ((σa i)⁻¹ * τ₁ i) := by group
    rw [e]; exact mul_mem (hσa i) (Gal_anti M1M (h1 i))
  exact ⟨L', M₀ ⊔ L', nf_of_fd fML, τ₁, τ₂, ⟨extL', extM, hσ, sup_le_sup_right M1M L', fl1', rps12, fl2'⟩, LL, rfl,
    twM, hmv, fun P hP hp => (loc_mono le_sup_right).trans (lz P hP hp)⟩

end FieldsAscendTower
end DeRhamFieldsAndCharacters
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace DeRhamFieldsAndCharacters

theorem fUp_of (hX : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) : FUp := FieldsAscendTower.fUp_main hX

theorem fieldAscentImplication_holds : TowerKillingFiniteField.FieldAscentImplication := fUp_of

end DeRhamFieldsAndCharacters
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
open SemistableCompatibility (WeightsSeparateCycles)
namespace DeRhamFieldsAndCharacters

theorem existsFieldWeightsCharacters_of (H : CharacterPowerConstruction.Hyp) (hX : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) (hW : ExistsFieldsAndWeights₂) : ExistsFieldWeightsCharacters :=
  CharacterSystemAssembly.existsFieldWeightsCharacters_of_ascent H hW (fUp_of hX) WeightDataFieldExtension.wtUp_holds AlgebraicCharacterExistence.charactersOverTowersExist_holds

theorem existsFieldWeightsCharacters_of_inputs (h0 : AlgebraicCharactersSplitOverP) (hcp : AlgebraicCharacterPure) (hbc : BcX) (htw : TwX) (hrt : PotentiallyCrystallineLaws) (hyp438 : AvoidFieldsAndWitnesses) (hFl : PolarisedDeformation.K.Fl)
    (hwin : AutomorphicTransferInputs₂) (hbg : BrG) (hba : AutomorphicNotionsComparison) (hX : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) (hW : ExistsFieldsAndWeights₂) : ExistsFieldWeightsCharacters :=
  existsFieldWeightsCharacters_of ⟨h0, hcp, hbc, htw, hrt, hyp438, hFl, hwin, hbg, hba⟩ hX hW

end DeRhamFieldsAndCharacters
end DeRhamReciprocity.DeRhamPotentialAutomorphy

end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamFieldChoice
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N DeRhamReciprocity.DeRhamPotentialAutomorphy DeRhamReciprocity.N.OrbitPlaceLabels DeRhamReciprocity.DeRhamPotentialAutomorphy.OrbitLabelInvariance
open SemistableCompatibility (DrW)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter)

theorem existsPlaceLabelsWithP_holds : ExistsPlaceLabelsWithP := by
  intro hJ hJp p n c s _ K L M r μ σ B₀ Bram q hn hC hr hd fK KL fl gk hB hB1 hq1 hq2
  obtain ⟨c0, hc0⟩ := PolarisedDeformation.hu.conj_ex
  have c0M : c0 ∈ Gal (kp M) := PolarisedDeformation.hu.conj_mem hc0
  have c0L : c0 ∉ Gal L := fl.fdL.1.cx c0 hc0
  have fLd : FiniteDimensional ℚ L := fl.fdL.1.fd
  have fKd : FiniteDimensional ℚ K := fK.1.fd
  have LM : L ≤ M := GaloisChainAscent.le_of_tower₇ fl.twr
  have hn1 : 1 ≤ n := by omega
  have pp : p.Prime := Fact.out
  let H := Gal (kp L)
  let T : Ideal Zb → Multiset ℕ := PlaceTypeOrbits.tyA K L r
  have hT : ∀ P : Ideal Zb, (p : Zb) ∉ P → T P = ty L r P := fun P hp => by
    show PlaceTypeOrbits.tyA K L r P = _; unfold PlaceTypeOrbits.tyA; rw [if_neg hp]
  let dd : Ideal Zb → Dat c s := fun P0 => Classical.epsilon (Good n c s (T P0) (T (c0⁻¹ • P0)) q P0)
  have hty : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → HasJordanType L P r (ty L r P) := fun P hP hp =>
    hasJordanType_chosenType ((hJ p).1 n L P r fLd hP hp (hr.mono (loc_le.trans (Gal_anti KL))))
  have hunr : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → Off Bram P → T P = Multiset.replicate n 1 :=
    fun P hP hp ho => by rw [hT P hp]; exact jordanType_eq_replicate_of_unramified KL (hB P hP ho) (hty P hP hp)
  have hgood : ∀ P0 : Ideal Zb, P0.IsMaximal → Good n c s (T P0) (T (c0⁻¹ • P0)) q P0 (dd P0) := by
    intro P0 hP0
    have hP1 : (c0⁻¹ • P0).IsMaximal := EllipticTateModule.NonDihedralAuxiliaryChoice.max_smul _ hP0
    apply Classical.epsilon_spec (p := Good n c s (T P0) (T (c0⁻¹ • P0)) q P0)
    refine good_ex hC (PlaceTypeOrbits.orbitType_pos_and_sum_eq hJ hJp fKd KL fLd hr hd hP0) (PlaceTypeOrbits.orbitType_pos_and_sum_eq hJ hJp fKd KL fLd hr hd hP1)
      fun i0 i1 hne hm => ?_
    have hp0 : (p : Zb) ∉ P0 := fun hpP =>
      fl.np (by rw [EllipticTateModule.NonDihedralAuxiliaryChoice.prime_eq hP0 pp (hq1 i0 i1).1 hpP hm]; exact (hq1 i0 i1).2.1)
    have hp1 : (p : Zb) ∉ c0⁻¹ • P0 := by rw [nat_smul]; exact hp0
    have hoff : Off Bram P0 := fun l hl hlp hlP =>
      (hq1 i0 i1).2.2 (by rw [← EllipticTateModule.NonDihedralAuxiliaryChoice.prime_eq hP0 hlp (hq1 i0 i1).1 hlP hm]; exact hl)
    refine ⟨hunr P0 hP0 hp0 hoff, hunr _ hP1 hp1 ((off_smul _ _ _).2 hoff), fun j0 j1 _ hjm => ?_⟩
    exact hq2 j0 j1 i0 i1 (EllipticTateModule.NonDihedralAuxiliaryChoice.prime_eq hP0 (hq1 j0 j1).1 (hq1 i0 i1).1 hjm hm)
  let fw : Fin s → Dat c s → Fin c → Bool → Prop := fun t0 d i _ => d.2.2.2 i = some t0
  let fb : Fin s → Dat c s → Fin c → Bool → Prop := fun t0 d i _ => d.2.2.1 i = some t0
  let fe : Dat c s → Fin c → Bool → Prop := fun d i b => (if b = true then d.1 i else d.2.1 i) = true
  let ε : Ideal Zb → Bool := fun Q => decide (isOrbitLabelled p L M σ B₀ dd fe Q)
  let tb : Ideal Zb → Option (Fin s) := fun Q => optOf fun t => isOrbitLabelled p L M σ B₀ dd (fb t) Q
  let tw : Ideal Zb → Option (Fin s) := fun Q => optOf fun t => isOrbitLabelled p L M σ B₀ dd (fw t) Q
  have hnot : ∀ Q : Ideal Zb, ¬ (¬ Off B₀ Q ∨ (p : Zb) ∈ Q) → ∀ f, ¬ isOrbitLabelled p L M σ B₀ dd f Q := fun Q h f hl => h hl.2.1
  have hnone : ∀ Q : Ideal Zb, ¬ (¬ Off B₀ Q ∨ (p : Zb) ∈ Q) → ε Q = false ∧ tb Q = none ∧ tw Q = none :=
    fun Q h => ⟨decide_eq_false (hnot Q h fe), opt_eq _ _ fun t => iff_of_false (hnot Q h _) (by simp),
      opt_eq _ _ fun t => iff_of_false (hnot Q h _) (by simp)⟩
  refine ⟨ε, tb, tw, {
    invE := fun Q g hg => ?_
    inv := fun Q g hg => ?_
    off := fun Q hQ hp ho => hnone Q (by rintro (h | h); exacts [h ho, hp h])
    sepE := ?_
    tc := ?_ }⟩
  · show decide (isOrbitLabelled p L M σ B₀ dd fe (g • Q)) = decide (isOrbitLabelled p L M σ B₀ dd fe Q)
    refine decide_eq_decide.2 (isOrbitLabelled_inv fl gk Q (mem_gal_realSubfield_of_mem_gal_top hg) fun h' _ e => Or.inl fun g' => ?_)
    have hL : h' ∈ Gal L := by rcases e with rfl | rfl; exacts [Gal_anti LM hg, inv_mem (Gal_anti LM hg)]
    exact ⟨fun h => by simpa using mul_mem (inv_mem hL) h, fun h => mul_mem hL h⟩
  · have e : ∀ f : Fin s → Dat c s → Fin c → Bool → Prop, (∀ t d i b b', f t d i b → f t d i b') →
        (fun t => isOrbitLabelled p L M σ B₀ dd (f t) (g • Q)) = fun t => isOrbitLabelled p L M σ B₀ dd (f t) Q := fun f hf =>
      funext fun t => propext (isOrbitLabelled_inv fl gk Q hg fun _ _ _ => Or.inr (hf t))
    refine ⟨?_, ?_⟩
    · show optOf (fun t => isOrbitLabelled p L M σ B₀ dd (fb t) (g • Q)) = optOf (fun t => isOrbitLabelled p L M σ B₀ dd (fb t) Q)
      rw [e fb (fun _ _ _ _ _ h => h)]
    · show optOf (fun t => isOrbitLabelled p L M σ B₀ dd (fw t) (g • Q)) = optOf (fun t => isOrbitLabelled p L M σ B₀ dd (fw t) Q)
      rw [e fw (fun _ _ _ _ _ h => h)]
  · intro i i' hne
    obtain ⟨P1, hP1, hq⟩ := DworkFamily.ClearedFamilyPolarisation.ex_over (hq1 i i').1
    obtain ⟨g1, hg1, e1⟩ := rep_spec H P1
    have hrr : rep H (rep H P1) = rep H P1 := rep_rep H P1
    have eP : rep H P1 = g1⁻¹ • P1 := eq_inv_smul_iff.2 e1.symm
    have hP0 : (rep H P1).IsMaximal := by rw [eP]; exact EllipticTateModule.NonDihedralAuxiliaryChoice.max_smul _ hP1
    have hqP0 : ((q i i' : ℕ) : Zb) ∈ rep H P1 := by rw [eP, nat_smul]; exact hq
    have ho0 : ¬ Off B₀ (rep H P1) := fun h => h _ (hq1 i i').2.1 (hq1 i i').1 hqP0
    have hp0 : (p : Zb) ∉ rep H P1 := natCast_notMem_of_not_off pp hP0 fl.np ho0
    have gd := (hgood _ hP0).2 i i' hne hqP0
    have key : ∀ k, isOrbitLabelled p L M σ B₀ dd fe ((σ k)⁻¹ • rep H P1) ↔ (dd (rep H P1)).1 k = true := fun k => by
      have hgk : (σ k)⁻¹ ∈ H := inv_mem (mem_gal_realSubfield_of_mem_gal_base (fl.cosetRepresentatives.1 k))
      have hrepk : rep H ((σ k)⁻¹ • rep H P1) = rep H P1 := by rw [rep_smul hgk, hrr]
      have hQ : ((σ k)⁻¹ • rep H P1).IsMaximal := EllipticTateModule.NonDihedralAuxiliaryChoice.max_smul _ hP0
      have hoQ : ¬ Off B₀ ((σ k)⁻¹ • rep H P1) := by rw [off_smul]; exact ho0
      have e : (σ k)⁻¹ • rep H P1 = (σ k)⁻¹ • rep H ((σ k)⁻¹ • rep H P1) := by rw [hrepk]
      rw [isOrbitLabelled_iff (dd := dd) (f := fe) fl hQ (Or.inl hoQ) hgk e (i := k) (by simp), hrepk]
      simp [fe, inv_mem (fl.cosetRepresentatives.1 k)]
    refine ⟨rep H P1, hP0, hp0, decide_eq_true ((key i).2 gd.1), decide_eq_false fun h => ?_⟩
    have h' := (key i').1 h
    rw [gd.2] at h'
    exact Bool.false_ne_true h'
  · intro P hP x hx
    by_cases hcn : ¬ Off B₀ P ∨ (p : Zb) ∈ P
    · obtain ⟨g0, hg0, e0⟩ := rep_spec H P
      have eP : rep H P = g0⁻¹ • P := eq_inv_smul_iff.2 e0.symm
      have hP0 : (rep H P).IsMaximal := by rw [eP]; exact EllipticTateModule.NonDihedralAuxiliaryChoice.max_smul _ hP
      have gd := (hgood _ hP0).1
      have hgi : ∀ i, (σ i)⁻¹ * g0 ∈ H := fun i => mul_mem (inv_mem (mem_gal_realSubfield_of_mem_gal_base (fl.cosetRepresentatives.1 i))) hg0
      choose j hj using fun i => idx_ex fl c0M c0L (hgi i)
      have hjb := idx_perm fl gk hj
      have hrep : ∀ i, rep H ((σ i)⁻¹ • P) = rep H P := fun i => rep_smul (inv_mem (mem_gal_realSubfield_of_mem_gal_base (fl.cosetRepresentatives.1 i))) P
      have eQ : ∀ i, (σ i)⁻¹ • P = ((σ i)⁻¹ * g0) • rep H ((σ i)⁻¹ • P) := fun i => by
        rw [hrep, mul_smul, ← e0]
      have hQm : ∀ i, ((σ i)⁻¹ • P).IsMaximal := fun i => EllipticTateModule.NonDihedralAuxiliaryChoice.max_smul _ hP
      have hQo : ∀ i, ¬ Off B₀ ((σ i)⁻¹ • P) ∨ (p : Zb) ∈ (σ i)⁻¹ • P := fun i => by rw [not_off_or_mem_smul_iff]; exact hcn
      have hbool : ∀ i, ((σ i)⁻¹ * g0 ∈ Gal L ↔ g0 ∈ Gal L) := fun i =>
        ⟨fun h => by simpa using mul_mem (fl.cosetRepresentatives.1 i) h, fun h => mul_mem (inv_mem (fl.cosetRepresentatives.1 i)) h⟩
      have mem : ∀ i (f : Dat c s → Fin c → Bool → Prop), isOrbitLabelled p L M σ B₀ dd f ((σ i)⁻¹ • P) ↔
          f (dd (rep H P)) (j i) (decide (g0 ∈ Gal L)) := fun i f => by
        rw [isOrbitLabelled_iff fl (hQm i) (hQo i) (hgi i) (eQ i) (hj i), hrep, decide_eq_decide.2 (hbool i)]
      let E : Fin c → Bool := fun k => if g0 ∈ Gal L then (dd (rep H P)).1 k else (dd (rep H P)).2.1 k
      have e1 : ∀ i, tw ((σ i)⁻¹ • P) = (dd (rep H P)).2.2.2 (j i) := fun i => opt_eq _ _ fun t => mem i (fw t)
      have e2 : ∀ i, tb ((σ i)⁻¹ • P) = (dd (rep H P)).2.2.1 (j i) := fun i => opt_eq _ _ fun t => mem i (fb t)
      have e3 : ∀ i, ε ((σ i)⁻¹ • P) = E (j i) := fun i =>
        dec_eq ((mem i fe).trans (by by_cases h : g0 ∈ Gal L <;> simp [fe, E, h]))
      simp only [e1, e2, e3]
      rw [hjb.sum_comp (fun k => multisetSumset x (lab s ((dd (rep H P)).2.2.2 k))),
        hjb.sum_comp (fun k => multisetSumset (symPowerPlaceCharacter n (E k)) (lab s ((dd (rep H P)).2.2.1 k)))]
      by_cases hgL : g0 ∈ Gal L
      · have hx0 : x = blockWeights₃ (T (rep H P)) :=
          PlaceTypeOrbits.monodromyCharacter_smul_eq_weights hJ hJp fKd KL fl.fdL hr hd hP0 hgL (by rw [← e0]; exact hx)
        simp only [E, if_pos hgL]; rw [hx0]; exact gd.1
      · have hgc : g0 * c0 ∈ Gal L := fl.fdL.1.two g0 hg0 c0 (mem_gal_realSubfield_mono fl c0M) hgL c0L
        have hP1 : (c0⁻¹ • rep H P).IsMaximal := EllipticTateModule.NonDihedralAuxiliaryChoice.max_smul _ hP0
        have eP1 : P = (g0 * c0) • (c0⁻¹ • rep H P) := by
          rw [smul_smul, mul_assoc, mul_inv_cancel, mul_one]; exact e0
        have hx0 : x = blockWeights₃ (T (c0⁻¹ • rep H P)) :=
          PlaceTypeOrbits.monodromyCharacter_smul_eq_weights hJ hJp fKd KL fl.fdL hr hd hP1 hgc (by rw [← eP1]; exact hx)
        simp only [E, if_neg hgL]; rw [hx0]; exact gd.2
    · have hp : (p : Zb) ∉ P := fun h => hcn (Or.inr h)
      have hoff : Off B₀ P := by by_contra h; exact hcn (Or.inl h)
      have hQ : ∀ i, ¬ (¬ Off B₀ ((σ i)⁻¹ • P) ∨ (p : Zb) ∈ (σ i)⁻¹ • P) := fun i => by rw [not_off_or_mem_smul_iff]; exact hcn
      have hoB : Off Bram P := fun l hl hlp hlP => by
        by_cases e : l = p
        · subst e; exact hp hlP
        · exact hoff l (hB1 l hl hlp e) hlp hlP
      unfold HasMonodromyCharacter at hx
      rw [if_neg hp] at hx
      obtain ⟨β, hβ, rfl⟩ := hx
      have hβ1 : β = Multiset.replicate n 1 := jordanType_eq_replicate_of_unramified KL (hB P hP hoB) hβ
      have e1 : ∀ i, tw ((σ i)⁻¹ • P) = none := fun i => (hnone _ (hQ i)).2.2
      have e2 : ∀ i, tb ((σ i)⁻¹ • P) = none := fun i => (hnone _ (hQ i)).2.1
      have e3 : ∀ i, ε ((σ i)⁻¹ • P) = false := fun i => (hnone _ (hQ i)).1
      simp only [e1, e2, e3, hβ1, wts_replicate_one₂]
      simp [symPowerPlaceCharacter]

end DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamFieldChoice

end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace BlockDiagonalUnits

variable {F : Type} [Field F] {I : Type} [Fintype I] [DecidableEq I] {N d : ℕ}

def bdH (e : Fin N ≃ I × Fin d) : (I → Matrix (Fin d) (Fin d) F) →+* Matrix (Fin N) (Fin N) F :=
  (Matrix.reindexAlgEquiv F F (e.trans (Equiv.prodComm I (Fin d))).symm).toRingEquiv.toRingHom.comp
    (Matrix.blockDiagonalRingHom (Fin d) I F)

def bdU (e : Fin N ≃ I × Fin d) (u : I → GL (Fin d) F) : GL (Fin N) F :=
  Units.map (bdH e).toMonoidHom (MulEquiv.piUnits.symm u)

theorem blockDiagonalUnit_apply (e : Fin N ≃ I × Fin d) (u : I → GL (Fin d) F) (s t : Fin N) :
    (bdU e u).val s t = if (e s).1 = (e t).1 then (u (e s).1).val (e s).2 (e t).2 else 0 := by
  simp only [bdU, bdH, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, RingHom.coe_comp,
    Function.comp_apply, Matrix.blockDiagonalRingHom_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    AlgEquiv.coe_ringEquiv, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    Matrix.blockDiagonal_apply]
  split_ifs <;> rfl

theorem blockDiagonalUnit_mul (e : Fin N ≃ I × Fin d) (u v : I → GL (Fin d) F) : bdU e (u * v) = bdU e u * bdU e v := by
  simp only [bdU, map_mul]

theorem blockDiagonalUnit_inv (e : Fin N ≃ I × Fin d) (u : I → GL (Fin d) F) : bdU e u⁻¹ = (bdU e u)⁻¹ := by
  simp only [bdU, map_inv]

end BlockDiagonalUnits
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace TwistedPullbackConjugation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open SemistableCompatibility.I (twL)

variable {p : ℕ} [Fact p.Prime] {N : ℕ}

theorem gen_inv_of {H : Subgroup G} {r : Rep N (Ol p)} (hr : IsRep H r) {a : G} (ha : a ∈ H) :
    gen r a⁻¹ = (gen r a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    rw [← LocalGaloisTransport.gen_mul_of hr (inv_mem ha) ha, inv_mul_cancel, LocalGaloisTransport.gen_one_of hr])

theorem pullback_twist_mul_eq_conj {M₁ : Fld} {X : Rep N (Ol p)} (hX : IsRep (Gal M₁) X) {s1 s2 : G} {j : Qb →+* Ql p} {γ : Γ p}
    {θv : Γ p → (Qp p)ˣ} {ψ : G → (Ol p)ˣ} (h2 : s2 ∈ Gal M₁) (hk : s1⁻¹ * PadicHodge.res j γ * s1 ∈ Gal M₁)
    (hl : PadicHodge.dgL (fun _ : Fin 1 => θv) γ = PadicHodge.localPullbackRep (j.comp ((s1 * s2 : G) : Qb →+* Qb)) (c1 ψ) γ) :
    PadicHodge.localPullbackRep (j.comp ((s1 * s2 : G) : Qb →+* Qb)) (TensorProductLifting.tw X ψ) γ =
      (gen X s2)⁻¹ * twL θv (PadicHodge.localPullbackRep (j.comp (s1 : Qb →+* Qb)) X) γ * gen X s2 := by
  have hres : PadicHodge.res (j.comp ((s1 * s2 : G) : Qb →+* Qb)) γ = s2⁻¹ * (s1⁻¹ * PadicHodge.res j γ * s1) * s2 := by
    rw [PadicHodge.res_comp]; group
  have hXm : gen X (s2⁻¹ * (s1⁻¹ * PadicHodge.res j γ * s1) * s2) =
      (gen X s2)⁻¹ * gen X (s1⁻¹ * PadicHodge.res j γ * s1) * gen X s2 := by
    rw [LocalGaloisTransport.gen_mul_of hX (mul_mem (inv_mem h2) hk) h2, LocalGaloisTransport.gen_mul_of hX (inv_mem h2) hk,
      gen_inv_of hX h2]
  have hθ := congrArg (fun u : GL (Fin 1) (Qp p) => u.val 0 0) hl
  simp only [PadicHodge.dgL, PadicHodge.localPullbackRep, hres, Matrix.diagonal_apply_eq] at hθ
  have hp1 : PadicHodge.localPullbackRep (j.comp (s1 : Qb →+* Qb)) X γ = gen X (s1⁻¹ * PadicHodge.res j γ * s1) := by
    simp only [PadicHodge.localPullbackRep, PadicHodge.res_comp]
  have htw : PadicHodge.localPullbackRep (j.comp ((s1 * s2 : G) : Qb →+* Qb)) (TensorProductLifting.tw X ψ) γ =
      gen (TensorProductLifting.dg fun _ : Fin N => ψ) (s2⁻¹ * (s1⁻¹ * PadicHodge.res j γ * s1) * s2) *
        gen X (s2⁻¹ * (s1⁻¹ * PadicHodge.res j γ * s1) * s2) := by
    simp only [PadicHodge.localPullbackRep, hres, gen, TensorProductLifting.tw, map_mul]
  have hc : (gen (TensorProductLifting.dg fun _ : Fin N => ψ) (s2⁻¹ * (s1⁻¹ * PadicHodge.res j γ * s1) * s2)).val =
      (θv γ : Qp p) • (1 : Matrix (Fin N) (Fin N) (Qp p)) := by
    rw [hθ]; ext a b
    simp [gen, TensorProductLifting.dg, PolarisedDeformation.c1, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> rfl
  rw [htw, hXm]
  simp only [SemistableCompatibility.I.twL]
  rw [hp1]
  apply Units.ext
  simp only [Units.val_mul, hc, Matrix.smul_mul, Matrix.one_mul]
  rw [show ((θv γ • gen X (s1⁻¹ * PadicHodge.res j γ * s1) : GL (Fin N) (Qp p)) : Matrix (Fin N) (Fin N) (Qp p)) =
      (θv γ : Qp p) • ((gen X (s1⁻¹ * PadicHodge.res j γ * s1) : GL (Fin N) (Qp p)) : Matrix (Fin N) (Fin N) (Qp p)) from rfl,
    Matrix.mul_smul, Matrix.smul_mul]

end TwistedPullbackConjugation
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace BlockDiagonalLocalForm
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N DeRhamWeightShiftStatements DeRhamStepExistence BlockDiagonalUnits TwistedPullbackConjugation
open SemistableCompatibility.I (twL)

variable {p : ℕ} [Fact p.Prime]

theorem side {c N : ℕ} {L M₁ M : Fld} {σ₁ : Fin c → G} {σ₂ : Fin (2 * (c * N)) → G} {B₀ : Finset ℕ}
    {X : Rep N (Ol p)} {ψ : G → (Ol p)ˣ} {j : Qb →+* Ql p} {P : Ideal Zb} {H₂ H' : Subgroup (Γ p)}
    {θl : Fin c → Fin (2 * (c * N)) → Γ p → (Qp p)ˣ}
    {eB : Fin (c * (2 * (c * N)) * N) ≃ (Fin c × Fin (2 * (c * N))) × Fin N} {ρ : Rep (c * (2 * (c * N)) * N) (Ol p)}
    (hX : IsRep (Gal M₁) X) (fl : SplitFieldPair p L M (prG σ₁ σ₂) B₀) (r₂ : IsCosetRepresentativeSystem M₁ M σ₂) (le : M₁ ≤ M)
    (hρ : IsInducedInBasis L M (prG σ₁ σ₂) eB (TensorProductLifting.tw X ψ) ρ) (hm : P.IsMaximal) (hp : (p : Zb) ∈ P)
    (hlink : LinkT j σ₁ σ₂ ψ H₂ θl) (h2 : H' ≤ H₂) (h3 : H' ≤ PadicHodge.localGaloisComap j L P) :
    ∀ γ ∈ H', PadicHodge.localPullbackRep j ρ γ = (bdU eB fun x => gen X (σ₂ x.2))⁻¹ *
      bdU eB (fun x => SemistableCompatibility.I.twL (θl x.1 x.2) (xl j σ₁ X x.1) γ) * (bdU eB fun x => gen X (σ₂ x.2)) := by
  have hspl : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → loc L Q ≤ Gal M :=
    fun Q hQ hq => (fl.spl Q hQ (Or.inr hq)).2
  have hblk := DeRhamClosure.InducedPurity.blk L M (prG σ₁ σ₂) eB (TensorProductLifting.tw X ψ) ρ fl.cosetRepresentatives hρ hspl P hm hp j
  intro γ hγ
  have hg : PadicHodge.res j γ ∈ loc L P := h3 hγ
  have hGal : Gal M ≤ Gal M₁ := IntermediateField.fixingSubgroup_antitone le
  have hb : ∀ x : Fin c × Fin (2 * (c * N)), PadicHodge.localPullbackRep (j.comp (prG σ₁ σ₂ x : Qb →+* Qb)) (TensorProductLifting.tw X ψ) γ =
      (gen X (σ₂ x.2))⁻¹ * SemistableCompatibility.I.twL (θl x.1 x.2) (xl j σ₁ X x.1) γ * gen X (σ₂ x.2) := by
    rintro ⟨i, y⟩
    have hd := DeRhamReciprocity.N.InducedRepProperties.InducedDeRham.diag L M (prG σ₁ σ₂) fl.cosetRepresentatives hspl P hm hp _ hg (i, y)
    have hy : σ₂ y ∈ Gal M₁ := r₂.1 y
    have hk : (σ₁ i)⁻¹ * PadicHodge.res j γ * σ₁ i ∈ Gal M₁ := by
      have e1 : (σ₁ i)⁻¹ * PadicHodge.res j γ * σ₁ i =
          σ₂ y * ((prG σ₁ σ₂ (i, y))⁻¹ * PadicHodge.res j γ * prG σ₁ σ₂ (i, y)) * (σ₂ y)⁻¹ := by
        simp only [prG]; group
      rw [e1]; exact mul_mem (mul_mem hy (hGal hd)) (inv_mem hy)
    exact pullback_twist_mul_eq_conj hX hy hk (hlink i y γ (h2 hγ))
  have e2 : PadicHodge.localPullbackRep j ρ γ = bdU eB (fun x => PadicHodge.localPullbackRep (j.comp (prG σ₁ σ₂ x : Qb →+* Qb)) (TensorProductLifting.tw X ψ) γ) := by
    apply Units.ext; ext s t; rw [hblk γ (h3 hγ) s t, blockDiagonalUnit_apply]; split_ifs <;> rfl
  simp only [e2, hb]
  rw [← blockDiagonalUnit_inv, ← blockDiagonalUnit_mul, ← blockDiagonalUnit_mul]
  rfl

end BlockDiagonalLocalForm
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
