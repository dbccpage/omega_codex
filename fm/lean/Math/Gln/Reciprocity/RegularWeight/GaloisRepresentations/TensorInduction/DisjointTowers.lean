import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.PrimeRepresentatives
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineRings.LiftingStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.GramSpanning
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.ClozelConjugation
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.AlgebraicCharacters.Statements
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace SemistableCompatibility
namespace NormalClosureGalois
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F

theorem galSup (A B : Fld) : Gal (A ⊔ B) = Gal A ⊓ Gal B := DeRhamReciprocity.F.ChainGaloisWeightsUp.gal_sup A B

theorem memSup {A B : Fld} {g : G} : g ∈ Gal (A ⊔ B) ↔ g ∈ Gal A ∧ g ∈ Gal B := by
  rw [galSup]; exact Subgroup.mem_inf

theorem realSubfield_mono₂ {K K' : Fld} (h : K ≤ K') : kp K ≤ kp K' := inf_le_inf_right _ h

theorem realSubfield_le (K : Fld) : kp K ≤ K := inf_le_left

theorem rpsUp {I : Type} {A B L' N : Fld} {σ σ' : I → G} (hR : IsCosetRepresentativeSystem A B σ) (hNB : Gal N ≤ Gal B)
    (hBA : Gal B ≤ Gal A) (h1 : ∀ i, σ' i ∈ Gal L') (h2 : ∀ i, (σ i)⁻¹ * σ' i ∈ Gal N) :
    IsCosetRepresentativeSystem (A ⊔ L') (B ⊔ L') σ' := by
  have hB : ∀ i, (σ i)⁻¹ * σ' i ∈ Gal B := fun i => hNB (h2 i)
  have hσ' : ∀ i, σ' i ∈ Gal A := fun i => by
    have := mul_mem (hR.1 i) (hBA (hB i)); simpa using this
  refine ⟨fun i => memSup.2 ⟨hσ' i, h1 i⟩, fun g hg => ?_⟩
  obtain ⟨hgA, hgL⟩ := memSup.1 hg
  obtain ⟨i, hi, hu⟩ := hR.2 g hgA
  have key : ∀ j, (σ' j)⁻¹ * g ∈ Gal B ↔ (σ j)⁻¹ * g ∈ Gal B := fun j => by
    constructor
    · intro h
      have e : (σ j)⁻¹ * g = ((σ j)⁻¹ * σ' j) * ((σ' j)⁻¹ * g) := by group
      rw [e]; exact mul_mem (hB j) h
    · intro h
      have e' : (σ' j)⁻¹ * g = ((σ j)⁻¹ * σ' j)⁻¹ * ((σ j)⁻¹ * g) := by group
      rw [e']; exact mul_mem (inv_mem (hB j)) h
  exact ⟨i, memSup.2 ⟨(key i).2 hi, mul_mem (inv_mem (h1 i)) hgL⟩,
    fun j hj => hu j ((key j).1 (memSup.1 hj).1)⟩

theorem pick {p : ℕ} [Fact p.Prime] {I : Type} {L L' N : Fld}
    (F : ∀ g ∈ Gal L, ∃ h ∈ Gal L', eps p h = eps p g ∧ h⁻¹ * g ∈ Gal N) (σ : I → G) (hσ : ∀ i, σ i ∈ Gal L) :
    ∃ σ' : I → G, ∀ i, σ' i ∈ Gal L' ∧ eps p (σ' i) = eps p (σ i) ∧ (σ i)⁻¹ * σ' i ∈ Gal N := by
  choose f hf using fun i => F (σ i) (hσ i)
  refine ⟨f, fun i => ⟨(hf i).1, (hf i).2.1, ?_⟩⟩
  have := inv_mem (hf i).2.2
  simpa using this

theorem cycUp {p : ℕ} [Fact p.Prime] {L L' M N : Fld}
    (F : ∀ g ∈ Gal L, ∃ h ∈ Gal L', eps p h = eps p g ∧ h⁻¹ * g ∈ Gal N) (hNM : Gal N ≤ Gal M)
    (hLL' : Gal L' ≤ Gal L) (hc : ∀ g ∈ Gal L, ∃ h ∈ CyclotomicTowerGalois p L, h⁻¹ * g ∈ Gal M) :
    ∀ g ∈ Gal L', ∃ h ∈ CyclotomicTowerGalois p L', h⁻¹ * g ∈ Gal (M ⊔ L') := by
  intro g hg
  obtain ⟨h0, ⟨h0L, h0e⟩, h0g⟩ := hc g (hLL' hg)
  obtain ⟨h, hL', he, hN⟩ := F h0 h0L
  refine ⟨h, ⟨hL', he.trans h0e⟩, memSup.2 ⟨?_, mul_mem (inv_mem hL') hg⟩⟩
  have e : h⁻¹ * g = (h⁻¹ * h0) * (h0⁻¹ * g) := by group
  rw [e]; exact mul_mem (hNM hN) h0g

theorem irrUp {p n : ℕ} [Fact p.Prime] {L L' X N : Fld} {r : Rep n (Ol p)}
    (F : ∀ g ∈ Gal L, ∃ h ∈ Gal L', eps p h = eps p g ∧ h⁻¹ * g ∈ Gal N ∧ r h = r g)
    (hXL : Gal X ≤ Gal L) (hNX : Gal N ≤ Gal X) (hi : IsIrreducibleOnCyclotomicTower X r) : IsIrreducibleOnCyclotomicTower (X ⊔ L') r := by
  unfold IsIrreducibleOnCyclotomicTower Spans at *
  rw [eq_top_iff, ← hi]
  refine Submodule.span_mono ?_
  rintro _ ⟨g, ⟨gX, ge⟩, rfl⟩
  obtain ⟨h, hL', he, hN, hr⟩ := F g (hXL gX)
  refine ⟨h, ⟨memSup.2 ⟨?_, hL'⟩, he.trans ge⟩, ?_⟩
  · have e : h = g * (h⁻¹ * g)⁻¹ := by group
    rw [e]; exact mul_mem gX (inv_mem (hNX hN))
  · simp only [gen, hr]

theorem galUp {L M L' : Fld} (h : GalOver L M) (hle : L ≤ L') : GalOver L' (M ⊔ L') :=
  ⟨le_sup_right, fun g hg x hx => memSup.2 ⟨h.2 g (Gal_anti hle hg) x (memSup.1 hx).1,
    mul_mem (mul_mem hg (memSup.1 hx).2) (inv_mem hg)⟩⟩

theorem galoisOver_realSubfield_sup {L M L' : Fld} (h : GalOver (kp L) M) (hle : L ≤ L') (fL' : Fd L') : GalOver (kp L') (M ⊔ L') :=
  ⟨(realSubfield_le L').trans le_sup_right, fun g hg x hx => memSup.2 ⟨h.2 g (Gal_anti (realSubfield_mono₂ hle) hg) x (memSup.1 hx).1,
    DeRhamReciprocity.F.ChainGaloisWeightsUp.conj_mem_gal_of_mem_gal_maxReal fL' hg (memSup.1 hx).2⟩⟩

theorem tower_sup₂ {L L' F : Fld} (fL : Fd L) (fF : Fd F) (hLF : L ≤ F) (t : FieldTower₃ L L') :
    FieldTower₃ F (F ⊔ L') ∧ Fd (F ⊔ L') := by
  have t' := PolarisedDeformation.b1.fieldTower_sup_of_le fL fF hLF t
  exact ⟨t', (DeRhamReciprocity.F.AlgebraicCharacterPurity.TwistedCharacterConjugation.le_and_cmField_of_tower t' fF).2⟩

theorem disjMono {L L' X Z : Fld} (d : LinearlyDisjointFromGalois L L' X) (h : Z ≤ X) : LinearlyDisjointFromGalois L L' Z := fun g hg => by
  obtain ⟨k, hk, e⟩ := d g hg
  exact ⟨k, hk, Gal_anti h e⟩

theorem extUp {K L L' Y X : Fld} (e : Ext K L Y) (t : FieldTower₃ L L') (fL' : Fd L') (dj : LinearlyDisjointFromGalois L L' X) (hYX : Y ≤ X) :
    Ext K L' Y :=
  ⟨fL', e.chain.trans (FramedDeformation.TowerConclusionProof.chain_of_tower₃ t), DeRhamReciprocity.F.ChainGaloisWeightsUp.disj_trans e.disj dj hYX⟩

theorem extSup {K L M' L' Y X : Fld} (e : Ext K M' Y) (tM : FieldTower₃ M' (M' ⊔ L')) (fd : Fd (M' ⊔ L'))
    (dj : LinearlyDisjointFromGalois L L' X) (hYX : Y ≤ X) (hMX : M' ≤ X) (hLM : L ≤ M') : Ext K (M' ⊔ L') Y :=
  ⟨fd, e.chain.trans (FramedDeformation.TowerConclusionProof.chain_of_tower₃ tM), DeRhamReciprocity.F.ChainGaloisWeightsUp.disj_sup e.disj dj hYX hMX hLM⟩

def normalClosureRat (E : Fld) : Fld := IntermediateField.normalClosure ℚ E Qb

theorem le_normalClosureRat (E : Fld) : E ≤ normalClosureRat E := IntermediateField.le_normalClosure E

theorem finiteDimensional_normalClosureRat (E : Fld) [FiniteDimensional ℚ E] : FiniteDimensional ℚ (normalClosureRat E) := by
  unfold normalClosureRat; infer_instance

theorem conj_mem_gal_normalClosureRat (E : Fld) (g h : G) (hh : h ∈ Gal (normalClosureRat E)) : g * h * g⁻¹ ∈ Gal (normalClosureRat E) :=
  FramedDeformation.NormalClosureDensity.conj_mem_gal_normalClosure₃ E g h hh

theorem galOver_normalClosureRat {K E : Fld} (h : K ≤ E) : GalOver K (normalClosureRat E) :=
  ⟨h.trans (le_normalClosureRat E), fun g _ x hx => conj_mem_gal_normalClosureRat E g x hx⟩

end NormalClosureGalois
end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace SemistableCompatibility
namespace DisjointTowerBaseChange
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F NormalClosureGalois

theorem finiteDimensional_maximalReal {L : Fld} (fL : Fd L) : FiniteDimensional ℚ (kp L) := by
  have := fL.1.fd
  exact Module.Finite.of_injective (IntermediateField.inclusion (realSubfield_le L)).toLinearMap
    (IntermediateField.inclusion (realSubfield_le L)).injective

theorem tower (hFl : PolarisedDeformation.K.Fl) (p : ℕ) [Fact p.Prime] {L X N : Fld} (fL : Fd L) (fX : FiniteDimensional ℚ X)
    (hX : GalOver (kp L) X) (fN : FiniteDimensional ℚ N) :
    ∃ L', FieldTower₃ L L' ∧ Fd L' ∧ LinearlyDisjointFromGalois L L' X ∧
      ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → PolarisedDeformation.Spl L' Q ∧ loc L' Q ≤ Gal N := by
  obtain ⟨h1, -, h3, -⟩ := hFl
  let D : Set (Ideal Zb) := {P | P.IsMaximal ∧ ¬ Off {p} P}
  obtain ⟨T, -, hT, hTD, hout⟩ := h3 D (kp L) {p} ∅ (finiteDimensional_maximalReal fL) (fun P hP => hP)
    ⟨by simp, by simp⟩ (by simp)
  have := fN
  have fN' : FiniteDimensional ℚ (normalClosureRat N) := finiteDimensional_normalClosureRat N
  obtain ⟨L', tw, fL', -, dj, hloc⟩ := h1 L X T (fun _ => normalClosureRat N) fL fX hX hT
    (fun P _ => ⟨fN', fun g _ h hh => conj_mem_gal_normalClosureRat N g h (Subgroup.mem_inf.1 hh).2⟩)
  refine ⟨L', tw, fL', dj, fun Q hQ hpQ => ?_⟩
  have hQD : Q ∈ D := ⟨hQ, fun h => h p (Finset.mem_singleton_self p) (Fact.out) hpQ⟩
  have ho := hout Q hQD
  simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at ho
  obtain ⟨P', hP', g, hg, rfl⟩ := ho
  obtain ⟨hs, hl⟩ := hloc P' hP' g hg
  refine ⟨hs, fun y hy => ?_⟩
  have e : g * (g⁻¹ * y * g) * g⁻¹ = y := by group
  have hx := ((hl (g⁻¹ * y * g)).1 (by rw [e]; exact hy)).2
  have := conj_mem_gal_normalClosureRat N g _ hx
  rw [e] at this
  exact Gal_anti (le_normalClosureRat N) this

theorem towerX (hFl : PolarisedDeformation.K.Fl) (hFr : FrattiniAvoidFieldKeepsJointImage) (p n : ℕ) [Fact p.Prime] {L E Nf N : Fld} {r : Rep n (Ol p)}
    (fL : Fd L) (hr : IsRep (Gal L) r) (fE : FiniteDimensional ℚ E) (hLE : L ≤ E)
    (fNf : FiniteDimensional ℚ Nf) (fN : FiniteDimensional ℚ N) :
    ∃ L', FieldTower₃ L L' ∧ Fd L' ∧ L ≤ L' ∧ LinearlyDisjointFromGalois L L' E ∧
      (∀ g ∈ Gal L, ∃ h ∈ Gal L', eps p h = eps p g ∧ h⁻¹ * g ∈ Gal Nf ∧ r h = r g) ∧
      ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → PolarisedDeformation.Spl L' Q ∧ loc L' Q ≤ Gal N := by
  obtain ⟨Yf, avY, -, hY⟩ := hFr p L Unit (fun _ => n) (fun _ => r) Nf fL (fun _ => hr) fNf
  have := avY.fin
  have := fE
  have fX : FiniteDimensional ℚ (normalClosureRat (E ⊔ Yf)) := finiteDimensional_normalClosureRat _
  obtain ⟨L', tw, fL', dj, hloc⟩ :=
    tower hFl p fL fX (galOver_normalClosureRat ((realSubfield_le L).trans (hLE.trans le_sup_left))) fN
  have hLL' := (DeRhamReciprocity.F.AlgebraicCharacterPurity.TwistedCharacterConjugation.le_and_cmField_of_tower tw fL).1
  refine ⟨L', tw, fL', hLL', disjMono dj (le_sup_left.trans (le_normalClosureRat _)), fun g hg => ?_, hloc⟩
  obtain ⟨h, hh, he, hn, hr'⟩ := hY L' hLL' fL'.1.fd (disjMono dj (le_sup_right.trans (le_normalClosureRat _))) g hg
  exact ⟨h, hh, he, hn, hr' ()⟩

end DisjointTowerBaseChange
end SemistableCompatibility
end
end
