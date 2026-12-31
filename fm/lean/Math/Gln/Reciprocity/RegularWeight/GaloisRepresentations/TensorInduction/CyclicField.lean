import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.Compositum
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.PrimeRepresentatives
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.TransportAtP
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.CharacterWeights
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TriangularPaths.MonodromyCocycle
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace SemistableCompatibility
namespace CyclicExtensionOfDegree
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.F.CyclicStepExtension

theorem fld_x (hc : ExistsTotallyRealTowerOfDegree) (hx : FrattiniAvoidFieldKeepsJointImage) (hk : DeRhamReciprocity.AvoidFieldsAndWitnesses) (p n d : ℕ) [Fact p.Prime] (K L X Y : Fld)
    (r : Rep n (Ol p)) (B : Finset ℕ) (Zv : Fld) (hd : 0 < d) (_hpB : p ∈ B) (_hK : Fd K) (hY : IsAvoidField K Y)
    (hL : Ext K L Y) (fL : Fd L) (hXe : Ext K X Y) (fX : Fd X) (hLX : GalOver L X) (_hkX : GalOver (kp L) X)
    (hr : IsRep (Gal K) r) (hirr : IsIrreducibleOnCyclotomicTower X r) (hZv : IsAvoidField L Zv) :
    ∃ (M₂ : Fld) (σ₂ : Fin d → G), Fd M₂ ∧ FieldTower₃ L M₂ ∧ GalOver (kp L) M₂ ∧ (∀ i, σ₂ i ∈ CyclotomicTowerGalois p L ∩ Gal X) ∧
      (∀ g ∈ Gal X, ∃! i, (σ₂ i)⁻¹ * g ∈ Gal (X ⊔ M₂)) ∧ Ext K M₂ Y ∧ LinearlyDisjointFromGalois L M₂ Zv ∧
      Ext K (X ⊔ M₂) Y ∧ IsIrreducibleOnCyclotomicTower (X ⊔ M₂) r ∧
      ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → loc L P ≤ Gal M₂ := by
  have hKL : K ≤ L := hk.2.2.2.1 K L Y hL
  have hLXle : L ≤ X := hLX.1
  have hrepL : IsRep (Gal L) r := PolarisedDeformation.hu.isRep_mono (Gal_anti hKL) hr
  have hrepX : IsRep (Gal X) r := PolarisedDeformation.hu.isRep_mono (Gal_anti (hKL.trans hLXle)) hr
  have := fL.1.fd
  have := fX.1.fd
  obtain ⟨Y₁, hY₁, -, hY₁f⟩ := hx p X Unit (fun _ => n) (fun _ => r) X fX (fun _ => hrepX) inferInstance
  obtain ⟨Y₂, hY₂, hXY₂, hY₂f⟩ := hx p L Unit (fun _ => n) (fun _ => r) X fL (fun _ => hrepL) inferInstance
  have := hY.fin
  have := hY₁.fin
  have := hY₂.fin
  have := hZv.fin
  obtain ⟨X₁, hX₁, hX₁le⟩ := hk.1 L (Y ⊔ Y₁ ⊔ Y₂ ⊔ Zv) fL inferInstance
  have hYX₁ : Y ≤ X₁ := le_sup_left.trans (le_sup_left.trans (le_sup_left.trans hX₁le))
  have hY₁X₁ : Y₁ ≤ X₁ := le_sup_right.trans (le_sup_left.trans (le_sup_left.trans hX₁le))
  have hY₂X₁ : Y₂ ≤ X₁ := le_sup_right.trans (le_sup_left.trans hX₁le)
  have hZX₁ : Zv ≤ X₁ := le_sup_right.trans hX₁le
  have hXX₁ : X ≤ X₁ := hXY₂.trans hY₂X₁
  obtain ⟨S, hSm, hS⟩ := DeRhamReciprocity.F.FinitePrimesOverSet.finitePlaceRepresentativesOver_holds (kp L) B fL.1.tr.1
  obtain ⟨Mp, σ, hMtr, hMgal, hTw, hMdisj, hMrps, hLocalIntertwiningIntegral⟩ :=
    hc L X₁ d S fL hd hX₁.le hX₁.fin hX₁.gal hSm
  have fM : Fd (L ⊔ Mp) := DeRhamReciprocity.F.FirstFieldsAndLabels.fdSup_holds L Mp fL hMtr
  have := fM.1.fd
  have dsj : ∀ Z : Fld, Z ≤ X₁ → LinearlyDisjointFromGalois L (L ⊔ Mp) Z := fun Z hZ => hk.2.2.2.2.1 L (L ⊔ Mp) Z X₁ hMdisj hZ
  have hext : Ext K (L ⊔ Mp) Y := hk.2.1 K L (L ⊔ Mp) Y Y hL
    ⟨fM, Relation.ReflTransGen.single (GaloisOverRealSubfield.galOverSupL hMgal), dsj Y hYX₁⟩ le_rfl
  have hrep2 : ∀ i, ∃ h ∈ Gal (L ⊔ Mp), eps p h = eps p (σ i)⁻¹ ∧ h⁻¹ * (σ i)⁻¹ ∈ Gal X := fun i => by
    obtain ⟨h, hh, e1, e2, -⟩ := hY₂f (L ⊔ Mp) le_sup_left inferInstance (dsj Y₂ hY₂X₁) (σ i)⁻¹
      ((Gal L).inv_mem (hMrps.1 i))
    exact ⟨h, hh, e1, e2⟩
  choose hσ hhσ ehσ xhσ using hrep2
  have hσL : ∀ i, σ i * hσ i ∈ Gal L := fun i =>
    (Gal L).mul_mem (hMrps.1 i) (Gal_anti le_sup_left (hhσ i))
  have hσX : ∀ i, σ i * hσ i ∈ Gal X := fun i => by
    simpa [mul_inv_rev] using (Gal X).inv_mem (xhσ i)
  have hXM : X ⊔ (L ⊔ Mp) = X ⊔ Mp := by rw [← sup_assoc, sup_eq_left.2 hLXle]
  have fXM : Fd (X ⊔ (L ⊔ Mp)) := hXM ▸ DeRhamReciprocity.F.FirstFieldsAndLabels.fdSup_holds X Mp fX hMtr
  have := fXM.1.fd
  have dX : ∀ Z : Fld, Z ≤ X₁ → LinearlyDisjointFromGalois X (X ⊔ (L ⊔ Mp)) Z := fun Z hZ =>
    hk.2.2.2.2.1 X _ Z X₁ (hk.2.2.2.2.2.1 L X (L ⊔ Mp) X₁ hLXle hXX₁ hMdisj) hZ
  have gXM : GalOver X (X ⊔ (L ⊔ Mp)) := by
    refine ⟨le_sup_left, fun g hg x hx => ?_⟩
    rw [Gal_sup] at hx ⊢
    exact ⟨(Gal X).mul_mem ((Gal X).mul_mem hg hx.1) ((Gal X).inv_mem hg),
      (GaloisOverRealSubfield.galOverSupL hMgal).2 g (Gal_anti hLXle hg) x hx.2⟩
  have hextX : Ext K (X ⊔ (L ⊔ Mp)) Y :=
    hk.2.1 K X _ Y Y hXe ⟨fXM, Relation.ReflTransGen.single gXM, dX Y hYX₁⟩ le_rfl
  have hirrM : IsIrreducibleOnCyclotomicTower (X ⊔ (L ⊔ Mp)) r := by
    unfold IsIrreducibleOnCyclotomicTower Spans at *
    rw [eq_top_iff, ← hirr]
    refine Submodule.span_mono ?_
    rintro _ ⟨g, ⟨hg, he⟩, rfl⟩
    obtain ⟨h, hh, e1, -, e3⟩ := hY₁f (X ⊔ (L ⊔ Mp)) le_sup_left inferInstance (dX Y₁ hY₁X₁) g hg
    refine ⟨h, ⟨hh, e1.trans he⟩, ?_⟩
    simp only [gen, e3 ()]
  refine ⟨L ⊔ Mp, fun i => σ i * hσ i, fM, hTw, GaloisOverRealSubfield.galOver_realSubfield_sup (GaloisOverRealSubfield.galOver_totallyRealSubfield fL) hMgal,
    fun i => ⟨⟨hσL i, ?_⟩, hσX i⟩, ?_, hext, dsj Zv hZX₁, hextX, hirrM, ?_⟩
  · rw [PolarisedDeformation.hf.eps_mul, ehσ i, ← PolarisedDeformation.hf.eps_mul, mul_inv_cancel, PolarisedDeformation.hf.eps_one]
  · intro g hg
    have hiff : ∀ i, (σ i * hσ i)⁻¹ * g ∈ Gal (X ⊔ (L ⊔ Mp)) ↔ (σ i)⁻¹ * g ∈ Gal (L ⊔ Mp) := fun i => by
      rw [Gal_sup, Subgroup.mem_inf, mul_inv_rev, mul_assoc]
      constructor
      · exact fun h => ((Gal (L ⊔ Mp)).mul_mem_cancel_left ((Gal (L ⊔ Mp)).inv_mem (hhσ i))).1 h.2
      · exact fun h => ⟨by rw [← mul_assoc, ← mul_inv_rev]; exact (Gal X).mul_mem ((Gal X).inv_mem (hσX i)) hg,
          ((Gal (L ⊔ Mp)).mul_mem_cancel_left ((Gal (L ⊔ Mp)).inv_mem (hhσ i))).2 h⟩
    simpa only [hiff] using hMrps.2 g (Gal_anti hLXle hg)
  · intro P hP hoff
    obtain ⟨P', hP', g, hg, rfl⟩ := hS P hP hoff
    exact hLocalIntertwiningIntegral P' hP' g hg

end CyclicExtensionOfDegree
end SemistableCompatibility
end
end
section

noncomputable section
namespace SemistableCompatibility

theorem relTr : T.RelTr := fun hS _ _ h3 N ι L B R hL hB hR hyp => RelationConjugationTransport.rel_tr hS h3 N ι L B R hL hB hR hyp

theorem tyCnt : T.SteinbergSizeCount := fun n J hJ => JordanTypeCounting.exists_jordan_block_sizes_rank_formula n J hJ

theorem existsSemistableExtension_holds : T.ExistsSemistableExtension := fun p n _ K μ r hS hK hr hdr => RepresentativePlaceTransfer.n0_ex p n K μ r hS hK hr hdr

theorem fldX (hs : DeRhamReciprocity.F.CyclicStepExtension.TotallyRealTowerCyclotomicStep) : T.ExistsCyclicTowerOfDegree :=
  fun hc hx hk p n d _ K L X Y r B Zv hd hpB hK hY hL fL hXe fX hLX hkX hr hirr hZv =>
    CyclicExtensionOfDegree.fld_x (DeRhamReciprocity.F.CyclicTowerConstruction.existsTotallyRealTowerOfDegree_of_step hs hc) hx hk p n d K L X Y r B Zv hd hpB hK hY hL fL hXe fX hLX hkX
      hr hirr hZv

end SemistableCompatibility
end
end
