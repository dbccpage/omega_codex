import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.AwayFromP
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.PrimeRepresentatives
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.CharactersOverTowers
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.CyclotomicSubfield
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.BlockSumField
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.LiftingTheorems
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.FirstFieldsAndLabels
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem fdSup_holds : FdSup := by
  intro L F hL hF
  refine PolarisedDeformation.ke.fd_sup_real hL hF.1 (fun c hc => ?_)
  obtain ⟨φ, h⟩ := hc
  exact (AutomorphicRepresentationsGL.complexConj_mem_gal_and_sq hF.2 ⟨φ, h⟩).1

end DeRhamReciprocity.F.FirstFieldsAndLabels
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace DeRhamReciprocity.F
namespace GaloisOverRealSubfield
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open CyclicStepExtension

theorem totallyRealSubfield_le_of_le {A B : Fld} (h : A ≤ B) : kp A ≤ kp B := by
  unfold kp; exact inf_le_inf_right _ h

theorem galOver_totallyRealSubfield {L : Fld} (h : Fd L) : GalOver (kp L) L := by
  refine ⟨h.1.le, fun g hg x hx => ?_⟩
  by_cases hgL : g ∈ Gal L
  · exact (Gal L).mul_mem ((Gal L).mul_mem hgL hx) ((Gal L).inv_mem hgL)
  · have h1 : g * x ∉ Gal L := fun m => hgL (by simpa using (Gal L).mul_mem m ((Gal L).inv_mem hx))
    have h2 : g⁻¹ ∉ Gal L := fun m => hgL (by simpa using (Gal L).inv_mem m)
    exact h.1.two _ ((Gal (kp L)).mul_mem hg (Gal_anti h.1.le hx)) _ ((Gal (kp L)).inv_mem hg) h1 h2

theorem galOver_realSubfield_sup {L Mp : Fld} (hL : GalOver (kp L) L) (h : GalOver (kp L) Mp) :
    GalOver (kp L) (L ⊔ Mp) := by
  refine ⟨hL.1.trans le_sup_left, fun g hg x hx => ?_⟩
  rw [Gal_sup] at hx ⊢
  exact ⟨hL.2 g hg x hx.1, h.2 g hg x hx.2⟩

theorem galOverSupL {L Mp : Fld} (h : GalOver (kp L) Mp) : GalOver L (L ⊔ Mp) := by
  have hk : kp L ≤ L := by unfold kp; exact inf_le_left
  refine ⟨le_sup_left, fun g hg x hx => ?_⟩
  rw [Gal_sup] at hx ⊢
  exact ⟨(Gal L).mul_mem ((Gal L).mul_mem hg hx.1) ((Gal L).inv_mem hg), h.2 g (Gal_anti hk hg) x hx.2⟩

theorem existsSplitExtensionIrreducible_of (hc : ExistsTotallyRealTowerOfDegree) (hr : FinitePlaceRepresentativesOver) : ExistsSplitExtensionIrreducible := by
  intro _ hx hk p n c _ K L Y r hc0 hK hY hL hrep hirr
  have fL : Fd L := hL.fd
  have hKL : K ≤ L := hk.2.2.2.1 K L Y hL
  have hrepL : IsRep (Gal L) r := PolarisedDeformation.hu.isRep_mono (Gal_anti hKL) hrep
  have := fL.1.fd
  obtain ⟨Y₁, hY₁, -, hY₁f⟩ := hx p L Unit (fun _ => n) (fun _ => r) L fL (fun _ => hrepL) inferInstance
  have := hY.fin
  have := hY₁.fin
  obtain ⟨X₁, hX₁, hX₁le⟩ := hk.1 L (Y ⊔ Y₁) fL inferInstance
  obtain ⟨S, hSm, hS⟩ := hr (kp L) {p} fL.1.tr.1
  obtain ⟨Mp, σ, hMtr, hMgal, hTw, hMdisj, hMrps, hLocalIntertwiningIntegral⟩ :=
    hc L X₁ c S fL hc0 hX₁.le hX₁.fin hX₁.gal hSm
  have fM : Fd (L ⊔ Mp) := DeRhamReciprocity.F.FirstFieldsAndLabels.fdSup_holds L Mp fL hMtr
  have := fM.1.fd
  have hd1 : LinearlyDisjointFromGalois L (L ⊔ Mp) Y₁ := hk.2.2.2.2.1 L (L ⊔ Mp) Y₁ X₁ hMdisj (le_sup_right.trans hX₁le)
  have hdY : LinearlyDisjointFromGalois L (L ⊔ Mp) Y := hk.2.2.2.2.1 L (L ⊔ Mp) Y X₁ hMdisj (le_sup_left.trans hX₁le)
  have hext : Ext K (L ⊔ Mp) Y :=
    hk.2.1 K L (L ⊔ Mp) Y Y hL ⟨fM, Relation.ReflTransGen.single (galOverSupL hMgal), hdY⟩ le_rfl
  have hirrM : IsIrreducibleOnCyclotomicTower (L ⊔ Mp) r := by
    unfold IsIrreducibleOnCyclotomicTower Spans at *
    rw [eq_top_iff, ← hirr]
    refine Submodule.span_mono ?_
    rintro _ ⟨g, ⟨hg, he⟩, rfl⟩
    obtain ⟨h, hh, e1, -, e3⟩ := hY₁f (L ⊔ Mp) le_sup_left inferInstance hd1 g hg
    refine ⟨h, ⟨hh, e1.trans he⟩, ?_⟩
    simp only [gen, e3 ()]
  have hrep2 : ∀ i, ∃ h ∈ Gal (L ⊔ Mp), eps p h = eps p (σ i) := fun i => by
    obtain ⟨h, hh, e1, -, -⟩ := hY₁f (L ⊔ Mp) le_sup_left inferInstance hd1 (σ i) (hMrps.1 i)
    exact ⟨h, hh, e1⟩
  choose hσ hhσ ehσ using hrep2
  refine ⟨L ⊔ Mp, fun i => σ i * (hσ i)⁻¹, fM, hTw, galOver_realSubfield_sup (galOver_totallyRealSubfield fL) hMgal, ?_, ?_, hext, hirrM, ?_⟩
  · intro i
    refine ⟨(Gal L).mul_mem (hMrps.1 i) ((Gal L).inv_mem (Gal_anti le_sup_left (hhσ i))), ?_⟩
    rw [PolarisedDeformation.hf.eps_mul, ← ehσ i, ← PolarisedDeformation.hf.eps_mul, mul_inv_cancel, PolarisedDeformation.hf.eps_one]
  · intro g hg
    have hiff : ∀ i, (σ i * (hσ i)⁻¹)⁻¹ * g ∈ Gal (L ⊔ Mp) ↔ (σ i)⁻¹ * g ∈ Gal (L ⊔ Mp) := fun i => by
      rw [mul_inv_rev, inv_inv, mul_assoc]
      exact (Gal (L ⊔ Mp)).mul_mem_cancel_left (hhσ i)
    simpa only [hiff] using hMrps.2 g hg
  · intro P hP hp hspl
    have hloc : loc L P ≤ Gal (L ⊔ Mp) := by
      obtain ⟨P', hP', g, hg, rfl⟩ := hS P hP (fun ho => ho p (Finset.mem_singleton_self p) Fact.out hp)
      exact hLocalIntertwiningIntegral P' hP' g hg
    refine ⟨fun x hx => ?_, hloc⟩
    have hx' := Subgroup.mem_inf.1 hx
    exact hloc (Subgroup.mem_inf.2 ⟨hx'.1, hspl (Subgroup.mem_inf.2
      ⟨hx'.1, Gal_anti (totallyRealSubfield_le_of_le (le_sup_left : L ≤ L ⊔ Mp)) hx'.2⟩)⟩)

end GaloisOverRealSubfield
end DeRhamReciprocity.F
end
end
section

noncomputable section
namespace DeRhamReciprocity.F
namespace CyclicStepExtension

theorem existsSplitExtensionIrreducible_holds (hs : TotallyRealTowerCyclotomicStep) : ExistsSplitExtensionIrreducible := fun hc =>
  GaloisOverRealSubfield.existsSplitExtensionIrreducible_of (CyclicTowerConstruction.existsTotallyRealTowerOfDegree_of_step hs hc) FinitePrimesOverSet.finitePlaceRepresentativesOver_holds hc

end CyclicStepExtension
end DeRhamReciprocity.F

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.SplittingClausePreserved
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BlockMonodromySupport DeRhamReciprocity.F.FirstFieldsAndLabels DeRhamReciprocity.F.ChainGaloisWeightsUp DeRhamReciprocity.F.FirstFieldsSplitStatement
open DworkFamily.BrauerDescentCMFields (maximalRealSubfield_mono₂ cm_key loc_anti spl_mono divisionPlaces_mono)

theorem keep (hFd : FdSup) {p n : ℕ} [Fact p.Prime] {K Y N₀ : Fld} {r : Rep n (Ol p)}
    {an bn : Fin (n - 1) → (Qb →+* Ql p) → ℤ} {L₀ Mp Yv : Fld} {σ₀ : Fin (2 * n) → G} {B₀ : Finset ℕ}
    {U : Fin (n - 1) → Set (Ideal Zb)} (hK : Fd K) (hab : ∀ t, AutomorphyLifting.X.IsConjugateSymmetricWeights K 1 (fun j => {an t j, bn t j}))
    (hF : FirstFieldsProperties p K Y N₀ r L₀ Mp Yv σ₀ B₀) (hdv : ∀ t, IsSplitPlaceSetAwayFromEll p (L₀ ⊔ Mp) (U t))
    (hUd : ∀ t t', t ≠ t' → Disjoint (U t) (U t'))
    (hjt : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∃ β : Multiset ℕ, HasJordanType L₀ P r β ∧
      (2 * Nat.factorial n) • β = ∑ i, labelPredictedJordanType ((σ₀ i)⁻¹ • P) U (Nat.factorial n))
    (L M : Fld) (σ : Fin (2 * n) → G) (hE : Ext L₀ L Yv) (hM : M = (L₀ ⊔ Mp) ⊔ L)
    (hσ : ∀ i, (σ₀ i)⁻¹ * σ i ∈ Gal (L₀ ⊔ Mp))
    (hloc : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → Spl L P ∧ loc L P ≤ Gal ((L₀ ⊔ Mp) ⊔ L))
    (hsp : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L P) :
    Good p K Y N₀ r an bn B₀ U L M σ := by
  subst hM
  have hLL : L₀ ≤ L := chain_le hE.chain
  have hKL : K ≤ L₀ := chain_le hF.ext.chain
  have fd0 : Fd (L₀ ⊔ Mp) := hF.extM.fd
  have hMe : (L₀ ⊔ Mp) ⊔ L = L ⊔ Mp :=
    le_antisymm (sup_le (sup_le (hLL.trans le_sup_left) le_sup_right) le_sup_left)
      (sup_le le_sup_right (le_sup_right.trans le_sup_left))
  have fdM : Fd ((L₀ ⊔ Mp) ⊔ L) := by rw [hMe]; exact hFd L Mp hE.fd hF.tr
  have finL : FiniteDimensional ℚ L := hE.fd.1.fd
  have finM : FiniteDimensional ℚ ↥((L₀ ⊔ Mp) ⊔ L) := fdM.1.fd
  have galM : Gal ((L₀ ⊔ Mp) ⊔ L) = Gal (L₀ ⊔ Mp) ⊓ Gal L := gal_sup _ _
  have hle0 : L₀ ⊔ Mp ≤ (L₀ ⊔ Mp) ⊔ L := le_sup_left
  have nrm : ∀ g ∈ Gal (kp L), ∀ h ∈ Gal ((L₀ ⊔ Mp) ⊔ L), g * h * g⁻¹ ∈ Gal ((L₀ ⊔ Mp) ⊔ L) := by
    intro g hg h hh
    rw [galM] at hh ⊢
    have hg0 : g ∈ Gal (kp L₀) := Gal_anti (maximalRealSubfield_mono₂ hLL) hg
    refine ⟨?_, conj_mem_gal_of_mem_gal_maxReal hE.fd hg hh.2⟩
    have hh0 := hh.1
    rw [gal_sup] at hh0 ⊢
    exact ⟨conj_mem_gal_of_mem_gal_maxReal hF.fd hg0 hh0.1, hF.gal.2 g hg0 h hh0.2⟩
  have go : GalOver L ((L₀ ⊔ Mp) ⊔ L) :=
    ⟨le_sup_right, fun g hg h hh => nrm g (Gal_anti inf_le_left hg) h hh⟩
  have galoisOverRealSubfield₂ : GalOver (kp L) ((L₀ ⊔ Mp) ⊔ L) := ⟨inf_le_left.trans le_sup_right, nrm⟩
  have splL : ∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) → Spl L₀ P → Spl L P := by
    intro P hP hc s0
    rcases hc with hc | hc
    · exact (hloc P hP hc).1
    · exact hsp P hP hc
  have locM : ∀ P : Ideal Zb, (¬ Off B₀ P ∨ (p : Zb) ∈ P) → loc L₀ P ≤ Gal (L₀ ⊔ Mp) →
      loc L P ≤ Gal ((L₀ ⊔ Mp) ⊔ L) := by
    intro P _ h0 g hg
    rw [galM]
    exact ⟨h0 (loc_anti hLL P hg), hg.2⟩
  have extL : Ext K L Y := ⟨hE.fd, hF.ext.chain.trans hE.chain, disj_trans hF.ext.disj hE.disj hF.yle⟩
  have extM : Ext K ((L₀ ⊔ Mp) ⊔ L) Y :=
    ⟨fdM, (hF.ext.chain.trans hE.chain).tail go, disj_sup hF.extM.disj hE.disj hF.yle hF.mle le_sup_left⟩
  have bf : AutomorphyLifting.IsDefiniteUnitaryBaseField p 4 ((L₀ ⊔ Mp) ⊔ L) := by
    refine ⟨fdM, ?_, ?_, ?_⟩
    · intro P hP hp
      obtain ⟨s0, P', hP', hpP', hns⟩ := hF.bf.ell P hP hp
      refine ⟨spl_mono fd0 fdM hle0 s0, P', hP', hpP', ?_⟩
      rintro ⟨g, hg, he⟩
      exact hns ⟨g, Gal_anti (maximalRealSubfield_mono₂ hle0) hg, he⟩
    · intro P hP
      exact (hF.bf.q P hP).imp (spl_mono fd0 fdM hle0) (fun h => h.trans (AutomorphyLifting.PrescribedCompletionTower.qq_le_qq_of_field_le finM hle0 hP))
    · have := finM
      exact hF.bf.d.trans (IntermediateField.finrank_le_of_le_right hle0)
  have hinf : ∀ g ∈ Gal L, ∃ h ∈ CyclotomicTowerGalois p L, h⁻¹ * g ∈ Gal ((L₀ ⊔ Mp) ⊔ L) := by
    intro g hg
    obtain ⟨k, ⟨hk, hke⟩, hkg⟩ := hF.hinf g (Gal_anti hLL hg)
    obtain ⟨h, hh, he, hhk, -⟩ := hF.frattiniJointImage L hLL finL hE.disj k hk
    refine ⟨h, ⟨hh, he.trans hke⟩, ?_⟩
    rw [galM]
    refine Subgroup.mem_inf.2 ⟨?_, mul_mem (inv_mem hh) hg⟩
    have := mul_mem hhk hkg
    simpa [mul_assoc] using this
  have irr : IsIrreducibleOnCyclotomicTower ((L₀ ⊔ Mp) ⊔ L) r := by
    have h0 := hF.irr
    unfold DeRhamReciprocity.IsIrreducibleOnCyclotomicTower DeRhamReciprocity.Spans at h0 ⊢
    apply top_unique
    rw [← h0]
    apply Submodule.span_mono
    rintro _ ⟨g, hg', rfl⟩
    obtain ⟨hg, hge⟩ := hg'
    obtain ⟨h, hh, he, hhg, hr⟩ := hF.frattiniJointImage L hLL finL hE.disj g (Gal_anti le_sup_left hg)
    refine ⟨h, ⟨?_, he.trans hge⟩, ?_⟩
    · rw [galM]
      refine ⟨?_, hh⟩
      have := mul_mem hg (inv_mem hhg)
      simpa [mul_assoc] using this
    · simp only [AutomorphyLiftingStatement.gen, hr]
  have atp : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
      Spl L P ∧ loc L P ≤ Gal ((L₀ ⊔ Mp) ⊔ L) ⊓ Gal N₀ := by
    intro P hP hp
    obtain ⟨s0, l0⟩ := hF.atp P hP hp
    refine ⟨splL P hP (Or.inr hp) s0, fun g hg => ?_⟩
    have h1 := l0 (loc_anti hLL P hg)
    exact ⟨locM P (Or.inr hp) (l0.trans inf_le_left) hg, h1.2⟩
  have spl : ∀ P : Ideal Zb, P.IsMaximal → (¬ Off B₀ P ∨ (p : Zb) ∈ P) →
      Spl L P ∧ loc L P ≤ Gal ((L₀ ⊔ Mp) ⊔ L) := by
    intro P hP hc
    by_cases hB : ¬ Off B₀ P
    · exact hloc P hP hB
    obtain ⟨s0, l0⟩ := hF.spl P hP hc
    exact ⟨splL P hP hc s0, locM P hc l0⟩
  have jt : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∃ β : Multiset ℕ, HasJordanType L P r β ∧
      (2 * Nat.factorial n) • β = ∑ i, labelPredictedJordanType ((σ i)⁻¹ • P) U (Nat.factorial n) := by
    intro P hP hp
    obtain ⟨β, ⟨h1, h2⟩, he⟩ := hjt P hP hp
    have nz1 : InertiaImageInfinite L P r → InertiaImageInfinite L₀ P r := fun h N hN => by
      obtain ⟨g, hg, hne⟩ := h N hN
      exact ⟨g, ⟨⟨hg.1.1, Gal_anti hLL hg.1.2⟩, hg.2⟩, hne⟩
    have nz2 : InertiaImageInfinite L₀ P r → InertiaImageInfinite L P r := fun h N hN => by
      obtain ⟨g, hg, hne⟩ := h (N ⊔ L) inferInstance
      have hg2 := hg.2
      rw [gal_sup] at hg2
      exact ⟨g, ⟨⟨hg.1.1, hg2.2⟩, hg2.1⟩, hne⟩
    refine ⟨β, ⟨fun hz => ?_, fun hz => h2 (fun h => hz (nz2 h))⟩, ?_⟩
    · obtain ⟨N, hN, hf⟩ := h1 (nz1 hz)
      exact ⟨N, hN, fun g hg => hf g ⟨⟨hg.1.1, Gal_anti hLL hg.1.2⟩, hg.2⟩⟩
    rw [he]
    refine Finset.sum_congr rfl fun i _ => labelPredictedJordanType_congr _ hUd fun t => ?_
    have hm := hσ i
    have hk : Gal (L₀ ⊔ Mp) ≤ Gal (kp (L₀ ⊔ Mp)) := Gal_anti inf_le_left
    have e : (σ i)⁻¹ • P = ((σ₀ i)⁻¹ * σ i)⁻¹ • ((σ₀ i)⁻¹ • P) := by
      rw [smul_smul]
      simp [mul_inv_rev]
    rw [e]
    constructor
    · intro hQ
      exact (hdv t).inv _ hQ _ (hk (inv_mem hm))
    · intro hQ
      have := (hdv t).inv _ hQ _ (hk hm)
      rwa [smul_inv_smul] at this
  exact ⟨hE.fd, fdM, extL, extM, bf, go, galoisOverRealSubfield₂, hinf, irr, atp, spl,
    fun t => divisionPlaces_mono fd0 fdM hle0 (hdv t), fun t => weightCondition_mono hK fdM (hKL.trans (le_sup_left.trans hle0)) (hab t), jt⟩

theorem existsFirstFieldsSplit_holds (hFF : ExistsFirstFields) (hFL : ExistsPlaceLabels) : ExistsFirstFieldsSplit := by
  intro p n _ K Y N₀ r an bn h1 hK hMu hAv hN hrep hur hirr hsym hab
  obtain ⟨L₀, Mp, Yv, σ₀, B₀, hF⟩ := hFF p n K Y N₀ r h1 hK hMu hAv hN hrep hur hirr
  obtain ⟨U, hUB, hUd, hdv, hjt⟩ := hFL p n K Y N₀ r L₀ Mp Yv σ₀ B₀ h1 hK hMu hrep hur hsym hF
  refine ⟨L₀, L₀ ⊔ Mp, Yv, hF.nfL, hF.nfM, σ₀, B₀, U, hF.fd, le_sup_left, hF.twr, hF.cosetRepresentatives,
    fun P hP hp => (hF.spl P hP (Or.inr hp)).1, fun P hP hB => hF.spl P hP (Or.inl hB), hF.p0, hF.av, hUB, hUd, ?_⟩
  intro L M σ hE hM _ hσ hloc hsp
  exact keep fdSup_holds hK (fun t => (hab t).2.2) hF hdv hUd hjt L M σ hE hM hσ (hM ▸ hloc) hsp

end DeRhamReciprocity.F.SplittingClausePreserved
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.StagewiseFieldConstruction
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BlockMonodromySupport DeRhamReciprocity.F.FirstFieldsSplitStatement
variable {p n : ℕ} [Fact p.Prime]

def StateAfterBlocks (ι : Ql p ≃+* ℂ) (an bn : Fin (n - 1) → (Qb →+* Ql p) → ℤ) (L₀ M₀ Yv : Fld) (σ₀ : Fin (2 * n) → G)
    (B₀ : Finset ℕ) (U : Fin (n - 1) → Set (Ideal Zb)) (s : ℕ) : Prop :=
  ∃ (hs : s ≤ n - 1) (L M : Fld) (_ : NumberField L) (_ : NumberField M) (σ : Fin (2 * n) → G)
    (Yb : Fin s → Rep 2 (Ol p)) (πY : Fin s → Cusp M (Fin 2)),
    Ext L₀ L Yv ∧ M = M₀ ⊔ L ∧ FieldTower₃ L (M₀ ⊔ L) ∧ IsCosetRepresentativeSystem L M σ ∧ (∀ i, (σ₀ i)⁻¹ * σ i ∈ Gal M₀) ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → Spl L P ∧ loc L P ≤ Gal (M₀ ⊔ L)) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L P) ∧
    (∀ t, Blk ι M B₀ (U (Fin.castLE hs t)) 1 (an (Fin.castLE hs t)) (bn (Fin.castLE hs t)) (Yb t) (πY t)) ∧
    (∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (Yb t)) (cjR (σ i') (Yb t')))

theorem stateAfterBlocks_zero {ι : Ql p ≃+* ℂ} {an bn : Fin (n - 1) → (Qb →+* Ql p) → ℤ} {L₀ M₀ Yv : Fld}
    {σ₀ : Fin (2 * n) → G} {B₀ : Finset ℕ} {U : Fin (n - 1) → Set (Ideal Zb)} [NumberField L₀] [NumberField M₀]
    (hfd : Fd L₀) (hle : L₀ ≤ M₀) (htw : FieldTower₃ L₀ M₀) (hR : IsCosetRepresentativeSystem L₀ M₀ σ₀)
    (hsp : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L₀ P)
    (hB0 : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → Spl L₀ P ∧ loc L₀ P ≤ Gal M₀) : StateAfterBlocks ι an bn L₀ M₀ Yv σ₀ B₀ U 0 := by
  have hD : LinearlyDisjointFromGalois L₀ L₀ Yv := by
    unfold AutomorphyLiftingStatement.LinearlyDisjointFromGalois
    intro g hg
    exact ⟨g, hg, by simp [one_mem]⟩
  refine ⟨Nat.zero_le _, L₀, M₀, inferInstance, inferInstance, σ₀, Fin.elim0, Fin.elim0,
    ⟨hfd, Relation.ReflTransGen.refl, hD⟩, (sup_eq_left.mpr hle).symm, by rw [sup_eq_left.mpr hle]; exact htw, hR, fun i => by simp [one_mem], ?_, hsp,
    fun t => t.elim0, fun _ _ t => t.elim0⟩
  intro P hP hB
  rw [sup_eq_left.mpr hle]
  exact hB0 P hP hB

theorem jordanType_eq_labelPredictedJordanType {s : ℕ} (M : Fld) (Q : Ideal Zb) (Yb : Fin s → Rep 2 (Ol p)) (U : Fin s → Set (Ideal Zb)) (D : ℕ)
    (h : ∀ t, InertiaImageInfinite M Q (Yb t) ↔ Q ∈ U t) (hd : ∀ t t', t ≠ t' → Disjoint (U t) (U t')) :
    symPowerProductJordanType M Q Yb (fun t => t.val + 1) D = labelPredictedJordanType Q U D := by
  unfold symPowerProductJordanType labelPredictedJordanType
  have hiff : (∃ t, InertiaImageInfinite M Q (Yb t)) ↔ ∃ t, Q ∈ U t := exists_congr h
  by_cases hq : ∃ t, Q ∈ U t
  · have hq' := hiff.mpr hq
    rw [dif_pos hq', dif_pos hq]
    have e : Classical.choose hq' = Classical.choose hq := by
      by_contra hne
      exact Set.disjoint_left.mp (hd _ _ hne) ((h _).mp (Classical.choose_spec hq')) (Classical.choose_spec hq)
    rw [e]
  · rw [dif_neg (fun h' => hq (hiff.mp h')), dif_neg hq]

theorem stateAfterBlocks_succ (hY : RankTwoBlockExtension) (hK : AvoidFieldsAndWitnesses) (hFl : PolarisedDeformation.K.Fl) {ι : Ql p ≃+* ℂ} {K Y N₀ : Fld} {r : Rep n (Ol p)}
    {an bn : Fin (n - 1) → (Qb →+* Ql p) → ℤ} {L₀ M₀ Yv : Fld} {σ₀ : Fin (2 * n) → G} {B₀ : Finset ℕ}
    {U : Fin (n - 1) → Set (Ideal Zb)} (hMu : ContainsTwoPRootsOfUnity p K) (hp0 : p ∉ B₀) (hAv : IsAvoidField L₀ Yv) (hUB : ∀ t, ∀ P ∈ U t, ¬ Off B₀ P)
    (hUd : ∀ t t', t ≠ t' → Disjoint (U t) (U t'))
    (hab : ∀ t, an t ≠ bn t ∧ (∀ j, an t j + bn t j = 1) ∧ AutomorphyLifting.X.IsConjugateSymmetricWeights K 1 (fun j => {an t j, bn t j}))
    (hk : ∀ (L M : Fld) (σ : Fin (2 * n) → G), Ext L₀ L Yv → M = M₀ ⊔ L → IsCosetRepresentativeSystem L M σ →
      (∀ i, (σ₀ i)⁻¹ * σ i ∈ Gal M₀) →
      (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → Spl L P ∧ loc L P ≤ Gal (M₀ ⊔ L)) →
      (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L P) → Good p K Y N₀ r an bn B₀ U L M σ)
    {s : ℕ} (hsn : s < n - 1) (h : StateAfterBlocks ι an bn L₀ M₀ Yv σ₀ B₀ U s) : StateAfterBlocks ι an bn L₀ M₀ Yv σ₀ B₀ U (s + 1) := by
  obtain ⟨hs, L, M, hL, hM, σ, Yb, πY, hE, hMe, htw, hR, hσ, hloc, hsp, hB, hS⟩ := h
  have G0 := hk L M σ hE hMe hR hσ hloc hsp
  have := hAv.fin
  have hKL : K ≤ L := hK.2.2.2.1 K L Y G0.extL
  have hMuL : ContainsTwoPRootsOfUnity p L := fun z hz => hKL (hMu z hz)
  have automorphicTwistModulus_of_hypotheses : FieldTower₃ L M := by rw [hMe]; exact htw
  obtain ⟨Yw, hAw, hle⟩ := hK.1 L (M ⊔ Yv) G0.fdL inferInstance
  let t0 : Fin (n - 1) := ⟨s, hsn⟩
  have hdis : ∀ t : Fin s, Disjoint (U t0) (U (Fin.castLE hs t)) := by
    intro t
    refine hUd t0 _ ?_
    intro he
    have h1 := congrArg Fin.val he
    have h2 := t.isLt
    simp [t0] at h1
    omega
  obtain ⟨L', hL', hML', σ', Yn, πn, πY', hT, _hFd', _hFdM', hD, hR', hσ', hloc', hBo, hBn, hS'⟩ :=
    hY p s ι L M Yw (Fin (2 * n)) σ B₀ (fun t => U (Fin.castLE hs t)) (fun _ => 1)
      (fun t => an (Fin.castLE hs t)) (fun t => bn (Fin.castLE hs t)) Yb πY (U t0) (an t0) (bn t0)
      G0.fdL hMuL G0.fdM G0.go G0.galoisOverRealSubfield₂ automorphicTwistModulus_of_hypotheses hR hp0 G0.spl hB hS (G0.dv t0) (hUB t0) hdis (hab t0).1 (hab t0).2.1
      (G0.weightsAdmissible t0) hAw (le_sup_left.trans hle)
  have hEL' : Ext L L' Yw := hK.2.2.1 L L' Yw G0.fdL hT hD
  have hLL' : L ≤ L' := hK.2.2.2.1 L L' Yw hEL'
  have hM₀M : M₀ ≤ M := hMe ▸ le_sup_left
  let f : Fin (s + 1) → Option (Fin s) := fun t => if h : t.val < s then some ⟨t.val, h⟩ else none
  have finj : ∀ a b : Fin (s + 1), f a = f b → a = b := by
    intro a b hab'
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    simp only [f] at hab'
    by_cases h1 : a.val < s <;> by_cases h2 : b.val < s <;> simp [h1, h2] at hab' <;> omega
  have hs' : s + 1 ≤ n - 1 := by omega
  have hMM : M ⊔ L' = M₀ ⊔ L' := by rw [hMe, sup_assoc, sup_eq_right.mpr hLL']
  refine ⟨hs', L', M ⊔ L', hL', hML', σ', fun t => (f t).elim Yn Yb, fun t => (f t).elim πn πY', ?_, ?_, ?_, hR', ?_,
    ?_, fun P hP hp => (hloc' P hP (Or.inr hp)).1, ?_, ?_⟩
  · exact hK.2.1 L₀ L L' Yv Yw hE hEL' (le_sup_right.trans hle)
  · exact hMM
  · have h4 := hFl.2.2.2.1 L (M₀ ⊔ L) L' G0.fdL htw hT
    rwa [sup_comm, sup_assoc, sup_eq_right.mpr hLL'] at h4
  · intro i
    have h1 := hσ i
    have h2 : (σ i)⁻¹ * σ' i ∈ Gal M₀ := Gal_anti hM₀M (hσ' i)
    have h3 := (Gal M₀).mul_mem h1 h2
    simpa [mul_assoc] using h3
  · intro P hP hPB
    rw [← hMM]
    exact hloc' P hP (Or.inl hPB)
  · intro t
    by_cases ht : t.val < s
    · have e : Fin.castLE hs' t = Fin.castLE hs ⟨t.val, ht⟩ := Fin.ext rfl
      simp only [f, dif_pos ht, Option.elim]
      rw [e]
      exact hBo ⟨t.val, ht⟩
    · have e : Fin.castLE hs' t = t0 := Fin.ext (by have := t.isLt; simp [t0]; omega)
      simp only [f, dif_neg ht, Option.elim]
      rw [e]
      exact hBn
  · intro i i' t t' hne
    refine hS' i i' (f t) (f t') ?_
    intro he
    apply hne
    simp only [Prod.mk.injEq] at he ⊢
    exact ⟨he.1, finj _ _ he.2⟩

theorem filPre_of (hY : RankTwoBlockExtension) (hK : AvoidFieldsAndWitnesses) (hFl : PolarisedDeformation.K.Fl) (hL : LocY) (hA : ExistsFirstFieldsSplit) (hZr : LocY → BlockMonodromyNonzeroIff) : FilPre := by
  have hZ := hZr hL
  intro p n _ ι K Y N₀ r an bn hn hK0 hMu hAv hN₀ hr hUn hIrr hSym hab
  obtain ⟨L₀, M₀, Yv, hL₀, hM₀, σ₀, B₀, U, hfd, hle, crystallineWeightsPrimeRank_of, hR, hsp0, hB0, hp0, hAvv, hUB, hUd, hk⟩ :=
    hA p n K Y N₀ r an bn hn hK0 hMu hAv hN₀ hr hUn hIrr hSym hab
  have main : ∀ s, s ≤ n - 1 → StateAfterBlocks ι an bn L₀ M₀ Yv σ₀ B₀ U s := by
    intro s
    induction s with
    | zero => intro _; exact stateAfterBlocks_zero hfd hle crystallineWeightsPrimeRank_of hR hsp0 hB0
    | succ s ih => intro hs; exact stateAfterBlocks_succ hY hK hFl hMu hp0 hAvv hUB hUd hab hk (by omega) (ih (by omega))
  obtain ⟨hs, L, M, hL, hM, σ, Yb, πY, hE, hMe, htw, hR', hσ, hloc, hsp, hB, hS⟩ := main (n - 1) le_rfl
  have G0 := hk L M σ hE hMe hR' hσ hloc hsp
  have hB' : ∀ t, Blk ι M B₀ (U t) 1 (an t) (bn t) (Yb t) (πY t) := fun t => hB t
  have hnz : ∀ t (P : Ideal Zb) (g : G), P.IsMaximal → (p : Zb) ∉ P → (InertiaImageInfinite M (g • P) (Yb t) ↔ g • P ∈ U t) :=
    fun t P g hP hp => hZ p ι M B₀ (U t) (an t) (bn t) (Yb t) (πY t) G0.fdM (hB' t) P g hP hp
  refine ⟨L, M, hL, hM, σ, B₀, U, Yb, πY, G0.extL, G0.extM, G0.bf, G0.go, G0.galoisOverRealSubfield₂, (by rw [hMe]; exact htw), hR', hp0, G0.hinf, G0.irr,
    G0.atp, hB', fun t P hP => ⟨hUB t P hP, (G0.dv t).ne P hP⟩, hS, ?_⟩
  intro P hP hp
  obtain ⟨β, hβ, heq⟩ := G0.jt P hP hp
  refine ⟨β, hβ, ?_, ?_⟩
  · intro i t t' h1 h2
    by_contra hne
    exact Set.disjoint_left.mp (hUd t t' hne) ((hnz t P _ hP hp).mp h1) ((hnz t' P _ hP hp).mp h2)
  · rw [heq]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (jordanType_eq_labelPredictedJordanType M _ Yb U _ (fun t => hnz t P _ hP hp) hUd).symm

end DeRhamReciprocity.F.StagewiseFieldConstruction
end
end
section

namespace DeRhamReciprocity.F.FirstFieldsSplitting

theorem existsFirstFieldsSplit_holds (hF : DeRhamReciprocity.F.FirstFieldsAndLabels.ExistsFirstFields) (hL : DeRhamReciprocity.F.FirstFieldsAndLabels.ExistsPlaceLabels) : DeRhamReciprocity.F.FirstFieldsSplitStatement.ExistsFirstFieldsSplit :=
  DeRhamReciprocity.F.SplittingClausePreserved.existsFirstFieldsSplit_holds hF hL

theorem filPre_of (hY : DeRhamReciprocity.F.RankTwoBlockExtension) (hK : DeRhamReciprocity.AvoidFieldsAndWitnesses) (hFl : PolarisedDeformation.K.Fl) (hL : DeRhamReciprocity.F.LocY) (hF : DeRhamReciprocity.F.FirstFieldsAndLabels.ExistsFirstFields)
    (hFL : DeRhamReciprocity.F.FirstFieldsAndLabels.ExistsPlaceLabels) (hZr : DeRhamReciprocity.F.LocY → DeRhamReciprocity.F.BlockMonodromySupport.BlockMonodromyNonzeroIff) : DeRhamReciprocity.F.FilPre :=
  DeRhamReciprocity.F.StagewiseFieldConstruction.filPre_of hY hK hFl hL (DeRhamReciprocity.F.SplittingClausePreserved.existsFirstFieldsSplit_holds hF hFL) hZr

end DeRhamReciprocity.F.FirstFieldsSplitting

end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace DeRhamReciprocity.F.FirstFieldsAssembly
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.FirstFieldsAndLabels DeRhamReciprocity.F.FirstFieldsStatements

theorem galOver_sup {L Mp : Fld} (h : GalOver (kp L) Mp) : GalOver L (L ⊔ Mp) := by
  have hk : kp L ≤ L := by unfold kp; exact inf_le_left
  refine ⟨le_sup_left, fun g hg x hx => ?_⟩
  rw [Gal_sup] at hx ⊢
  exact ⟨(Gal L).mul_mem ((Gal L).mul_mem hg hx.1) ((Gal L).inv_mem hg), h.2 g (Gal_anti hk hg) x hx.2⟩

theorem existsFirstFields_of (hk : DeRhamReciprocity.AvoidFieldsAndWitnesses) (ht : FTw) (hr : FinitePlaceRepresentatives) (hc : ExistsTotallyRealFieldOfDegree) (hi : AvoidFieldKeepsIrreducible) (hh : ExistsAvoidingFieldCyclotomic) (hb : FBf)
    (hx : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) : ExistsFirstFields := by
  intro p n _ K Y N₀ r hn hK _ hY hN hrep hae hirr
  obtain ⟨B, hB⟩ := hae
  set B₀ : Finset ℕ := (B ∪ (Finset.range 25).filter Nat.Prime).erase p with hB₀
  set Bs : Finset ℕ := insert p B₀ with hBs
  obtain ⟨Y₁, hY₁, hY₁i⟩ := hi p n K r hK hrep hirr
  have := hY.fin; have := hY₁.fin
  obtain ⟨Y', hY', hY'le⟩ := hk.1 K (Y ⊔ Y₁) hK inferInstance
  obtain ⟨L₀, hL₀, hL₀s⟩ := ht K Y' N₀ Bs hK hY' hN
  have fL₀ : Fd L₀ := hL₀.fd
  have hKL : K ≤ L₀ := hk.2.2.2.1 K L₀ Y' hL₀
  obtain ⟨Y₂, hY₂, hY₂h⟩ := hh p L₀ fL₀
  have := hY'.fin; have := hY₂.fin
  obtain ⟨X₁, hX₁, hX₁le⟩ := hk.1 L₀ (Y' ⊔ Y₂) fL₀ inferInstance
  obtain ⟨S, hSm, hS⟩ := hr (kp L₀) Bs fL₀.1.tr.1
  obtain ⟨Mp, σ₀, hMtw, hMtr, hMgal, hMdisj, hMrps, hLocalIntertwiningIntegral⟩ :=
    hc L₀ X₁ (2 * n) S fL₀ (by omega) hX₁.le hX₁.fin hX₁.gal hSm
  have fM : Fd (L₀ ⊔ Mp) := fdSup_holds L₀ Mp fL₀ hMtr
  have := fM.1.fd
  have := fL₀.1.fd
  obtain ⟨Y₃, hY₃, hMY₃, hY₃f⟩ := hx p L₀ Unit (fun _ => n) (fun _ => r) (L₀ ⊔ Mp) fL₀
    (fun _ => PolarisedDeformation.hu.isRep_mono (Gal_anti hKL) hrep) inferInstance
  have := hY₃.fin
  obtain ⟨Yv, hYv, hYvle⟩ := hk.1 L₀ (Y ⊔ Y₃) fL₀ inferInstance
  have hLM : Ext L₀ (L₀ ⊔ Mp) Y' := ⟨fM, Relation.ReflTransGen.single (galOver_sup hMgal),
    hk.2.2.2.2.1 L₀ (L₀ ⊔ Mp) Y' X₁ hMdisj (le_sup_left.trans hX₁le)⟩
  have hKM : Ext K (L₀ ⊔ Mp) Y' := hk.2.1 K L₀ (L₀ ⊔ Mp) Y' Y' hL₀ hLM le_rfl
  have hsplit : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off Bs P → Spl L₀ P ∧ loc L₀ P ≤ Gal (L₀ ⊔ Mp) :=
    fun P hP ho => ⟨(hL₀s P hP ho).1, by
      obtain ⟨P', hP', g, hg, rfl⟩ := hS P hP ho
      exact hLocalIntertwiningIntegral P' hP' g hg⟩
  have hpB : ∀ P : Ideal Zb, (p : Zb) ∈ P → ¬ Off Bs P := fun P hp ho =>
    ho p (Finset.mem_insert_self _ _) Fact.out hp
  have hlt : ∀ q < 25, q.Prime → q ∈ Bs := fun q hq hqp => by
    rcases eq_or_ne q p with rfl | h
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h, Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨Finset.mem_range.2 hq, hqp⟩)⟩)
  refine ⟨L₀, Mp, Yv, σ₀, B₀, ?_⟩
  exact
    { nfL := { to_charZero := inferInstance, to_finiteDimensional := fL₀.1.fd }
      nfM := { to_charZero := inferInstance, to_finiteDimensional := fM.1.fd }
      fd := fL₀
      twr := hMtw
      tr := hMtr
      gal := hMgal
      cosetRepresentatives := hMrps
      p0 := Finset.notMem_erase _ _
      av := hYv
      yle := le_sup_left.trans hYvle
      mle := hMY₃.trans (le_sup_right.trans hYvle)
      ext := ⟨fL₀, hL₀.chain, hk.2.2.2.2.1 K L₀ Y Y' hL₀.disj (le_sup_left.trans hY'le)⟩
      extM := ⟨fM, hKM.chain, hk.2.2.2.2.1 K (L₀ ⊔ Mp) Y Y' hKM.disj (le_sup_left.trans hY'le)⟩
      bf := hb p L₀ Mp Bs (2 * n) σ₀ fL₀ hMtr (by omega) hMrps (Finset.mem_insert_self _ _) hlt hsplit
      hinf := hY₂h (L₀ ⊔ Mp) le_sup_left inferInstance
        (hk.2.2.2.2.1 L₀ (L₀ ⊔ Mp) Y₂ X₁ hMdisj (le_sup_right.trans hX₁le))
      irr := hY₁i (L₀ ⊔ Mp) (hKL.trans le_sup_left) inferInstance
        (hk.2.2.2.2.1 K (L₀ ⊔ Mp) Y₁ Y' hKM.disj (le_sup_right.trans hY'le))
      atp := fun P hP hp => ⟨(hsplit P hP (hpB P hp)).1, le_inf (hsplit P hP (hpB P hp)).2 (hL₀s P hP (hpB P hp)).2⟩
      spl := fun P hP h => hsplit P hP (by
        rcases h with h | h
        · exact fun ho => h fun q hq => ho q (Finset.mem_insert_of_mem hq)
        · exact hpB P h)
      ur := fun P hP ho hp => hB P hP fun q hq hqp => by
        rcases eq_or_ne q p with rfl | h
        · exact hp
        · exact ho q (Finset.mem_erase.2 ⟨h, Finset.mem_union_left _ hq⟩) hqp
      frattiniJointImage := fun L hL fL hd g hg => by
        obtain ⟨h, hh', e1, e2, e3⟩ := hY₃f L hL fL (hk.2.2.2.2.1 L₀ L Y₃ Yv hd (le_sup_right.trans hYvle)) g hg
        exact ⟨h, hh', e1, e2, e3 ()⟩ }

end DeRhamReciprocity.F.FirstFieldsAssembly
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace DeRhamReciprocity.F.FirstFieldsStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace SquareRootConjugation
open RealSubfieldSplittingUp

theorem conj_sqrt {x : Qb} {m : ℕ} (hx : x ^ 2 = (m : Qb)) {c : G} (hc : GreenbergWilesCohomology.Conj c) : c x = x := by
  obtain ⟨φ, hφ⟩ := hc
  have hz : φ x * φ x = (m : ℂ) := by rw [← map_mul, ← pow_two, hx, map_natCast]
  have h := congrArg Complex.im hz
  have h' := congrArg Complex.re hz
  simp only [Complex.mul_im, Complex.mul_re, Complex.natCast_im, Complex.natCast_re] at h h'
  have him : (φ x).im = 0 := by
    have hre : (φ x).re * (φ x).im = 0 := by linarith
    rcases mul_eq_zero.1 hre with h0 | h0
    · rw [h0] at h'
      have : (φ x).im * (φ x).im = 0 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) m, mul_self_nonneg (φ x).im]
      exact mul_self_eq_zero.1 this
    · exact h0
  apply φ.injective
  rw [hφ]
  exact Complex.conj_eq_iff_im.2 him

theorem bot_ne_kp {L : Fld} (hL : Fd L) : (⊥ : Fld) ≠ kp L := by
  obtain ⟨-, -, m, x, hm, hxL, hx⟩ := hL
  intro e
  have hk : x ∈ kp L := PolarisedDeformation.hf.mem_maximalRealSubfield_iff₂.2 ⟨hxL, fun c hc => conj_sqrt hx hc⟩
  rw [← e] at hk
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hk
  apply hm
  have hq : q * q = (m : ℚ) := by
    apply (algebraMap ℚ Qb).injective
    rw [map_mul, ← pow_two, hx, map_natCast]
  exact Rat.isSquare_natCast_iff.1 ⟨q, hq.symm⟩

theorem maxRealSubfield_ne {L : Fld} (hL : Fd L) : kp L ≠ L := by
  intro e
  obtain ⟨c, hc⟩ := PolarisedDeformation.hu.conj_ex
  have h1 : c ∈ Gal (kp L) := PolarisedDeformation.hu.conj_mem hc
  rw [e] at h1
  exact hL.1.cx c hc h1

end SquareRootConjugation


namespace SquareRootConjugation
open RealSubfieldSplittingUp

theorem fBf_holds : FBf := by
  intro p _ L Mp B d σ₀ hL hMp hd hrps hpB hlt hs
  have fM : Fd (L ⊔ Mp) := FirstFieldsAndLabels.fdSup_holds L Mp hL hMp
  have : FiniteDimensional ℚ ↥(L ⊔ Mp : Fld) := fM.1.fd
  have : NumberField ↥(L ⊔ Mp : Fld) := { to_charZero := inferInstance, to_finiteDimensional := fM.1.fd }
  have : FiniteDimensional ℚ L := hL.1.fd
  have : FiniteDimensional ℚ (kp L) := hL.1.tr.1
  have hσ : (σ₀ ⟨0, by omega⟩)⁻¹ * σ₀ ⟨1, by omega⟩ ∈ Gal L :=
    (Gal L).mul_mem ((Gal L).inv_mem (hrps.1 _)) (hrps.1 _)
  have hσM : (σ₀ ⟨0, by omega⟩)⁻¹ * σ₀ ⟨1, by omega⟩ ∉ Gal (L ⊔ Mp) := by
    intro h
    obtain ⟨j, -, hj⟩ := hrps.2 (σ₀ ⟨1, by omega⟩) (hrps.1 _)
    have a := hj ⟨1, by omega⟩ (by beta_reduce; rw [inv_mul_cancel]; exact (Gal _).one_mem)
    have b := hj ⟨0, by omega⟩ h
    have := a.trans b.symm
    simp [Fin.ext_iff] at this
  have hLM : L ≠ L ⊔ Mp := fun e => hσM (by rw [← e]; exact hσ)
  refine ⟨fM, fun P hP hp => ?_, fun P hP => ?_, ?_⟩
  · have ho : ¬ Off B P := fun o => o p hpB Fact.out hp
    refine ⟨spl_up le_sup_left (hs P hP ho).1 (hs P hP ho).2, _ • P, LocalLiftingRing.smul_max _ hP, ?_,
      second hMp hσ hσM (hs P hP ho).1 (hs P hP ho).2⟩
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have e : ((σ₀ ⟨0, by omega⟩)⁻¹ * σ₀ ⟨1, by omega⟩)⁻¹ • (p : Zb) = p :=
      map_natCast (MulSemiringAction.toRingHom G Zb _) p
    rw [e]; exact hp
  · by_cases ho : Off B P
    · right
      obtain ⟨l, hl, hlP⟩ := PolarisedDeformation.ke.prime_mem fM.1.fd hP
      have h25 : 25 ≤ l := by
        by_contra h
        exact ho l (hlt l (by omega) hl) hl hlP
      exact h25.trans (DworkFamily.CharacterTwistImage.prime_le_residueCard₂ hl hP hlP)
    · left; exact spl_up le_sup_left (hs P hP ho).1 (hs P hP ho).2
  · have h1 := two_mul_le bot_le (bot_ne_kp hL)
    have h2 := two_mul_le (maximalRealSubfield_le L) (maxRealSubfield_ne hL)
    have h3 := two_mul_le (le_sup_left : L ≤ L ⊔ Mp) hLM
    rw [IntermediateField.finrank_bot] at h1
    omega

end SquareRootConjugation

end DeRhamReciprocity.F.FirstFieldsStatements
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace DeRhamReciprocity.F.FirstFieldsAndLabels

theorem existsFirstFields_of_avoidFields (hk : DeRhamReciprocity.AvoidFieldsAndWitnesses) (hf : PolarisedDeformation.K.Fl) (hx : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) (hc : FirstFieldsStatements.ExistsTotallyRealFieldOfDegree) : ExistsFirstFields :=
  FirstFieldsAssembly.existsFirstFields_of hk (FirstFieldsStatements.FirstFieldsTower.fTw_of hf hk) (FirstFieldsStatements.IrreducibilityAvoidingField.fRep_of hf) hc
    (FirstFieldsStatements.IrreducibilityAvoidingField.fIrr_of hx) (FirstFieldsStatements.IrreducibilityAvoidingField.existsAvoidingFieldCyclotomic_of hx) FirstFieldsStatements.SquareRootConjugation.fBf_holds hx

end DeRhamReciprocity.F.FirstFieldsAndLabels

end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace DeRhamReciprocity.F.FirstFieldsStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

theorem fCyc_holds (hC : CyclicTotallyRealExtension₂) : ExistsTotallyRealFieldOfDegree := fun L X d S hL hd hLX hX hXo hS => by
  obtain ⟨Mp, σ, a, b, c, e, f, g⟩ := CyclicStepExtension.existsTotallyRealTowerOfDegree_holds hC L X d S hL hd hLX hX hXo hS
  exact ⟨Mp, σ, c, a, b, e, f, g⟩

end DeRhamReciprocity.F.FirstFieldsStatements

namespace DeRhamReciprocity.F.FirstFieldsAndLabels

theorem existsFirstFields_holds : ExistsFirstFields :=
  existsFirstFields_of_avoidFields DeRhamReciprocity.avoidFieldsAndWitnesses_holds DeRhamReciprocity.kFl DeRhamReciprocity.frattini_avoidFieldKeepsJointImage_holds (FirstFieldsStatements.fCyc_holds DeRhamReciprocity.F.exists_cyclotomic_subfield_of_degree)

end DeRhamReciprocity.F.FirstFieldsAndLabels

end
end
