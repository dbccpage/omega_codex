import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.DecompositionRootsOfUnity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace FrameAscent₂
open TowerNormalityConjugate
variable {p n : ℕ} [Fact p.Prime]

theorem sep_up (hI : In) {L M L' : Fld} {I : Type} (σ σ' : I → G) (A A' : Rep 2 (Ol p)) (i i' : I)
    (hg : GalOver L M) (hr : ∀ i, σ i ∈ Gal L) (hσ : ∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) (hA : IsRep (Gal M) A)
    (hA' : IsRep (Gal M) A') (hL : FiniteDimensional ℚ L') (h : Sep M (cjR (σ i) A) (cjR (σ i') A')) :
    Sep (M ⊔ L') (cjR (σ' i) A) (cjR (σ' i') A') := by
  have h1 := hI.sepCj p L M L' (σ i) (σ i') ((σ i)⁻¹ * σ' i) ((σ i')⁻¹ * σ' i') A A' hg (hr i) (hr i') (hσ i) (hσ i')
    hA hA' hL h
  simpa only [mul_inv_cancel_left] using h1

theorem partialFrame_restrict (hI : In) {ι : Ql p ≃+* ℂ} {K Y : Fld} {r : Rep n (Ol p)} {c s : ℕ} {B₀ : Finset ℕ}
    {Ub : Fin (s + 1) → Set (Ideal Zb)} {Uw : Fin s → Set (Ideal Zb)} {ab bb : Fin (s + 1) → ℤ}
    {Yb : Fin (s + 1) → Rep 2 (Ol p)} {k : ℕ} {L M : Fld} [NumberField M] {σ : Fin c → G}
    (hr : IsRep (Gal K) r) (hY : FiniteDimensional ℚ Y) (hF : PartialBlockFrame ι K Y r c s B₀ Ub Uw ab bb Yb k L M σ) :
    ∃ Z : Fld, IsAvoidField L Z ∧ Y ≤ Z ∧ M ≤ Z ∧ ∀ (L' : Fld) [NumberField (M ⊔ L' : Fld)], Ext L L' Z →
      ∃ σ' : Fin c → G, (∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) ∧ PartialBlockFrame ι K Y r c s B₀ Ub Uw ab bb Yb k L' (M ⊔ L') σ' := by
  obtain ⟨Z, hZ1, hZ2, hZ3, hZ⟩ := hI.fldUp hI.sharedTransfer.frattiniAvoidField₂ hI.sharedTransfer.avoidFieldsTransfer hI.jordanTypeFirst p n c s K Y L M r σ B₀ Ub Uw
    hr hF.extL hF.extM hF.splitFieldPair₂ hF.lab hY
  refine ⟨Z, hZ1, hZ2, hZ3, fun L' _ hL' => ?_⟩
  obtain ⟨σ', hσ, hK1, hK2, hfl, hlab⟩ := hZ Z L' le_rfl hL'
  have hle : M ≤ M ⊔ L' := le_sup_left
  have hfd : FiniteDimensional ℚ L' := hL'.fd.1.fd
  refine ⟨σ', hσ, ⟨hF.c1, hF.s0, hK1, hK2, hfl, hlab, fun t ht => ?_, fun i i' t t' ht ht' h => ?_, hF.pureOfLt⟩⟩
  · obtain ⟨π, hb⟩ := hF.blk t ht
    exact (hI.blkL hI.crystallineExactWeights₂ hI.sphericalLocalCompatibility₃ hI.transferHypothesis hI.sharedTransfer.jd0 hI.sharedTransfer.jd1 hI.sharedTransfer.relT hI.jordanTypeFirst p ι M
      (Ub t) (ab t) (bb t) (Yb t) π hF.splitFieldPair₂.fdM).2 hb (M ⊔ L') hfl.fdM hle
  · obtain ⟨π, hb⟩ := hF.blk t ht
    obtain ⟨π', hb'⟩ := hF.blk t' ht'
    exact sep_up hI σ σ' _ _ i i' hF.splitFieldPair₂.gal hF.splitFieldPair₂.cosetRepresentatives.1 hσ hb.aut.att.1 hb'.aut.att.1 hfd (hF.sep i i' t t' ht ht' h)

end FrameAscent₂
end DeRhamReciprocity.N
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace FrameConjugation
open TowerNormalityConjugate FieldTowerConjugation
variable {p : ℕ} [Fact p.Prime]

theorem conj_inv {r r' : Rep 2 (Ol p)} {K : Fld} {C : GL (Fin 2) (Ol p)} (h : ∀ g ∈ Gal K, r' g = C⁻¹ * r g * C) :
    ∀ g ∈ Gal K, r g = C⁻¹⁻¹ * r' g * C⁻¹ := by
  intro g hg
  rw [h g hg]
  group

theorem cross (hI : In) (hC : BigImageBasisChangeStable) (hN : ConjugationIsInner) {c : ℕ} {L M L' : Fld} {σ σ' : Fin c → G} (hgal : GalOver L M)
    (hrps : ∀ i, σ i ∈ Gal L) (hσ : ∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) (hgal' : GalOver L' (M ⊔ L'))
    (hrps' : ∀ i, σ' i ∈ Gal L') (hfd : FiniteDimensional ℚ (M ⊔ L' : Fld)) {Yn Yt : Rep 2 (Ol p)}
    (hYt : IsRep (Gal M) Yt) (hYt' : IsRep (Gal (M ⊔ L')) Yt) (hbt : HasBigAdjointImage (M ⊔ L') Yt)
    (hYn : IsRep (Gal (M ⊔ L')) Yn) (hbn : HasBigAdjointImage (M ⊔ L') Yn) (hfdM : FiniteDimensional ℚ M) (i i' : Fin c)
    (hd : Dens (M ⊔ L') Yn (cjR ((σ i)⁻¹ * σ i') Yt)) :
    Sep (M ⊔ L') (cjR (σ' i) Yn) (cjR (σ' i') Yt) ∧ Sep (M ⊔ L') (cjR (σ' i') Yt) (cjR (σ' i) Yn) := by
  set x := (σ i)⁻¹ * σ i' with hx
  set y := (σ' i)⁻¹ * σ' i' with hy
  have hxL : x ∈ Gal L := mul_mem (inv_mem (hrps i)) (hrps i')
  have hyL : y ∈ Gal L' := mul_mem (inv_mem (hrps' i)) (hrps' i')
  obtain ⟨C, hCg⟩ := hN p L M x ((σ i)⁻¹ * σ' i) ((σ i')⁻¹ * σ' i') Yt hgal hxL (hσ i) (hσ i') hYt
  have exy : ((σ i)⁻¹ * σ' i)⁻¹ * x * ((σ i')⁻¹ * σ' i') = y := by rw [hx, hy]; group
  rw [exy] at hCg
  have hle : Gal (M ⊔ L') ≤ Gal M := gal_anti le_sup_left
  have hCg' : ∀ g ∈ Gal (M ⊔ L'), cjR y Yt g = C⁻¹ * cjR x Yt g * C := fun g hg => hCg g (hle hg)
  have cjy := hI.conjugation_law p 2 (M ⊔ L') y Yt hfd (norm_of hgal' hyL) hYt'
  have cjx := hI.conjugation_law p 2 M x Yt hfdM (norm_of hgal hxL) hYt
  have hbx : HasBigAdjointImage (M ⊔ L') (cjR x Yt) := (hC p (M ⊔ L') _ _ C⁻¹ (conj_inv hCg')).1 (cjy.2.1 hbt)
  have hs := (hI.sepL hI.sharedTransfer.jd0 hI.sharedTransfer.jd1 hI.symA p (M ⊔ L') hfd).2.1 Yn (cjR x Yt) hYn
    (isRep_mono cjx.1 hle) hbn hbx hd
  have hT := hC p (M ⊔ L') _ _ C hCg'
  have s1 : Sep (M ⊔ L') Yn (cjR y Yt) := (hT.2 Yn).1 hs.1
  have s2 : Sep (M ⊔ L') (cjR y Yt) Yn := (hT.2 Yn).2 hs.2
  have ci := hI.conjugation_law p 2 (M ⊔ L') (σ' i) Yn hfd (norm_of hgal' (hrps' i)) hYn
  have cy := hI.conjugation_law p 2 (M ⊔ L') (σ' i) (cjR y Yt) hfd (norm_of hgal' (hrps' i)) cjy.1
  have e : σ' i * y = σ' i' := by rw [hy]; group
  constructor
  · have := ci.2.2 Yn rfl HEq.rfl (cjR y Yt) s1
    rwa [conjRep_conjRep, e] at this
  · have := cy.2.2 (cjR y Yt) rfl HEq.rfl Yn s2
    rwa [conjRep_conjRep, e] at this

end FrameConjugation
end DeRhamReciprocity.N
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace FrameStep
open TowerNormalityConjugate FieldTowerConjugation FrameAscent₂ FrameConjugation
variable {p n : ℕ} [Fact p.Prime]

theorem off_mem {c : ℕ} {L M : Fld} {σ σ' : Fin c → G} (hg : GalOver L M) (hR : IsCosetRepresentativeSystem L M σ)
    (hσ : ∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) {i i' : Fin c} (h : i ≠ i') : (σ' i)⁻¹ * σ' i' ∉ Gal M := by
  intro hm
  have hle : Gal M ≤ Gal L := gal_anti hg.1
  have hg' : σ' i' ∈ Gal L := by
    have : σ' i' = σ i' * ((σ i')⁻¹ * σ' i') := by group
    rw [this]; exact mul_mem (hR.1 i') (hle (hσ i'))
  obtain ⟨j, -, hj⟩ := hR.2 _ hg'
  have a1 := hj i' (hσ i')
  have e : (σ i)⁻¹ * σ' i' = ((σ i)⁻¹ * σ' i) * ((σ' i)⁻¹ * σ' i') := by group
  have a2 := hj i (show (σ i)⁻¹ * σ' i' ∈ Gal M by rw [e]; exact mul_mem (hσ i) hm)
  exact h (a2.trans a1.symm)

theorem step (hI : In) (hT : TowerIsGaloisChain) (hU : UnramifiedAeConjStable) (hC : BigImageBasisChangeStable) (hN : ConjugationIsInner) (ι : Ql p ≃+* ℂ) {K Y : Fld}
    {r : Rep n (Ol p)} {c s : ℕ} {B₀ : Finset ℕ} {Ub : Fin (s + 1) → Set (Ideal Zb)} {Uw : Fin s → Set (Ideal Zb)}
    {ab bb : Fin (s + 1) → ℤ} (hr : IsRep (Gal K) r) (hY : FiniteDimensional ℚ Y)
    (hab : ∀ t, ab t ≠ bb t ∧ ab t + bb t = 1) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ s) {Yb : Fin (s + 1) → Rep 2 (Ol p)}
    {L M : Fld} [NumberField M] {σ : Fin c → G} (hF : PartialBlockFrame ι K Y r c s B₀ Ub Uw ab bb Yb k L M σ) :
    ∃ (L' M' : Fld) (_ : NumberField M') (σ' : Fin c → G) (Yn : Rep 2 (Ol p)),
      PartialBlockFrame ι K Y r c s B₀ Ub Uw ab bb (Function.update Yb ⟨k, by omega⟩ Yn) (k + 1) L' M' σ' := by
  obtain ⟨Z, hZ1, hZ2, hZ3, hZ⟩ := partialFrame_restrict hI hr hY hF
  have hfl := hF.splitFieldPair₂
  have hfdM : FiniteDimensional ℚ M := hfl.fdM.1.fd
  have := nf_of_fd hfl.fdL
  let tc : Fin k → Fin (s + 1) := fun u => ⟨u.val, by omega⟩
  let ρ : Fin c × Fin c × Fin k → Rep 2 (Ol p) := fun j => cjR ((σ j.1)⁻¹ * σ j.2.1) (Yb (tc j.2.2))
  have hρ : ∀ j, IsRep (Gal M) (ρ j) ∧ AutomorphyLifting.UnrAe M (ρ j) := by
    intro j
    obtain ⟨π, hb⟩ := hF.blk (tc j.2.2) j.2.2.2
    have hx : (σ j.1)⁻¹ * σ j.2.1 ∈ Gal L := mul_mem (inv_mem (hfl.cosetRepresentatives.1 _)) (hfl.cosetRepresentatives.1 _)
    exact ⟨(hI.conjugation_law p 2 M _ _ hfdM (norm_of hfl.gal hx) hb.aut.att.1).1,
      hU p 2 M _ _ (norm_of hfl.gal hx) (unramified_ae_of_attached hb.aut.att)⟩
  obtain ⟨D, ρ₀, hρ1, hρ2, hρd⟩ := (hI.sepL hI.sharedTransfer.jd0 hI.sharedTransfer.jd1 hI.symA p M hfdM).2.2.2.1
    (Fin c × Fin c × Fin k) (fun _ => 2) ρ hρ
  set tn : Fin (s + 1) := ⟨k, by omega⟩ with htn
  have etn : (⟨k - 1, by omega⟩ : Fin s).succ = tn := Fin.ext (by simp [htn]; omega)
  have hdv : IsSplitPlaceSetAwayFromEll p M (Ub tn) := etn ▸ hF.lab.dvb ⟨k - 1, by omega⟩
  obtain ⟨L', _, _, Yn, πn, htw, hfdL', hfdM', hdisj, hblk, hdens, hsepn⟩ := hI.ystep p D ι L M Z (Fin c) σ B₀
    (Ub tn) (ab tn) (bb tn) ρ₀ hfl.fdL hfl.fdM hfl.mu hfl.twr hfl.gal hfl.gal' hfl.cosetRepresentatives hfl.np hfl.spl hdv
    (hF.lab.ovb tn) (hab tn).1 (hab tn).2 hZ1 hZ3 hρ1 hρ2
  obtain ⟨σ', hσ, hF'⟩ := hZ L' ⟨hfdL', hT L L' htw, hdisj⟩
  have hfd' : FiniteDimensional ℚ (M ⊔ L' : Fld) := hfdM'.1.fd
  have hbn : IsRankTwoBlock ι (M ⊔ L') (Ub tn) (ab tn) (bb tn) Yn πn :=
    (hI.blkL hI.crystallineExactWeights₂ hI.sphericalLocalCompatibility₃ hI.transferHypothesis hI.sharedTransfer.jd0 hI.sharedTransfer.jd1 hI.sharedTransfer.relT hI.jordanTypeFirst p ι (M ⊔ L') (Ub tn) (ab tn)
      (bb tn) Yn πn hfdM').1 B₀ (fun P hP => hdv.ne P hP) hblk
  have hpn : IsPureOverPOpen ι 1 Yn := hI.blkP p ι (M ⊔ L') B₀ (Ub tn) (ab tn) (bb tn) Yn πn hfdM' (fun P hP => hdv.ne P hP) hblk
  have hcross : ∀ (i i' : Fin c) (t : Fin (s + 1)), t.val < k →
      Sep (M ⊔ L') (cjR (σ' i) Yn) (cjR (σ' i') (Yb t)) ∧ Sep (M ⊔ L') (cjR (σ' i') (Yb t)) (cjR (σ' i) Yn) := by
    intro i i' t ht
    obtain ⟨π, hb⟩ := hF.blk t ht
    obtain ⟨π', hb'⟩ := hF'.blk t ht
    exact cross hI hC hN hfl.gal hfl.cosetRepresentatives.1 hσ hF'.splitFieldPair₂.gal hF'.splitFieldPair₂.cosetRepresentatives.1 hfd' hb.aut.att.1 hb'.aut.att.1 hb'.big
      hbn.aut.att.1 hbn.big hfdM i i' (hρd (M ⊔ L') 2 Yn hdens (i, i', ⟨t.val, ht⟩))
  have lt_of : ∀ t : Fin (s + 1), t.val < k + 1 → t ≠ tn → t.val < k := by
    intro t ht e
    have : t.val ≠ k := fun h' => e (Fin.ext (by rw [h', htn]))
    omega
  refine ⟨L', M ⊔ L', inferInstance, σ', Yn, ⟨hF.c1, hF.s0, hF'.extL, hF'.extM, hF'.splitFieldPair₂, hF'.lab, fun t ht => ?_,
    fun i i' t t' ht ht' h => ?_, fun t ht => ?_⟩⟩
  · by_cases e : t = tn
    · rw [e, Function.update_self]; exact ⟨πn, hbn⟩
    · rw [Function.update_of_ne e]; exact hF'.blk t (lt_of t ht e)
  · by_cases e : t = tn <;> by_cases e' : t' = tn
    · rw [e, e', Function.update_self]
      have hii : i ≠ i' := fun h' => h (by rw [h', e, e'])
      exact hsepn (σ' i) (hF'.splitFieldPair₂.cosetRepresentatives.1 i) (σ' i') (hF'.splitFieldPair₂.cosetRepresentatives.1 i') (off_mem hfl.gal hfl.cosetRepresentatives hσ hii)
    · rw [e, Function.update_self, Function.update_of_ne e']
      exact (hcross i i' t' (lt_of t' ht' e')).1
    · rw [e', Function.update_self, Function.update_of_ne e]
      exact (hcross i' i t (lt_of t ht e)).2
    · rw [Function.update_of_ne e, Function.update_of_ne e']
      exact hF'.sep i i' t t' (lt_of t ht e) (lt_of t' ht' e') h
  · by_cases e : t = tn
    · rw [e, Function.update_self]; exact hpn
    · rw [Function.update_of_ne e]; exact hF'.pureOfLt t (lt_of t ht e)

end FrameStep
end DeRhamReciprocity.N
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace FrameBase
open TowerNormalityConjugate
variable {p n : ℕ} [Fact p.Prime]

theorem max_conj (σ : G) {P : Ideal Zb} (hP : P.IsMaximal) : (σ⁻¹ • P).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)

omit [Fact p.Prime] in
theorem nat_conj (σ : G) {P : Ideal Zb} (hp : (p : Zb) ∉ P) : (p : Zb) ∉ σ⁻¹ • P := by
  rw [Ideal.mem_inv_pointwise_smul_iff]
  have : σ • (p : Zb) = p := map_natCast (MulSemiringAction.toRingHom G Zb σ) p
  rwa [this]

theorem base (hI : In) (ι : Ql p ≃+* ℂ) {K Y : Fld} {r : Rep n (Ol p)} {c s : ℕ} {L M : Fld} {σ : Fin c → G}
    {B₀ : Finset ℕ} {Ub : Fin (s + 1) → Set (Ideal Zb)} {Uw : Fin s → Set (Ideal Zb)} {ab bb : Fin (s + 1) → ℤ}
    (hc : 1 < c) (hs : 0 < s) (h1 : Ext K L Y) (h2 : Ext K M Y) (hfl : SplitFieldPair p L M σ B₀) (hlab : LabelledPlaces₂ r L M σ B₀ Ub Uw)
    (ha : ab 0 = 0) (hb : bb 0 = 1) :
    ∃ (_ : NumberField M) (E : Rep 2 (Ol p)), PartialBlockFrame ι K Y r c s B₀ Ub Uw ab bb (fun _ => E) 1 L M σ := by
  have := nf_of_fd hfl.fdM
  have hfd : FiniteDimensional ℚ M := hfl.fdM.1.fd
  have hne : (Ub 0).Nonempty := by
    obtain ⟨P, -, -, h, -⟩ := hlab.sepE ⟨0, by omega⟩ ⟨1, hc⟩ (by simp [Fin.ext_iff])
    exact ⟨_, h⟩
  obtain ⟨E, π, hE, hEp⟩ := hI.ellP p ι M (Ub 0) hfl.fdM hlab.plE hne
  refine ⟨inferInstance, E, ⟨hc, hs, h1, h2, hfl, hlab, fun t ht => ?_, fun i i' t t' ht ht' h => ?_, fun _ _ => hEp⟩⟩
  · have : t = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    subst this
    rw [ha, hb]
    exact ⟨π, hE⟩
  · have e1 : t = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    have e2 : t' = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    subst e1 e2
    have hii : i ≠ i' := fun e => h (by rw [e])
    obtain ⟨P, hP, hp, hin, hout⟩ := hlab.sepE i i' hii
    have cj := fun j : Fin c => hI.conjugation_law p 2 M (σ j) E hfd (norm_of hfl.gal (hfl.cosetRepresentatives.1 j)) hE.aut.att.1
    have nz1 : InertiaImageInfinite M P (cjR (σ i) E) :=
      (DeRhamReciprocity.F.JordanTypeRanks.JordanTypeConjugation.nz_iff (norm_of hfl.gal (hfl.cosetRepresentatives.1 i)) E).1
        ((hE.nz _ (max_conj _ hP) (nat_conj _ hp)).2 hin)
    have nz2 : ¬ InertiaImageInfinite M P (cjR (σ i') E) := fun h' =>
      hout ((hE.nz _ (max_conj _ hP) (nat_conj _ hp)).1
        ((DeRhamReciprocity.F.JordanTypeRanks.JordanTypeConjugation.nz_iff (norm_of hfl.gal (hfl.cosetRepresentatives.1 i')) E).2 h'))
    exact ((hI.sepL hI.sharedTransfer.jd0 hI.sharedTransfer.jd1 hI.symA p M hfd).1 _ _ P (cj i).1 (cj i').1 ((cj i).2.1 hE.big)
      ((cj i').2.1 hE.big) hP hp nz1 nz2).1

end FrameBase
end DeRhamReciprocity.N
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace FrameReach
open TowerNormalityConjugate FieldTowerConjugation FrameAscent₂ FrameStep FrameBase
variable {p n : ℕ} [Fact p.Prime]

theorem comp_mul (j : Qb →+* Ql p) (g h : G) :
    j.comp ((g * h : G) : Qb →+* Qb) = (j.comp (g : Qb →+* Qb)).comp (h : Qb →+* Qb) := by
  ext x; rfl

theorem b_mul {M : Fld} {b : (Qb →+* Ql p) → ℤ} (hw : AutomorphyLifting.X.IsConjugateSymmetricWeights M 0 fun j => {b j}) (j : Qb →+* Ql p) (g m : G)
    (hm : m ∈ Gal M) : b (j.comp ((g * m : G) : Qb →+* Qb)) = b (j.comp (g : Qb →+* Qb)) := by
  rw [comp_mul]
  have h := (hw (j.comp (g : Qb →+* Qb))).1 m hm
  exact Multiset.singleton_inj.mp h

theorem sgn_up {M : Fld} {I : Type} (σ σ' : I → G) (b : (Qb →+* Ql p) → ℤ) (hw : AutomorphyLifting.X.IsConjugateSymmetricWeights M 0 fun j => {b j})
    (hσ : ∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) (h : Sgn σ b) : Sgn σ' b := by
  have e : ∀ (j : Qb →+* Ql p) (i : I), b (j.comp (σ' i : Qb →+* Qb)) = b (j.comp (σ i : Qb →+* Qb)) := by
    intro j i
    have h1 : σ' i = σ i * ((σ i)⁻¹ * σ' i) := by group
    rw [h1]
    exact b_mul hw j _ _ (hσ i)
  refine ⟨fun j => ?_, fun P hP hp => ?_⟩
  · intro i i' hii
    apply h.1 j
    simpa only [e] using hii
  · obtain ⟨j₁, j₂, i₀, h1, h2, h3⟩ := h.2 P hP hp
    exact ⟨j₁, j₂, i₀, h1, h2, fun i hi => by simpa only [e] using h3 i hi⟩

theorem reach (hI : In) (hT : TowerIsGaloisChain) (hU : UnramifiedAeConjStable) (hC : BigImageBasisChangeStable) (hN : ConjugationIsInner) (ι : Ql p ≃+* ℂ) {K Y : Fld}
    {r : Rep n (Ol p)} {c s : ℕ} {B₀ : Finset ℕ} {Ub : Fin (s + 1) → Set (Ideal Zb)} {Uw : Fin s → Set (Ideal Zb)}
    {ab bb : Fin (s + 1) → ℤ} (hr : IsRep (Gal K) r) (hY : FiniteDimensional ℚ Y)
    (hab : ∀ t, ab t ≠ bb t ∧ ab t + bb t = 1) {Yb : Fin (s + 1) → Rep 2 (Ol p)} {L M : Fld} [NumberField M]
    {σ : Fin c → G} (hF : PartialBlockFrame ι K Y r c s B₀ Ub Uw ab bb Yb 1 L M σ) :
    ∀ j, j ≤ s → ∃ (L' M' : Fld) (_ : NumberField M') (σ' : Fin c → G) (Yb' : Fin (s + 1) → Rep 2 (Ol p)),
      PartialBlockFrame ι K Y r c s B₀ Ub Uw ab bb Yb' (j + 1) L' M' σ' := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨L, M, inferInstance, σ, Yb, hF⟩
  | succ j ih =>
    intro hj
    obtain ⟨L₁, M₁, _, σ₁, Y₁, h₁⟩ := ih (by omega)
    obtain ⟨L₂, M₂, i₂, σ₂, Yn, h₂⟩ := step hI hT hU hC hN ι hr hY hab (k := j + 1) (by omega) hj h₁
    exact ⟨L₂, M₂, i₂, σ₂, _, h₂⟩

end FrameReach
end DeRhamReciprocity.N
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace FrameExistenceAssembly
open TowerNormalityConjugate FieldTowerConjugation FrameAscent₂ FrameBase FrameReach
variable {p n : ℕ} [Fact p.Prime]

theorem frameExistsOfAscent_of (hT : TowerIsGaloisChain) (hNB : ExistsDistinctBlockWeights) (hU : UnramifiedAeConjStable) (hC : BigImageBasisChangeStable) (hN : ConjugationIsInner) : IrreducibleFrameExtension.FrameExistsOfAscent := by
  intro hI _ p n _ ι K Y r hn hK hmu hav hr hunr
  obtain ⟨c, s, L, M, σ, B₀, Ub, Uw, hc, hs, h1, h2, hfl, hlab⟩ :=
    hI.preN hI.comb hI.cycF hI.jordanTypeFirst hI.sharedTransfer.avoidFieldsTransfer hI.fl p n K Y r hn hK hmu hav hr hunr
  obtain ⟨ab, bb, ha0, hb0, hab, hnod⟩ := hNB p n s
  obtain ⟨_, E, hF1⟩ := base (r := r) hI ι hc hs h1 h2 hfl hlab ha0 hb0
  have hY := hav.fin
  obtain ⟨L₁, M₁, _, σ₁, Yb, hF⟩ := reach hI hT hU hC hN ι hr hY hab hF1 s le_rfl
  obtain ⟨Z, hZ1, hZ2, hZ3, hZ⟩ := partialFrame_restrict hI hr hY hF
  obtain ⟨L', _, b, t, φ, htw, hfdL', hfdM', hdisj, hsgn, hwok, hchf⟩ :=
    (hI.chrN hI.chr0 hI.chp hI.sharedTransfer.bc hI.twistDatum₃ hI.sharedTransfer.relT hI.sharedTransfer.avoidFieldsTransfer hI.fl hI.sharedTransfer.win hI.sharedTransfer.brG
      hI.sharedTransfer.brA p ι L₁ M₁ Z (Fin c) σ₁ B₀ hF.splitFieldPair₂ hF.splitFieldPair₂.twr hZ1 hZ3).1
  obtain ⟨σ', hσ, hF'⟩ := hZ L' ⟨hfdL', hT L₁ L' htw, hdisj⟩
  exact ⟨⟨c, s, B₀, Ub, Uw, ab, bb, Yb, b, t, φ⟩, L', M₁ ⊔ L', inferInstance, σ',
    ⟨hF'.c1, hF'.s0, hF'.extL, hF'.extM, hF'.splitFieldPair₂, hF'.lab, fun u => ⟨(hab u).1, hF'.blk u u.2⟩,
      fun i i' u u' h => hF'.sep i i' u u' u.2 u'.2 h, hchf, sgn_up σ₁ σ' b hwok hσ hsgn, hnod, fun u => hF'.pureOfLt u u.2⟩⟩

end FrameExistenceAssembly
end DeRhamReciprocity.N
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace TowerInnerConjugation

theorem twrCh : FieldTowerConjugation.TowerIsGaloisChain := fun _ _ h => DeRhamReciprocity.FieldAndWeightBounds.chain_of_tower₂ h

def pb (x : G) (P : Ideal Zb) : Ideal Zb := P.comap (MulSemiringAction.toRingHom G Zb x)

lemma isMaximal_pb (x : G) {P : Ideal Zb} (hP : P.IsMaximal) : (pb x P).IsMaximal :=
  Ideal.comap_isMaximal_of_surjective _ (fun a => ⟨x⁻¹ • a, smul_inv_smul x a⟩)

lemma off_pb_of_off (x : G) {B : Finset ℕ} {P : Ideal Zb} (h : Off B P) : Off B (pb x P) := by
  intro q hq hpr hm
  apply h q hq hpr
  have e : (MulSemiringAction.toRingHom G Zb x) (q : Zb) = q := map_natCast _ q
  simpa [pb, Ideal.mem_comap, e] using hm

lemma conj_mem_inertia_pb (x g : G) {P : Ideal Zb} (hg : g ∈ Ine P) : x⁻¹ * g * x ∈ Ine (pb x P) := by
  intro a
  show (MulSemiringAction.toRingHom G Zb x) ((x⁻¹ * g * x) • a - a) ∈ P
  rw [map_sub, MulSemiringAction.toRingHom_apply, MulSemiringAction.toRingHom_apply, smul_smul,
    ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  exact hg (x • a)

theorem unramifiedAeConjStable_aux : FieldTowerConjugation.UnramifiedAeConjStable := by
  intro p m _ M x Y hM hY
  obtain ⟨B, hB⟩ := hY
  refine ⟨B, fun P hP hO g hg => ?_⟩
  exact hB (pb x P) (isMaximal_pb x hP) (off_pb_of_off x hO) _ ⟨conj_mem_inertia_pb x g hg.1, (hM g).1 hg.2⟩

lemma hom_one {M : Type} [Group M] {H : Subgroup G} {r : G → M} (h : IsHom H r) : r 1 = 1 := by
  have e := h 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at e
  exact (mul_eq_left.1 e.symm)

lemma hom_inv {M : Type} [Group M] {H : Subgroup G} {r : G → M} (h : IsHom H r) {w : G} (hw : w ∈ H) :
    r w⁻¹ = (r w)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← h _ (inv_mem hw) _ hw, inv_mul_cancel, hom_one h]

theorem fieldTower_conjugationIsInner_holds : FieldTowerConjugation.ConjugationIsInner := by
  intro p _ L M x m m' Y hLM hx hm hm' hY
  have hu : x⁻¹ * m * x ∈ Gal M := by
    have := hLM.2 x⁻¹ (inv_mem hx) m hm
    simpa using this
  have hw : m'⁻¹ * (x⁻¹ * m * x) ∈ Gal M := mul_mem (inv_mem hm') hu
  refine ⟨(Y (m'⁻¹ * (x⁻¹ * m * x)))⁻¹, fun g hg => ?_⟩
  have hxg : x⁻¹ * g * x ∈ Gal M := by
    have := hLM.2 x⁻¹ (inv_mem hx) g hg
    simpa using this
  have e : (m⁻¹ * x * m')⁻¹ * g * (m⁻¹ * x * m') =
      (m'⁻¹ * (x⁻¹ * m * x)) * (x⁻¹ * g * x) * (m'⁻¹ * (x⁻¹ * m * x))⁻¹ := by group
  simp only [cjR, inv_inv]
  rw [e, hY.1 _ (mul_mem hw hxg) _ (inv_mem hw), hY.1 _ hw _ hxg, hom_inv hY.1 hw]
end TowerInnerConjugation
end DeRhamReciprocity.N
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace DigitNodup

lemma digits_inj (D : ℕ) : ∀ (s : ℕ) (f g : Fin s → ℕ), (∀ t, f t < D) → (∀ t, g t < D) →
    ∑ t, f t * D ^ (t : ℕ) = ∑ t, g t * D ^ (t : ℕ) → f = g := by
  intro s
  induction s with
  | zero => intro f g _ _ _; funext t; exact t.elim0
  | succ s ih =>
    intro f g hf hg he
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at he
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at he
    have hs : ∀ h : Fin (s + 1) → ℕ, ∑ t : Fin s, h t.succ * (D ^ (t : ℕ) * D) =
        D * ∑ t : Fin s, h t.succ * D ^ (t : ℕ) := by
      intro h; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    rw [hs f, hs g] at he
    have h0 : f 0 = g 0 := by
      have := congrArg (· % D) he
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] at this
      exact this
    rw [h0] at he
    have hD : 0 < D := lt_of_le_of_lt (Nat.zero_le _) (hf 0)
    have h1 := ih (fun t => f t.succ) (fun t => g t.succ) (fun t => hf _) (fun t => hg _)
      (Nat.eq_of_mul_eq_mul_left hD (Nat.add_left_cancel he))
    funext t
    refine Fin.cases h0 (fun t => congrFun h1 t) t

theorem fieldTower_existsDistinctBlockWeights_holds : FieldTowerConjugation.ExistsDistinctBlockWeights := by
  intro p n s _
  set k := kb n s with hk
  set D := 2 * (∑ t, k t) + 1 with hD
  have hodd : ∀ t : ℕ, 2 * (D ^ t / 2) + 1 = D ^ t := by
    intro t
    have ho : Odd (D ^ t) := Odd.pow ⟨_, rfl⟩
    have := Nat.div_add_mod (D ^ t) 2
    rw [Nat.odd_iff.1 ho] at this
    exact this
  refine ⟨fun t => -((D ^ (t : ℕ) / 2 : ℕ) : ℤ), fun t => ((D ^ (t : ℕ) / 2 : ℕ) : ℤ) + 1, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro t; dsimp only; constructor <;> omega
  · intro j
    have hb : ∀ t : Fin (s + 1), ((D ^ (t : ℕ) / 2 : ℕ) : ℤ) + 1 = -((D ^ (t : ℕ) / 2 : ℕ) : ℤ) + ((D ^ (t : ℕ) : ℕ) : ℤ) := by
      intro t; have := hodd t; omega
    have hv : ∀ x : (∀ t : Fin (s + 1), Fin (k t + 1)),
        (0 : ℤ) + ∑ t, (((k t : ℤ) - (x t : ℕ)) * (-((D ^ (t : ℕ) / 2 : ℕ) : ℤ)) +
          ((x t : ℕ) : ℤ) * (((D ^ (t : ℕ) / 2 : ℕ) : ℤ) + 1)) =
        ∑ t, (k t : ℤ) * (-((D ^ (t : ℕ) / 2 : ℕ) : ℤ)) + ((∑ t, (x t : ℕ) * D ^ (t : ℕ) : ℕ) : ℤ) := by
      intro x
      rw [zero_add, Nat.cast_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hb t]; push_cast; ring
    have hlt : ∀ t, k t < D := by
      intro t
      have := Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
      omega
    show ((Finset.univ : Finset (∀ t : Fin (s + 1), Fin (k t + 1))).val.map _).Nodup
    refine Multiset.Nodup.map ?_ Finset.univ.nodup
    intro x y hxy
    simp only at hxy
    rw [hv x, hv y, add_right_inj, Nat.cast_inj] at hxy
    have := digits_inj D (s + 1) (fun t => (x t : ℕ)) (fun t => (y t : ℕ))
      (fun t => lt_of_lt_of_le (x t).2 (hlt t)) (fun t => lt_of_lt_of_le (y t).2 (hlt t)) hxy
    funext t
    exact Fin.ext (congrFun this t)

end DigitNodup
end DeRhamReciprocity.N
end
end
