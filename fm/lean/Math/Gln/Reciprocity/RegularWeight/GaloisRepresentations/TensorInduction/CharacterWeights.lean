import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.BlockWeights.PullbackRepresentations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.UnramifiedCharacterNorm
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.PurityStatements
import Gln.Reciprocity.RegularWeight.Families.Monodromy.WeightsAndCMType
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.TransportAtP
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SmoothPoints
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Substatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.Twist
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DworkArgument
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.LocalToGlobal
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace SemistableCompatibility
namespace ConjugateEmbeddingWeights
variable {p : ℕ} [Fact p.Prime]

def emb (γ : PadicHodge.Γ p) (j₀ : Qb →+* PadicHodge.Qp p) (g : G) : Qb →+* PadicHodge.Qp p :=
  ((γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j₀).comp (g : Qb →+* Qb)

def InO (k : Fld) (j₀ : Qb →+* PadicHodge.Qp p) (τ : Qb →+* PadicHodge.Qp p) (γ : PadicHodge.Γ p) : Prop :=
  ∃ g ∈ Gal k, τ = emb γ j₀ g
def InC (k : Fld) (j₀ : Qb →+* PadicHodge.Qp p) (τ : Qb →+* PadicHodge.Qp p) (γ : PadicHodge.Γ p) : Prop :=
  ∃ s ∈ Gal (PolarisedDeformation.kp k), s ∉ Gal k ∧ τ = emb γ j₀ s

open Classical in
def wt (k : Fld) (j₀ : Qb →+* PadicHodge.Qp p) (A : PadicHodge.Γ p → ℤ) (τ : Qb →+* PadicHodge.Qp p) : ℤ :=
  if h : ∃ γ, InO k j₀ τ γ then A h.choose else if h' : ∃ γ, InC k j₀ τ γ then -A h'.choose else 0

theorem emb_mul (γ : PadicHodge.Γ p) (j₀ : Qb →+* PadicHodge.Qp p) (g h : G) :
    (emb γ j₀ g).comp (h : Qb →+* Qb) = emb γ j₀ (g * h) := by
  ext x; simp [emb, AlgEquiv.mul_apply]

theorem emb_one (γ : PadicHodge.Γ p) (j₀ : Qb →+* PadicHodge.Qp p) : emb γ j₀ 1 = (γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j₀ := by
  ext x; simp [emb]

theorem key {γ γ' : PadicHodge.Γ p} {j₀ : Qb →+* PadicHodge.Qp p} {g g' : G} (h : emb γ j₀ g = emb γ' j₀ g') :
    PadicHodge.res j₀ (γ'⁻¹ * γ) = g' * g⁻¹ := by
  apply AlgEquiv.ext; intro x
  apply j₀.injective
  rw [PadicHodge.res_spec]
  have e := congrArg (fun f : Qb →+* PadicHodge.Qp p => f (g⁻¹ x)) h
  simp only [emb, RingHom.comp_apply] at e
  have e2 : (g : Qb →+* Qb) (g⁻¹ x) = x := by simp
  rw [e2] at e
  rw [show (γ'⁻¹ * γ) (j₀ x) = γ'⁻¹ ((γ : PadicHodge.Qp p →+* PadicHodge.Qp p) (j₀ x)) from rfl, e]
  simp [AlgEquiv.mul_apply, AlgEquiv.aut_inv]

theorem comp_inv (τ : Qb →+* PadicHodge.Qp p) (g : G) :
    (τ.comp (g : Qb →+* Qb)).comp ((g⁻¹ : G) : Qb →+* Qb) = τ := by
  ext x; simp [AlgEquiv.aut_inv]

theorem spl_mem {k : Fld} {P₀ : Ideal Zb} (hS : PolarisedDeformation.Spl k P₀) {s : G} (hs : s ∈ Gal (PolarisedDeformation.kp k))
    (hd : s ∈ Dec P₀) : s ∈ Gal k :=
  hS (Subgroup.mem_inf.2 ⟨hd, hs⟩)

theorem gal_le {k : Fld} (hCM : PolarisedDeformation.CM (PolarisedDeformation.kp k) k) : Gal k ≤ Gal (PolarisedDeformation.kp k) := Gal_anti hCM.le

section wd
variable {k : Fld} {j₀ : Qb →+* PadicHodge.Qp p} {P₀ : Ideal Zb} {A : PadicHodge.Γ p → ℤ}
  (hTr : PadicHodge.T.Trans p) (hj : PadicHodge.Ind j₀ P₀) (hA : ∀ γ, ∀ h ∈ PadicHodge.localGaloisComap j₀ k P₀, A (γ * h) = A γ)
  (hS : PolarisedDeformation.Spl k P₀) (hCM : PolarisedDeformation.CM (PolarisedDeformation.kp k) k)
include hTr hj

theorem dec {γ γ' : PadicHodge.Γ p} {g g' : G} (h : emb γ j₀ g = emb γ' j₀ g') : g' * g⁻¹ ∈ Dec P₀ := by
  have m : PadicHodge.res j₀ (γ'⁻¹ * γ) ∈ (PadicHodge.res j₀).range := ⟨_, rfl⟩
  rwa [hTr.range P₀ j₀ hj, key h] at m

include hA in
theorem a_eq {γ γ' : PadicHodge.Γ p} {g g' : G} (h : emb γ j₀ g = emb γ' j₀ g') (m : g' * g⁻¹ ∈ Gal k) :
    A γ = A γ' := by
  have hl : γ'⁻¹ * γ ∈ PadicHodge.localGaloisComap j₀ k P₀ := by
    show PadicHodge.res j₀ (γ'⁻¹ * γ) ∈ loc k P₀
    rw [key h]; exact Subgroup.mem_inf.2 ⟨dec hTr hj h, m⟩
  have e := hA γ' _ hl
  rw [mul_inv_cancel_left] at e
  exact e

include hA in
theorem o_o {τ : Qb →+* PadicHodge.Qp p} {γ γ' : PadicHodge.Γ p} (h : InO k j₀ τ γ) (h' : InO k j₀ τ γ') : A γ = A γ' := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', e⟩ := h'
  exact a_eq hTr hj hA e (mul_mem hg' (inv_mem hg))

include hA hS in
theorem c_c {τ : Qb →+* PadicHodge.Qp p} {γ γ' : PadicHodge.Γ p} (h : InC k j₀ τ γ) (h' : InC k j₀ τ γ') : A γ = A γ' := by
  obtain ⟨g, hg, -, rfl⟩ := h
  obtain ⟨g', hg', -, e⟩ := h'
  exact a_eq hTr hj hA e (spl_mem hS (mul_mem hg' (inv_mem hg)) (dec hTr hj e))

include hS hCM in
theorem o_c {τ : Qb →+* PadicHodge.Qp p} {γ γ' : PadicHodge.Γ p} (h : InO k j₀ τ γ) (h' : InC k j₀ τ γ') : False := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨s, hs, hns, e⟩ := h'
  have m := spl_mem hS (mul_mem hs (inv_mem (gal_le hCM hg))) (dec hTr hj e)
  exact hns (by simpa using mul_mem m hg)

include hA in
theorem wt_o {τ : Qb →+* PadicHodge.Qp p} {γ : PadicHodge.Γ p} (h : InO k j₀ τ γ) : wt k j₀ A τ = A γ := by
  have hE : ∃ γ, InO k j₀ τ γ := ⟨γ, h⟩
  simp only [wt, dif_pos hE]
  exact o_o hTr hj hA hE.choose_spec h

include hA hS hCM in
theorem wt_c {τ : Qb →+* PadicHodge.Qp p} {γ : PadicHodge.Γ p} (h : InC k j₀ τ γ) : wt k j₀ A τ = -A γ := by
  have hO : ¬ ∃ γ, InO k j₀ τ γ := fun ⟨_, h'⟩ => o_c hTr hj hS hCM h' h
  have hE : ∃ γ, InC k j₀ τ γ := ⟨γ, h⟩
  simp only [wt, dif_neg hO, dif_pos hE]
  rw [c_c hTr hj hA hS hE.choose_spec h]

include hA in
theorem wt_g (γ : PadicHodge.Γ p) : wt k j₀ A ((γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j₀) = A γ :=
  wt_o hTr hj hA ⟨1, one_mem _, (emb_one γ j₀).symm⟩

end wd

theorem wt_n {k : Fld} {j₀ : Qb →+* PadicHodge.Qp p} {A : PadicHodge.Γ p → ℤ} {τ : Qb →+* PadicHodge.Qp p}
    (hO : ¬ ∃ γ, InO k j₀ τ γ) (hC : ¬ ∃ γ, InC k j₀ τ γ) : wt k j₀ A τ = 0 := by
  simp only [wt, dif_neg hO, dif_neg hC]

section tr
variable {k : Fld} {j₀ : Qb →+* PadicHodge.Qp p} {τ : Qb →+* PadicHodge.Qp p} {γ : PadicHodge.Γ p}

theorem o_mul {g₁ : G} (h : InO k j₀ τ γ) (hg : g₁ ∈ Gal k) : InO k j₀ (τ.comp (g₁ : Qb →+* Qb)) γ := by
  obtain ⟨g, hg', rfl⟩ := h
  exact ⟨g * g₁, mul_mem hg' hg, emb_mul _ _ _ _⟩

theorem c_mul (hCM : PolarisedDeformation.CM (PolarisedDeformation.kp k) k) {g₁ : G} (h : InC k j₀ τ γ) (hg : g₁ ∈ Gal k) :
    InC k j₀ (τ.comp (g₁ : Qb →+* Qb)) γ := by
  obtain ⟨s, hs, hns, rfl⟩ := h
  exact ⟨s * g₁, mul_mem hs (gal_le hCM hg), fun m => hns (by simpa using mul_mem m (inv_mem hg)),
    emb_mul _ _ _ _⟩

theorem o_s (hCM : PolarisedDeformation.CM (PolarisedDeformation.kp k) k) {s : G} (h : InO k j₀ τ γ) (hs : s ∈ Gal (PolarisedDeformation.kp k)) (hns : s ∉ Gal k) :
    InC k j₀ (τ.comp (s : Qb →+* Qb)) γ := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g * s, mul_mem (gal_le hCM hg) hs, fun m => hns (by simpa using mul_mem (inv_mem hg) m),
    emb_mul _ _ _ _⟩

theorem c_s (hCM : PolarisedDeformation.CM (PolarisedDeformation.kp k) k) {s : G} (h : InC k j₀ τ γ) (hs : s ∈ Gal (PolarisedDeformation.kp k)) (hns : s ∉ Gal k) :
    InO k j₀ (τ.comp (s : Qb →+* Qb)) γ := by
  obtain ⟨s', hs', hns', rfl⟩ := h
  exact ⟨s' * s, hCM.two s' hs' s hs hns' hns, emb_mul _ _ _ _⟩

end tr

theorem weightsAdmissible {k : Fld} {j₀ : Qb →+* PadicHodge.Qp p} {P₀ : Ideal Zb} {A : PadicHodge.Γ p → ℤ}
    (hTr : PadicHodge.T.Trans p) (hj : PadicHodge.Ind j₀ P₀) (hA : ∀ γ, ∀ h ∈ PadicHodge.localGaloisComap j₀ k P₀, A (γ * h) = A γ)
    (hS : PolarisedDeformation.Spl k P₀) (hCM : PolarisedDeformation.CM (PolarisedDeformation.kp k) k) : AutomorphyLifting.X.IsConjugateSymmetricWeights k 0 (fun τ => {wt k j₀ A τ}) := by
  intro τ
  refine ⟨fun g₁ hg₁ => ?_, fun s hs hns => ?_⟩
  · show ({wt k j₀ A (τ.comp (g₁ : Qb →+* Qb))} : Multiset ℤ) = {wt k j₀ A τ}
    congr 1
    by_cases hO : ∃ γ, InO k j₀ τ γ
    · obtain ⟨γ, h⟩ := hO
      rw [wt_o hTr hj hA (o_mul h hg₁), wt_o hTr hj hA h]
    by_cases hC : ∃ γ, InC k j₀ τ γ
    · obtain ⟨γ, h⟩ := hC
      rw [wt_c hTr hj hA hS hCM (c_mul hCM h hg₁), wt_c hTr hj hA hS hCM h]
    rw [wt_n hO hC, wt_n]
    · rintro ⟨γ, h⟩
      have := o_mul h (inv_mem hg₁)
      rw [comp_inv] at this
      exact hO ⟨γ, this⟩
    · rintro ⟨γ, h⟩
      have := c_mul hCM h (inv_mem hg₁)
      rw [comp_inv] at this
      exact hC ⟨γ, this⟩
  · show ({wt k j₀ A (τ.comp (s : Qb →+* Qb))} : Multiset ℤ) = Multiset.map (fun x => 0 - x) {wt k j₀ A τ}
    rw [Multiset.map_singleton]
    congr 1
    have hns' : s⁻¹ ∉ Gal k := fun m => hns (by simpa using inv_mem m)
    by_cases hO : ∃ γ, InO k j₀ τ γ
    · obtain ⟨γ, h⟩ := hO
      rw [wt_c hTr hj hA hS hCM (o_s hCM h hs hns), wt_o hTr hj hA h]
      ring
    by_cases hC : ∃ γ, InC k j₀ τ γ
    · obtain ⟨γ, h⟩ := hC
      rw [wt_o hTr hj hA (c_s hCM h hs hns), wt_c hTr hj hA hS hCM h]
      ring
    rw [wt_n hO hC, wt_n]
    · ring
    · rintro ⟨γ, h⟩
      have := o_s hCM h (inv_mem hs) hns'
      rw [comp_inv] at this
      exact hC ⟨γ, this⟩
    · rintro ⟨γ, h⟩
      have := c_s hCM h (inv_mem hs) hns'
      rw [comp_inv] at this
      exact hO ⟨γ, this⟩

end ConjugateEmbeddingWeights
end SemistableCompatibility
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
namespace LocalGroupInclusion₂
variable {p : ℕ} [Fact p.Prime]

theorem root_one {F : Type} [Field F] (M : Matrix (Fin 1) (Fin 1) F) : M.charpoly.IsRoot (M 0 0) := by
  simp [Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply]

theorem p_mem {j₀ : Qb →+* PadicHodge.Qp p} {P₀ : Ideal Zb} (hj : PadicHodge.Ind j₀ P₀) : (p : Zb) ∈ P₀ := by
  refine (hj _).2 ?_
  have e : j₀ ((p : Zb) : Qb) = (p : PadicHodge.Qp p) := by simp
  rw [e, ← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p p]
  have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  push_cast
  rw [one_div]
  exact inv_lt_one_of_one_lt₀ this

theorem locH_antitone_field {j₀ : Qb →+* PadicHodge.Qp p} {P₀ : Ideal Zb} {k K : Fld} (le : k ≤ K) :
    PadicHodge.localGaloisComap j₀ K P₀ ≤ PadicHodge.localGaloisComap j₀ k P₀ := fun g hg =>
  Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, Gal_anti le (Subgroup.mem_inf.1 hg).2⟩

end LocalGroupInclusion₂

open LocalGroupInclusion₂ in
theorem thetaX_of (hC0 : DeRhamReciprocity.F.AlgebraicCharactersSplitOverP) (hCP : DeRhamReciprocity.F.AlgebraicCharacterPure) (hMX : T.SphericalCrystallinePure) (hBc : DeRhamReciprocity.BcX) (hTw : AutomorphyLifting.T.Tow)
    (hPH : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p ∧ PadicHodge.T.Trans p) : T.ThetaX := by
  intro p _ ι k _ _ w P₀ j₀ A hBf hw hOv hj hA
  obtain ⟨hL, hTr⟩ := hPH p
  have hP₀ : P₀.IsMaximal := hOv.1
  have hp₀ : (p : Zb) ∈ P₀ := p_mem hj
  have hFd := hBf.fd
  have hCM := hFd.1
  haveI : FiniteDimensional ℚ k := hCM.fd
  have weightsAdmissible := ConjugateEmbeddingWeights.weightsAdmissible hTr hj hA (hBf.ell P₀ hP₀ hp₀).1 hCM
  obtain ⟨θ, χ, N, aut, -, pcr, fN, htw⟩ :=
    hC0 p ι k 0 (ConjugateEmbeddingWeights.wt k j₀ A) hFd (fun P hP hp => (hBf.ell P hP hp).1) weightsAdmissible
  have rep := aut.att.1
  obtain ⟨B₀, hB₀⟩ := aut.att.2
  have off : ∀ Q : Ideal Zb, Off (insert p B₀) Q → Off B₀ Q ∧ (p : Zb) ∉ Q := fun Q h =>
    ⟨fun q hq => h q (Finset.mem_insert_of_mem hq), h p (Finset.mem_insert_self _ _) Fact.out⟩
  have unr : ∀ Q : Ideal Zb, Q.IsMaximal → Off (insert p B₀) Q → Unram k Q (PolarisedDeformation.c1 θ) := fun Q hQ h =>
    (hB₀ Q hQ (off Q h).1).2.1
  have hno : ¬ Off {p} P₀ := fun h => h p (Finset.mem_singleton_self _) Fact.out hp₀
  obtain ⟨K', tw, fdK', hK'loc, -⟩ :=
    hTw p 1 k N (PolarisedDeformation.c1 θ) {p} ∅ hFd rep fN (Finset.disjoint_empty_right _)
  have le : k ≤ K' := CharacterDataTowerLift.le_of_tower₄ tw
  haveI : FiniteDimensional ℚ K' := fdK'.1.fd
  haveI : NumberField K' := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  obtain ⟨χ', aut', -⟩ := hBc p 1 ι k K' 0 _ (PolarisedDeformation.c1 θ) χ one_pos hFd fdK' le aut (DeRhamReciprocity.WeightFamilyOverP.irr_one _ _)
  obtain ⟨sph, cris⟩ := htw K' χ' tw aut' P₀ hP₀ hp₀ (hK'loc P₀ hP₀ hno).2
  obtain ⟨H, hHle, R, hWD, hpure⟩ :=
    hMX p 1 ι K' 0 _ (PolarisedDeformation.c1 θ) χ' one_pos fdK' aut' (DeRhamReciprocity.WeightFamilyOverP.irr_one _ _) P₀ hP₀ hp₀ sph j₀ hj
  have oH : IsOpen (H : Set (PadicHodge.Γ p)) := hWD.1.1
  have Hk : H ≤ PadicHodge.localGaloisComap j₀ k P₀ := hHle.trans (locH_antitone_field le)
  have d : PadicHodge.deRhamWithHodgeTateWeights 1 p k P₀ (PolarisedDeformation.c1 θ) (fun τ => {ConjugateEmbeddingWeights.wt k j₀ A τ}) := (pcr P₀ hP₀ hp₀).2
  refine ⟨θ, insert p B₀, H, R, rep, unr, fun Q hQ h K hkK fK φ hφ => ?_, fun Q hQ hpQ j hjQ => ?_, oH, Hk,
    DeRhamReciprocity.F.PullbackCrystallineWeights.crys_at hL cris hj oH hHle, fun γ => ?_, hWD, fun g hg f hf hd => ?_⟩
  · haveI := hQ
    haveI := fK
    exact UnramifiedFrobeniusNormOne.frob_norm ι rep.1 (unr Q hQ h)
      ((hCP p ι k 0 (ConjugateEmbeddingWeights.wt k j₀ A) θ hFd).1 χ aut Q hQ (off Q h).2) hkK hφ
  · have d' : PadicHodge.deRhamWithHodgeTateWeights 1 p k Q (PolarisedDeformation.c1 θ) (fun τ => {ConjugateEmbeddingWeights.wt k j₀ A τ}) := (pcr Q hQ hpQ).2
    exact (d'.2 j hjQ).1
  · have h := DeRhamReciprocity.F.PullbackCrystallineWeights.ht_at hL d hj oH Hk γ
    rwa [ConjugateEmbeddingWeights.wt_g hTr hj hA] at h
  · have h := hpure g hg f hf hd _ (root_one _)
    rw [zpow_zero] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F
namespace T
def RegularDeRhamDictionary : Prop := SharedTransferHypotheses → ∀ (p n : ℕ) [Fact p.Prime] (μ : HodgeTateWeightFamily p) (K : Fld) (ρ : DworkFamily.St.Rep p n) (r : Rep n (Ol p)),
  1 < n → Fd K → RegularReciprocity.St.RegGeom .dR K μ ρ → RegularReciprocity.St.IrrInf K ρ → IsRep (Gal K) r → RegularReciprocity.St.Iso K ρ (gen r) →
  AutomorphyLifting.UnrAe K r ∧ DrW K μ r ∧ DworkFamily.IsRegularHodgeTate n μ ∧ IsIrreducibleOnCyclotomicTower K r
def PolarisedDeRhamClass : Prop := SharedTransferHypotheses → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (μ : HodgeTateWeightFamily p) (K : Fld) (ρ : DworkFamily.St.Rep p n)
  (r : Rep n (Ol p)), 1 < n → Fd K → RegularReciprocity.St.RegGeom .dR K μ ρ → RegularReciprocity.St.IrrInf K ρ → RegularReciprocity.clsPol p n ι μ K ρ →
  IsRep (Gal K) r → RegularReciprocity.St.Iso K ρ (gen r) → AutomorphyLifting.X.IsConjugateSymmetricWeights K (AutomorphyLifting.E.hf n) μ ∧ IsSymmetricallyPolarised K (AutomorphyLifting.E.hf n) r ∧ IsJordanTypeUniform K r
def ExtendedDeRhamSymmetricMonodromy : Prop := SharedTransferHypotheses → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (μ : HodgeTateWeightFamily p) (K : Fld) (ρ : DworkFamily.St.Rep p n)
  (r : Rep n (Ol p)), 1 < n → Fd K → RegularReciprocity.St.RegGeom .dR K μ ρ → RegularReciprocity.St.IrrInf K ρ → RegularReciprocity.clsExt p n ι μ K ρ →
  IsRep (Gal K) r → RegularReciprocity.St.Iso K ρ (gen r) → ∃ e : ℤ, AutomorphyLifting.X.IsConjugateSymmetricWeights K e μ ∧ ConjugateMonodromyAgrees K r ∧ IsJordanTypeUniform K r
def FilSt : Prop := FilC .dR RegularReciprocity.clsPol locSt True ∧ FilC .dR RegularReciprocity.clsExt locSt False
def FilSOf : Prop := SharedTransferHypotheses → PolarisedSymmetricTypes → RegularDeRhamDictionary → PolarisedDeRhamClass → ExtendedDeRhamSymmetricMonodromy → SemistableFillerData → TensorInductionFinalStep → FilCore2 → F.JTa → F.SpanningFromDensity → SemistableTensorInductionHypotheses → FilSt
end T
end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace SemistableCompatibility.T
open DeRhamReciprocity DeRhamReciprocity.F

theorem filSOf_holds : FilSOf := by
  intro T sp geo wpol wext h15 h6 hc jordanTypeFirst multisetSpread H
  constructor
  · intro p n _ ι μ K ρ r hn hK hMu hreg hirr hcls hr hiso
    obtain ⟨hu, hdr, hrh, hih⟩ := geo T p n μ K ρ r hn hK hreg hirr hr hiso
    obtain ⟨hw, hps, hty⟩ := wpol T p n ι μ K ρ r hn hK hreg hirr hcls hr hiso
    have hs : ConjugateMonodromyAgrees K r := sp p n K _ r hK hr hps
    refine ⟨AutomorphyLifting.E.hf n, fun _ => hps, fun Y hY => ?_⟩
    obtain ⟨d⟩ := h15 H p n ι K Y (AutomorphyLifting.E.hf n) μ r True hn hK hMu hY hr hu hdr hrh hw hih hs hty (fun _ => hps)
    exact h6 hc jordanTypeFirst multisetSpread p n ι K Y _ μ r True hn d
  · intro p n _ ι μ K ρ r hn hK hMu hreg hirr hcls hr hiso
    obtain ⟨hu, hdr, hrh, hih⟩ := geo T p n μ K ρ r hn hK hreg hirr hr hiso
    obtain ⟨e, hw, hs, hty⟩ := wext T p n ι μ K ρ r hn hK hreg hirr hcls hr hiso
    refine ⟨e, fun h => h.elim, fun Y hY => ?_⟩
    obtain ⟨d⟩ := h15 H p n ι K Y e μ r False hn hK hMu hY hr hu hdr hrh hw hih hs hty (fun h => h.elim)
    exact h6 hc jordanTypeFirst multisetSpread p n ι K Y _ μ r False hn d
end SemistableCompatibility.T
end
end
section

open scoped Matrix
open PadicHodge

namespace SemistableCompatibility
namespace DualRepresentationType
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
open RestrictedTypeWeight TensorRepresentationFamily InnerConjugationRelation

def transposeInverseLocalRep (ρ : LRep p n) : LRep p n := fun g => W.inverseTransposeGL (ρ g)

theorem transposeInverseLocalRep_val (ρ : LRep p n) (g : Γ p) : (transposeInverseLocalRep ρ g).val = (ρ g)⁻¹.valᵀ := rfl

theorem duL_eq_twL_transposeInverseLocalRep (e : ℤ) (ρ : LRep p n) : duL e ρ = twL (-e) (transposeInverseLocalRep ρ) := by
  funext g; ext1
  rw [tateTwist_val, duL, Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.smul_eq_diagonal_mul]
  rfl

theorem map_neg_transpose_intCast (J : Matrix (Fin n) (Fin n) ℤ) :
    (-Jᵀ).map (Int.castRingHom (Qp p)) = -(J.map (Int.castRingHom (Qp p)))ᵀ := by
  ext i j; simp

theorem jordanType_du (hD : T.WeilDeligneLaws p) {J : Matrix (Fin n) (Fin n) ℤ} {H : Subgroup (Γ p)} {ρ : LRep p n}
    (h : TyL J H ρ) : TyL (-Jᵀ) H (transposeInverseLocalRep ρ) := by
  obtain ⟨r, hr⟩ := h
  exact ⟨_, by rw [map_neg_transpose_intCast]; exact hD.dual n H ρ (transposeInverseLocalRep ρ) r _ (fun g _ => rfl) hr⟩

theorem tyL_twL {J : Matrix (Fin n) (Fin n) ℤ} {H : Subgroup (Γ p)} {ρ : LRep p n} (c : ℤ) (h : TyL J H ρ) :
    TyL J H (twL c ρ) := by
  obtain ⟨r, hr⟩ := h
  exact ⟨_, PhiModuleTheory.G.wdTwist p n H ρ (twL c ρ) c r _ (fun g _ => tateTwist_val c ρ g) hr⟩

theorem rkJ_neg_transpose (J : Matrix (Fin n) (Fin n) ℤ) (i : ℕ) : rkJ (-Jᵀ) i = rkJ J i := by
  have e : (-Jᵀ).map (Int.castRingHom ℚ) = -(J.map (Int.castRingHom ℚ))ᵀ := by ext a b; simp
  rw [rkJ, rkJ, e, neg_pow, ← Matrix.transpose_pow]
  rcases neg_one_pow_eq_or (Matrix (Fin n) (Fin n) ℚ) i with h | h <;> rw [h]
  · rw [one_mul, Matrix.rank_transpose]
  · rw [neg_one_mul, ← neg_one_smul ℚ, Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (by norm_num)), Matrix.rank_transpose]

theorem intL_transposeInverseLocalRep {H : Subgroup (Γ p)} {ρ : LRep p n} (hρ : ∀ g ∈ H, (ρ g)⁻¹ = ρ g⁻¹) (h : IsIntegralRepOn H ρ) :
    IsIntegralRepOn H (transposeInverseLocalRep ρ) := fun g hg i j => by
  rw [transposeInverseLocalRep_val, Matrix.transpose_apply, hρ g hg]; exact h _ (inv_mem hg) j i

theorem conjN_transposeInverseLocalRep (hN : T.SemistableRepLaws p) (hD : T.WeilDeligneLaws p) {J : Matrix (Fin n) (Fin n) ℤ} {a b : LRep p n}
    (h : AreLatticesInSemistableOfType J a b) : AreLatticesInSemistableOfType (-Jᵀ) (transposeInverseLocalRep a) (transposeInverseLocalRep b) := by
  obtain ⟨H, Z, h1, h0, h2, h3, h4⟩ := h
  have ia : ∀ g ∈ H, (a g)⁻¹ = a g⁻¹ := fun g hg => (h1.1.inv hg).symm
  have ib : ∀ g ∈ H, (b g)⁻¹ = b g⁻¹ := fun g hg => by
    rw [h4 g hg, h4 _ (inv_mem hg), ← ia g hg]; group
  refine ⟨H, W.inverseTransposeGL Z, hN.dual n H a _ (fun g _ => rfl) h1, jordanType_du hD h0, intL_transposeInverseLocalRep ia h2, intL_transposeInverseLocalRep ib h3,
    fun g hg => Units.ext ?_⟩
  have e : (W.inverseTransposeGL Z)⁻¹.val = Z.valᵀ := rfl
  rw [Units.val_mul, Units.val_mul, e, transposeInverseLocalRep_val, transposeInverseLocalRep_val, h4 g hg]
  simp only [W.inverseTransposeGL, mul_inv_rev, inv_inv, Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]

theorem transposeInverseLocalRep_sub_one_apply {ρ : LRep p n} {g : Γ p} (hρ : (ρ g)⁻¹ = ρ g⁻¹) (i j : Fin n) :
    ((transposeInverseLocalRep ρ g).val - 1) i j = ((ρ g⁻¹).val - 1) j i := by
  rw [transposeInverseLocalRep_val, hρ, Matrix.sub_apply, Matrix.sub_apply, Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]

theorem famN_transposeInverseLocalRep (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) (hD : T.WeilDeligneLaws p) {J : Matrix (Fin n) (Fin n) ℤ}
    {a b : LRep p n} (h : AreInIrreducibleFamilyOfType J a b) : AreInIrreducibleFamilyOfType (-Jᵀ) (transposeInverseLocalRep a) (transposeInverseLocalRep b) := by
  obtain ⟨H₀, X, 𝒜, r, M, x, y, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have iv : ∀ z, ∀ g ∈ H₀, (r z g)⁻¹ = r z g⁻¹ := fun z g hg => ((h6 z).1.1.inv hg).symm
  refine ⟨H₀, X, 𝒜, fun z => transposeInverseLocalRep (r z), fun γ => (M γ).map (fun a => -a), x, y, h1, h2, fun g hg i j => ?_,
    fun z g hg i j => by rw [transposeInverseLocalRep_sub_one_apply (iv z g hg)]; exact h4 z _ (inv_mem hg) j i, fun ε hε => ?_, fun z => ?_,
    congrArg transposeInverseLocalRep h7, congrArg transposeInverseLocalRep h8⟩
  · have e : (fun z => (((transposeInverseLocalRep (r z) g).val i j : Qp p) : ℂ_[p])) = fun z => (((r z g⁻¹).val j i : Qp p) : ℂ_[p]) :=
      funext fun z => by rw [transposeInverseLocalRep_val, iv z g hg]; rfl
    rw [e]; exact h3 _ (inv_mem hg) j i
  · obtain ⟨V, v1, v2⟩ := h5 ε hε
    exact ⟨V, v1, fun g hg hgH z i j => by
      rw [transposeInverseLocalRep_sub_one_apply (iv z g hgH)]; exact v2 _ (inv_mem hg) (inv_mem hgH) z j i⟩
  · obtain ⟨k1, k0, k2, k3⟩ := h6 z
    have Dl := hL.dual n H₀ (r z) (transposeInverseLocalRep (r z)) fun g _ => rfl
    exact ⟨hN.dual n H₀ (r z) _ (fun g _ => rfl) k1, jordanType_du hD k0, Dl.2.1 k2,
      fun γ => (Dl.2.2 (isHodgeTateLocal_of_semistable hL hN k1)).2 γ _ (k3 γ)⟩

theorem relN_transposeInverseLocalRep (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) (hD : T.WeilDeligneLaws p) {J : Matrix (Fin n) (Fin n) ℤ}
    {ρ ρ' : LRep p n} (h : OrbitConnected J ρ ρ') : OrbitConnected (-Jᵀ) (transposeInverseLocalRep ρ) (transposeInverseLocalRep ρ') := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (h.elim (fun h => .inl (conjN_transposeInverseLocalRep hN hD h)) fun h => .inr (famN_transposeInverseLocalRep hL hN hD h))

theorem rel_tw (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (c : ℤ) {J : Matrix (Fin n) (Fin n) ℤ} {ρ ρ' : LRep p n} (h : OrbitConnected J ρ ρ') :
    OrbitConnected J (twL c ρ) (twL c ρ') := by
  induction h with
  | refl => exact .refl
  | @tail a b _ h ih =>
  refine ih.tail ?_
  rcases h with (⟨H, X, h1, h0, h2, h3, h4⟩ | ⟨H, X, 𝒜, r, M, x, y, h1, h2, h3, h4, h5, h6, rfl, rfl⟩)
  · refine .inl ⟨H, X, (hL.twist n H a _ c fun g _ => tateTwist_val c a g).2.1 h1, tyL_twL c h0,
      h2.tw c, h3.tw c, fun g hg => Units.ext ?_⟩
    simp only [tateTwist_val, h4 g hg, Units.val_mul, Matrix.mul_smul, Matrix.smul_mul]
  · have hp : (0 : ℝ) < ‖(p : Qp p)‖ := norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    obtain ⟨U, u1, u2⟩ := eps_near (p := p) c _ hp
    have ho : IsOpen ((H ⊓ U : Subgroup (Γ p)) : Set (Γ p)) := (h6 x).1.1.1.inter u1
    refine .inr ⟨H ⊓ U, X, 𝒜, fun z => twL c (r z), fun γ => (M γ).map (· - c), x, y, h1, h2,
      fun g hg i j => ?_, fun z g hg i j => tw_near c (u2 g hg.2) (h4 z g hg.1 i j), fun ε hε => ?_,
      fun z => ?_, rfl, rfl⟩
    · convert 𝒜.smul_mem (h3 g hg.1 i j) ((epsL g ^ c : (Qp p)ˣ) : Qp p) using 1
      funext z
      simp [tateTwist_val, Algebra.smul_def, PadicComplex.coe_eq]
    · obtain ⟨V, v1, v2⟩ := h5 ε hε
      obtain ⟨V', w1, w2⟩ := eps_near (p := p) c _ hε
      exact ⟨V ⊓ V', v1.inter w1, fun g a b z i j => tw_near c (w2 g a.2) (v2 g a.1 b.1 z i j)⟩
    · obtain ⟨k1, k0, k2, k3⟩ := h6 z
      have R := localConditions_restrict_subgroup (ρ := r z) hL ho inf_le_left
      have Tw := hL.twist n (H ⊓ U) (r z) _ c fun g _ => tateTwist_val c (r z) g
      refine ⟨Tw.2.1 (R.1 k1), tyL_twL c (R.2.2.1 _ k0), Tw.2.2.1 (R.2.1 k2), fun γ i => ?_⟩
      rw [Tw.2.2.2, ← ((R.2.2.2 (hL.hodgeTateOfDeRham _ _ _ k2)).2 γ (M γ)).1 (k3 γ) (i + c),
        ← Multiset.count_map_eq_count' (· - c) _ (sub_left_injective) (i + c), add_sub_cancel_right]

theorem relN_duL_neg_transpose (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) (hD : T.WeilDeligneLaws p) {J : Matrix (Fin n) (Fin n) ℤ} (e : ℤ)
    {ρ ρ' : LRep p n} (h : OrbitConnected J ρ ρ') : OrbitConnected (-Jᵀ) (duL e ρ) (duL e ρ') := by
  rw [duL_eq_twL_transposeInverseLocalRep, duL_eq_twL_transposeInverseLocalRep]; exact rel_tw hL (-e) (relN_transposeInverseLocalRep hL hN hD h)

theorem tyL_duL_neg_transpose (hD : T.WeilDeligneLaws p) {J : Matrix (Fin n) (Fin n) ℤ} {H : Subgroup (Γ p)} {ρ : LRep p n} (e : ℤ)
    (h : TyL J H ρ) : TyL (-Jᵀ) H (duL e ρ) := by
  rw [duL_eq_twL_transposeInverseLocalRep]; exact tyL_twL (-e) (jordanType_du hD h)
end
end DualRepresentationType
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge

namespace SemistableCompatibility
namespace DirectSumRelation
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n n' : ℕ}
open RestrictedTypeWeight TensorRepresentationFamily InnerConjugationRelation BlockSumMatrices

variable {J : Matrix (Fin n) (Fin n) ℤ} {J' : Matrix (Fin n') (Fin n') ℤ} {H : Subgroup (Γ p)} {σ : LRep p n'}

theorem conj_s (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) (hD : T.WeilDeligneLaws p) (s : SSt H σ) (iσ : IsIntegralRepOn H σ)
    (tσ : TyL J' H σ) {a b : LRep p n} (h : AreLatticesInSemistableOfType J a b) :
    AreLatticesInSemistableOfType (reindexedBlockSum J J') (directSumRep₂ a σ) (directSumRep₂ b σ) ∧ AreLatticesInSemistableOfType (reindexedBlockSum J' J) (directSumRep₂ σ a) (directSumRep₂ σ b) := by
  obtain ⟨H₀, Y, h1, h0, h2, h3, h4⟩ := h
  have ho : IsOpen ((H₀ ⊓ H : Subgroup (Γ p)) : Set (Γ p)) := h1.1.1.inter s.1.1
  have R := localConditions_restrict_subgroup (ρ := a) hL ho inf_le_left
  have Rσ := localConditions_restrict_subgroup (ρ := σ) hL ho inf_le_right
  obtain ⟨s1, t1, s2, t2⟩ := semistable_jordanType_directSumRep hN hD (Rσ.1 s) (Rσ.2.2.1 _ tσ) (R.1 h1) (R.2.2.1 _ h0)
  refine ⟨⟨H₀ ⊓ H, blockSumUnit Y 1, s1, t1, fun g hg i j => norm_bsum_apply_le zero_le_one (h2 g hg.1) (iσ g hg.2) i j,
    fun g hg i j => norm_bsum_apply_le zero_le_one (h3 g hg.1) (iσ g hg.2) i j, fun g hg => Units.ext ?_⟩,
    ⟨H₀ ⊓ H, blockSumUnit 1 Y, s2, t2, fun g hg i j => norm_bsum_apply_le zero_le_one (iσ g hg.2) (h2 g hg.1) i j,
    fun g hg i j => norm_bsum_apply_le zero_le_one (iσ g hg.2) (h3 g hg.1) i j, fun g hg => Units.ext ?_⟩⟩
  · simp only [sR_val, Units.val_mul, blockSumUnit_val₂, blockSumUnit_inv, h4 g hg.1, blockSum_mul₂, inv_one, Units.val_one,
      Matrix.mul_one, Matrix.one_mul]
  · simp only [sR_val, Units.val_mul, blockSumUnit_val₂, blockSumUnit_inv, h4 g hg.1, blockSum_mul₂, inv_one, Units.val_one,
      Matrix.mul_one, Matrix.one_mul]

theorem fam_s (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) (hD : T.WeilDeligneLaws p) (s : SSt H σ) (tσ : TyL J' H σ) {a b : LRep p n} (h : AreInIrreducibleFamilyOfType J a b) :
    AreInIrreducibleFamilyOfType (reindexedBlockSum J J') (directSumRep₂ a σ) (directSumRep₂ b σ) ∧ AreInIrreducibleFamilyOfType (reindexedBlockSum J' J) (directSumRep₂ σ a) (directSumRep₂ σ b) := by
  obtain ⟨H₀, X, 𝒜, r, M, x, y, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hp : (0 : ℝ) < ‖(p : Qp p)‖ := norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  obtain ⟨U, u1, u2⟩ := near_one s.1 _ hp
  have ho : IsOpen ((H₀ ⊓ H ⊓ U : Subgroup (Γ p)) : Set (Γ p)) := ((h6 x).1.1.1.inter s.1.1).inter u1
  have kH₀ : H₀ ⊓ H ⊓ U ≤ H₀ := inf_le_left.trans inf_le_left
  have kH : H₀ ⊓ H ⊓ U ≤ H := inf_le_left.trans inf_le_right
  have Rσ := localConditions_restrict_subgroup (ρ := σ) hL ho kH
  have sK := Rσ.1 s
  have hσ := isHodgeTateLocal_of_semistable hL hN sK
  choose Mσ _ hMσ using hσ.2
  have cσ : ∀ g ∈ H₀ ⊓ H ⊓ U, ∀ a b, (fun _ : X => (((σ g).val a b : Qp p) : ℂ_[p])) ∈ 𝒜 :=
    fun g _ a b => const_mem 𝒜 _
  have ok : ∀ z, SSt (H₀ ⊓ H ⊓ U) (r z) ∧ TyL J (H₀ ⊓ H ⊓ U) (r z) ∧ IsHodgeTateLocal (H₀ ⊓ H ⊓ U) (r z) ∧
      ∀ γ, HasHT (H₀ ⊓ H ⊓ U) (r z) γ (M γ) := fun z => by
    have Rz := localConditions_restrict_subgroup (ρ := r z) hL ho kH₀
    exact ⟨Rz.1 (h6 z).1, Rz.2.2.1 _ (h6 z).2.1, isHodgeTateLocal_of_semistable hL hN (Rz.1 (h6 z).1),
      fun γ => (Rz.2.2.2 (isHodgeTateLocal_of_semistable hL hN (h6 z).1)).2 γ _ |>.1 ((h6 z).2.2.2 γ)⟩
  refine ⟨⟨H₀ ⊓ H ⊓ U, X, 𝒜, fun z => directSumRep₂ (r z) σ, fun γ => M γ + Mσ γ, x, y, h1, h2,
    fun g hg i j => bsum_entry_mem (h3 g (kH₀ hg)) (cσ g hg) i j, fun z g hg i j => ?_, fun ε hε => ?_,
    fun z => ?_, congrArg (fun w => directSumRep₂ w σ) h7, congrArg (fun w => directSumRep₂ w σ) h8⟩,
    ⟨H₀ ⊓ H ⊓ U, X, 𝒜, fun z => directSumRep₂ σ (r z), fun γ => Mσ γ + M γ, x, y, h1, h2,
    fun g hg i j => bsum_entry_mem (cσ g hg) (h3 g (kH₀ hg)) i j, fun z g hg i j => ?_, fun ε hε => ?_,
    fun z => ?_, congrArg (fun w => directSumRep₂ σ w) h7, congrArg (fun w => directSumRep₂ σ w) h8⟩⟩
  · rw [sR_val, bsum_sub_one_eq_bsum]; exact norm_bsum_apply_le hp.le (h4 z g (kH₀ hg)) (u2 g hg.2 (kH hg)) i j
  · obtain ⟨V, v1, v2⟩ := h5 ε hε
    obtain ⟨V', w1, w2⟩ := near_one s.1 ε hε
    exact ⟨V ⊓ V', v1.inter w1, fun g hg hgK z i j => by
      rw [sR_val, bsum_sub_one_eq_bsum]; exact norm_bsum_apply_le hε.le (v2 g hg.1 (kH₀ hgK) z) (w2 g hg.2 (kH hgK)) i j⟩
  · obtain ⟨s1, t1, -, -⟩ := semistable_jordanType_directSumRep hN hD sK (Rσ.2.2.1 _ tσ) (ok z).1 (ok z).2.1
    exact ⟨s1, t1, hN.dR _ _ _ s1, fun γ => (hN.sum n n' _ (r z) σ _ (fun g _ => rfl)).2.2.2 (ok z).2.2.1 hσ γ
      _ _ ((ok z).2.2.2 γ) (hMσ γ)⟩
  · rw [sR_val, bsum_sub_one_eq_bsum]; exact norm_bsum_apply_le hp.le (u2 g hg.2 (kH hg)) (h4 z g (kH₀ hg)) i j
  · obtain ⟨V, v1, v2⟩ := h5 ε hε
    obtain ⟨V', w1, w2⟩ := near_one s.1 ε hε
    exact ⟨V ⊓ V', v1.inter w1, fun g hg hgK z i j => by
      rw [sR_val, bsum_sub_one_eq_bsum]; exact norm_bsum_apply_le hε.le (w2 g hg.2 (kH hgK)) (v2 g hg.1 (kH₀ hgK) z) i j⟩
  · obtain ⟨-, -, s2, t2⟩ := semistable_jordanType_directSumRep hN hD sK (Rσ.2.2.1 _ tσ) (ok z).1 (ok z).2.1
    exact ⟨s2, t2, hN.dR _ _ _ s2, fun γ => (hN.sum n' n _ σ (r z) _ (fun g _ => rfl)).2.2.2 hσ (ok z).2.2.1 γ
      _ _ (hMσ γ) ((ok z).2.2.2 γ)⟩

theorem rel_sR (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) (hD : T.WeilDeligneLaws p) (s : SSt H σ) (iσ : IsIntegralRepOn H σ)
    (tσ : TyL J' H σ) {ρ ρ' : LRep p n} {τ τ' : LRep p (n + n')} (e : IsSum Set.univ ρ σ τ)
    (e' : IsSum Set.univ ρ' σ τ') (h : OrbitConnected J ρ ρ') : OrbitConnected (reindexedBlockSum J J') τ τ' := by
  rw [eq_sR e, eq_sR e']
  clear e e'
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (h.elim (fun h => .inl (conj_s hL hN hD s iσ tσ h).1)
      fun h => .inr (fam_s hL hN hD s tσ h).1)

theorem rel_sL (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) (hD : T.WeilDeligneLaws p) (s : SSt H σ) (iσ : IsIntegralRepOn H σ)
    (tσ : TyL J' H σ) {ρ ρ' : LRep p n} {τ τ' : LRep p (n' + n)} (e : IsSum Set.univ σ ρ τ)
    (e' : IsSum Set.univ σ ρ' τ') (h : OrbitConnected J ρ ρ') : OrbitConnected (reindexedBlockSum J' J) τ τ' := by
  rw [eq_sR e, eq_sR e']
  clear e e'
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (h.elim (fun h => .inl (conj_s hL hN hD s iσ tσ h).2)
      fun h => .inr (fam_s hL hN hD s tσ h).2)
end
end DirectSumRelation
end SemistableCompatibility
end
section

open PadicHodge

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open RestrictedTypeWeight InnerConjugationRelation DualRepresentationType BlockSumMatrices DirectSumRelation

theorem relL3_of_relL (hN : T.SemistableRepLaws p) (hD : T.WeilDeligneLaws p) (hL : PadicHodge.T.HodgeTateDeRhamProperties p) : T.OrbitConnectedBasicLaws p → T.RelationConjugationSumLaws p := fun _ => {
  cj := fun _ _ _ _ Y h => relN_conj hL hN Y h
  inn := fun _ _ _ _ s h => relN_inL hL hN s h
  du := fun _ _ _ _ e h => relN_duL_neg_transpose hL hN hD e h
  eq := fun _ _ H _ ρ' _ _ h s t i e => h.tail (.inl ⟨H, 1, s, t, i,
    fun g hg a b => by rw [e g hg]; exact i g hg a b, fun g hg => by rw [e g hg]; simp⟩)
  sumR := fun _ _ _ _ _ _ _ _ _ _ s i t e e' h => rel_sR hL hN hD s i t e e' h
  sumL := fun _ _ _ _ _ _ _ _ _ _ s i t e e' h => rel_sL hL hN hD s i t e e' h
  tyd := fun _ J i => rkJ_neg_transpose J i
  tys := fun _ _ J J' i => rank_pow_blockSum J J' i
  tyc := fun _ J _ _ Y h => by
    obtain ⟨r, hr⟩ := h
    exact (res1 hL Y hr.1.1 le_rfl fun g _ => rfl).2.2.1 J ⟨r, hr⟩
  typeSubgroupTransport := fun _ J _ _ _ s ho hm h => (local_properties_inner_conj hL s ho hm).2.2.1 J h
  typeDual := fun _ _ _ _ e h => tyL_duL_neg_transpose hD e h }
end
end SemistableCompatibility
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyCore

theorem fs6 : T.TensorInductionFinalStep := by
  intro hC hJ hSp p n _ ι K Y e μ r b hn d
  letI := d.nL
  letI := d.nM''
  letI := d.nM'
  letI := d.fI
  obtain ⟨Ψ, hA, hP, hR, hI, hG⟩ := hC p d.s d.D (n * d.c) ι d.L d.M d.M'' d.I d.σ d.Yb d.πY d.w d.a d.b' d.θ
    d.χ d.wθ d.aθ d.k d.eZ d.eB d.Z d.B (fun j => multisetSumset (μ j) (d.ν j)) d.core d.odd d.prd d.ind d.repB d.repZ
    d.polZ d.wt
  rw [d.hw] at hA hP
  have hspan : RegularElementsSpan₂ d.L (tn r d.W) d.B := hSp p (n * d.c) d.L (tn r d.W) d.B inferInstance d.rep d.repB hR d.irr hI
  refine ⟨d.c, d.L, d.M', d.nL, d.nM', d.σ', d.θ', d.a', d.χ', d.W, d.ν, d.B, Ψ, d.cpos, d.extL, d.extM, d.fil,
    ?_, d.pol⟩
  refine ⟨d.rep, d.unr, d.dr, d.deRhamSumWeights, hA, hP, fun h => h.elim, hspan, fun P hP hp => ⟨?_, hG P hP hp⟩, d.rel⟩
  obtain ⟨β, h1, h2⟩ := d.jt P hP hp
  have hB : HasJordanType d.L P d.B (∑ i, β i) := (hJ p).2.2.2.2.2.2 (n * d.c) d.D d.L d.M'' P d.I d.σ d.eB d.Z d.B β
    inferInstance inferInstance d.core.gal hP hp d.core.cosetRepresentatives d.ind d.repB d.repZ h2
  exact ((hJ p).2.1 (n * d.c) d.L P (tn r d.W) d.B _ _ inferInstance hP hp (d.rep.mono loc_le)
    (d.repB.mono loc_le) h1 hB).1 rfl

end SemistableCompatibility
end
end
section

open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace SemistableCompatibility
namespace RelationConjugationTransport
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem gen_conj {σ : Rep n (Ol p)} {K : Subgroup G} (h : IsRep K σ) {g x : G} (hg : g ∈ K) (hx : x ∈ K) :
    gen σ (g * x * g⁻¹) = gen σ g * gen σ x * (gen σ g)⁻¹ := by
  have h1 : σ 1 = 1 := by
    have := h.1 1 K.one_mem 1 K.one_mem
    rw [mul_one] at this
    simpa using this
  have hinv : σ g⁻¹ = (σ g)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← h.1 g hg g⁻¹ (K.inv_mem hg), mul_inv_cancel, h1])
  have e : σ (g * x * g⁻¹) = σ g * σ x * (σ g)⁻¹ := by
    rw [h.1 _ (K.mul_mem hg hx) _ (K.inv_mem hg), h.1 _ hg _ hx, hinv]
  simp only [gen, e, map_mul, map_inv]

theorem pull_conj {L : Fld} {j : Qb →+* Ql p} {P : Ideal Zb} (hj : PadicHodge.Ind j P) {σ : Rep n (Ol p)}
    (h : IsRep (Gal L) σ) {g : G} (hg : g ∈ Gal L) {γ : Γ p} (hγ : γ ∈ localGaloisComap j L P) :
    localPullbackRep (j.comp ((g⁻¹ : G) : Qb →+* Qb)) σ γ = gen σ g * localPullbackRep j σ γ * (gen σ g)⁻¹ := by
  have hx : res j γ ∈ Gal L := (LarsenPink.mem_localGaloisSubgroup_iff hj).1 hγ
  simp only [localPullbackRep, res_comp, inv_inv]
  exact gen_conj h hg hx

theorem rel_tr (hS : T.SemistableLocalLaws) {p : ℕ} [Fact p.Prime] (_h3 : T.RelationConjugationSumLaws p) (N : ℕ) (ι : Ql p ≃+* ℂ) (L : Fld)
    (B R : Rep N (Ol p)) (hL : PolarisedDeformation.Fd L) (hB : IsRep (Gal L) B) (hR : IsRep (Gal L) R)
    (hyp : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ g ∈ Gal L, RelAtS ι (g • P) B R) :
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → RelAtS ι P B R := by
  intro P hP hp j hj
  have : FiniteDimensional ℚ L := hL.1.fd
  obtain ⟨g, hg, hrel⟩ := hyp P hP hp
  have hj' : PadicHodge.Ind (j.comp ((g⁻¹ : G) : Qb →+* Qb)) (g • P) := by simpa using LarsenPink.Ind.comp hj g⁻¹
  obtain ⟨J, H, w, hSB, hTB, hPB, hRel⟩ := hrel _ hj'
  have hRL := (hS p).2.2.1
  have hPL := (hS p).2.2.2.1
  have o0 : IsOpen (localGaloisComap j L P : Set (Γ p)) := LarsenPink.isOpen_localGaloisSubgroup hj L
  have o1 : IsOpen ((H ⊓ localGaloisComap j L P : Subgroup (Γ p)) : Set (Γ p)) := by
    rw [Subgroup.coe_inf]; exact hSB.1.1.inter o0
  have sst1 : SSt (H ⊓ localGaloisComap j L P) (localPullbackRep (j.comp ((g⁻¹ : G) : Qb →+* Qb)) B) :=
    ((PadicHodge.local_admissibility_laws p).res N H _ _ _ 1 1 o1 (fun γ hγ => by simpa using hγ.1) (fun γ _ => by simp)).2.1 hSB
  have ty1 : TyL J (H ⊓ localGaloisComap j L P) (localPullbackRep (j.comp ((g⁻¹ : G) : Qb →+* Qb)) B) :=
    (hPL.res ι w N H _ _ _ 1 1 o1 (fun γ hγ => by simpa using hγ.1) (fun γ _ => by simp)).2.2 J hTB
  have eB : ∀ γ ∈ H ⊓ localGaloisComap j L P, localPullbackRep j B γ =
      (gen B g)⁻¹ * localPullbackRep (j.comp ((g⁻¹ : G) : Qb →+* Qb)) B γ * (gen B g)⁻¹⁻¹ := by
    intro γ hγ
    rw [pull_conj hj hB hg hγ.2]
    group
  have c1 : AreLatticesInSemistableOfType J (localPullbackRep (j.comp ((g⁻¹ : G) : Qb →+* Qb)) B) (localPullbackRep j B) :=
    ⟨_, _, sst1, ty1, integral_pullback₅ _ _, integral_pullback₅ _ _, eB⟩
  obtain ⟨H2, le2, sst2, ty2, -, -⟩ := hRL.wt N J _ _ _ sst1 ty1 (integral_pullback₅ _ _)
    (Relation.ReflTransGen.single (Or.inl c1))
  have pure2 : IsWeilDelignePure ι w H2 (localPullbackRep j B) :=
    (hPL.res ι w N H H2 _ _ (gen B g)⁻¹ 1 sst2.1.1 (fun γ hγ => by simpa using (le2 hγ).1)
      (fun γ hγ => by simpa using eB γ (le2 hγ))).1 hPB
  have c2 : AreLatticesInSemistableOfType J (localPullbackRep j B) (localPullbackRep (j.comp ((g⁻¹ : G) : Qb →+* Qb)) B) :=
    ⟨H2, gen B g, sst2, ty2, integral_pullback₅ _ _, integral_pullback₅ _ _, fun γ hγ => pull_conj hj hB hg (le2 hγ).2⟩
  obtain ⟨H3, le3, sst3, ty3, -, -⟩ := hRL.wt N J _ _ _ sst1 ty1 (integral_pullback₅ _ _) hRel
  have c3 : AreLatticesInSemistableOfType J (localPullbackRep (j.comp ((g⁻¹ : G) : Qb →+* Qb)) R) (localPullbackRep j R) :=
    ⟨H3, (gen R g)⁻¹, sst3, ty3, integral_pullback₅ _ _, integral_pullback₅ _ _, fun γ hγ => by
      rw [pull_conj hj hR hg (le3 hγ).2]; group⟩
  have r2 : OrbitConnected J (localPullbackRep j B) (localPullbackRep (j.comp ((g⁻¹ : G) : Qb →+* Qb)) B) :=
    Relation.ReflTransGen.single (Or.inl c2)
  have r3 : OrbitConnected J (localPullbackRep (j.comp ((g⁻¹ : G) : Qb →+* Qb)) R) (localPullbackRep j R) :=
    Relation.ReflTransGen.single (Or.inl c3)
  exact ⟨J, H2, w, sst2, ty2, pure2, Relation.ReflTransGen.trans r2 (Relation.ReflTransGen.trans hRel r3)⟩

end RelationConjugationTransport
end SemistableCompatibility
end
end
section

open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace SemistableCompatibility
namespace RepresentativePlaceTransfer
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem gen_inv {σ : Rep n (Ol p)} {K : Subgroup G} (h : IsRep K σ) {g : G} (hg : g ∈ K) :
    gen σ g⁻¹ = (gen σ g)⁻¹ := by
  have h1 : σ 1 = 1 := by
    have := h.1 1 K.one_mem 1 K.one_mem
    rw [mul_one] at this
    simpa using this
  have e : σ g⁻¹ = (σ g)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← h.1 g hg g⁻¹ (K.inv_mem hg), mul_inv_cancel, h1])
  simp only [gen, e, map_inv]

theorem move {K L k' N₀ : Fld} {r : Rep n (Ol p)} (hr : IsRep (Gal K) r) {P₀ : Ideal Zb}
    {j₀ j : Qb →+* Ql p} {g : G} (hg : g ∈ Gal K) (hP₀ : P₀.IsMaximal) (h₀ : PadicHodge.Ind j₀ P₀)
    (hj : PadicHodge.Ind j (g • P₀)) (hKL : K ≤ L) (hk : k' ≤ N₀) (hN : ∀ x : G, ∀ h ∈ Gal N₀, x * h * x⁻¹ ∈ Gal N₀)
    (hloc : loc L (g • P₀) ≤ Gal N₀) {H : Subgroup (Γ p)} (hH : localGaloisComap j₀ k' P₀ ≤ H) :
    ∃ s : Γ p, (∀ γ ∈ localGaloisComap j L (g • P₀), s⁻¹ * γ * s ∈ H) ∧
      ∀ γ ∈ localGaloisComap j L (g • P₀), localPullbackRep j r γ = gen r g * localPullbackRep j₀ r (s⁻¹ * γ * s) * (gen r g)⁻¹ := by
  have hj' : PadicHodge.Ind (j.comp (g : Qb →+* Qb)) P₀ := PadicHodge.Ind.smul hj
  obtain ⟨s, e⟩ := LarsenPink.exists_gal hP₀ h₀ hj'
  have mem : ∀ γ ∈ localGaloisComap j L (g • P₀), res j γ ∈ Gal L ∧ g⁻¹ * res j γ * g ∈ Gal k' := by
    intro γ hγ
    have h1 : res j γ ∈ loc L (g • P₀) := hγ
    refine ⟨h1.2, Gal_anti hk ?_⟩
    simpa using hN g⁻¹ _ (hloc h1)
  refine ⟨s, fun γ hγ => hH ?_, fun γ hγ => ?_⟩
  · refine (PadicHodge.mem_localSubgroup_iff_conj_mem h₀ hj' e γ).1 ((LarsenPink.mem_localGaloisSubgroup_iff hj').2 ?_)
    rw [PadicHodge.res_comp]; exact (mem γ hγ).2
  · have hx : res j γ ∈ Gal K := Gal_anti hKL (mem γ hγ).1
    simp only [localPullbackRep]
    rw [← LarsenPink.res_conj e, PadicHodge.res_comp]
    have := RelationConjugationTransport.gen_conj hr (Gal K |>.inv_mem hg) hx
    rw [inv_inv] at this
    rw [this, gen_inv hr hg]; group

theorem pow_zero_of {J : Matrix (Fin n) (Fin n) ℤ}
    (h : IsNilpotent (J.map (Int.castRingHom (Qp p)))) : J ^ n = 0 := by
  have hJ : IsNilpotent J := by
    obtain ⟨k, hk⟩ := h
    refine ⟨k, Matrix.map_injective (f := Int.castRingHom (Qp p)) (Int.cast_injective) ?_⟩
    show (J ^ k).map _ = (0 : Matrix (Fin n) (Fin n) ℤ).map _
    rw [Matrix.map_pow, hk, Matrix.map_zero _ (map_zero _)]
  have hc : J.charpoly = Polynomial.X ^ n := by
    have := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hJ).eq_zero
    rw [sub_eq_zero, Fintype.card_fin] at this
    exact this
  have := Matrix.aeval_self_charpoly J
  rwa [hc, map_pow, Polynomial.aeval_X] at this

theorem at_rep (hS : T.SemistableLocalLaws) {K : Fld} [FiniteDimensional ℚ K] {μ : LocalLiftingRing.HodgeTateWeightFamily p} {r : Rep n (Ol p)}
    (hdr : DrW K μ r) {P₀ : Ideal Zb} (hP₀ : P₀.IsMaximal) (hp : (p : Zb) ∈ P₀) :
    ∃ (j₀ : Qb →+* Ql p) (k' : Fld) (H : Subgroup (Γ p)) (J : Matrix (Fin n) (Fin n) ℤ),
      PadicHodge.Ind j₀ P₀ ∧ K ≤ k' ∧ FiniteDimensional ℚ k' ∧ localGaloisComap j₀ k' P₀ ≤ H ∧ SSt H (localPullbackRep j₀ r) ∧
      TyL J H (localPullbackRep j₀ r) ∧ J ^ n = 0 := by
  obtain ⟨j₀, h₀⟩ := (PadicHodge.trans p).ex P₀ hP₀ hp
  have hde : DeR (localGaloisComap j₀ K P₀) (localPullbackRep j₀ r) := ((hdr P₀ hP₀ hp).2 j₀ h₀).1
  obtain ⟨H, -, hop, hsst⟩ := (hS p).2.2.2.2.2.2 n _ _ hde
  obtain ⟨k', hk, fk, hle⟩ := ((PadicHodge.trans p).op P₀ j₀ K h₀ inferInstance).2.2 H hop
  obtain ⟨w, J, hw⟩ := (hS p).2.1.ex n H H _ hsst.1 le_rfl hsst
  exact ⟨j₀, k', H, J, h₀, hk, fk, hle, hsst, ⟨w, hw⟩, pow_zero_of ((hS p).2.1.str _ _ _ _ _ hw).1⟩

theorem n0_ex (p n : ℕ) [Fact p.Prime] (K : Fld) (μ : LocalLiftingRing.HodgeTateWeightFamily p) (r : Rep n (Ol p)) (hS : T.SemistableLocalLaws) (hK : PolarisedDeformation.Fd K)
    (hr : IsRep (Gal K) r) (hdr : DrW K μ r) : ∃ N₀ : Fld, FiniteDimensional ℚ N₀ ∧
      ∀ (L : Fld) (P : Ideal Zb) (j : Qb →+* Ql p), K ≤ L → FiniteDimensional ℚ L → P.IsMaximal →
        (p : Zb) ∈ P → PadicHodge.Ind j P → loc L P ≤ Gal N₀ →
        PadicHodge.SSt (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j r) ∧ PadicHodge.IsIntegralRepOn (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j r) ∧
        ∃ J : Matrix (Fin n) (Fin n) ℤ, TyL J (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j r) ∧ J ^ n = 0 := by
  have fK : FiniteDimensional ℚ K := hK.1.fd
  have := CharactersWithLocalConditions.nf K
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) :=
    {w | ((p : NumberField.RingOfIntegers K)) ∈ w.asIdeal} with hSdef
  have hSf : S.Finite :=
    (Ideal.finite_factors (I := Ideal.span {((p : NumberField.RingOfIntegers K))}) (by simpa using hp0)).subset
      fun w hw => Ideal.dvd_span_singleton.2 hw
  have key : ∀ w : S, ∃ k' : Fld, FiniteDimensional ℚ k' ∧ ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
      P.under (NumberField.RingOfIntegers K) = w.1.asIdeal →
      ∃ (P₀ : Ideal Zb) (j₀ : Qb →+* Ql p) (H : Subgroup (Γ p)) (J : Matrix (Fin n) (Fin n) ℤ),
        P₀.IsMaximal ∧ P₀.under (NumberField.RingOfIntegers K) = w.1.asIdeal ∧ PadicHodge.Ind j₀ P₀ ∧
        localGaloisComap j₀ k' P₀ ≤ H ∧ SSt H (localPullbackRep j₀ r) ∧ TyL J H (localPullbackRep j₀ r) ∧ J ^ n = 0 := by
    intro w
    by_cases hex : ∃ P₀ : Ideal Zb, P₀.IsMaximal ∧ (p : Zb) ∈ P₀ ∧
        P₀.under (NumberField.RingOfIntegers K) = w.1.asIdeal
    · obtain ⟨P₀, hm, hp, hu⟩ := hex
      obtain ⟨j₀, k', H, J, h₀, -, fk, hle, hs, ht, hn⟩ := at_rep hS hdr hm hp
      exact ⟨k', fk, fun _ _ _ _ => ⟨P₀, j₀, H, J, hm, hu, h₀, hle, hs, ht, hn⟩⟩
    · exact ⟨K, fK, fun P hm hp hu => (hex ⟨P, hm, hp, hu⟩).elim⟩
  choose kf fkf hkf using key
  have : Finite S := hSf.to_subtype
  have : ∀ w, FiniteDimensional ℚ (kf w) := fkf
  obtain ⟨N₀, fN₀, le1, hN⟩ := CharactersWithLocalConditions.exists_normal (⨆ w : S, kf w)
  refine ⟨N₀, fN₀, fun L P j hKL fL hP hp hj hloc => ?_⟩
  have hmem : ((p : NumberField.RingOfIntegers K)) ∈ P.under (NumberField.RingOfIntegers K) := by
    rw [Ideal.under, Ideal.mem_comap, map_natCast]; exact hp
  have hne : P.under (NumberField.RingOfIntegers K) ≠ ⊥ := fun h => by
    rw [h, Ideal.mem_bot] at hmem
    exact hp0 (by exact_mod_cast hmem)
  let w : S := ⟨⟨P.under (NumberField.RingOfIntegers K), inferInstance, hne⟩, hmem⟩
  obtain ⟨P₀, j₀, H, J, hm0, hu0, h₀, hle, hs, ht, hn⟩ := hkf w P hP hp rfl
  have := hm0.isPrime
  have := hP.isPrime
  obtain ⟨g, hg, hPg⟩ := CharactersWithLocalConditions.trans_primes K P₀ P hu0
  subst hPg
  have hk : kf w ≤ N₀ := le_trans (le_iSup kf w) le1
  obtain ⟨s, hsH, heq⟩ := move hr hg hm0 h₀ hj hKL hk hN hloc hle
  have o : IsOpen (localGaloisComap j L (g • P₀) : Set (Γ p)) := LarsenPink.isOpen_localGaloisSubgroup hj L
  obtain ⟨-, hsst, -, -, hwd⟩ := (PadicHodge.local_admissibility_laws p).res n H _ _ _ (gen r g) s o hsH heq
  obtain ⟨w', hw⟩ := ht
  exact ⟨hsst hs, integral_pullback₅ _ _, J, ⟨_, hwd _ _ hw⟩, hn⟩

end RepresentativePlaceTransfer
end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F
namespace SelfConjugateMonodromy

def IsConjugateInvariantRep {p n : ℕ} [Fact p.Prime] (K : Fld) (r : Rep n (Ol p)) : Prop :=
  ∀ c, GreenbergWilesCohomology.Conj c → ∃ X : GL (Fin n) (Ql p), ∀ g ∈ Gal K, gen r (c * g * c) = X * gen r g * X⁻¹
def PolarisedMonodromyTypeSymm : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K : Fld) (e : ℤ) (r : Rep n (Ol p)), Fd K → IsRep (Gal K) r →
  IsSymmetricallyPolarised K e r → IsJordanTypeUniform K r
def SelfConjugateMonodromyTypeSymm : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K : Fld) (r : Rep n (Ol p)), Fd K → IsRep (Gal K) r →
  IsConjugateInvariantRep K r → IsJordanTypeUniform K r

variable {p n : ℕ} [Fact p.Prime]

theorem ext_conj {K : Fld} {ρ : DworkFamily.St.Rep p n}
    (h : ∀ a ∈ RegularReciprocity.GalP K, ∀ b ∈ RegularReciprocity.GalP K, ρ (a * b) = ρ a * ρ b) {c : G} (hc : RegularReciprocity.St.IsComplexConjugationElement c) {g : G}
    (hg : g ∈ Gal K) : ρ (c * g * c) = ρ c * ρ g * (ρ c)⁻¹ := by
  have cG : c ∈ RegularReciprocity.GalP K := Subgroup.mem_sup_right (Subgroup.subset_closure hc)
  have oG : 1 ∈ RegularReciprocity.GalP K := one_mem _
  have h1 : ρ 1 = 1 := by
    have e := h 1 oG 1 oG
    rw [one_mul] at e
    exact mul_left_cancel (e.symm.trans (mul_one _).symm)
  have cc : c * c = 1 := PolarisationIsoInvariance.complexConj_mul_self₄ (by obtain ⟨φ, e⟩ := hc; exact ⟨φ, fun z => by rw [e z]; rfl⟩)
  have hcc : ρ c * ρ c = 1 := by rw [← h c cG c cG, cc, h1]
  have hinv : (ρ c)⁻¹ = ρ c := inv_eq_of_mul_eq_one_right hcc
  have gG : g ∈ RegularReciprocity.GalP K := Subgroup.mem_sup_left hg
  rw [h _ (mul_mem cG gG) c cG, h c cG g gG, hinv]

theorem isConjugateInvariantRep_of_extension {K : Fld} (hK : Fd K) {ρ : DworkFamily.St.Rep p n} {r : Rep n (Ol p)} (Y : GL (Fin n) (Ql p))
    (hY : ∀ g ∈ Gal K, gen r g = Y * ρ g * Y⁻¹)
    (h : ∀ a ∈ RegularReciprocity.GalP K, ∀ b ∈ RegularReciprocity.GalP K, ρ (a * b) = ρ a * ρ b) : IsConjugateInvariantRep K r := by
  intro c hc
  have hcx : AutomorphicRepresentationsGL.IsCx c := hc
  have hcc : RegularReciprocity.St.IsComplexConjugationElement c := by obtain ⟨φ, e⟩ := hc; exact ⟨φ, fun z => by rw [e z]; rfl⟩
  refine ⟨Y * ρ c * Y⁻¹, fun g hg => ?_⟩
  rw [hY _ (IsomorphismInvariance.conj_mem hK hcx hg), ext_conj h hcc hg, hY g hg]
  group

end SelfConjugateMonodromy
end SemistableCompatibility
end
end
section

namespace SemistableCompatibility

theorem geoDr : T.RegularDeRhamDictionary := GeometricDeRham.geoDr'

theorem wPolDr (hT : SelfConjugateMonodromy.PolarisedMonodromyTypeSymm) : T.PolarisedDeRhamClass := by
  intro T p n _ ι μ K ρ r hn hK hreg hirr hcls hr hiso
  obtain ⟨hw, hps⟩ := PolarizedDeRham.wPolDr' T p n ι μ K ρ r hn hK hreg hirr hcls hr hiso
  exact ⟨hw, hps, hT p n K _ r hK hr hps⟩

theorem wExtDr (hT : SelfConjugateMonodromy.SelfConjugateMonodromyTypeSymm) : T.ExtendedDeRhamSymmetricMonodromy := by
  intro T p n _ ι μ K ρ r hn hK hreg hirr hcls hr hiso
  obtain ⟨e, hw, hs⟩ := ExtendedDeRham.wExtDr' T p n ι μ K ρ r hn hK hreg hirr hcls hr hiso
  obtain ⟨-, hext⟩ := hcls
  obtain ⟨Y, hY⟩ := hiso
  exact ⟨e, hw, hs, hT p n K r hK hr (SelfConjugateMonodromy.isConjugateInvariantRep_of_extension hK Y hY hext)⟩

end SemistableCompatibility

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
namespace CyclotomicMultiplicativity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F
open PadicHodge PH
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem move' {K L k' N₀ : Fld} {r : Rep n (Ol p)} (hr : IsRep (Gal K) r) {P₀ : Ideal Zb}
    {j₀ j : Qb →+* Ql p} {g : G} (hg : g ∈ Gal K) (hP₀ : P₀.IsMaximal) (h₀ : PadicHodge.Ind j₀ P₀)
    (hj : PadicHodge.Ind j (g • P₀)) (hLK : loc L (g • P₀) ≤ Gal K) (hk : k' ≤ N₀)
    (hN : ∀ x : G, ∀ h ∈ Gal N₀, x * h * x⁻¹ ∈ Gal N₀)
    (hloc : loc L (g • P₀) ≤ Gal N₀) {H : Subgroup (Γ p)} (hH : localGaloisComap j₀ k' P₀ ≤ H) :
    ∃ s : Γ p, (∀ γ ∈ localGaloisComap j L (g • P₀), s⁻¹ * γ * s ∈ H) ∧
      ∀ γ ∈ localGaloisComap j L (g • P₀), localPullbackRep j r γ = gen r g * localPullbackRep j₀ r (s⁻¹ * γ * s) * (gen r g)⁻¹ := by
  have hj' : PadicHodge.Ind (j.comp (g : Qb →+* Qb)) P₀ := PadicHodge.Ind.smul hj
  obtain ⟨s, e⟩ := LarsenPink.exists_gal hP₀ h₀ hj'
  have mem : ∀ γ ∈ localGaloisComap j L (g • P₀), res j γ ∈ Gal K ∧ g⁻¹ * res j γ * g ∈ Gal k' := by
    intro γ hγ
    have h1 : res j γ ∈ loc L (g • P₀) := hγ
    refine ⟨hLK h1, Gal_anti hk ?_⟩
    simpa using hN g⁻¹ _ (hloc h1)
  refine ⟨s, fun γ hγ => hH ?_, fun γ hγ => ?_⟩
  · refine (PadicHodge.mem_localSubgroup_iff_conj_mem h₀ hj' e γ).1 ((LarsenPink.mem_localGaloisSubgroup_iff hj').2 ?_)
    rw [PadicHodge.res_comp]; exact (mem γ hγ).2
  · have hx : res j γ ∈ Gal K := (mem γ hγ).1
    simp only [localPullbackRep]
    rw [← LarsenPink.res_conj e, PadicHodge.res_comp]
    have := RelationConjugationTransport.gen_conj hr (Gal K |>.inv_mem hg) hx
    rw [inv_inv] at this
    rw [this, RepresentativePlaceTransfer.gen_inv hr hg]; group

theorem eps_mul (g h : G) : eps p (g * h) = eps p g * eps p h := by
  simp only [eps]
  rw [← map_mul]
  congr 1
  have : (g * h).toRingEquiv = g.toRingEquiv * h.toRingEquiv := rfl
  rw [this, map_mul]
  push_cast
  rfl

theorem mul_mem_HInf {K : Fld} {g h : G} (hg : g ∈ CyclotomicTowerGalois p K) (hh : h ∈ CyclotomicTowerGalois p K) : g * h ∈ CyclotomicTowerGalois p K :=
  ⟨mul_mem hg.1 hh.1, by rw [eps_mul, hg.2, hh.2, one_mul]⟩

end CyclotomicMultiplicativity
end SemistableCompatibility
end
end
