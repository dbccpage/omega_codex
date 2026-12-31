import Gln.Reciprocity.RegularWeight.FieldTheory.AuxiliaryFields.PadicComplexIsomorphism
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.SymmetricPowerTensor
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.WeightChangeLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.TensorPolarisation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.InducedWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.LargeSplitPrimes
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnlinkedPrincipalSeries
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
section

noncomputable section
namespace DeRhamReciprocity.N
namespace JordanShapeCharacter
open TameTaylorWilesSystems.TameRingJordanTypes DeRhamReciprocity.N.JordanShapeGrading
variable {a : ℕ} (μ : Sh a)

theorem card_blk (b : μ.κ) (Q : ℕ → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun x => Q (μ.lev x) ∧ μ.blk x = b).card = ((Finset.range (μ.ν b)).filter Q).card := by
  refine Finset.card_bij (fun x _ => μ.lev x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hx.2 ▸ μ.lt x, hx.1⟩
  · intro x hx y hy e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact μ.inj _ _ (hx.2.trans hy.2.symm) e
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_range] at hl
    obtain ⟨x, h1, h2⟩ := μ.ex b l hl.1
    exact ⟨x, by simp [h1, h2, hl.2], h2⟩

theorem r_eq (i : ℕ) : μ.r i = ((Finset.univ.val.map μ.ν).map fun b => b - i).sum := by
  rw [Multiset.map_map, Sh.r, Finset.card_eq_sum_card_fiberwise (f := μ.blk) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _), ← Finset.sum_eq_multiset_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.filter_filter, card_blk μ b (fun l => i ≤ l),
    show (Finset.range (μ.ν b)).filter (fun l => i ≤ l) = Finset.Ico i (μ.ν b) by ext; simp; omega,
    Nat.card_Ico]
  rfl

theorem sum_eq : (Finset.univ.val.map μ.ν).sum = a := by
  have h := r_eq μ 0
  simp only [Nat.sub_zero, Multiset.map_id'] at h
  rw [← h, Sh.r]
  simp

theorem map_shapeWeight_eq_blockWeights : Finset.univ.val.map (hv μ) = blockWeights₃ (Finset.univ.val.map μ.ν) := by
  ext w
  rw [blockWeights₃, Multiset.bind_map, Multiset.count_bind, Multiset.count_map, ← Finset.sum_eq_multiset_sum]
  rw [show (Multiset.filter (fun x => w = hv μ x) Finset.univ.val).card
      = (Finset.univ.filter fun x => w = hv μ x).card from rfl,
    Finset.card_eq_sum_card_fiberwise (f := μ.blk) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.filter_filter]
  rw [show (Finset.univ.filter fun x => w = hv μ x ∧ μ.blk x = b)
      = Finset.univ.filter fun x => (w = (μ.ν b : ℤ) - 1 - 2 * (μ.lev x)) ∧ μ.blk x = b by
    refine Finset.filter_congr fun x _ => ?_
    simp only [hv]
    constructor
    · rintro ⟨h1, h2⟩; rw [h2] at h1; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; rw [← h2] at h1; exact ⟨h1, h2⟩]
  rw [card_blk μ b (fun l => w = (μ.ν b : ℤ) - 1 - 2 * l), Multiset.count_map]
  rfl

end JordanShapeCharacter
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
namespace CharacterPowerConstruction

def Hyp : Prop := AlgebraicCharactersSplitOverP ∧ AlgebraicCharacterPure ∧ BcX ∧ TwX ∧ PotentiallyCrystallineLaws ∧ AvoidFieldsAndWitnesses ∧ PolarisedDeformation.K.Fl ∧ AutomorphicTransferInputs₂ ∧ BrG ∧ AutomorphicNotionsComparison

def ConjugateWeightsExist : Prop := Hyp → ∀ (p : ℕ) [Fact p.Prime] (L M : Fld) (I : Type) [Fintype I] (σ : I → G) (B₀ : Finset ℕ),
  SplitFieldPair p L M σ B₀ → FieldTower₃ L M → ∃ b : (Qb →+* Ql p) → ℤ, Sgn σ b ∧ AutomorphyLifting.X.IsConjugateSymmetricWeights M 0 (fun j => {b j})

def TrivialCharacterAutomorphic : Prop := Hyp → ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K], Fd K →
  ∃ χ : Cusp K (Fin 1), Aut K ι 0 (fun _ => {0}) (c1 (fun _ : G => (1 : (Ol p)ˣ))) χ ∧ IsSphericalOverP p χ

def CharacterResiduallyFiniteOrder : Prop := Hyp → ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (θ : G → (Ol p)ˣ), Fd K → IsRep (Gal K) (c1 θ) →
  ∃ t : ℕ, 0 < t ∧ ∀ k : ℕ, ∀ g ∈ Gal K, red (c1 (fun h => θ h ^ (k * t))) g = 1

def PotCrystallinePowWeights : Prop := Hyp → ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (a : (Qb →+* Ql p) → ℤ) (θ : G → (Ol p)ˣ), Fd K →
  (∀ m : ℕ, IsRep (Gal K) (c1 (fun h => θ h ^ m))) → IsPotCrystallineWithWeights K (fun j => {a j}) (c1 θ) →
  ∀ m : ℕ, IsPotCrystallineWithWeights K (fun j => {(m : ℤ) * a j}) (c1 (fun h => θ h ^ m))

def PotCrystallineBaseChange : Prop := Hyp → ∀ (p n : ℕ) [Fact p.Prime] (K K' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)), Fd K → Fd K' →
  K ≤ K' → IsRep (Gal K) r → IsPotCrystallineWithWeights K μ r → IsPotCrystallineWithWeights K' μ r

def Num : Prop := Hyp → ∀ (p : ℕ) [Fact p.Prime] (L M : Fld) (I : Type) [Fintype I] (σ : I → G) (B₀ : Finset ℕ),
  SplitFieldPair p L M σ B₀ → FieldTower₃ L M → ∃ h : (Qb →+* Ql p) → ℕ,
    (∀ (τ : Qb →+* Ql p), ∀ s ∈ Gal (kp M), h (τ.comp (s : Qb →+* Qb)) = h τ) ∧
    (∀ j : Qb →+* Ql p, Function.Injective fun i => h (j.comp (σ i : Qb →+* Qb))) ∧
    ∀ (P : Ideal Zb) (j₁ j₂ : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j₁ P → PadicHodge.Ind j₂ P → ∀ i,
      h (j₁.comp (σ i : Qb →+* Qb)) = h (j₂.comp (σ i : Qb →+* Qb))

def Eps : Prop := Hyp → ∀ (p : ℕ) [Fact p.Prime] (L M : Fld) (I : Type) [Fintype I] (σ : I → G) (B₀ : Finset ℕ),
  SplitFieldPair p L M σ B₀ → FieldTower₃ L M → ∃ ε : (Qb →+* Ql p) → ℤ,
    (∀ τ, ε τ = 1 ∨ ε τ = -1) ∧
    (∀ (τ : Qb →+* Ql p), ∀ g ∈ Gal L, ε (τ.comp (g : Qb →+* Qb)) = ε τ) ∧
    (∀ (τ : Qb →+* Ql p), ∀ s ∈ Gal (kp M), s ∉ Gal M → ε (τ.comp (s : Qb →+* Qb)) = -ε τ) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ j₁ j₂ : Qb →+* Ql p, PadicHodge.Ind j₁ P ∧ PadicHodge.Ind j₂ P ∧ ε j₁ = 1 ∧ ε j₂ = -1

def DecMu : Prop := ∀ (p : ℕ) [Fact p.Prime] (L : Fld), Fd L → ContainsTwoPRootsOfUnity p L →
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ d ∈ Dec P, d ∉ Gal L

end CharacterPowerConstruction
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
namespace CharacterPowerConstruction
namespace AutomorphicCharacterPower

theorem tw_c1_pow {p : ℕ} [Fact p.Prime] (θ : G → (Ol p)ˣ) (m : ℕ) :
    TensorProductLifting.tw (c1 (fun h => θ h ^ m)) θ = c1 (fun h => θ h ^ (m + 1)) := by
  funext g
  apply Units.ext
  ext i j
  fin_cases i; fin_cases j
  simp [TensorProductLifting.tw, c1, TensorProductLifting.dg, pow_succ, mul_comm]

theorem autPow (H : Hyp) (hT : TrivialCharacterAutomorphic) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K]
    (a : (Qb →+* Ql p) → ℤ) (θ : G → (Ol p)ˣ) (χ : Cusp K (Fin 1)) (hK : Fd K)
    (hA : Aut K ι 0 (fun j => {a j}) (c1 θ) χ) (hS : IsSphericalOverP p χ) (m : ℕ) :
    ∃ χ' : Cusp K (Fin 1), Aut K ι 0 (fun j => {(m : ℤ) * a j}) (c1 (fun h => θ h ^ m)) χ' ∧ IsSphericalOverP p χ' := by
  induction m with
  | zero =>
    obtain ⟨χ0, h0, s0⟩ := hT H p ι K hK
    refine ⟨χ0, ?_, s0⟩
    have e1 : (fun j : Qb →+* Ql p => ({((0 : ℕ) : ℤ) * a j} : Multiset ℤ)) = fun _ => {0} := by
      funext j; simp
    have e2 : (fun h : G => θ h ^ 0) = fun _ => 1 := by funext h; simp
    rw [e1, e2]; exact h0
  | succ m ih =>
    obtain ⟨π, hπ, sπ⟩ := ih
    obtain ⟨π', h', s'⟩ := H.2.2.2.1 p 1 ι K 0 0 (fun j => {(m : ℤ) * a j}) a (c1 (fun h => θ h ^ m)) θ π χ
      one_pos hK hπ hA (PolarisedDeformation.hi.irr_one _ _)
    refine ⟨π', ?_, fun P hP hp => s' P hP (sπ P hP hp) (hS P hP hp)⟩
    have e1 : (fun j => Multiset.map (fun x => x + a j) ({(m : ℤ) * a j} : Multiset ℤ)) =
        fun j => {((m + 1 : ℕ) : ℤ) * a j} := by
      funext j; simp; ring
    rw [tw_c1_pow, e1, add_zero] at h'
    exact h'

end AutomorphicCharacterPower
end CharacterPowerConstruction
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
namespace CharacterPowerConstruction
namespace CharacterConstructionAssembly

theorem notOff {p : ℕ} [Fact p.Prime] {P : Ideal Zb} (hp : (p : Zb) ∈ P) : ¬ Off {p} P :=
  fun o => o p (Finset.mem_singleton_self p) Fact.out hp

theorem wt_cast {p : ℕ} [Fact p.Prime] (b : (Qb →+* Ql p) → ℤ) (k t : ℕ) :
    (fun j : Qb →+* Ql p => ({((k * t : ℕ) : ℤ) * b j} : Multiset ℤ)) = fun j => {((k : ℤ) * (t : ℤ)) * b j} := by
  funext j; push_cast; rfl

theorem exists_crystallineCharacterFamily (H : Hyp) (hT : TrivialCharacterAutomorphic) (hO : CharacterResiduallyFiniteOrder) (hP : PotCrystallinePowWeights) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
    (K : Fld) [NumberField K] (b : (Qb →+* Ql p) → ℤ) (θ : G → (Ol p)ˣ) (χ : Cusp K (Fin 1)) (hK : Fd K)
    (hA : Aut K ι 0 (fun j => {b j}) (c1 θ) χ) (hS : IsSphericalOverP p χ) (hC : IsPotCrystallineWithWeights K (fun j => {b j}) (c1 θ))
    (hW : AutomorphyLifting.X.IsConjugateSymmetricWeights K 0 (fun j => {b j})) :
    ∃ (t : ℕ) (φ : ℕ → G → (Ol p)ˣ), CrystallineCharacterFamily ι K b t φ := by
  obtain ⟨t, ht, hred⟩ := hO H p K θ hK hA.att.1
  refine ⟨t, fun k h => θ h ^ (k * t), ht, hW, hred, fun k => ?_, fun k => ?_, fun g _ => by simp⟩
  · obtain ⟨χ', h1, h2⟩ := AutomorphicCharacterPower.autPow H hT ι K b θ χ hK hA hS (k * t)
    rw [wt_cast] at h1
    exact ⟨χ', h1, h2⟩
  · have hR : ∀ m : ℕ, IsRep (Gal K) (c1 (fun h => θ h ^ m)) := fun m =>
      (AutomorphicCharacterPower.autPow H hT ι K b θ χ hK hA hS m).choose_spec.1.att.1
    have h1 := hP H p K b θ hK hR hC (k * t)
    rw [wt_cast] at h1
    exact h1

theorem crystallineCharacterFamily_mono (H : Hyp) (hU : PotCrystallineBaseChange) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M]
    (hM : Fd M) (b : (Qb →+* Ql p) → ℤ) (t : ℕ) (φ : ℕ → G → (Ol p)ˣ) (h : CrystallineCharacterFamily ι M b t φ)
    (M' : Fld) [NumberField M'] (hM' : Fd M') (le : M ≤ M') : CrystallineCharacterFamily ι M' b t φ := by
  refine ⟨h.pos, AutomorphyLifting.X.FillerWeightsOnCMType.isConjugateSymmetricWeights_of_le h.weightsAdmissible hM hM' le, fun k g hg => h.red k g (Gal_anti le hg), fun k => ?_,
    fun k => ?_, fun g hg => h.zero g (Gal_anti le hg)⟩
  · obtain ⟨χ, hA, hS⟩ := h.aut k
    obtain ⟨χ', hA', hs⟩ := H.2.2.1 p 1 ι M M' 0 _ _ χ one_pos hM hM' le hA (PolarisedDeformation.hi.irr_one _ _)
    exact ⟨χ', hA', fun P hP hp => hs P hP (hS P hP hp)⟩
  · obtain ⟨χ, hA, -⟩ := h.aut k
    exact hU H p 1 M M' _ _ hM hM' le hA.att.1 (h.pcr k)


theorem exists_crystallineCharacterFamily_of_components (h1 : ConjugateWeightsExist) (h2 : TrivialCharacterAutomorphic) (h3 : CharacterResiduallyFiniteOrder) (h4 : PotCrystallinePowWeights) (h5 : PotCrystallineBaseChange) : ChrN := by
  intro h0 hcp hbc htw hrt hyp438 hFl hwin hbg hba p _ ι L M Y _ I _ σ B₀ hF hLM hav hMY
  have H : Hyp := ⟨h0, hcp, hbc, htw, hrt, hyp438, hFl, hwin, hbg, hba⟩
  refine ⟨?_, fun b t φ h M' _ hM' le => CharacterConstructionAssembly.crystallineCharacterFamily_mono H h5 ι M hF.fdM b t φ h M' hM' le⟩
  obtain ⟨b, hsg, hwok⟩ := h1 H p L M I σ B₀ hF hLM
  have leLM : L ≤ M := PolarisedDeformation.hu.le_of_fieldTower₂ hLM
  have spl : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PolarisedDeformation.Spl M P := fun P hP hp =>
    PolarisedDeformation.hu.spl_mono hF.fdL hF.fdM leLM (hF.spl P hP (Or.inr hp)).1
  obtain ⟨θ, χ, N, hA, -, hPc, hN, hcl⟩ := h0 p ι M 0 b hF.fdM spl hwok
  haveI := hN
  obtain ⟨N', hNN', fN', gN'⟩ := PolarisedDeformation.kb.gal_closure N
  let S : Set (Ideal Zb) := {P | P.IsMaximal ∧ (p : Zb) ∈ P}
  have hS : ∀ P ∈ S, P.IsMaximal ∧ ¬ Off {p} P := fun P hP => ⟨hP.1, CharacterConstructionAssembly.notOff hP.2⟩
  obtain ⟨L', t2, fL', -, d2, -, lz⟩ := PolarisedDeformation.mm1.enlarge2 hFl hF.fdL hav.fin hav.gal fN' gN' (S := ∅) (Z := S)
    (fun P h => by simp at h) hS (fun P h => by simp at h)
  have tML : FieldTower₃ M (M ⊔ L') := hFl.2.2.2.1 L L' M hF.fdL t2 hLM
  obtain ⟨fML, leML⟩ := PolarisedDeformation.ke.fieldTower_isUnramifiedCMField_and_le tML hF.fdM
  letI nfML : NumberField (M ⊔ L' : Fld) := PolarisedDeformation.hu.nf fML
  obtain ⟨χ', hA', -⟩ := hbc p 1 ι M (M ⊔ L') 0 (fun j => {b j}) (c1 θ) χ one_pos hF.fdM fML leML hA
    (PolarisedDeformation.hi.irr_one _ _)
  have hloc : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc (M ⊔ L') P ≤ Gal N := fun P hP hp =>
    (loc_mono le_sup_right).trans ((lz P ⟨hP, hp⟩ (by simp)).trans (Gal_anti hNN'))
  have hS' : IsSphericalOverP p χ' := fun P hP hp => (hcl (M ⊔ L') χ' tML hA' P hP hp (hloc P hP hp)).1
  have hC' := h5 H p 1 M (M ⊔ L') _ _ hF.fdM fML leML hA.att.1 hPc
  obtain ⟨t, φ, hCh⟩ := CharacterConstructionAssembly.exists_crystallineCharacterFamily H h2 h3 h4 ι (M ⊔ L') b θ χ' fML hA' hS' hC'
    (AutomorphyLifting.X.FillerWeightsOnCMType.isConjugateSymmetricWeights_of_le hwok hF.fdM fML leML)
  exact ⟨L', nfML, b, t, φ, t2, fL', fML, d2, hsg, hwok, hCh⟩

end CharacterConstructionAssembly
end CharacterPowerConstruction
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
namespace CharacterPowerConstruction

theorem potCrystallineBaseChange_holds : PotCrystallineBaseChange := by
  intro H p n _ K K' μ r hK hK' le hr hc
  exact ((H.2.2.2.2.1 p n K r r μ hK hr hr hc hc (fun _ _ _ _ _ => Relation.ReflTransGen.refl)).1 K' le hK').1

end CharacterPowerConstruction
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
namespace CharacterPowerConstruction
namespace ConjugateWeightExistence

theorem totallyRealSubfield_le (K : Fld) : kp K ≤ K := by
  unfold kp
  exact inf_le_left

theorem conjugateWeightsExist_of (hN : Num) (hE : Eps) : ConjugateWeightsExist := by
  intro H p _ L M I _ σ B₀ hF hLM
  obtain ⟨h, hinv, hinj, hsame⟩ := hN H p L M I σ B₀ hF hLM
  obtain ⟨ε, hpm, heL, heM, hboth⟩ := hE H p L M I σ B₀ hF hLM
  have leLM : L ≤ M := PolarisedDeformation.hu.le_of_fieldTower₂ hLM
  have e0 : ∀ τ, ε τ ≠ 0 := fun τ => by rcases hpm τ with e | e <;> rw [e] <;> decide
  have eσ : ∀ (j : Qb →+* Ql p) i, ε (j.comp (σ i : Qb →+* Qb)) = ε j := fun j i => heL j _ (hF.cosetRepresentatives.1 i)
  refine ⟨fun τ => ε τ * ((h τ : ℤ) + 1), ⟨fun j i i' e => ?_, fun P hP hp => ?_⟩, fun τ => ⟨fun g hg => ?_,
    fun s hs hn => ?_⟩⟩
  · simp only [eσ] at e
    have := mul_left_cancel₀ (e0 j) e
    exact hinj j (by exact_mod_cast (add_right_cancel this))
  · obtain ⟨j₁, j₂, i1, i2, s1, s2⟩ := hboth P hP hp
    obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset I)
      (fun i => h (j₁.comp (σ i : Qb →+* Qb))) ⟨(hF.cosetRepresentatives.2 1 (one_mem _)).exists.choose, Finset.mem_univ _⟩
    refine ⟨j₁, j₂, i₀, i1, i2, fun i hi => ?_⟩
    have le := hmin i (Finset.mem_univ _)
    have ne : h (j₁.comp (σ i₀ : Qb →+* Qb)) ≠ h (j₁.comp (σ i : Qb →+* Qb)) := fun e => hi (hinj j₁ e).symm
    have lt : h (j₁.comp (σ i₀ : Qb →+* Qb)) < h (j₁.comp (σ i : Qb →+* Qb)) := lt_of_le_of_ne le ne
    simp only [eσ, s1, s2, hsame P j₁ j₂ hP hp i1 i2]
    rw [← hsame P j₁ j₂ hP hp i1 i2 i₀, ← hsame P j₁ j₂ hP hp i1 i2 i]
    constructor <;> omega
  · have g1 : g ∈ Gal L := Gal_anti leLM hg
    have g2 : g ∈ Gal (kp M) := Gal_anti (ConjugateWeightExistence.totallyRealSubfield_le M) hg
    simp only [heL τ g g1, hinv τ g g2]
  · simp only [heM τ s hs hn, hinv τ s hs]
    simp [neg_mul]

end ConjugateWeightExistence
end CharacterPowerConstruction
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
namespace CharacterPowerConstruction
namespace CharacterPowerReduction
variable {p : ℕ} [Fact p.Prime]

theorem c1_pow (θ : G → (Ol p)ˣ) (m : ℕ) (g : G) : c1 (fun h => θ h ^ m) g = (c1 θ g) ^ m := by
  apply Units.ext
  ext i j
  fin_cases i; fin_cases j
  simp [c1, TensorProductLifting.dg, Units.val_pow_eq_pow_val, Matrix.diagonal_pow]

theorem red_pow (θ : G → (Ol p)ˣ) (m : ℕ) (g : G) :
    red (c1 (fun h => θ h ^ m)) g = (red (c1 θ) g) ^ m := by
  simp only [AutomorphyLiftingStatement.red, c1_pow, map_pow]

end CharacterPowerReduction

theorem characterResiduallyFiniteOrder_holds : CharacterResiduallyFiniteOrder := by
  intro H p _ K θ hK hr
  obtain ⟨M', hav, hM'⟩ := H.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 p 1 K (c1 θ) hK hr
  have hmul : ∀ a ∈ Gal K, ∀ b ∈ Gal K, red (c1 θ) (a * b) = red (c1 θ) a * red (c1 θ) b :=
    fun a ha b hb => by simp only [AutomorphyLiftingStatement.red, hr.1 a ha b hb, map_mul]
  have hle : Gal M' ≤ Gal K := Gal_anti hav.le
  haveI : FiniteDimensional ℚ M' := hav.fin
  let res : G → (M' →ₐ[ℚ] Qb) := fun g => (g : Qb ≃ₐ[ℚ] Qb).toAlgHom.comp M'.val
  let F : (M' →ₐ[ℚ] Qb) → _ := fun a => red (c1 θ) (Classical.epsilon fun g => g ∈ Gal K ∧ res g = a)
  have key : ∀ g ∈ Gal K, red (c1 θ) g = F (res g) := by
    intro g hg
    have hs := Classical.epsilon_spec (p := fun g' => g' ∈ Gal K ∧ res g' = res g) ⟨g, hg, rfl⟩
    obtain ⟨hs1, hs2⟩ := hs
    have hm : g⁻¹ * (Classical.epsilon fun g' => g' ∈ Gal K ∧ res g' = res g) ∈ Gal M' := by
      rw [CharactersWithLocalConditions.Gal, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have e2 : (Classical.epsilon fun g' => g' ∈ Gal K ∧ res g' = res g) x = g x :=
        AlgHom.congr_fun hs2 ⟨x, hx⟩
      rw [AlgEquiv.mul_apply, e2, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    have e := hmul g hg _ (hle hm)
    rw [mul_inv_cancel_left, hM' _ hm, mul_one] at e
    exact e.symm
  let φ : Gal K →* GL (Fin 1) (kl p) := MonoidHom.mk' (fun g => red (c1 θ) g) (fun a b => hmul a a.2 b b.2)
  have hfin : (φ.range : Set (GL (Fin 1) (kl p))).Finite := by
    refine (Set.finite_range F).subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨res g, (key g g.2).symm⟩
  haveI : Finite φ.range := hfin.to_subtype
  refine ⟨Monoid.exponent φ.range, Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite, fun k g hg => ?_⟩
  have h1 := congrArg Subtype.val (Monoid.pow_exponent_eq_one (⟨φ ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩⟩ : φ.range))
  simp only [SubgroupClass.coe_pow, OneMemClass.coe_one] at h1
  rw [CharacterPowerReduction.red_pow, mul_comm, pow_mul]
  change (red (c1 θ) g) ^ _ = 1 at h1
  rw [h1, one_pow]

end CharacterPowerConstruction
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
namespace CharacterPowerConstruction
namespace PotCrystallineCharacterPower
variable {p : ℕ} [Fact p.Prime]

theorem gen_one : gen (c1 (fun _ : G => (1 : (Ol p)ˣ))) = RegularReciprocity.chRep (fun _ => 1) := by
  funext g
  apply Units.ext
  ext i j
  fin_cases i; fin_cases j
  simp [gen, c1, TensorProductLifting.dg, RegularReciprocity.chRep]

theorem isPotCrystalline_trivial_character (H : Hyp) (K : Fld) (hK : Fd K) :
    IsPotCrystallineWithWeights K (fun _ => {0}) (c1 (fun _ : G => (1 : (Ol p)ˣ))) := by
  haveI : FiniteDimensional ℚ K := hK.1.fd
  have hG := (H.2.2.2.2.2.2.2.1.hodge.twist p).2 K K 0 (fun _ => 1) inferInstance le_rfl
    (fun _ _ _ _ => by simp) (fun _ _ => by simp)
  have e : (fun _ : Qb →+* Ql p => ({-0} : Multiset ℤ)) = fun _ => {0} := by funext; simp
  rw [e, ← gen_one] at hG
  exact (((H.2.2.2.2.2.2.2.2.1 p 1 K inferInstance).1 (c1 fun _ => 1)).2.2.2.2.2.2.2.2.1 _).2 hG |>.2.2.1

theorem tensor_character_eq_character_mul (ψ θ : G → (Ol p)ˣ) : tn (c1 ψ) (c1 θ) = c1 (fun h => ψ h * θ h) := by
  funext g
  apply Units.ext
  ext i j
  fin_cases i; fin_cases j
  simp only [tn, c1, TensorProductLifting.dg]
  simp [Matrix.GeneralLinearGroup.kronecker, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.diagonal]

end PotCrystallineCharacterPower

theorem potCrystallinePowWeights_holds : PotCrystallinePowWeights := by
  intro H p _ K a θ hK hR hC m
  induction m with
  | zero =>
    have e1 : (fun j : Qb →+* Ql p => ({((0 : ℕ) : ℤ) * a j} : Multiset ℤ)) = fun _ => {0} := by
      funext j; simp
    have e2 : (fun h : G => θ h ^ 0) = fun _ => 1 := by funext h; simp
    rw [e1, e2]
    exact PotCrystallineCharacterPower.isPotCrystalline_trivial_character H K hK
  | succ m ih =>
    have r1 : IsRep (Gal K) (c1 θ) := by simpa using hR 1
    have h2 := ((H.2.2.2.2.1 p 1 K _ _ _ hK (hR m) (hR m) ih ih
      (fun _ _ _ _ _ => Relation.ReflTransGen.refl)).2.1 1 (c1 θ) _ r1 hC).1
    rw [PotCrystallineCharacterPower.tensor_character_eq_character_mul] at h2
    have e1 : (fun j => multisetSumset ({(m : ℤ) * a j} : Multiset ℤ) {a j}) = fun j => {((m + 1 : ℕ) : ℤ) * a j} := by
      funext j; simp [multisetSumset]; ring
    have e2 : (fun h : G => θ h ^ m * θ h) = fun h => θ h ^ (m + 1) := by funext h; rw [pow_succ]
    rw [e1, e2] at h2
    exact h2

end CharacterPowerConstruction
end DeRhamReciprocity.N
end
end
