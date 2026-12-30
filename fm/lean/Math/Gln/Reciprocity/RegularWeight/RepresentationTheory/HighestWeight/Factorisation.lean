import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.TensorLatticeStatements
import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.LatticeFiltration
import Gln.Reciprocity.RegularWeight.RepresentationTheory.HighestWeight.AdjointCompatibility
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.GeneralLinearFaces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.TensorDecomposition
import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.Statements
section
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open ArithmeticGroupCohomology (GLq)
open scoped Matrix
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace KroneckerFactorStatements
def kr {κ : Type} [Fintype κ] {α β : κ → Type} (A : ∀ x, Matrix (α x) (β x) ℂ) : Matrix (∀ x, α x) (∀ x, β x) ℂ :=
  fun I J => ∏ x, A x (I x) (J x)
def Fac : Prop := ∀ (n d : ℕ) (a : Fin n → ℤ) (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ), DefiniteUnitaryGroup.IsHighestWeightRep a ξ → Antitone a →
  ∀ (sg rv : Bool) (j : ℤ) (m : ℕ), (∀ t, 0 ≤ (if sg then a t + j else j - a t)) →
  (m : ℤ) = ∑ t, (if sg then a t + j else j - a t) →
  ∃ (I : Matrix (Fin m → Fin n) (Fin d) ℂ) (P : Matrix (Fin d) (Fin m → Fin n) ℂ), P * I = 1 ∧ ∀ g : GL (Fin n) ℂ,
    AutomorphicCohomology.tens m (WeightedShifting.TensorLatticeShifting.signedEmbeddingFactor sg rv g.val) * I = (g.val.det ^ (if sg then j else -j)) • (I * ξ g) ∧
    P * AutomorphicCohomology.tens m (WeightedShifting.TensorLatticeShifting.signedEmbeddingFactor sg rv g.val) = (g.val.det ^ (if sg then j else -j)) • (ξ g * P)
def Dec : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (n dW : ℕ) (lam : (F →+* ℂ) → Fin n → ℤ) (V : Type)
  [AddCommGroup V] [Module ℂ V] (ρC : Representation ℂ (GLq F n) V) (e : V ≃ₗ[ℂ] (Fin dW → ℂ)), AutomorphicCohomology.IsWt lam ρC →
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (φ : κ ≃ (F →+* ℂ)),
  ∃ (d : κ → ℕ) (ξ : ∀ x, GL (Fin n) ℂ →* WeilDeligneTheory.Mat (d x) ℂ) (Q : Matrix (Fin dW) (∀ x, Fin (d x)) ℂ)
    (Q' : Matrix (∀ x, Fin (d x)) (Fin dW) ℂ), (∀ x, DefiniteUnitaryGroup.IsHighestWeightRep (lam (φ x)) (ξ x)) ∧ (∀ x, Antitone (lam (φ x))) ∧
    Q' * Q = 1 ∧ Q * Q' = 1 ∧ ∀ γ : GLq F n,
      WeightedShifting.TensorLatticeShifting.repMatrixInBasis ρC e γ = Q * kr (fun x => ξ x (Matrix.GeneralLinearGroup.map (φ x) γ)) * Q'
end KroneckerFactorStatements
end AutomorphicCohomology
end
end
section
open NumberField
open ArithmeticGroupCohomology (GLq)
open scoped Matrix
noncomputable section
namespace AutomorphicCohomology
namespace KroneckerProductRepresentation
open KroneckerFactorStatements
variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem kroneckerPi_mul {α β γ' : κ → Type} [∀ x, Fintype (β x)] (A : ∀ x, Matrix (α x) (β x) ℂ)
    (B : ∀ x, Matrix (β x) (γ' x) ℂ) : kr A * kr B = kr fun x => A x * B x := by
  ext I J
  simp only [KroneckerFactorStatements.kr, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem kroneckerPi_one {α : κ → Type} [∀ x, DecidableEq (α x)] : kr (fun x => (1 : Matrix (α x) (α x) ℂ)) = 1 := by
  ext I J
  simp only [KroneckerFactorStatements.kr, Matrix.one_apply]
  by_cases h : I = J
  · subst h; simp
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx)

theorem kroneckerPi_smul {α β : κ → Type} (c : κ → ℂ) (A : ∀ x, Matrix (α x) (β x) ℂ) :
    kr (fun x => c x • A x) = (∏ x, c x) • kr A := by
  ext I J
  simp only [KroneckerFactorStatements.kr, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

theorem nrm (F : CharactersWithLocalConditions.Fld) [NumberField F] (φ : κ ≃ (F →+* ℂ)) (x : F) :
    ((Algebra.norm ℚ x : ℚ) : ℂ) = ∏ k, φ k x := by
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  rw [eq_ratCast] at h
  rw [h]
  exact (Fintype.prod_equiv (φ.trans (RingHom.equivRatAlgHom _ _)) _ _ fun k => rfl).symm

theorem tensorLatticeShifting_of_factor_decomposition (hF : KroneckerFactorStatements.Fac) (hD : KroneckerFactorStatements.Dec) : WeightedShifting.TensorLatticeShifting.TwistedWeightDirectSummand := by
  intro F _ _ n dW lam V _ _ ρC e hW sg j κ _ _ φ m rv h0 hm
  obtain ⟨d, ξ, Q, Q', hξ, ha, hQ'Q, hQQ', hmat⟩ := hD F n dW lam V ρC e hW κ φ
  choose I P hPI hIP using fun x => hF n (d x) (lam (φ x)) (ξ x) (hξ x) (ha x) sg (rv x) j (m x) (h0 x) (hm x)
  have hT : ∀ γ : GLq F n, WeightedShifting.TensorLatticeShifting.fullT φ m sg rv γ = kr fun x =>
      AutomorphicCohomology.tens (m x) (WeightedShifting.TensorLatticeShifting.signedEmbeddingFactor sg (rv x) (Matrix.GeneralLinearGroup.map (φ x) γ).val) := fun γ => rfl
  have hc : ∀ γ : GLq F n, ∏ x, (Matrix.GeneralLinearGroup.map (φ x) γ).val.det ^ (if sg then j else -j) =
      ((Algebra.norm ℚ γ.val.det : ℚ) : ℂ) ^ (if sg then j else -j) := fun γ => by
    rw [nrm F φ, Finset.prod_zpow]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    exact (RingHom.map_det (φ x) γ.val).symm
  refine ⟨kr I * Q', Q * kr P, ?_, fun γ => ⟨?_, ?_⟩⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (kr P), kroneckerPi_mul, show (fun x => P x * I x) = fun x => 1 from funext hPI,
      kroneckerPi_one, Matrix.one_mul, hQQ']
  · have hI : (fun x => AutomorphicCohomology.tens (m x) (WeightedShifting.TensorLatticeShifting.signedEmbeddingFactor sg (rv x) (Matrix.GeneralLinearGroup.map (φ x) γ).val) * I x) =
        fun x => ((Matrix.GeneralLinearGroup.map (φ x) γ).val.det ^ (if sg then j else -j)) •
          (I x * ξ x (Matrix.GeneralLinearGroup.map (φ x) γ)) := funext fun x => (hIP x _).1
    rw [hT, hmat, ← Matrix.mul_assoc, kroneckerPi_mul, hI, kroneckerPi_smul, hc, ← kroneckerPi_mul]
    rw [Matrix.smul_mul]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q' Q, hQ'Q, Matrix.one_mul]
  · have hP : (fun x => P x * AutomorphicCohomology.tens (m x) (WeightedShifting.TensorLatticeShifting.signedEmbeddingFactor sg (rv x) (Matrix.GeneralLinearGroup.map (φ x) γ).val)) =
        fun x => ((Matrix.GeneralLinearGroup.map (φ x) γ).val.det ^ (if sg then j else -j)) •
          (ξ x (Matrix.GeneralLinearGroup.map (φ x) γ) * P x) := funext fun x => (hIP x _).2
    rw [hT, hmat, Matrix.mul_assoc, kroneckerPi_mul, hP, kroneckerPi_smul, hc, ← kroneckerPi_mul]
    rw [Matrix.mul_smul]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q' Q, hQ'Q, Matrix.one_mul]
end KroneckerProductRepresentation
end AutomorphicCohomology
end
end
section
open scoped Matrix
noncomputable section
namespace AutomorphicCohomology
namespace KroneckerFactorization
variable {n d m : ℕ}

def IsTensorPowerSummand (m : ℕ) (B : GL (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) (c : GL (Fin n) ℂ → ℂ) (X : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) :
    Prop := ∃ (I : Matrix (Fin m → Fin n) (Fin d) ℂ) (P : Matrix (Fin d) (Fin m → Fin n) ℂ), P * I = 1 ∧ ∀ g,
  AutomorphicCohomology.tens m (B g) * I = c g • (I * X g) ∧ P * AutomorphicCohomology.tens m (B g) = c g • (X g * P)

def rvE (m n : ℕ) : (Fin m → Fin n) ≃ (Fin m → Fin n) := Equiv.arrowCongr (Equiv.refl _) Fin.revPerm

theorem tens_sub (M : Matrix (Fin n) (Fin n) ℂ) :
    AutomorphicCohomology.tens m (M.submatrix Fin.rev Fin.rev) = (AutomorphicCohomology.tens m M).submatrix (rvE m n) (rvE m n) := by
  ext p q
  simp [AutomorphicCohomology.tens, rvE]

theorem lift {B : GL (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ} {c : GL (Fin n) ℂ → ℂ} {X : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ}
    (h : IsTensorPowerSummand m B c X) : IsTensorPowerSummand m (fun g => (B g).submatrix Fin.rev Fin.rev) c X := by
  obtain ⟨I, P, h1, h2⟩ := h
  refine ⟨I.submatrix (rvE m n) id, P.submatrix id (rvE m n), ?_, fun g => ⟨?_, ?_⟩⟩
  · rw [Matrix.submatrix_mul_equiv, h1, Matrix.submatrix_id_id]
  · rw [tens_sub, Matrix.submatrix_mul_equiv, (h2 g).1]
    ext p k
    simp [Matrix.mul_apply]
  · rw [tens_sub, Matrix.submatrix_mul_equiv, (h2 g).2]
    ext k q
    simp [Matrix.mul_apply]

theorem congrB {B B' : GL (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ} {c : GL (Fin n) ℂ → ℂ} {X : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ}
    (h : IsTensorPowerSummand m B c X) (e : ∀ g, B g = B' g) : IsTensorPowerSummand m B' c X := by
  rwa [← funext e]

theorem highestWeightFactor_true {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} (hξ : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (ha : Antitone a) (j : ℤ)
    (h0 : ∀ t, 0 ≤ a t + j) (hm : (m : ℤ) = ∑ t, (a t + j)) : IsTensorPowerSummand m (fun g => g.val) (fun g => g.val.det ^ j) ξ := by
  obtain ⟨I, P, h1, h2⟩ := AutomorphicCohomology.highestWeightTensorSummand_holds n d m _ _ (HighestWeightDeterminantTwist.isHighestWeight_twist hξ j) (fun s t hst => by linarith [ha hst]) h0 hm.symm
  refine ⟨I, P, h1, fun g => ⟨?_, ?_⟩⟩
  · rw [(h2 g).1, HighestWeightDeterminantTwist.tw_apply, Matrix.mul_smul]
  · rw [(h2 g).2, HighestWeightDeterminantTwist.tw_apply, Matrix.smul_mul]

theorem highestWeightFactor_false {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} (hξ : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (ha : Antitone a) (j : ℤ)
    (h0 : ∀ t, 0 ≤ j - a t) (hm : (m : ℤ) = ∑ t, (j - a t)) :
    IsTensorPowerSummand m (fun g => (HighestWeightInvolution.th g).val) (fun g => g.val.det ^ (-j)) ξ := by
  have hs : ∑ t : Fin n, (-a t.rev + j) = m := by
    rw [hm]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun t => by simp; ring
  obtain ⟨I, P, h1, h2⟩ := AutomorphicCohomology.highestWeightTensorSummand_holds n d m _ _ (HighestWeightDeterminantTwist.isHighestWeight_twist (HighestWeightInvolution.isHighestWeight_comp_involution hξ) j)
    (fun s t hst => by linarith [ha (Fin.rev_le_rev.2 hst)])
    (fun t => by have := h0 t.rev; linarith) hs
  refine ⟨I, P, h1, fun g => ⟨?_, ?_⟩⟩
  · rw [(h2 (HighestWeightInvolution.th g)).1, HighestWeightDeterminantTwist.tw_apply, MonoidHom.comp_apply, HighestWeightInvolution.th_th, HighestWeightInvolution.det_th, inv_zpow',
      Matrix.mul_smul]
  · rw [(h2 (HighestWeightInvolution.th g)).2, HighestWeightDeterminantTwist.tw_apply, MonoidHom.comp_apply, HighestWeightInvolution.th_th, HighestWeightInvolution.det_th, inv_zpow',
      Matrix.smul_mul]

theorem fac_holds : KroneckerFactorStatements.Fac := by
  intro n d a ξ hξ ha sg rv j m h0 hm
  cases sg <;> cases rv <;> simp only [Bool.false_eq_true, ↓reduceIte] at h0 hm ⊢
  · exact congrB (B' := fun g => WeightedShifting.TensorLatticeShifting.signedEmbeddingFactor false false g.val) (lift (highestWeightFactor_false hξ ha j h0 hm)) fun g => by
      ext i k; simp [WeightedShifting.TensorLatticeShifting.signedEmbeddingFactor, HighestWeightInvolution.th_val, Matrix.coe_units_inv]
  · exact congrB (B' := fun g => WeightedShifting.TensorLatticeShifting.signedEmbeddingFactor false true g.val) (highestWeightFactor_false hξ ha j h0 hm) fun g => by
      ext i k; simp [WeightedShifting.TensorLatticeShifting.signedEmbeddingFactor, HighestWeightInvolution.th_val, Matrix.coe_units_inv]
  · exact congrB (B' := fun g => WeightedShifting.TensorLatticeShifting.signedEmbeddingFactor true false g.val) (highestWeightFactor_true hξ ha j h0 hm) fun g => by
      simp [WeightedShifting.TensorLatticeShifting.signedEmbeddingFactor]
  · exact congrB (B' := fun g => WeightedShifting.TensorLatticeShifting.signedEmbeddingFactor true true g.val) (lift (highestWeightFactor_true hξ ha j h0 hm)) fun g => by
      simp [WeightedShifting.TensorLatticeShifting.signedEmbeddingFactor]
end KroneckerFactorization
end AutomorphicCohomology
end
end
section
open scoped Matrix
open NumberField
noncomputable section
namespace AutomorphicCohomology
namespace EmbeddingConjugateEntries
variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {n : ℕ}

def emb : AutomorphicRepresentationsGL.CP F × Bool → (F →+* ℂ)
  | (i, true) => AutomorphicRepresentationsGL.coE i
  | (i, false) => ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)

theorem mk_emb (ib : AutomorphicRepresentationsGL.CP F × Bool) : InfinitePlace.mk (emb ib) = ib.1.1 := by
  obtain ⟨i, _ | _⟩ := ib
  · show InfinitePlace.mk (ComplexEmbedding.conjugate i.1.embedding) = i.1
    rw [InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]
  · exact InfinitePlace.mk_embedding i.1

theorem emb_bij [IsTotallyComplex F] : Function.Bijective (emb (F := F)) := by
  refine ⟨fun ib ib' h => ?_, fun σ => ?_⟩
  · have h1 : ib.1 = ib'.1 := Subtype.ext (by rw [← mk_emb ib, ← mk_emb ib', h])
    obtain ⟨i, b⟩ := ib
    obtain ⟨i', b'⟩ := ib'
    simp only at h1
    subst h1
    have hc : ¬ (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i) = AutomorphicRepresentationsGL.coE i) := fun hc =>
      InfinitePlace.not_isReal_iff_isComplex.2 i.2 (InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 hc))
    cases b <;> cases b' <;> simp only [emb] at h
    · rfl
    · exact absurd h hc
    · exact absurd h.symm hc
    · rfl
  · have hw : (InfinitePlace.mk σ).IsComplex := IsTotallyComplex.isComplex _
    rcases InfinitePlace.embedding_mk_eq σ with h | h
    · exact ⟨(⟨_, hw⟩, true), h⟩
    · refine ⟨(⟨_, hw⟩, false), ?_⟩
      show ComplexEmbedding.conjugate (InfinitePlace.mk σ).embedding = σ
      rw [h]
      ext x
      simp [ComplexEmbedding.conjugate_coe_eq]

theorem kr_comp_eq_submatrix {κ ι : Type} [Fintype κ] [Fintype ι] (s : κ ≃ ι) {α β : ι → Type} (A : ∀ i, Matrix (α i) (β i) ℂ) :
    (KroneckerFactorStatements.kr fun x => A (s x)) = (KroneckerFactorStatements.kr A).submatrix (Equiv.piCongrLeft α s) (Equiv.piCongrLeft β s) := by
  ext p q
  simp only [KroneckerFactorStatements.kr, Matrix.submatrix_apply]
  exact Fintype.prod_equiv s _ _ fun x => by rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]

def DD (l : AutomorphicCohomology.GeneralLinearWeight F n) (ib : AutomorphicRepresentationsGL.CP F × Bool) : ℕ := cond ib.2 (l.d ib.1) (l.d' ib.1)

def WeightModelAtPlace (l : AutomorphicCohomology.GeneralLinearWeight F n) : ∀ ib, GL (Fin n) ℂ →* WeilDeligneTheory.Mat (DD l ib) ℂ
  | (i, true) => l.ξ i
  | (i, false) => l.ξ' i

def G (l : AutomorphicCohomology.GeneralLinearWeight F n) : l.δ ≃ ∀ ib, Fin (DD l ib) where
  toFun p ib := match ib with
    | (i, true) => (p i).1
    | (i, false) => (p i).2
  invFun f i := (f (i, true), f (i, false))
  left_inv p := rfl
  right_inv f := by funext ⟨i, b⟩; cases b <;> rfl

omit [NumberField F] in
theorem map_conj (f : F →+* ℂ) (γ : GL (Fin n) F) :
    Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (Matrix.GeneralLinearGroup.map f γ) =
      Matrix.GeneralLinearGroup.map (ComplexEmbedding.conjugate f) γ := by
  ext i k
  simp [ComplexEmbedding.conjugate_coe_eq]

theorem ent_eq (l : AutomorphicCohomology.GeneralLinearWeight F n) (γ : GL (Fin n) F) :
    Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) =
      (KroneckerFactorStatements.kr fun ib => WeightModelAtPlace l ib (Matrix.GeneralLinearGroup.map (emb ib) γ)).submatrix (G l) (G l) := by
  ext p q
  simp only [Matrix.of_apply, AutomorphicCohomology.GeneralLinearWeight.ent, Matrix.submatrix_apply, KroneckerFactorStatements.kr, Fintype.prod_prod_type, Fintype.prod_bool]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_conj]
  rfl
end EmbeddingConjugateEntries
end AutomorphicCohomology
end
end
section
open scoped Matrix
open NumberField
noncomputable section
namespace AutomorphicCohomology
namespace PermutationDecomposition

theorem perm_one {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (H : α ≃ β) :
    (1 : Matrix β β ℂ).submatrix H id * (1 : Matrix β β ℂ).submatrix id H = 1 := by
  ext p q
  simp [Matrix.mul_apply, Matrix.one_apply, H.injective.eq_iff]

theorem perm_one' {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (H : α ≃ β) :
    (1 : Matrix β β ℂ).submatrix id H * (1 : Matrix β β ℂ).submatrix H id = 1 := by
  rw [Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_id_id]

theorem perm_conj {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (H : α ≃ β) (M : Matrix β β ℂ) :
    (1 : Matrix β β ℂ).submatrix H id * M * (1 : Matrix β β ℂ).submatrix id H = M.submatrix H H := by
  ext p q
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem dec_holds : KroneckerFactorStatements.Dec := by
  intro F _ _ n dW lam V _ _ ρC e hW κ _ _ φ
  classical
  obtain ⟨l, e', hla, hρ⟩ := hW
  let s : κ ≃ AutomorphicRepresentationsGL.CP F × Bool := φ.trans (Equiv.ofBijective _ EmbeddingConjugateEntries.emb_bij).symm
  have hs : ∀ x, EmbeddingConjugateEntries.emb (s x) = φ x := fun x => Equiv.ofBijective_apply_symm_apply _ EmbeddingConjugateEntries.emb_bij (φ x)
  let Pc := Equiv.piCongrLeft (fun ib => Fin (EmbeddingConjugateEntries.DD l ib)) s
  let H : l.δ ≃ ∀ x, Fin (EmbeddingConjugateEntries.DD l (s x)) := (EmbeddingConjugateEntries.G l).trans Pc.symm
  let C : (Fin dW → ℂ) ≃ₗ[ℂ] (l.δ → ℂ) := e.symm.trans e'
  let Cm := LinearMap.toMatrix' (C : (Fin dW → ℂ) →ₗ[ℂ] (l.δ → ℂ))
  let Ci := LinearMap.toMatrix' (C.symm : (l.δ → ℂ) →ₗ[ℂ] (Fin dW → ℂ))
  have hCC : Cm * Ci = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    exact LinearMap.ext fun v => C.apply_symm_apply v
  have hCC' : Ci * Cm = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    exact LinearMap.ext fun v => C.symm_apply_apply v
  let one := (1 : Matrix (∀ x, Fin (EmbeddingConjugateEntries.DD l (s x))) (∀ x, Fin (EmbeddingConjugateEntries.DD l (s x))) ℂ)
  refine ⟨fun x => EmbeddingConjugateEntries.DD l (s x), fun x => EmbeddingConjugateEntries.WeightModelAtPlace l (s x), Ci * one.submatrix H id, one.submatrix id H * Cm,
    fun x => ?_, fun x => by rw [← hla]; exact l.anti _, ?_, ?_, fun γ => ?_⟩
  · show DefiniteUnitaryGroup.IsHighestWeightRep (lam (φ x)) (EmbeddingConjugateEntries.WeightModelAtPlace l (s x))
    rw [← hs x, ← hla]
    generalize s x = ib
    obtain ⟨i, _ | _⟩ := ib
    · exact l.hw' i
    · exact l.hw i
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Cm, hCC, Matrix.one_mul]
    exact perm_one' H
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (one.submatrix H id), perm_one H, Matrix.one_mul, hCC']
  · have key : ∀ w, e' (ρC γ w) = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) *ᵥ e' w :=
      fun w => funext fun p => by rw [hρ]; rfl
    have hlin : ((e : V →ₗ[ℂ] (Fin dW → ℂ)) ∘ₗ ρC γ ∘ₗ (e.symm : (Fin dW → ℂ) →ₗ[ℂ] V)) =
        (C.symm : (l.δ → ℂ) →ₗ[ℂ] (Fin dW → ℂ)) ∘ₗ
          Matrix.toLin' (Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) ∘ₗ
            (C : (Fin dW → ℂ) →ₗ[ℂ] (l.δ → ℂ)) := by
      refine LinearMap.ext fun v => ?_
      have h1 : C v = e' (e.symm v) := rfl
      have h2 : ∀ y, C.symm y = e (e'.symm y) := fun y => rfl
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.toLin'_apply, h1, h2, ← key,
        LinearEquiv.symm_apply_apply]
    have hkr : (KroneckerFactorStatements.kr fun x => EmbeddingConjugateEntries.WeightModelAtPlace l (s x) (Matrix.GeneralLinearGroup.map (φ x) γ)) =
        (KroneckerFactorStatements.kr fun ib => EmbeddingConjugateEntries.WeightModelAtPlace l ib (Matrix.GeneralLinearGroup.map (EmbeddingConjugateEntries.emb ib) γ)).submatrix Pc Pc := by
      rw [← EmbeddingConjugateEntries.kr_comp_eq_submatrix s]
      congr 1
      funext x
      rw [hs x]
    have hent : Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) =
        (KroneckerFactorStatements.kr fun x => EmbeddingConjugateEntries.WeightModelAtPlace l (s x) (Matrix.GeneralLinearGroup.map (φ x) γ)).submatrix H H := by
      rw [hkr, EmbeddingConjugateEntries.ent_eq, Matrix.submatrix_submatrix]
      congr 1 <;> funext p <;> simp [H]
    show LinearMap.toMatrix' _ = _
    rw [hlin, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', hent, ← perm_conj H]
    simp only [Matrix.mul_assoc, one, Cm, Ci]
end PermutationDecomposition
end AutomorphicCohomology
end
end
section
namespace AutomorphicCohomology

theorem tensorLatticeShifting_cx_holds : WeightedShifting.TensorLatticeShifting.TwistedWeightDirectSummand := KroneckerProductRepresentation.tensorLatticeShifting_of_factor_decomposition KroneckerFactorization.fac_holds PermutationDecomposition.dec_holds

end AutomorphicCohomology
end
section
open scoped Matrix
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.TensorRootPowerMap

theorem tprod_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {N r : ℕ}
    (X : Fin r → Matrix (Fin N) (Fin N) R) (a : Fin r → ℕ) :
    (WeightedShifting.tprod X a).map f = WeightedShifting.tprod (fun i => (X i).map f) a := by
  ext I J
  simp [WeightedShifting.tprod, AutomorphicCohomology.tens, Matrix.map_apply, map_prod]

theorem append_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {N r : ℕ}
    (A B : Fin r → Matrix (Fin N) (Fin N) R) :
    (fun j => (Fin.append A B j).map f) = Fin.append (fun i => (A i).map f) (fun i => (B i).map f) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp only [Fin.append_right, Fin.append_left]

theorem append_mul {R : Type} [CommRing R] {N r : ℕ} (A B C D : Fin r → Matrix (Fin N) (Fin N) R) :
    Fin.append (fun i => A i * B i) (fun i => C i * D i) = fun j => Fin.append A C j * Fin.append B D j := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp only [Fin.append_right, Fin.append_left]

theorem root_pow (S : Type) [CommRing S] (n : ℕ) :
    (AdjoinRoot.root (∑ i ∈ Finset.range n, Polynomial.X ^ i : Polynomial S)) ^ n = 1 := by
  have h := AdjoinRoot.eval₂_root (∑ i ∈ Finset.range n, (Polynomial.X : Polynomial S) ^ i)
  simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_X_pow] at h
  have h2 := geom_sum_mul (AdjoinRoot.root (∑ i ∈ Finset.range n, (Polynomial.X : Polynomial S) ^ i)) n
  rw [h, zero_mul] at h2
  exact (sub_eq_zero.1 h2.symm)

def rootPow (S : Type) [CommRing S] (n : ℕ) (x : Multiplicative (ZMod n)) : ArithmeticGroupCohomology.GeometricSumRing S n :=
  AdjoinRoot.root _ ^ (Multiplicative.toAdd x).val

theorem rootPow_one (S : Type) [CommRing S] (n : ℕ) : rootPow S n 1 = 1 := by
  simp [rootPow]

theorem rootPow_mul (S : Type) [CommRing S] (n : ℕ) [NeZero n] (x y : Multiplicative (ZMod n)) :
    rootPow S n (x * y) = rootPow S n x * rootPow S n y := by
  unfold rootPow
  rw [toAdd_mul, ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) n, pow_add, pow_mul]
  rw [show (AdjoinRoot.root (∑ i ∈ Finset.range n, Polynomial.X ^ i : Polynomial S)) ^ n = 1 from root_pow S n, one_pow, mul_one]

end AutomorphicCohomology.TensorRootPowerMap
end
end
section
open scoped Matrix
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.CharacterTwistedRepresentation
open AutomorphicCohomology.TensorRootPowerMap (rootPow rootPow_one rootPow_mul)

variable {S Γ : Type} [CommRing S] [Group Γ] (n d : ℕ) [NeZero n]

def tensorCoefficientRep (W : Γ →* Matrix (Fin d) (Fin d) S) (lam : Γ →* Multiplicative (ZMod n)) :
    Representation S Γ (Fin d → ArithmeticGroupCohomology.GeometricSumRing S n) where
  toFun γ :=
    { toFun := fun x => rootPow S n (lam γ) • ((W γ).map (algebraMap S (ArithmeticGroupCohomology.GeometricSumRing S n)) *ᵥ x)
      map_add' := fun x y => by simp [Matrix.mulVec_add, smul_add]
      map_smul' := fun s x => by
        simp only [RingHom.id_apply, Matrix.mulVec_smul]
        exact smul_comm _ _ _ }
  map_one' := by
    apply LinearMap.ext; intro x
    show rootPow S n (lam 1) • ((W 1).map (algebraMap S (ArithmeticGroupCohomology.GeometricSumRing S n)) *ᵥ x) = x
    rw [map_one, map_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec, rootPow_one, one_smul]
  map_mul' g h := by
    apply LinearMap.ext; intro x
    show rootPow S n (lam (g * h)) • ((W (g * h)).map (algebraMap S (ArithmeticGroupCohomology.GeometricSumRing S n)) *ᵥ x) =
      rootPow S n (lam g) • ((W g).map (algebraMap S (ArithmeticGroupCohomology.GeometricSumRing S n)) *ᵥ
        (rootPow S n (lam h) • ((W h).map (algebraMap S (ArithmeticGroupCohomology.GeometricSumRing S n)) *ᵥ x)))
    rw [map_mul W, map_mul lam, Matrix.map_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, rootPow_mul, mul_smul]

theorem isTensorCoefficientRep_tensorCoefficientRep (p k : ℕ) [NeZero (p ^ k)] (W : Γ →* Matrix (Fin d) (Fin d) S) (lam : Γ →* Multiplicative (ZMod (p ^ k))) :
    WeightedShifting.IsTensorCoefficientRep p k d W lam (tensorCoefficientRep (p ^ k) d W lam) := by
  intro γ x
  funext i
  simp [tensorCoefficientRep, rootPow, Matrix.mulVec, dotProduct, Matrix.map_apply]

theorem tensorCoefficientRep_sub_self (W : Γ →* Matrix (Fin d) (Fin d) S) (lam : Γ →* Multiplicative (ZMod n)) (γ : Γ) (q : ℕ)
    (Z : Matrix (Fin d) (Fin d) S) (hl : lam γ = 1) (hZ : W γ - 1 = ((q : ℕ) : S) • Z) (v : Fin d → ArithmeticGroupCohomology.GeometricSumRing S n) :
    tensorCoefficientRep n d W lam γ v - v = q • (Z.map (algebraMap S (ArithmeticGroupCohomology.GeometricSumRing S n)) *ᵥ v) := by
  have hW : W γ = 1 + ((q : ℕ) : S) • Z := by rw [← hZ]; abel
  have hm : (((q : ℕ) : S) • Z).map (algebraMap S (ArithmeticGroupCohomology.GeometricSumRing S n)) =
      ((q : ℕ) : ArithmeticGroupCohomology.GeometricSumRing S n) • Z.map (algebraMap S (ArithmeticGroupCohomology.GeometricSumRing S n)) := by
    ext i j; simp [Matrix.map_apply]
  show rootPow S n (lam γ) • ((W γ).map (algebraMap S (ArithmeticGroupCohomology.GeometricSumRing S n)) *ᵥ v) - v = _
  rw [hl, rootPow_one, one_smul, hW, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.add_mulVec,
    Matrix.one_mulVec, add_sub_cancel_left, hm, Matrix.smul_mulVec, Nat.cast_smul_eq_nsmul]

end AutomorphicCohomology.CharacterTwistedRepresentation
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphyLiftingStatement (Ql Ol)
open IwahoriModel (Rank)
open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.IntegralTensorRepresentation
open AutomorphicCohomology.TensorRootPowerMap (tprod_map append_map append_mul)

theorem append_const {α : Type} {r : ℕ} (x : α) : Fin.append (fun _ : Fin r => x) (fun _ : Fin r => x) = fun _ => x := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp only [Fin.append_right, Fin.append_left]

section
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {p : ℕ} [Fact p.Prime] [Rank] (w : Pl E) {r : ℕ}
  (e : Fin r → (Fv E w →+* Ql p)) (a b : Fin r → ℕ)

open Classical in
def liftToIntegers (x : Ql p) : Ol p := if h : x ∈ Ol p then ⟨x, h⟩ else 0

theorem coe_liftToIntegers {x : Ql p} (h : x ∈ Ol p) : ((liftToIntegers x : Ol p) : Ql p) = x := by simp [liftToIntegers, h]

theorem liftToIntegers_coe (x : Ol p) : liftToIntegers (x : Ql p) = x := by simp [liftToIntegers]

def xo {n : ℕ} (φ : Fv E w →+* Ql p) (M : Matrix (Fin n) (Fin n) (Fv E w)) : Matrix (Fin n) (Fin n) (Ol p) :=
  fun i j => liftToIntegers (φ (M i j))

def integralTensorMatrix (g : GL (Fin (2 * Rank.r)) (Fv E w)) : Matrix (WeightedShifting.TensorPowerIndex r a b) (WeightedShifting.TensorPowerIndex r a b) (Ol p) :=
  WeightedShifting.tprod (Fin.append (fun i => xo w (e i) g.val) (fun i => (xo w (e i) (g⁻¹).val)ᵀ)) (Fin.append a b)

theorem int_of (φ : Fv E w →+* Ql p) (hφ : ∀ x, Valued.v x ≤ 1 ↔ ‖φ x‖ ≤ 1) (x : Fv E w) (hx : ‖x‖ ≤ 1) :
    φ x ∈ Ol p :=
  (AutomorphicCohomology.RamificationPadicEstimate.mem_padicIntegers_iff p _).2 ((hφ x).1 (Valued.toNormedField.norm_le_one_iff.1 hx))

theorem xo_map_algebraMap (φ : Fv E w →+* Ql p) (hφ : ∀ x, Valued.v x ≤ 1 ↔ ‖φ x‖ ≤ 1) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (Fv E w)) (hM : SymplecticTransfer.IsIntegralMatrix₃ w M) : (xo w φ M).map (algebraMap (Ol p) (Ql p)) = M.map φ := by
  ext i j
  exact coe_liftToIntegers (int_of w φ hφ _ (hM i j))

theorem integralTensorMatrix_map (he : ∀ i x, Valued.v x ≤ 1 ↔ ‖e i x‖ ≤ 1) (g : GL (Fin (2 * Rank.r)) (Fv E w))
    (hg : g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) : (integralTensorMatrix w e a b g).map (algebraMap (Ol p) (Ql p)) = WeightedShifting.tensorPowerRep w e a b g := by
  obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hg
  unfold integralTensorMatrix WeightedShifting.tensorPowerRep
  rw [tprod_map, append_map]
  congr 2 <;> funext i
  · exact xo_map_algebraMap w (e i) (he i) _ h1
  · rw [Matrix.transpose_map, xo_map_algebraMap w (e i) (he i) _ h2]

theorem tensorMatrix_mul (g h : GL (Fin (2 * Rank.r)) (Fv E w)) :
    WeightedShifting.tensorPowerRep w e a b (g * h) = WeightedShifting.tensorPowerRep w e a b g * WeightedShifting.tensorPowerRep w e a b h := by
  unfold WeightedShifting.tensorPowerRep
  rw [← (WeightedShifting.tensorProdMultiplicative_holds (Ql p) _ _ _ _ _).1, ← append_mul]
  congr 2 <;> funext i <;> simp [Matrix.map_mul, mul_inv_rev, Matrix.transpose_mul]

theorem tensorMatrix_one : WeightedShifting.tensorPowerRep w e a b 1 = 1 := by
  unfold WeightedShifting.tensorPowerRep
  simp only [inv_one, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one, append_const]
  exact (WeightedShifting.tensorProdMultiplicative_holds (Ql p) _ _ (fun _ => 1) (fun _ => 1) _).2

theorem inj_map {m : Type} [Fintype m] : Function.Injective (fun M : Matrix m m (Ol p) => M.map (algebraMap (Ol p) (Ql p))) :=
  Matrix.map_injective (fun x y h => Subtype.ext h)

theorem integralTensorMatrix_mul (he : ∀ i x, Valued.v x ≤ 1 ↔ ‖e i x‖ ≤ 1) (g h : GL (Fin (2 * Rank.r)) (Fv E w))
    (hg : g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (hh : h ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) :
    integralTensorMatrix w e a b (g * h) = integralTensorMatrix w e a b g * integralTensorMatrix w e a b h := by
  apply inj_map
  simp only
  rw [Matrix.map_mul, integralTensorMatrix_map w e a b he _ (mul_mem hg hh), integralTensorMatrix_map w e a b he _ hg, integralTensorMatrix_map w e a b he _ hh, tensorMatrix_mul]

theorem integralTensorMatrix_one (he : ∀ i x, Valued.v x ≤ 1 ↔ ‖e i x‖ ≤ 1) : integralTensorMatrix w e a b 1 = 1 := by
  apply inj_map
  simp only
  rw [integralTensorMatrix_map w e a b he _ (one_mem _), tensorMatrix_one, Matrix.map_one _ (map_zero _) (map_one _)]

end
end AutomorphicCohomology.IntegralTensorRepresentation
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphyLiftingStatement (Ql Ol)
open IwahoriModel (Rank)
open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.IntegralTensorCongruence
open AutomorphicCohomology.TensorRootPowerMap (tprod_map append_map)
open AutomorphicCohomology.IntegralTensorRepresentation (liftToIntegers liftToIntegers_coe xo integralTensorMatrix append_const)

section
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {p : ℕ} [Fact p.Prime] [Rank] (w : Pl E) {r : ℕ}
  (e : Fin r → (Fv E w →+* Ql p)) (a b : Fin r → ℕ)

theorem xo_map_quotient_eq_one (hw : (p : 𝓞 E) ∈ w.asIdeal) (φ : Fv E w →+* Ql p) (hφ : ∀ x, Valued.v x ≤ 1 ↔ ‖φ x‖ ≤ 1)
    (s m : ℕ) (hm : s * Module.finrank ℚ E ≤ m) {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fv E w))
    (hM : ∀ i j, ‖(M - 1) i j‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m) :
    (xo w φ M).map (Ideal.Quotient.mk (Ideal.span {(p : Ol p) ^ s})) = 1 := by
  rw [← Matrix.map_one (Ideal.Quotient.mk (Ideal.span {(p : Ol p) ^ s})) (map_zero _) (map_one _)]
  ext i j
  simp only [Matrix.map_apply]
  rw [Ideal.Quotient.eq]
  have key := AutomorphicCohomology.RamificationPadicEstimate.ext_le w p hw φ hφ s m hm _ (hM i j)
  obtain ⟨x, hx, hx'⟩ := AutomorphicCohomology.RamificationPadicEstimate.exists_integral_congr_of_norm_sub_le p (φ (M i j)) ((1 : Matrix (Fin n) (Fin n) (Ol p)) i j) s (by
    have h1 : (((1 : Matrix (Fin n) (Fin n) (Ol p)) i j : Ol p) : Ql p) = φ ((1 : Matrix (Fin n) (Fin n) (Fv E w)) i j) := by
      by_cases h : i = j
      · subst h; simp
      · simp [Matrix.one_apply_ne h]
    rw [h1, ← map_sub]
    exact key)
  have : xo w φ M i j = x := by
    show liftToIntegers (φ (M i j)) = x
    rw [← hx, liftToIntegers_coe]
  rw [this]
  exact hx'

theorem integralTensorMatrix_sub_one_eq_smul (hw : (p : 𝓞 E) ∈ w.asIdeal) (he : ∀ i x, Valued.v x ≤ 1 ↔ ‖e i x‖ ≤ 1) (s m : ℕ)
    (hm : s * Module.finrank ℚ E ≤ m) (g : GL (Fin (2 * Rank.r)) (Fv E w)) (hg : g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) :
    ∃ Z : Matrix (WeightedShifting.TensorPowerIndex r a b) (WeightedShifting.TensorPowerIndex r a b) (Ol p), integralTensorMatrix w e a b g - 1 = ((p ^ s : ℕ) : Ol p) • Z := by
  have hg' := (AutomorphicCohomology.PrincipalCongruenceOpen.mem_congruenceSubgroup_iff₃ _ _ g).1 hg
  have hi := (AutomorphicCohomology.PrincipalCongruenceOpen.mem_congruenceSubgroup_iff₃ _ _ g⁻¹).1 (inv_mem hg)
  have h1 : ∀ i, (xo w (e i) g.val).map (Ideal.Quotient.mk (Ideal.span {(p : Ol p) ^ s})) = 1 :=
    fun i => xo_map_quotient_eq_one w hw (e i) (he i) s m hm _ hg'.2
  have h2 : ∀ i, (xo w (e i) (g⁻¹).val).map (Ideal.Quotient.mk (Ideal.span {(p : Ol p) ^ s})) = 1 :=
    fun i => xo_map_quotient_eq_one w hw (e i) (he i) s m hm _ hi.2
  have hmap : (integralTensorMatrix w e a b g).map (Ideal.Quotient.mk (Ideal.span {(p : Ol p) ^ s})) =
      (1 : Matrix (WeightedShifting.TensorPowerIndex r a b) (WeightedShifting.TensorPowerIndex r a b) (Ol p)).map (Ideal.Quotient.mk (Ideal.span {(p : Ol p) ^ s})) := by
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    unfold integralTensorMatrix
    rw [tprod_map, append_map]
    simp only [Matrix.transpose_map, h1, h2, Matrix.transpose_one, append_const]
    exact (WeightedShifting.tensorProdMultiplicative_holds _ _ _ (fun _ => 1) (fun _ => 1) _).2
  have hE : ∀ I J, Ideal.Quotient.mk (Ideal.span {(p : Ol p) ^ s}) (integralTensorMatrix w e a b g I J) =
      Ideal.Quotient.mk (Ideal.span {(p : Ol p) ^ s}) ((1 : Matrix (WeightedShifting.TensorPowerIndex r a b) (WeightedShifting.TensorPowerIndex r a b) (Ol p)) I J) :=
    fun I J => congrArg (fun M : Matrix (WeightedShifting.TensorPowerIndex r a b) (WeightedShifting.TensorPowerIndex r a b) (Ol p ⧸ Ideal.span {(p : Ol p) ^ s}) => M I J) hmap
  have hz : ∀ I J, ∃ z : Ol p, z * (p : Ol p) ^ s = integralTensorMatrix w e a b g I J - (1 : Matrix (WeightedShifting.TensorPowerIndex r a b) (WeightedShifting.TensorPowerIndex r a b) (Ol p)) I J :=
    fun I J => Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (hE I J))
  choose Z hZ using hz
  refine ⟨Matrix.of Z, ?_⟩
  ext I J
  rw [Matrix.sub_apply, ← hZ, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Nat.cast_pow, mul_comm]

end
end AutomorphicCohomology.IntegralTensorCongruence
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphyLiftingStatement (Ql Ol)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq UUa rationalToAdelicUnitary₂ unitaryLocalComponent)
open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace IntegralLatticeRepresentation
open AutomorphicCohomology.IntegralTensorRepresentation (integralTensorMatrix integralTensorMatrix_map integralTensorMatrix_mul integralTensorMatrix_one)

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime] [Rank]

theorem mem_w {S : Finset (Pl E)} {J : AutomorphicCohomology.LocalLevelFamily E} {w : Pl E} (hwS : w ∈ S) (γ : AutomorphicCohomology.unitaryCongruenceSubgroup₂ S J) :
    unitaryLocalComponent w (rationalToAdelicUnitary₂ E γ.1) ∈ J w :=
  Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 γ.2 w) hwS

theorem mem_congruenceSubgroup_of_le {u : Pl E} {N m m' : ℕ} (hm : m ≤ m') {g : AutomorphicComparison.GLv (Fin N) u} (hg : g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u N m') :
    g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u N m := by
  rw [AutomorphicCohomology.PrincipalCongruenceOpen.mem_congruenceSubgroup_iff₃] at hg ⊢
  exact ⟨hg.1, fun i j => (hg.2 i j).trans
    (pow_le_pow_of_le_one (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ u).le) (inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ u).le) hm)⟩

def latticeRepCongruence (S : Finset (Pl E)) (J : AutomorphicCohomology.LocalLevelFamily E) (w : Pl E) {r δ : ℕ} (e : Fin r → (Fv E w →+* Ql p)) (a b : Fin r → ℕ)
    (eqU : WeightedShifting.TensorPowerIndex r a b ≃ Fin δ) (he : ∀ i x, Valued.v x ≤ 1 ↔ ‖e i x‖ ≤ 1)
    (hK : ∀ γ : AutomorphicCohomology.unitaryCongruenceSubgroup₂ S J, unitaryLocalComponent w (rationalToAdelicUnitary₂ E γ.1) ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) :
    AutomorphicCohomology.unitaryCongruenceSubgroup₂ S J →* Matrix (Fin δ) (Fin δ) (Ol p) where
  toFun γ := Matrix.reindexAlgEquiv (Ol p) (Ol p) eqU (integralTensorMatrix w e a b (unitaryLocalComponent w (rationalToAdelicUnitary₂ E γ.1)))
  map_one' := by
    simp only [OneMemClass.coe_one, map_one]
    rw [integralTensorMatrix_one w e a b he, map_one]
  map_mul' x y := by
    simp only [Subgroup.coe_mul, map_mul]
    rw [integralTensorMatrix_mul w e a b he _ _ (hK x) (hK y), map_mul]

end IntegralLatticeRepresentation

theorem tensEx_holds : WeightedShifting.TensEx := by
  intro _ E _ _ p _ ι S J k r δ w τ a b eqU lam' hwp hwS hJ hEnum hlam
  have hex : ∀ i, ∃ e : Fv E w →+* Ql p, Continuous e ∧ (∀ x, e (algebraMap E (Fv E w) x) = ι.symm (τ i x)) ∧
      ∀ x, Valued.v x ≤ 1 ↔ ‖e x‖ ≤ 1 :=
    fun i => AutomorphicCohomology.ValuationExtensionNorm.ex_ext p w (ι.symm.toRingHom.comp (τ i)) ((hEnum.2 (τ i)).2 ⟨i, rfl⟩)
  choose e he1 he2 he3 using hex
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hK : ∀ γ : AutomorphicCohomology.unitaryCongruenceSubgroup₂ S J, unitaryLocalComponent w (rationalToAdelicUnitary₂ E γ.1) ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) :=
    fun γ => hJ (IntegralLatticeRepresentation.mem_w hwS γ)
  refine ⟨e, IntegralLatticeRepresentation.latticeRepCongruence S J w e a b eqU he3 hK, AutomorphicCohomology.CharacterTwistedRepresentation.tensorCoefficientRep (p ^ k) δ (IntegralLatticeRepresentation.latticeRepCongruence S J w e a b eqU he3 hK) lam',
    fun i => ⟨he1 i, he2 i⟩, fun γ => ?_, AutomorphicCohomology.CharacterTwistedRepresentation.isTensorCoefficientRep_tensorCoefficientRep δ p k _ lam', fun s => ?_⟩
  · show (Matrix.reindexAlgEquiv (Ol p) (Ol p) eqU (AutomorphicCohomology.IntegralTensorRepresentation.integralTensorMatrix w e a b (unitaryLocalComponent w (rationalToAdelicUnitary₂ E γ.1)))).map _ = _
    rw [Matrix.reindexAlgEquiv_apply, ← AutomorphicCohomology.IntegralTensorRepresentation.integralTensorMatrix_map w e a b he3 _ (hK γ)]
    rfl
  · obtain ⟨m0, hm0⟩ := hlam
    refine ⟨max m0 (s * Module.finrank ℚ E), fun γ hγ v => ?_⟩
    have hl : lam' γ = 1 := hm0 γ (fun u hu => IntegralLatticeRepresentation.mem_congruenceSubgroup_of_le (le_max_left _ _) (hγ u hu))
    obtain ⟨Z, hZ⟩ := AutomorphicCohomology.IntegralTensorCongruence.integralTensorMatrix_sub_one_eq_smul w e a b hwp he3 s _ (le_max_right _ _) _ (hγ w hwp)
    refine ⟨_, AutomorphicCohomology.CharacterTwistedRepresentation.tensorCoefficientRep_sub_self (p ^ k) δ _ lam' γ (p ^ s) (Matrix.reindexAlgEquiv (Ol p) (Ol p) eqU Z) hl ?_ v⟩
    show Matrix.reindexAlgEquiv (Ol p) (Ol p) eqU (AutomorphicCohomology.IntegralTensorRepresentation.integralTensorMatrix w e a b (unitaryLocalComponent w (rationalToAdelicUnitary₂ E γ.1))) - 1 = _
    rw [← map_one (Matrix.reindexAlgEquiv (Ol p) (Ol p) eqU), ← map_sub, hZ, map_smul]

end AutomorphicCohomology

end
end
section
open NumberField Matrix
open AutomorphyLiftingStatement (Ol Ql)
open ArithmeticGroupCohomology (IsLatticeSubgroup)
open CharactersWithLocalConditions (Fld)
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace SkewHermitianStatements
section defs
variable (F : Fld) [NumberField F] [IsCMField F] (n : ℕ)
theorem star_qsmul (q : ℚ) (x : F) : star (q • x) = q • star x := by
  rw [Rat.smul_def, Rat.smul_def, star_mul', star_ratCast]
def Sk : Submodule ℚ (Matrix (Fin n) (Fin n) F) where
  carrier := {B | Bᴴ = -B}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at *
    rw [conjTranspose_add, ha, hb, neg_add]
  zero_mem' := by simp
  smul_mem' q B hB := by
    simp only [Set.mem_setOf_eq] at *
    ext i j
    have := congrFun (congrFun hB i) j
    simp only [conjTranspose_apply, Matrix.neg_apply, Matrix.smul_apply] at *
    rw [star_qsmul, this, smul_neg]
variable {F n}
theorem conj_mem (X : Matrix (Fin n) (Fin n) F) (B : Sk F n) : X * B.1 * Xᴴ ∈ Sk F n := by
  have h : (B.1)ᴴ = -B.1 := B.2
  show (X * B.1 * Xᴴ)ᴴ = -(X * B.1 * Xᴴ)
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h]
  simp [Matrix.mul_assoc]
def conjSk (X : Matrix (Fin n) (Fin n) F) : Sk F n →ₗ[ℚ] Sk F n where
  toFun B := ⟨X * B.1 * Xᴴ, conj_mem X B⟩
  map_add' a b := by ext1; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' q a := by
    ext1
    simp only [SetLike.val_smul, RingHom.id_apply]
    rw [Matrix.mul_smul, Matrix.smul_mul]
end defs
def SkDim : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (n : ℕ),
  Module.finrank ℚ (Sk F n) = n ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F)
def SkDet : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (n : ℕ) (X : GL (Fin n) F),
  LinearMap.det (conjSk X.val) = Algebra.norm ℚ X.val.det ^ n
def AbsLat : Prop := ∀ (Γ V : Type) [Group Γ] [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (p k R : ℕ) [Fact p.Prime]
  (K N₀ : Subgroup Γ) (v : Γ → V) (y : Γ → Fin R → ZMod (p ^ k)) (c : Γ → Γ) (L : V →ₗ[ℚ] V)
  (A : Matrix (Fin R) (Fin R) (ZMod (p ^ k))), 0 < k → Module.finrank ℚ V = R → N₀ ≤ K →
  (∀ a ∈ K, ∀ b ∈ K, v (a * b) = v a + v b ∧ y (a * b) = y a + y b) → (∀ a ∈ K, v a = 0 → a = 1) →
  IsLatticeSubgroup (ZMod (p ^ k)) N₀ y → (∀ a ∈ K, ∃ e : ℕ, e.Coprime p ∧ a ^ e ∈ N₀) →
  (∀ a ∈ K, c a ∈ K ∧ v (c a) = L (v a) ∧ y (c a) = A *ᵥ y a) →
  ∃ o : Ol p, ((LinearMap.det L : ℚ) : Ql p) - (A.det.val : Ql p) = (p : Ql p) ^ k * o
end SkewHermitianStatements
end AutomorphicCohomology
end
end
section
open NumberField Matrix
open AutomorphyLiftingStatement (Ol Ql)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq siegel)
open ArithmeticGroupCohomology (GLq)
open WeightedShifting (nDet)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace SkewHermitianKernelForm
section blk
variable {A : Type} [CommRing A] [StarRing A] {n : ℕ}
theorem ker_form (B D : Matrix (Fin n) (Fin n) A)
    (h : fromBlocks 1 B 0 D * fromBlocks 0 1 1 0 * (fromBlocks 1 B 0 D)ᴴ = (fromBlocks 0 1 1 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) A)) :
    D = 1 ∧ Bᴴ = -B := by
  simp only [fromBlocks_conjTranspose, fromBlocks_multiply] at h
  simp at h
  exact ⟨h.2, eq_neg_of_add_eq_zero_right h.1⟩
theorem conj_form (X Y Z B : Matrix (Fin n) (Fin n) A)
    (h : fromBlocks X Y 0 Z * fromBlocks 0 1 1 0 * (fromBlocks X Y 0 Z)ᴴ = (fromBlocks 0 1 1 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) A)) :
    toBlocks₁₂ (fromBlocks X Y 0 Z * fromBlocks 1 B 0 1 * (fromBlocks 0 1 1 0 * (fromBlocks X Y 0 Z)ᴴ * fromBlocks 0 1 1 0)) =
      X * B * Xᴴ := by
  simp only [fromBlocks_conjTranspose, fromBlocks_multiply] at h ⊢
  simp at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  rw [Matrix.add_mul, show X * Yᴴ + (X * B * Xᴴ + Y * Xᴴ) = X * B * Xᴴ + (Y * Xᴴ + X * Yᴴ) by abel, h1, add_zero]
end blk
section grp
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
def bB (g : UUq F) : Matrix (Fin Rank.r) (Fin Rank.r) F := toBlocks₁₂ (UnitaryLift.mat g)
theorem mat_inv (g : UUq F) : UnitaryLift.mat g⁻¹ = UnitaryLift.EvenFormMatrix Rank.r F * (UnitaryLift.mat g)ᴴ * UnitaryLift.EvenFormMatrix Rank.r F := by
  have h : UnitaryLift.mat g * UnitaryLift.EvenFormMatrix Rank.r F * (UnitaryLift.mat g)ᴴ = UnitaryLift.EvenFormMatrix Rank.r F := g.2
  refine (Units.inv_eq_of_mul_eq_one_right ?_)
  show UnitaryLift.mat g * _ = 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, UnitaryLift.evenFormMatrix_mul_self]
theorem mat_mul (a b : UUq F) : UnitaryLift.mat (a * b) = UnitaryLift.mat a * UnitaryLift.mat b := rfl
variable {ΓP : Subgroup (UUq F)} {hP : ΓP ≤ siegel F} {ΓM : Subgroup (GLq F Rank.r)} {π : ΓP →* ΓM}
  {prq : siegel F →* GLq F Rank.r}
theorem ker_mat (hpr : WeightedShifting.IsSiegelProjection prq) (hπ : ∀ γ, (π γ).1 = prq ⟨γ.1, hP γ.2⟩) (a : ΓP) (ha : π a = 1) :
    UnitaryLift.mat a.1 = fromBlocks 1 (bB a.1) 0 1 ∧ (bB a.1)ᴴ = -bB a.1 := by
  have hs : toBlocks₂₁ (UnitaryLift.mat a.1) = 0 := hP a.2
  have h11 : toBlocks₁₁ (UnitaryLift.mat a.1) = 1 := by
    ext i j
    have := hpr ⟨a.1, hP a.2⟩ i j
    rw [← hπ a, ha] at this
    rw [toBlocks₁₁, of_apply, ← this]
    rfl
  have hu : UnitaryLift.mat a.1 * UnitaryLift.EvenFormMatrix Rank.r F * (UnitaryLift.mat a.1)ᴴ = UnitaryLift.EvenFormMatrix Rank.r F := a.1.2
  have e := (fromBlocks_toBlocks (UnitaryLift.mat a.1)).symm
  rw [hs, h11] at e
  rw [e] at hu
  obtain ⟨h1, h2⟩ := ker_form _ _ hu
  rw [h1] at e
  exact ⟨e, h2⟩
theorem conj_B (hpr : WeightedShifting.IsSiegelProjection prq) (hπ : ∀ γ, (π γ).1 = prq ⟨γ.1, hP γ.2⟩) (γ n : ΓP) (hn : π n = 1) :
    bB (γ.1 * n.1 * γ.1⁻¹) = (π γ).1.val * bB n.1 * ((π γ).1.val)ᴴ := by
  have hs : toBlocks₂₁ (UnitaryLift.mat γ.1) = 0 := hP γ.2
  have hX : toBlocks₁₁ (UnitaryLift.mat γ.1) = (π γ).1.val := by
    ext i j
    rw [hπ γ, hpr]
    rfl
  have hu : UnitaryLift.mat γ.1 * UnitaryLift.EvenFormMatrix Rank.r F * (UnitaryLift.mat γ.1)ᴴ = UnitaryLift.EvenFormMatrix Rank.r F := γ.1.2
  have hn' := (ker_mat hpr hπ n hn).1
  have e : UnitaryLift.mat (γ.1 * n.1 * γ.1⁻¹) =
      UnitaryLift.mat γ.1 * UnitaryLift.mat n.1 * (UnitaryLift.EvenFormMatrix Rank.r F * (UnitaryLift.mat γ.1)ᴴ * UnitaryLift.EvenFormMatrix Rank.r F) := by
    rw [← mat_inv]; rfl
  have e2 := (fromBlocks_toBlocks (UnitaryLift.mat γ.1)).symm
  rw [hs, hX] at e2
  unfold bB
  rw [e, hn', e2]
  rw [e2] at hu
  unfold UnitaryLift.EvenFormMatrix at hu ⊢
  exact conj_form _ _ _ _ hu
theorem upperRightBlock_mul_of_mem_ker (hpr : WeightedShifting.IsSiegelProjection prq) (hπ : ∀ γ, (π γ).1 = prq ⟨γ.1, hP γ.2⟩) (a b : ΓP) (ha : π a = 1) (hb : π b = 1) :
    bB (a.1 * b.1) = bB a.1 + bB b.1 := by
  have ea := (ker_mat hpr hπ a ha).1
  have eb := (ker_mat hpr hπ b hb).1
  show toBlocks₁₂ (UnitaryLift.mat (a.1 * b.1)) = bB a.1 + bB b.1
  rw [mat_mul, ea, eb]
  simp [fromBlocks_multiply]
  exact add_comm _ _
end grp
theorem detA_of (h1 : SkewHermitianStatements.SkDim) (h2 : SkewHermitianStatements.SkDet) (h3 : SkewHermitianStatements.AbsLat) : WeightedShifting.UnipotentRadicalActionDeterminant := by
  intro inst F hF hCM p hp k R ΓP hP ΓM π prq y A hk hpr hπ hR hy hlat γ
  let v : ΓP → SkewHermitianStatements.Sk F Rank.r := fun g => if h : (bB g.1)ᴴ = -bB g.1 then ⟨bB g.1, h⟩ else 0
  have hv : ∀ a : ΓP, π a = 1 → (v a).1 = bB a.1 := fun a ha => by
    simp only [v, dif_pos (ker_mat (hP := hP) hpr hπ a ha).2]
  have hy1 : y 1 = 0 := by simpa using hy 1 1
  have hyinv : ∀ g, y g + (A (π g)) *ᵥ y g⁻¹ = 0 := fun g => by
    have := hy g g⁻¹
    rw [mul_inv_cancel, hy1] at this
    exact this.symm
  obtain ⟨hcomm, -, N₀, hN₀, hL, hcop⟩ := hlat
  have hadd : ∀ a ∈ π.ker, ∀ b ∈ π.ker, v (a * b) = v a + v b ∧ y (a * b) = y a + y b := by
    intro a ha' b hb'
    have ha := MonoidHom.mem_ker.1 ha'
    have hb := MonoidHom.mem_ker.1 hb'
    refine ⟨Subtype.ext ?_, (hcomm a ha' b hb').2⟩
    rw [Submodule.coe_add, hv _ (by simp [ha, hb]), hv a ha, hv b hb]
    exact upperRightBlock_mul_of_mem_ker (hP := hP) hpr hπ a b ha hb
  have hinj : ∀ a ∈ π.ker, v a = 0 → a = 1 := by
    intro a ha' hva
    have ha := MonoidHom.mem_ker.1 ha'
    have e := hv a ha
    rw [hva] at e
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    show UnitaryLift.mat a.1 = 1
    rw [(ker_mat (hP := hP) hpr hπ a ha).1, ← e]
    simp
  have hconj : ∀ a ∈ π.ker, γ * a * γ⁻¹ ∈ π.ker ∧ v (γ * a * γ⁻¹) = SkewHermitianStatements.conjSk (π γ).1.val (v a) ∧
      y (γ * a * γ⁻¹) = A (π γ) *ᵥ y a := by
    intro a ha'
    have ha := MonoidHom.mem_ker.1 ha'
    have hc : π (γ * a * γ⁻¹) = 1 := by simp [ha]
    refine ⟨MonoidHom.mem_ker.2 hc, Subtype.ext ?_, ?_⟩
    · show (v _).1 = (π γ).1.val * (v a).1 * ((π γ).1.val)ᴴ
      rw [hv _ hc, hv a ha]
      exact conj_B (hP := hP) hpr hπ γ a ha
    · rw [mul_assoc, hy, hy, ha, map_one, one_mulVec, mulVec_add, add_left_comm, hyinv, add_zero]
  obtain ⟨o, ho⟩ := h3 ΓP (SkewHermitianStatements.Sk F Rank.r) p k R π.ker N₀ v y (fun n => γ * n * γ⁻¹)
    (SkewHermitianStatements.conjSk (π γ).1.val) (A (π γ)) hk (by rw [h1, hR]) hN₀ hadd hinj hL hcop hconj
  refine ⟨o, ?_⟩
  rw [h2, Rat.cast_pow] at ho
  exact ho
end SkewHermitianKernelForm
end AutomorphicCohomology
end
end
section
open Matrix
open AutomorphyLiftingStatement (Ol Ql)
open ArithmeticGroupCohomology (IsLatticeSubgroup)
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LatticeAbsoluteDeterminant
theorem inv_mem {p : ℕ} [Fact p.Prime] (P : ℕ) (hP : P.Coprime p) : ((P : Ql p))⁻¹ ∈ Ol p := by
  have h1 : ‖((P : ℕ) : Ql p)‖ = 1 := by
    have : ((P : ℕ) : Ql p) = algebraMap ℚ_[p] (Ql p) ((P : ℕ) : ℚ_[p]) := (map_natCast _ _).symm
    rw [this]
    refine (PadicAlgCl.norm_extends p _).trans ?_
    exact Padic.norm_natCast_eq_one_iff.2 hP.symm
  have h2 : ‖(((P : ℕ) : Ql p))⁻¹‖ = 1 := by
    rw [norm_inv, h1, inv_one]
  have h3 : (Valued.v : Valuation (Ql p) NNReal) (((P : ℕ) : Ql p))⁻¹ = 1 := by
    rw [PadicAlgCl.valuation_def]
    exact NNReal.coe_injective (by simpa using h2)
  exact (Valuation.mem_valuationSubring_iff _ _).2 (le_of_eq h3)
theorem col_scale {Rg X : Type} [CommRing Rg] [AddCommGroup X] [Module Rg X] {R : ℕ} (b : Module.Basis (Fin R) Rg X)
    (f : X →ₗ[Rg] X) (E : Fin R → ℕ) (M : Fin R → Fin R → ℤ) (h : ∀ i, E i • f (b i) = ∑ j, M i j • b j) :
    LinearMap.det f * ∏ i, (E i : Rg) = (((Matrix.of fun j i => M i j).det : ℤ) : Rg) := by
  have hm : ∀ i j, (E i : Rg) * LinearMap.toMatrix b b f j i = M i j := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    have := congrArg (fun x => b.repr x j) (h i)
    simpa [map_sum, Finsupp.single_apply, nsmul_eq_mul, zsmul_eq_mul] using this
  rw [← LinearMap.det_toMatrix b, ← det_diagonal, ← det_mul]
  have e : LinearMap.toMatrix b b f * diagonal (fun i => (E i : Rg)) = (Matrix.of fun j i => M i j).map (Int.castRingHom Rg) := by
    ext j i
    simp [mul_diagonal, mul_comm, hm]
  rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rfl
section grp
variable {Γ W : Type} [Group Γ] [AddCommGroup W] {K N₀ : Subgroup Γ} {R : ℕ}
theorem f_one (f : Γ → W) (hf : ∀ a ∈ K, ∀ b ∈ K, f (a * b) = f a + f b) : f 1 = 0 := by
  have := hf 1 K.one_mem 1 K.one_mem
  rw [mul_one] at this
  simpa using this
theorem f_pow (f : Γ → W) (hf : ∀ a ∈ K, ∀ b ∈ K, f (a * b) = f a + f b) (a : Γ) (ha : a ∈ K) (n : ℕ) :
    f (a ^ n) = n • f a := by
  induction n with
  | zero => simp [f_one f hf]
  | succ n ih => rw [pow_succ, hf _ (K.pow_mem ha n) _ ha, ih, succ_nsmul]
theorem f_sum (f : Γ → W) (hf : ∀ a ∈ K, ∀ b ∈ K, f (a * b) = f a + f b) (hN : N₀ ≤ K)
    (e : Multiplicative (Fin R → ℤ) ≃* N₀) (m : Fin R → ℤ) :
    f (e (Multiplicative.ofAdd m)) = ∑ i, m i • f (e (Multiplicative.ofAdd (Pi.single i 1))) := by
  let φ : (Fin R → ℤ) →+ W :=
    { toFun := fun m => f (e (Multiplicative.ofAdd m))
      map_zero' := by simp [f_one f hf]
      map_add' := fun a b => by
        simp only [ofAdd_add, map_mul, Subgroup.coe_mul]
        exact hf _ (hN (e _).2) _ (hN (e _).2) }
  show φ m = ∑ i, m i • φ (Pi.single i 1)
  conv_lhs => rw [← Finset.univ_sum_single m]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_zsmul]
  congr 1
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]
end grp
theorem absLat : SkewHermitianStatements.AbsLat := by
  intro Γ V _ _ _ _ p k R _ K N₀ v y c L A hk hdim hN₀K hadd hinj hLatt hcop hc
  obtain ⟨r', e, Bs, hBs⟩ := hLatt
  have : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt⟩
  have hr : r' = R := by
    have := Module.finrank_eq_card_basis Bs
    rw [Module.finrank_fin_fun, Fintype.card_fin] at this
    exact this.symm
  subst hr
  have hv : ∀ a ∈ K, ∀ b ∈ K, v (a * b) = v a + v b := fun a ha b hb => (hadd a ha b hb).1
  have hy : ∀ a ∈ K, ∀ b ∈ K, y (a * b) = y a + y b := fun a ha b hb => (hadd a ha b hb).2
  let kk : Fin r' → Γ := fun i => e (Multiplicative.ofAdd (Pi.single i 1))
  have hkk : ∀ i, kk i ∈ K := fun i => hN₀K (e _).2
  let w : Fin r' → V := fun i => v (kk i)
  have hliZ : LinearIndependent ℤ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : v (e (Multiplicative.ofAdd g)) = 0 := by rw [f_sum v hv hN₀K]; exact hg
    have h1 := hinj _ (hN₀K (e _).2) h0
    have h2 : e (Multiplicative.ofAdd g) = 1 := Subtype.ext h1
    rw [MulEquiv.map_eq_one_iff] at h2
    have h3 : g = 0 := h2
    rw [h3]; rfl
  have hliQ : LinearIndependent ℚ w := (LinearIndependent.iff_fractionRing ℤ ℚ).1 hliZ
  let bV := basisOfLinearIndependentOfCardEqFinrank' w hliQ (by rw [Fintype.card_fin, hdim])
  have hbV : ∀ i, bV i = w i := fun i => by simp [bV, basisOfLinearIndependentOfCardEqFinrank']
  have hex : ∀ i, ∃ E : ℕ, E.Coprime p ∧ ∃ m : Fin r' → ℤ, (e (Multiplicative.ofAdd m) : Γ) = c (kk i) ^ E := by
    intro i
    obtain ⟨E, hE, hmem⟩ := hcop _ (hc _ (hkk i)).1
    exact ⟨E, hE, (e.symm ⟨_, hmem⟩).toAdd, by simp⟩
  choose E hE M hM using hex
  have hL : ∀ i, E i • L (bV i) = ∑ j, M i j • bV j := by
    intro i
    simp only [hbV, w]
    rw [← (hc _ (hkk i)).2.1, ← f_pow v hv _ (hc _ (hkk i)).1, ← hM, f_sum v hv hN₀K]
  have hA : ∀ i, E i • Matrix.toLin' A (Bs i) = ∑ j, M i j • Bs j := by
    intro i
    simp only [hBs, Matrix.toLin'_apply]
    rw [← (hc _ (hkk i)).2.2, ← f_pow y hy _ (hc _ (hkk i)).1, ← hM, f_sum y hy hN₀K]
  have cQ := col_scale bV L E M hL
  have cZ := col_scale Bs (Matrix.toLin' A) E M hA
  rw [LinearMap.det_toLin'] at cZ
  set d := (Matrix.of fun j i => M i j).det with hd
  set P := ∏ i, E i with hPdef
  have hPc : P.Coprime p := Nat.Coprime.prod_left fun i _ => hE i
  have hP0 : P ≠ 0 := by
    intro h
    rw [h, Nat.coprime_zero_left] at hPc
    exact (Fact.out : p.Prime).one_lt.ne' hPc
  have cQ' : LinearMap.det L * (P : ℚ) = d := by rw [hPdef, Nat.cast_prod]; exact cQ
  have cZ' : (((A.det.val * P : ℕ) : ℤ) : ZMod (p ^ k)) = ((d : ℤ) : ZMod (p ^ k)) := by
    rw [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, hPdef, Nat.cast_prod]
    exact cZ
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 cZ'
  refine ⟨⟨(t : Ql p) * ((P : ℕ) : Ql p)⁻¹, mul_mem (intCast_mem _ t) (inv_mem P hPc)⟩, ?_⟩
  have hQl : ((LinearMap.det L : ℚ) : Ql p) * (P : Ql p) = (d : Ql p) := by
    have := congrArg (Rat.cast : ℚ → Ql p) cQ'
    push_cast at this
    exact this
  have key : (d : Ql p) - (A.det.val : Ql p) * (P : Ql p) = (p : Ql p) ^ k * t := by
    have := congrArg (Int.cast : ℤ → Ql p) ht
    push_cast at this
    exact this
  have hP0' : (P : Ql p) ≠ 0 := Nat.cast_ne_zero.2 hP0
  show _ = _ * ((t : Ql p) * (P : Ql p)⁻¹)
  rw [← mul_assoc, ← key, sub_mul, mul_assoc (A.det.val : Ql p), mul_inv_cancel₀ hP0', mul_one, ← hQl, mul_assoc,
    mul_inv_cancel₀ hP0', mul_one]
end LatticeAbsoluteDeterminant
end AutomorphicCohomology
end
end
section
open NumberField Matrix
open CharactersWithLocalConditions (Fld)
noncomputable section
namespace AutomorphicCohomology
namespace ImaginaryElementMultiplication
open AutomorphicCohomology.SkewHermitianStatements
variable {F : Fld} [NumberField F] [IsCMField F] {n : ℕ}

theorem exists_imag : ∃ θ : F, θ ≠ 0 ∧ star θ = -θ := by
  have hne : ∃ x : F, star x ≠ x := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact IsCMField.complexConj_ne_one F (AlgEquiv.ext fun x => h x)
  obtain ⟨x, hx⟩ := hne
  refine ⟨x - star x, ?_, ?_⟩
  · intro h
    exact hx (sub_eq_zero.mp h).symm
  · rw [star_sub, star_star, neg_sub]

theorem conjTranspose_rat_smul₂ (q : ℚ) (B : Matrix (Fin n) (Fin n) F) : (q • B)ᴴ = q • Bᴴ := by
  ext i j : 1
  simp only [conjTranspose_apply, Matrix.smul_apply]
  exact SkewHermitianStatements.star_qsmul F q (B j i)

def skewPart : Matrix (Fin n) (Fin n) F →ₗ[ℚ] Matrix (Fin n) (Fin n) F where
  toFun B := B - Bᴴ
  map_add' a b := by rw [conjTranspose_add]; abel
  map_smul' q a := by
    simp only [RingHom.id_apply]
    rw [conjTranspose_rat_smul₂, smul_sub]

theorem range_skewPart : LinearMap.range (skewPart (F := F) (n := n)) = Sk F n := by
  apply le_antisymm
  · rintro _ ⟨B, rfl⟩
    show (B - Bᴴ)ᴴ = -(B - Bᴴ)
    rw [conjTranspose_sub, conjTranspose_conjTranspose, neg_sub]
  · intro B hB
    have h : Bᴴ = -B := hB
    refine ⟨(1 / 2 : ℚ) • B, ?_⟩
    show (1 / 2 : ℚ) • B - ((1 / 2 : ℚ) • B)ᴴ = B
    rw [conjTranspose_rat_smul₂, h, smul_neg, sub_neg_eq_add, ← add_smul]
    norm_num

theorem mem_ker_iff (B : Matrix (Fin n) (Fin n) F) :
    B ∈ LinearMap.ker (skewPart (F := F) (n := n)) ↔ Bᴴ = B := by
  rw [LinearMap.mem_ker]
  show B - Bᴴ = 0 ↔ _
  rw [sub_eq_zero, eq_comm]

def mulBy (θ : F) : Matrix (Fin n) (Fin n) F →ₗ[ℚ] Matrix (Fin n) (Fin n) F where
  toFun B := θ • B
  map_add' a b := smul_add θ a b
  map_smul' q a := by
    simp only [RingHom.id_apply]
    exact smul_comm θ q a

theorem mulBy_inj {θ : F} (hθ : θ ≠ 0) : Function.Injective (mulBy (n := n) θ) := by
  intro a b h
  have h' : θ • a = θ • b := h
  ext i j : 1
  have := congrFun (congrFun h' i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hθ this

theorem conjTranspose_mulBy_of_star_eq_neg {θ : F} (hθ : star θ = -θ) (B : Matrix (Fin n) (Fin n) F) :
    (mulBy θ B)ᴴ = -(mulBy θ Bᴴ) := by
  ext i j : 1
  show star (θ * B j i) = -(θ * star (B j i))
  rw [star_mul', hθ]
  ring

end ImaginaryElementMultiplication
end AutomorphicCohomology
end
end
