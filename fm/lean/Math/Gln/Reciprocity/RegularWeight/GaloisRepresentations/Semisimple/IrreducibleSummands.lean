import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.BrauerNesbitt
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.Decompositions
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.BrauerNesbitt
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.CliffordLatticesPolarisations
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurSmallPrimes.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Descent
section
open scoped Matrix Classical
open DworkFamily.St
noncomputable section
namespace RegularReciprocity
open St
namespace DirectSumDecomposition₂
variable {p n : ℕ} [Fact p.Prime]

def DcD (E H : Type) [Field E] [Group H] (n : ℕ) (ρ : H →* Matrix (Fin n) (Fin n) E) (ι : Type) [Fintype ι] : Prop :=
  ∃ (m : ι → ℕ) (σ : ∀ i, H →* Matrix (Fin (m i)) (Fin (m i)) E)
  (R : ∀ i, Matrix (Fin (m i)) (Fin n) E) (I : ∀ i, Matrix (Fin n) (Fin (m i)) E),
  (∀ i, 0 < m i ∧ ∀ V : Submodule E (Fin (m i) → E), (∀ g, ∀ v ∈ V, σ i g *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) ∧
  (∀ i g, ρ g * I i = I i * σ i g) ∧ (∀ i, R i * I i = 1) ∧ (∀ i j, i ≠ j → R i * I j = 0) ∧
  ∑ i, I i * R i = 1
def DcP : Prop := ∀ (E H : Type) [Field E] [Group H] (n : ℕ) (ρ : H →* Matrix (Fin n) (Fin n) E),
  (∀ U : Submodule E (Fin n → E), (∀ g, ∀ v ∈ U, ρ g *ᵥ v ∈ U) → ∃ W, (∀ g, ∀ v ∈ W, ρ g *ᵥ v ∈ W) ∧ IsCompl U W) →
  ∃ (ι : Type) (_ : Fintype ι), DcD E H n ρ ι

lemma decomposition_fin_card {E H : Type} [Field E] [Group H] {ρ : H →* Matrix (Fin n) (Fin n) E} {ι : Type} [Fintype ι]
    (h : DcD E H n ρ ι) : DcD E H n ρ (Fin (Fintype.card ι)) := by
  obtain ⟨m, σ, R, I, c1, c2, c3, c4, c5⟩ := h
  let q := (Fintype.equivFin ι).symm
  refine ⟨fun j => m (q j), fun j => σ (q j), fun j => R (q j), fun j => I (q j), fun j => c1 _, fun j => c2 _,
    fun j => c3 _, fun i j hij => c4 _ _ (q.injective.ne hij), ?_⟩
  rw [← c5]
  exact Equiv.sum_comp q (fun i => I i * R i)

lemma rc {E H : Type} [Field E] [Group H] {ρ : H →* Matrix (Fin n) (Fin n) E} {ι : Type} [Fintype ι]
    {m : ι → ℕ} {σ : ∀ i, H →* Matrix (Fin (m i)) (Fin (m i)) E}
    {R : ∀ i, Matrix (Fin (m i)) (Fin n) E} {I : ∀ i, Matrix (Fin n) (Fin (m i)) E}
    (c2 : ∀ i g, ρ g * I i = I i * σ i g) (c3 : ∀ i, R i * I i = 1) (c4 : ∀ i j, i ≠ j → R i * I j = 0)
    (c5 : ∑ i, I i * R i = 1) (j : ι) (g : H) : R j * ρ g = σ j g * R j := by
  rw [← Matrix.mul_one (R j * ρ g), ← c5, Matrix.mul_sum, Finset.sum_eq_single j]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc (R j), c2, ← Matrix.mul_assoc, c3, Matrix.one_mul]
  · intro k _ hk
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (R j), c2, ← Matrix.mul_assoc, c4 _ _ hk.symm]; simp
  · simp

def sg {k : Fld} {m : ℕ} (s : ↥(Gal k) →* Matrix (Fin m) (Fin m) (Ql p)) : Rep p m :=
  fun g => if h : g ∈ Gal k then s.toHomUnits ⟨g, h⟩ else 1

lemma repOfMatrixHom_val {k : Fld} {m : ℕ} (s : ↥(Gal k) →* Matrix (Fin m) (Fin m) (Ql p)) {g : AbsGaloisRat} (h : g ∈ Gal k) :
    (sg s g).val = s ⟨g, h⟩ := by simp [sg, h]

theorem bn4 (D : DcP) (k : Fld) (ρ : Rep p n) (hρ : IsRep k ρ) (h : IsSemisimpleOver k ρ) :
    ∃ (r : ℕ) (d : Fin r → ℕ) (σ : ∀ i, Rep p (d i)), IsSum (Gal k) ρ σ ∧ ∀ i, 0 < d i ∧ IsRep k (σ i) ∧ Irr k (σ i) := by
  obtain ⟨ι, _, hD⟩ := D (Ql p) (↥(Gal k)) n (mh hρ) ((semisimple_iff₂ hρ).1 h)
  obtain ⟨m, σ, R, I, c1, c2, c3, c4, c5⟩ := decomposition_fin_card hD
  have rc' := rc c2 c3 c4 c5
  have form : ∀ j g (hg : g ∈ Gal k), σ j ⟨g, hg⟩ = R j * (ρ g).val * I j := fun j g hg => by
    have := rc' j ⟨g, hg⟩
    simp only [repMatrixHom_apply] at this
    rw [this, Matrix.mul_assoc, c3, Matrix.mul_one]
  refine ⟨_, m, fun j => sg (σ j), ?_, fun j => ⟨(c1 j).1, ⟨fun a ha b hb => ?_, ?_⟩, fun V hV => ?_⟩⟩
  · let e : (Fin n → Ql p) ≃ₗ[Ql p] ∀ j, Fin (m j) → Ql p :=
      { toFun := fun v j => R j *ᵥ v
        map_add' := fun v w => by funext j; simp [Matrix.mulVec_add]
        map_smul' := fun c v => by funext j; simp [Matrix.mulVec_smul]
        invFun := fun w => ∑ j, I j *ᵥ w j
        left_inv := fun v => by
          simp only [Matrix.mulVec_mulVec]
          have hs := map_sum (Matrix.mulVec.addMonoidHomLeft v) (fun x => I x * R x) Finset.univ
          simp only [Matrix.mulVec.addMonoidHomLeft, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hs
          rw [← hs, c5, Matrix.one_mulVec]
        right_inv := fun w => by
          funext j
          simp only [Matrix.mulVec_sum, Matrix.mulVec_mulVec]
          rw [Finset.sum_eq_single j, c3, Matrix.one_mulVec]
          · intro i _ hi; rw [c4 _ _ (Ne.symm hi), Matrix.zero_mulVec]
          · simp }
    refine ⟨e, fun g hg v j => ?_⟩
    show R j *ᵥ ((ρ g).val *ᵥ v) = (sg (σ j) g).val *ᵥ (R j *ᵥ v)
    rw [repOfMatrixHom_val _ hg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have := rc' j ⟨g, hg⟩
    simp only [repMatrixHom_apply] at this
    rw [this]
  · ext1
    simp only [Units.val_mul, repOfMatrixHom_val _ (mul_mem ha hb), repOfMatrixHom_val _ ha, repOfMatrixHom_val _ hb, ← map_mul]
    rfl
  · have cont : Continuous fun M : Matrix (Fin n) (Fin n) (Ql p) => R j * M * I j :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    refine (cont.comp_continuousOn hρ.2).congr fun g hg => ?_
    simp only [Function.comp_apply, repOfMatrixHom_val _ hg, form j g hg]
  · refine (c1 j).2 V fun g v hv => ?_
    have := hV g g.2 v hv
    rwa [repOfMatrixHom_val _ g.2] at this

end DirectSumDecomposition₂
end RegularReciprocity
end
end
section
open scoped Matrix Classical
open DworkFamily.St
noncomputable section
namespace RegularReciprocity
open St
namespace DirectSumDecomposition₂
theorem brauer_nesbitt_semisimple : BrauerNesbittSemisimple := fun E H _ _ _ _ n ρ ρ' h h' e => AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauer_nesbitt_semisimple₂ h h' (funext e)
theorem brauer_nesbitt_irreducible : BrauerNesbittIrreducible := DworkFamily.FontaineMazurCoprimeCase.brauerNesbittIrreducibleAnyChar_holds
theorem clifford_theorem : CliffP := fun n l _ k K ρ fd kK h s => AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff n l k K ρ fd kK h s
theorem irreducible_characters_independent : IrreducibleCharactersIndependent := fun E H _ _ _ M M' h h' e => WeilDeligneTheory.multiset_eq_of_sum_irreducible_eq h h' e
theorem semisimple_decomposition_holds : TraceCompositionSeries := fun E H _ _ n ρ => by
  obtain ⟨M, h1, h2, h3⟩ := WeilDeligneTheory.IsCharacterWithCoeffsIn.dec (A := ⊤) n _ ⟨ρ, fun _ _ => Algebra.mem_top, rfl⟩
  exact ⟨M, fun a ha => (h1 a ha).mem_irreducibleCharacters, h2, h3⟩
theorem schur_lemma : SchurP := fun E H _ _ _ n ρ h A hA => WeilDeligneTheory.Irred.scalar h A hA
theorem burnsideSpan_holds : BurnsideSpan := fun m A _ _ H r hm hr h => AutomorphyLiftingStatement.burnside hm hr h
theorem irreducible_decomposition_holds : DcP := fun E H _ _ n ρ h => AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep.dc n ρ h
end DirectSumDecomposition₂

theorem aBn : ABn := fun p _ n k ρ _ hρ =>
  ⟨fun ρ' hρ' h h' e => DirectSumDecomposition₂.bn1 DirectSumDecomposition₂.brauer_nesbitt_semisimple k ρ hρ ρ' hρ' h h' e,
   fun ρ' hρ' h e => DirectSumDecomposition₂.bn2 DirectSumDecomposition₂.brauer_nesbitt_irreducible k ρ hρ ρ' hρ' h e,
   fun K hK kK h => DirectSumDecomposition₂.bn3 DirectSumDecomposition₂.clifford_theorem k ρ hρ K hK kK h, DirectSumDecomposition₂.bn4 DirectSumDecomposition₂.irreducible_decomposition_holds k ρ hρ,
   fun I _ d σ hs => DirectSumDecomposition₂.bn5 k ρ hρ I d σ hs⟩

theorem aJh : AJh := DirectSumDecomposition₂.jh DirectSumDecomposition₂.semisimple_decomposition_holds DirectSumDecomposition₂.irreducible_characters_independent

theorem aTw : ATw := fun p _ n k ρ ρ' fk hρ hρ' =>
  ⟨fun L _ kL st irr e => DirectSumDecomposition₂.tw1 DirectSumDecomposition₂.brauer_nesbitt_irreducible DirectSumDecomposition₂.schur_lemma k ρ ρ' hρ hρ' L kL st irr e,
   fun a A ha hA sA e => DirectSumDecomposition₂.tw2 DirectSumDecomposition₂.burnsideSpan_holds k fk ρ ρ' hρ hρ' a A ha hA sA e⟩

end RegularReciprocity

end
end
