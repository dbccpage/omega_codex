import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.Statement
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.MatrixIntegrality
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.FiniteSupportCount
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Reciprocity.RegularWeight.RepresentationTheory.Semisimple.BlockSums
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace EmbeddingIdealAboveP
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
theorem norm_le_one_int (y : PadicAlgCl p) (hy : IsIntegral ℤ y) : ‖y‖ ≤ 1 := by
  have hv := Valuation.integer.integers (Valued.v : Valuation (PadicAlgCl p) NNReal)
  have h2 : IsIntegral (Valued.v : Valuation (PadicAlgCl p) NNReal).integer y := hy.tower_top
  have h3 := hv.isIntegral_iff_v_le_one.1 h2
  rw [← PadicAlgCl.valuation_coe]
  exact_mod_cast h3
theorem norm_emb_le (ι : Ql p ≃+* ℂ) (τ : F →+* ℂ) (x : 𝓞 F) : ‖ι.symm (τ (x : F))‖ ≤ 1 := by
  apply norm_le_one_int
  have := (RingOfIntegers.isIntegral_coe x).map ((ι.symm.toRingHom.comp τ).toIntAlgHom)
  simpa using this
theorem norm_p_lt : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  push_cast
  exact (div_lt_one (by linarith)).2 this
def idealUnderEmbedding (ι : Ql p ≃+* ℂ) (τ : F →+* ℂ) : Ideal (𝓞 F) where
  carrier := {x | ‖ι.symm (τ (x : F))‖ < 1}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change ‖ι.symm (τ ((x + y : 𝓞 F) : F))‖ < 1
    push_cast
    rw [map_add, map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  smul_mem' := by
    intro c x hx
    change ‖ι.symm (τ ((c * x : 𝓞 F) : F))‖ < 1
    push_cast
    rw [map_mul, map_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (norm_emb_le ι τ c)) hx
theorem mem_idealUnderEmbedding {ι : Ql p ≃+* ℂ} {τ : F →+* ℂ} {x : 𝓞 F} : x ∈ idealUnderEmbedding ι τ ↔ ‖ι.symm (τ (x : F))‖ < 1 := Iff.rfl
theorem p_mem (ι : Ql p ≃+* ℂ) (τ : F →+* ℂ) : ((p : ℕ) : 𝓞 F) ∈ idealUnderEmbedding ι τ := by
  rw [mem_idealUnderEmbedding]
  simpa using (norm_p_lt (p := p))
end EmbeddingIdealAboveP
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace OtherPlaceAboveP
open WeightedShifting.EmbeddingIdealAboveP
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
theorem idealUnderEmbedding_isPrime (ι : Ql p ≃+* ℂ) (τ : F →+* ℂ) : (idealUnderEmbedding ι τ).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨fun h => ?_, fun {x y} h => ?_⟩
  · have : (1 : 𝓞 F) ∈ idealUnderEmbedding ι τ := h ▸ Submodule.mem_top
    rw [mem_idealUnderEmbedding] at this
    simp at this
  · rw [mem_idealUnderEmbedding] at h ⊢
    rw [mem_idealUnderEmbedding]
    by_contra hc
    simp only [not_or, not_lt] at hc
    have e : ‖ι.symm (τ ((x * y : 𝓞 F) : F))‖ = ‖ι.symm (τ (x : F))‖ * ‖ι.symm (τ (y : F))‖ := by
      push_cast; rw [map_mul, map_mul, norm_mul]
    rw [e] at h
    nlinarith [hc.1, hc.2]
def placeUnderEmbedding₃ (ι : Ql p ≃+* ℂ) (τ : F →+* ℂ) : Pl F := ⟨idealUnderEmbedding ι τ, idealUnderEmbedding_isPrime ι τ, fun h => by
  have := p_mem ι τ
  rw [h] at this
  exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast (Submodule.mem_bot _).1 this)⟩
theorem embedding_over_placeUnderEmbedding (ι : Ql p ≃+* ℂ) (τ : F →+* ℂ) : OvA ι τ (placeUnderEmbedding₃ ι τ) := fun _ => Iff.rfl
theorem placeUnderEmbedding_mem_placesOver (ι : Ql p ≃+* ℂ) (τ : F →+* ℂ) : placeUnderEmbedding₃ ι τ ∈ UnitaryTraceFormula.ovP F p := p_mem ι τ
theorem place_under_embedding_unique {ι : Ql p ≃+* ℂ} {τ : F →+* ℂ} {w w' : Pl F} (h : OvA ι τ w) (h' : OvA ι τ w') : w = w' :=
  IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => (h x).trans (h' x).symm)
def cc : F →+* F := (IsCMField.complexConj F).toRingEquiv.toRingHom
theorem cc_cc (x : F) : cc (cc x) = x := IsCMField.complexConj_apply_apply _ _
theorem mem_conjPlace_asIdeal {a : Pl F} {x : 𝓞 F} : x ∈ (cP a).asIdeal ↔ IsCMField.ringOfIntegersComplexConj F x ∈ a.asIdeal :=
  Iff.rfl
theorem over_conj_iff {ι : Ql p ≃+* ℂ} {τ : F →+* ℂ} {a : Pl F} : OvA ι τ (cP a) ↔ OvA ι (τ.comp cc) a := by
  constructor
  · intro h x
    have := h (IsCMField.ringOfIntegersComplexConj F x)
    rw [mem_conjPlace_asIdeal] at this
    have e : IsCMField.ringOfIntegersComplexConj F (IsCMField.ringOfIntegersComplexConj F x) = x :=
      RingOfIntegers.ext (by simp only [IsCMField.coe_ringOfIntegersComplexConj]; exact cc_cc (x : F))
    rw [e] at this
    exact this
  · intro h x
    rw [mem_conjPlace_asIdeal, h]
    change ‖ι.symm (τ (cc (cc (x : F))))‖ < 1 ↔ _
    rw [cc_cc]
theorem card_c (ι : Ql p ≃+* ℂ) (a : Pl F) : (Finset.univ.filter fun τ : F →+* ℂ => OvA ι τ (cP a)).card =
    (Finset.univ.filter fun τ : F →+* ℂ => OvA ι τ a).card := by
  refine Finset.card_bij' (fun τ _ => τ.comp cc) (fun τ _ => τ.comp cc) ?_ ?_ ?_ ?_
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    exact over_conj_iff.1 hτ
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    rw [over_conj_iff]
    have : (τ.comp cc).comp cc = τ := RingHom.ext fun x => by simp [cc_cc]
    rwa [this]
  · intro τ _; exact RingHom.ext fun x => by simp [cc_cc]
  · intro τ _; exact RingHom.ext fun x => by simp [cc_cc]
theorem ex_other (ι : Ql p ≃+* ℂ) (a : Pl F) {d : ℕ} (hd : Fintype.card (AutomorphicRepresentationsGL.CP F) = d)
    (ha : 2 * (Finset.univ.filter fun τ => OvA ι τ a).card ≤ d) : ∃ w ∈ UnitaryTraceFormula.ovP F p, w ≠ a ∧ w ≠ cP a := by
  by_contra hne
  simp only [not_exists, not_and, not_not] at hne
  have hall : ∀ τ : F →+* ℂ, τ ∈ (Finset.univ.filter fun τ => OvA ι τ a) ∪
      (Finset.univ.filter fun τ => OvA ι τ (cP a)) := fun τ => by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : placeUnderEmbedding₃ ι τ = a
    · left; exact h ▸ embedding_over_placeUnderEmbedding ι τ
    · right; exact (hne _ (placeUnderEmbedding_mem_placesOver ι τ) h) ▸ embedding_over_placeUnderEmbedding ι τ
  have h2 : Fintype.card (F →+* ℂ) ≤ 2 * (Finset.univ.filter fun τ => OvA ι τ a).card := by
    rw [two_mul, ← Finset.card_univ]
    nth_rewrite 2 [← card_c ι a]
    exact (Finset.card_le_card fun τ _ => hall τ).trans (Finset.card_union_le _ _)
  rw [NumberField.Embeddings.card, ← NumberField.InfinitePlace.card_add_two_mul_card_eq_rank] at h2
  have e : NumberField.InfinitePlace.nrComplexPlaces F = d := by rw [← hd]; convert rfl
  have := Module.finrank_pos (R := ℚ) (M := F)
  rw [← NumberField.InfinitePlace.card_add_two_mul_card_eq_rank] at this
  omega
end OtherPlaceAboveP
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent siegel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace CongruenceEntryComparison
variable [Rank] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F]
theorem unitary_component_rational_entry (w : Pl F) (x : UUq F) (a b : UnitaryLift.EvenUnitaryIndex Rank.r) :
    (unitaryLocalComponent w (rationalToAdelicUnitary₂ F x)).val (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b) = AdelicSymplecticBasics.toV w (UnitaryLift.mat x a b) := by
  simp [unitaryLocalComponent, IwahoriModel.VH.reindexGL₃, rationalToAdelicUnitary₂, UnitaryLift.mapH, UnitaryLift.unitaryGroupMap, localComponentGL, AutomorphicRepresentationsGL.ev_alg]
theorem ent_gl (w : Pl F) {N : ℕ} (g : GLq F N) (i j : Fin N) :
    (localComponentGL w (rationalToAdelicGL₅ F N g)).val i j = AdelicSymplecticBasics.toV w (g.val i j) := by
  simp [localComponentGL, rationalToAdelicGL₅, AutomorphicRepresentationsGL.ev_alg]
theorem matrix_inv_inr_inr_eq_star {A : Type} [CommRing A] [StarRing A] {n : ℕ} (x : UnitaryLift.EvenUnitaryGroup n A) (i j : Fin n) :
    UnitaryLift.mat x⁻¹ (.inr i) (.inr j) = star (UnitaryLift.mat x (.inl j) (.inl i)) := by
  have h : UnitaryLift.mat x * UnitaryLift.EvenFormMatrix n A * (UnitaryLift.mat x)ᴴ = UnitaryLift.EvenFormMatrix n A := x.2
  have e : UnitaryLift.mat x⁻¹ = UnitaryLift.EvenFormMatrix n A * (UnitaryLift.mat x)ᴴ * UnitaryLift.EvenFormMatrix n A := by
    refine (Units.inv_eq_of_mul_eq_one_right ?_)
    show UnitaryLift.mat x * _ = 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, UnitaryLift.evenFormMatrix_mul_self]
  rw [e]
  simp [UnitaryLift.EvenFormMatrix, mul_apply, Fintype.sum_sum_type, one_apply]
theorem mem_principalCongruence_iff {w : Pl F} {N m : ℕ} (g : GL (Fin N) (Fv F w)) :
    g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m ↔ SymplecticTransfer.Cong w m g.val ∧ SymplecticTransfer.Cong w m (g⁻¹).val := by
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL]; exact SymplecticTransfer.mem_principalCongruenceSubgroupGL
theorem nrm_star (w : Pl F) (x : F) : ‖AdelicSymplecticBasics.toV w (star x)‖ = ‖AdelicSymplecticBasics.toV (cP w) x‖ := by
  have := UnitaryConverseTheorem.norm_toV_conj w x
  exact this
theorem residueCard_conjPlace₃ (w : Pl F) : SymplecticTransfer.qv (cP w) = SymplecticTransfer.qv w := by
  unfold SymplecticTransfer.qv; rw [ArithmeticGroupCohomology.LatticeHeightProductFormula.absNorm_cPl]
def EntriesSubOneSmallAt {ι : Type} [Fintype ι] [DecidableEq ι] (w : Pl F) (m : ℕ) (M : Matrix ι ι F) : Prop :=
  ∀ i j, ‖AdelicSymplecticBasics.toV w ((M - 1) i j)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m
theorem toCompletion_sub_one_apply {ι : Type} [Fintype ι] [DecidableEq ι] (w : Pl F) (M : Matrix ι ι F) (i j : ι) :
    AdelicSymplecticBasics.toV w ((M - 1) i j) = AdelicSymplecticBasics.toV w (M i j) - (1 : Matrix ι ι (Fv F w)) i j := by
  rw [Matrix.sub_apply, map_sub]; congr 1; by_cases h : i = j <;> simp [one_apply, h]
theorem gl_mem (w : Pl F) {N m : ℕ} (g : GLq F N) :
    localComponentGL w (rationalToAdelicGL₅ F N g) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m ↔ EntriesSubOneSmallAt w m g.val ∧ EntriesSubOneSmallAt w m (g⁻¹).val := by
  rw [mem_principalCongruence_iff, ← map_inv, ← map_inv]
  refine and_congr (forall_congr' fun i => forall_congr' fun j => ?_) (forall_congr' fun i => forall_congr' fun j => ?_) <;>
    rw [toCompletion_sub_one_apply, Matrix.sub_apply, ent_gl]
theorem one_apply_reindex₂ (a b : UnitaryLift.EvenUnitaryIndex Rank.r) :
    (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w)) (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b) =
      (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (Fv F w)) a b := by
  simp [one_apply, IwahoriModel.VH.ix4.injective.eq_iff]
theorem unitary_component_mem_principalCongruence_iff (w : Pl F) {m : ℕ} (x : UUq F) :
    unitaryLocalComponent w (rationalToAdelicUnitary₂ F x) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m ↔ EntriesSubOneSmallAt w m (UnitaryLift.mat x) ∧ EntriesSubOneSmallAt w m (UnitaryLift.mat x⁻¹) := by
  rw [mem_principalCongruence_iff, ← map_inv, ← map_inv]
  have key : ∀ y : UUq F, SymplecticTransfer.Cong w m (unitaryLocalComponent w (rationalToAdelicUnitary₂ F y)).val ↔ EntriesSubOneSmallAt w m (UnitaryLift.mat y) := fun y => by
    constructor
    · intro h a b
      have := h (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b)
      rw [Matrix.sub_apply, unitary_component_rational_entry, one_apply_reindex₂] at this; rw [toCompletion_sub_one_apply]; exact this
    · intro h i j
      obtain ⟨a, rfl⟩ := IwahoriModel.VH.ix4.surjective i
      obtain ⟨b, rfl⟩ := IwahoriModel.VH.ix4.surjective j
      rw [Matrix.sub_apply, unitary_component_rational_entry, one_apply_reindex₂]; have := h a b; rw [toCompletion_sub_one_apply] at this; exact this
  exact and_congr (key x) (key x⁻¹)
theorem entriesSubOneSmallAt_upperLeft_block {w : Pl F} {m : ℕ} (P : Matrix (Fin Rank.r) (Fin Rank.r) F) (x : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F)
    (e : ∀ i j, P i j = x (.inl i) (.inl j)) (h : EntriesSubOneSmallAt w m x) : EntriesSubOneSmallAt w m P := fun i j => by
  have : (P - 1) i j = (x - 1) (.inl i) (.inl j) := by
    rw [Matrix.sub_apply, Matrix.sub_apply, e]; by_cases hij : i = j <;> simp [one_apply, hij]
  rw [this]; exact h _ _
theorem entriesSubOneSmallAt_conjPlace_of_lowerRight {w : Pl F} {m : ℕ} (P : Matrix (Fin Rank.r) (Fin Rank.r) F) (x : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F)
    (e : ∀ i j, star (P i j) = x (.inr j) (.inr i)) (h : EntriesSubOneSmallAt w m x) : EntriesSubOneSmallAt (cP w) m P := fun i j => by
  rw [← nrm_star, residueCard_conjPlace₃]
  have : star ((P - 1) i j) = (x - 1) (.inr j) (.inr i) := by
    rw [Matrix.sub_apply, Matrix.sub_apply, star_sub, e]; by_cases hij : i = j <;> simp [one_apply, hij, eq_comm]
  rw [this]; exact h _ _
theorem blk (w : Pl F) {a : ℕ} (prq : siegel F →* GLq F Rank.r) (hp : IsSiegelProjection prq) (δ : UUq F) (hδ : δ ∈ siegel F)
    (h : unitaryLocalComponent w (rationalToAdelicUnitary₂ F δ) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) a) :
    localComponentGL w (rationalToAdelicGL₅ F Rank.r (prq ⟨δ, hδ⟩)) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w Rank.r a ∧
      localComponentGL (cP w) (rationalToAdelicGL₅ F Rank.r (prq ⟨δ, hδ⟩)) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ (cP w) Rank.r a := by
  rw [unitary_component_mem_principalCongruence_iff] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : ∀ i j, (prq ⟨δ, hδ⟩).val i j = UnitaryLift.mat δ (.inl i) (.inl j) := hp _
  have e2 : ∀ i j, ((prq ⟨δ, hδ⟩)⁻¹).val i j = UnitaryLift.mat δ⁻¹ (.inl i) (.inl j) := fun i j => by
    rw [← map_inv]; exact hp _ i j
  refine ⟨(gl_mem w _).2 ⟨entriesSubOneSmallAt_upperLeft_block _ _ e1 h1, entriesSubOneSmallAt_upperLeft_block _ _ e2 h2⟩, (gl_mem (cP w) _).2 ⟨entriesSubOneSmallAt_conjPlace_of_lowerRight _ _ ?_ h2, entriesSubOneSmallAt_conjPlace_of_lowerRight _ _ ?_ h1⟩⟩
  · intro i j; rw [e1, matrix_inv_inr_inr_eq_star]
  · intro i j; rw [e2, ← matrix_inv_inr_inr_eq_star, inv_inv]
theorem matrix_leviEmbedding (g : GLq F Rank.r) : UnitaryLift.mat (UnitaryLift.mH (n := Rank.r) g) = fromBlocks g.val 0 0 (g⁻¹).valᴴ := rfl
theorem entriesSubOneSmallAt_leviEmbedding {w : Pl F} {a : ℕ} (g : GLq F Rank.r) (h1 : EntriesSubOneSmallAt w a g.val) (h4 : EntriesSubOneSmallAt (cP w) a (g⁻¹).val) :
    EntriesSubOneSmallAt w a (UnitaryLift.mat (UnitaryLift.mH (n := Rank.r) g)) := by
  have z : (0 : ℝ) ≤ (SymplecticTransfer.qv w)⁻¹ ^ a := pow_nonneg (inv_nonneg.2 (by unfold SymplecticTransfer.qv; exact Nat.cast_nonneg _)) _
  rw [matrix_leviEmbedding]
  intro i j
  rw [← fromBlocks_one, Matrix.sub_apply]
  rcases i with i | i <;> rcases j with j | j
  · simpa [Matrix.sub_apply] using h1 i j
  · simpa using z
  · simpa using z
  · have := h4 j i
    rw [residueCard_conjPlace₃, ← nrm_star] at this
    have e : star (((g⁻¹).val - 1) j i) = ((g⁻¹).valᴴ - 1) i j := by
      rw [Matrix.sub_apply, Matrix.sub_apply, star_sub, conjTranspose_apply]
      by_cases hij : i = j <;> simp [one_apply, hij, eq_comm]
    rw [e] at this
    simpa [Matrix.sub_apply] using this
theorem diag (w : Pl F) {a : ℕ} (g : GLq F Rank.r) (h1 : EntriesSubOneSmallAt w a g.val) (h2 : EntriesSubOneSmallAt w a (g⁻¹).val)
    (h3 : EntriesSubOneSmallAt (cP w) a g.val) (h4 : EntriesSubOneSmallAt (cP w) a (g⁻¹).val) :
    unitaryLocalComponent w (rationalToAdelicUnitary₂ F (UnitaryLift.mH (n := Rank.r) g)) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) a := by
  rw [unitary_component_mem_principalCongruence_iff]
  refine ⟨entriesSubOneSmallAt_leviEmbedding g h1 h4, ?_⟩
  rw [← map_inv]
  exact entriesSubOneSmallAt_leviEmbedding g⁻¹ h2 (by rwa [inv_inv])
theorem lvl {w : Pl F} {N a b : ℕ} {x : GL (Fin N) (Fv F w)} (h : x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N a) (hb : b ≤ a) : x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N b := by
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL] at *; exact SymplecticTransfer.principalCongruenceSubgroupGL_anti hb h
theorem mem_integralGLSubgroup_of_mem_level {w : Pl F} {N a : ℕ} {x : GL (Fin N) (Fv F w)} (h : x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N a) : x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) := by
  have := lvl h (Nat.zero_le a)
  rwa [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL, SymplecticTransfer.principalCongruenceSubgroupGL_zero] at this
theorem conj_mem_principalCongruence₂ {w : Pl F} {N a : ℕ} {h x : GL (Fin N) (Fv F w)} (hh : h ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (hx : x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N a) :
    h * x * h⁻¹ ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N a := by
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL] at *; exact SymplecticTransfer.principalCongruenceSubgroupGL_conj hh hx
theorem mem_unitaryLevelSubgroup_iff {S : Finset (Pl F)} {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} {x : UUq F} :
    x ∈ unitaryCongruenceSubgroup S J ↔ ∀ w ∈ S, unitaryLocalComponent w (rationalToAdelicUnitary₂ F x) ∈ J w := by
  simp [unitaryCongruenceSubgroup, Subgroup.mem_iInf]
theorem mem_cong {S : Finset (Pl F)} {m : Pl F → ℕ} {g : GLq F Rank.r} :
    g ∈ cong Rank.r S m ↔ ∀ w ∈ S, localComponentGL w (rationalToAdelicGL₅ F Rank.r g) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w Rank.r (m w) := by
  simp [cong, Subgroup.mem_iInf]
theorem leviEmbedding_mem_siegel (g : GLq F Rank.r) : UnitaryLift.mH (n := Rank.r) g ∈ siegel F := by
  show (UnitaryLift.mat (UnitaryLift.mH (n := Rank.r) g)).toBlocks₂₁ = 0
  simp [UnitaryLift.mH, UnitaryLift.mkU, UnitaryLift.mat]
theorem siegelProjection_leviEmbedding (prq : siegel F →* GLq F Rank.r) (hp : IsSiegelProjection prq) (g : GLq F Rank.r) : prq ⟨_, leviEmbedding_mem_siegel g⟩ = g := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [hp]
  simp [UnitaryLift.mH, UnitaryLift.mkU, UnitaryLift.mat]
theorem leviEmbedding_mem_principalCongruence (w : Pl F) {a b c : ℕ} (g : GLq F Rank.r) (h1 : localComponentGL w (rationalToAdelicGL₅ F Rank.r g) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w Rank.r a)
    (h2 : localComponentGL (cP w) (rationalToAdelicGL₅ F Rank.r g) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ (cP w) Rank.r b) (ha : c ≤ a) (hb : c ≤ b) :
    unitaryLocalComponent w (rationalToAdelicUnitary₂ F (UnitaryLift.mH (n := Rank.r) g)) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) c := by
  obtain ⟨b1, b2⟩ := (gl_mem w g).1 (lvl h1 ha)
  obtain ⟨b3, b4⟩ := (gl_mem (cP w) g).1 (lvl h2 hb)
  exact diag w g b1 b2 b3 b4
end CongruenceEntryComparison
end WeightedShifting
end
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace WeightedShifting.RootMultiplicityCount

lemma cnt_le {K : Type} [Field K] [DecidableEq K] (Ma Mb Gm : Multiset K) (D : ℕ → Multiset K) (z : K) (L : ℕ)
    (hb : Mb.card ≤ L) (hz : ∀ e : ℕ, 0 < e → z ^ e ≠ 1) (hG : (0 : K) ∉ Gm)
    (h : ∀ i ≤ L, Ma + Mb.map (· * z ^ i) = Gm + D i) : Gm ≤ Ma := by
  rw [Multiset.le_iff_count]
  intro x
  by_cases hx : x ∈ Gm
  swap
  · rw [Multiset.count_eq_zero.2 hx]; exact Nat.zero_le _
  have x0 : x ≠ 0 := fun e => hG (e ▸ hx)
  have ex : ∃ i ≤ L, x ∉ Mb.map (· * z ^ i) := by
    by_contra hc
    push_neg at hc
    have hy : ∀ i : Fin (L + 1), ∃ y ∈ Mb, y * z ^ (i : ℕ) = x := fun i => by
      obtain ⟨y, hy, e⟩ := Multiset.mem_map.1 (hc i (Nat.lt_succ_iff.1 i.2))
      exact ⟨y, hy, e⟩
    choose f hf1 hf2 using hy
    have inj : Function.Injective f := by
      intro i j e
      have e1 : f i * z ^ (i : ℕ) = f i * z ^ (j : ℕ) := by rw [hf2 i, e, hf2 j]
      have fi0 : f i ≠ 0 := fun h0 => x0 (by rw [← hf2 i, h0, zero_mul])
      have e2 : z ^ (i : ℕ) = z ^ (j : ℕ) := mul_left_cancel₀ fi0 e1
      have zi0 : z ^ (i : ℕ) ≠ 0 := fun h0 => x0 (by rw [← hf2 i, h0, mul_zero])
      have zj0 : z ^ (j : ℕ) ≠ 0 := e2 ▸ zi0
      ext
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hl | hl
      · apply hz ((j : ℕ) - i) (by omega)
        have : z ^ (j : ℕ) = z ^ (i : ℕ) * z ^ ((j : ℕ) - i) := by rw [← pow_add]; congr 1; omega
        rw [this] at e2
        exact (mul_right_eq_self₀.1 e2.symm).resolve_right zi0
      · apply hz ((i : ℕ) - j) (by omega)
        have : z ^ (i : ℕ) = z ^ (j : ℕ) * z ^ ((i : ℕ) - j) := by rw [← pow_add]; congr 1; omega
        rw [this] at e2
        exact (mul_right_eq_self₀.1 e2).resolve_right zj0
    have c1 : (Finset.univ.image f).card ≤ Mb.toFinset.card :=
      Finset.card_le_card fun y hy => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
        exact Multiset.mem_toFinset.2 (hf1 i)
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] at c1
    have := Multiset.toFinset_card_le Mb
    omega
  obtain ⟨i, hi, hxi⟩ := ex
  have e := congrArg (Multiset.count x) (h i hi)
  rw [Multiset.count_add, Multiset.count_add, Multiset.count_eq_zero.2 hxi] at e
  omega

lemma cnt_eq {K : Type} [Field K] [DecidableEq K] (Ma Mb Gm : Multiset K) (D : ℕ → Multiset K) (z : K) (L : ℕ)
    (hb : Mb.card ≤ L) (hz : ∀ e : ℕ, 0 < e → z ^ e ≠ 1) (hG : (0 : K) ∉ Gm) (hc : Ma.card ≤ Gm.card)
    (h : ∀ i ≤ L, Ma + Mb.map (· * z ^ i) = Gm + D i) : Ma = Gm :=
  (Multiset.eq_of_le_of_card_le (cnt_le Ma Mb Gm D z L hb hz hG h) hc).symm

end WeightedShifting.RootMultiplicityCount
end
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace WeightedShifting.FrobeniusPowerSumSeparation
open FrobeniusTracePolynomial FrobeniusCharpolyRoots
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

lemma trm {n : ℕ} (M : Matrix (Fin n) (Fin n) (Ql p)) {Ms : Multiset (Ql p)} (hM : M.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol Ms)
    (m : ℕ) : ι ((M ^ m).trace) = ((Ms.map ι).map (· ^ m)).sum := by
  rw [tr_pol (AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_pow₂ hM m)]
  simp [map_multiset_sum, Multiset.map_map]

lemma nz {n : ℕ} {M M' : Matrix (Fin n) (Fin n) (Ql p)} (e : M * M' = 1) {Ms : Multiset (Ql p)}
    (hM : M.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol Ms) : (0 : ℂ) ∉ Ms.map ι := fun h => by
  obtain ⟨x, hx, e'⟩ := Multiset.mem_map.1 h
  rw [(map_eq_zero_iff ι ι.injective)] at e'
  subst e'
  exact not_mem_roots e hM hx

lemma psum_sc (b : Multiset ℂ) (y : ℂ) (m : ℕ) : ((b.map (· * y)).map (· ^ m)).sum = y ^ m * (b.map (· ^ m)).sum := by
  rw [← Multiset.sum_map_mul_left, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
  simp only [Function.comp_apply]
  ring

theorem frobenius_charpoly_separation_at_place {N : ℕ} {R : ℕ → Rep (2 * N) (Ol p)} (hRr : ∀ i, IsRep (Gal F) (R i)) {s : Rep 1 (Ol p)}
    (hs : IsRep (Gal F) s) {P : Ideal Zb} {z : ℂ} (hz : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F P s (X - C z)) (hz0 : z ≠ 0)
    (hzw : ∀ e : ℕ, 0 < e → z ^ e ≠ 1) {Gm : Multiset ℂ} (hG : (0 : ℂ) ∉ Gm) {a' b' : ℕ}
    (hb : b' ≤ 2 * N + 1) (hca : a' ≤ Gm.card)
    {A : ↥(Gal F) →* Matrix (Fin a') (Fin a') (Ql p)} {B : ↥(Gal F) →* Matrix (Fin b') (Fin b') (Ql p)}
    (hA : ∀ i ≤ 2 * N + 1, ∀ g : ↥(Gal F),
      (AutomorphyLiftingStatement.gen (R i) (g : G)).val.trace = (A g).trace + (AutomorphyLiftingStatement.gen s (g : G)).val 0 0 ^ i * (B g).trace)
    (hP : MultisetEqOfPowerSumsEq) {φ : G} (hφ : IsFrob F P φ)
    (hD : ∀ i ≤ 2 * N + 1, ∃ D : Multiset ℂ,
      (AutomorphyLiftingStatement.gen (R i) φ⁻¹).val.charpoly.map ι.toRingHom = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (Gm + D)) :
    (A ⟨φ⁻¹, inv_mem hφ.1⟩).charpoly.map ι.toRingHom = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol Gm := by
  classical
  set g0 : ↥(Gal F) := ⟨φ⁻¹, inv_mem hφ.1⟩ with hg0
  have hD2 : ∀ i, ∃ D : Multiset ℂ, i ≤ 2 * N + 1 →
      (AutomorphyLiftingStatement.gen (R i) φ⁻¹).val.charpoly.map ι.toRingHom = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (Gm + D) := fun i => by
    by_cases hi : i ≤ 2 * N + 1
    · obtain ⟨D, h⟩ := hD i hi
      exact ⟨D, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose D hD' using hD2
  obtain ⟨Ma, hMa⟩ := ex_pol (A g0)
  obtain ⟨Mb, hMb⟩ := ex_pol (B g0)
  have hv : ι ((AutomorphyLiftingStatement.gen s (g0 : G)).val 0 0) = z := UnitaryTraceFormula.HeckePolynomialLimits.character_inv_frobenius_eq ι hz hφ
  have a0 : (0 : ℂ) ∉ Ma.map ι := nz ι (M' := A g0⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one]) hMa
  have b0 : (0 : ℂ) ∉ Mb.map ι := nz ι (M' := B g0⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one]) hMb
  have eqi : ∀ i ≤ 2 * N + 1, Ma.map ι + (Mb.map ι).map (· * z ^ i) = Gm + D i := fun i hi => by
    obtain ⟨Mr, hMr⟩ := ex_pol (AutomorphyLiftingStatement.gen (R i) φ⁻¹).val
    have e1 := hD' i hi
    rw [hMr, UnitarySimilitudeShimura.SemisimpleMatrixFamilies.pol_map] at e1
    have e2 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_inj e1
    have t0 : (0 : ℂ) ∉ Gm + D i := e2 ▸ nz ι (Units.mul_inv _) hMr
    refine hP ℂ _ _ ?_ t0 fun m hm _ => ?_
    · intro h
      rcases Multiset.mem_add.1 h with h | h
      · exact a0 h
      · obtain ⟨x, hx, ex⟩ := Multiset.mem_map.1 h
        rcases mul_eq_zero.1 ex with h' | h'
        · exact b0 (h' ▸ hx)
        · exact pow_ne_zero i hz0 h'
    · have e4 : ι (((AutomorphyLiftingStatement.gen (R i) (g0 : G)).val ^ m).trace) = ((Mr.map ι).map (· ^ m)).sum := trm ι _ hMr m
      have e3 := congrArg ι (hA i hi (g0 ^ m))
      rw [gen_pow (hRr i), character_entry_pow hs, map_pow A, map_pow B, e4, map_add, map_mul, map_pow, map_pow, hv,
        trm ι _ hMa, trm ι _ hMb] at e3
      rw [Multiset.map_add, Multiset.sum_add, psum_sc, ← e2]
      show _ = ((Mr.map ι).map (· ^ m)).sum
      rw [e3]
      ring
  have ea := RootMultiplicityCount.cnt_eq (Ma.map ι) (Mb.map ι) Gm D z (2 * N + 1)
    (by rw [Multiset.card_map, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_card hMb]; exact hb) hzw hG
    (by rw [Multiset.card_map, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_card hMa]; exact hca) eqi
  rw [hMa, UnitarySimilitudeShimura.SemisimpleMatrixFamilies.pol_map, ← ea]
  rfl

end WeightedShifting.FrobeniusPowerSumSeparation
end
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace WeightedShifting.IwahoriTwistFamilyCore
open FrobeniusTracePolynomial

theorem coreI (hDiv : Div) (hP : MultisetEqOfPowerSumsEq) {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
    (ι : Ql p ≃+* ℂ) {E₀ : Fld} {N : ℕ} {S : Finset (Pl F)} {a b : Pl F → Multiset ℂ} {z : Pl F → ℂ}
    {s : Rep 1 (Ol p)} {v : Pl F} {Gv : Multiset ℂ} (hB : UnitarySimilitudeShimura.Base F E₀)
    (hab : ∀ w ∉ S, (a w).card = N ∧ (b w).card = N ∧ 0 ∉ a w ∧ 0 ∉ b w ∧ ∀ e : ℕ, 0 < e → z w ^ e ≠ 1)
    (hs : IsRep (Gal F) s)
    (hz : ∀ (w : Pl F) (o : UnitarySimilitudeShimura.Over F w), w ∉ S → UnitarySimilitudeShimura.SplitE E₀ w → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F o.P s (X - C (z w)))
    (hzv : ∀ o : UnitarySimilitudeShimura.Over F v, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F o.P s (X - C (z v))) (hz0 : z v ≠ 0)
    (hzv1 : ∀ e : ℕ, 0 < e → z v ^ e ≠ 1) (hG0 : (0 : ℂ) ∉ Gv) (hGc : Gv.card = N)
    (hR : ∀ i ≤ 2 * N + 1, ∃ R : Rep (2 * N) (Ol p),
      UnitaryTraceFormula.AtS ι E₀ (S : Set (Pl F)) (fun w => a w + (b w).map (· * z w ^ i)) R ∧
      (∀ (o : UnitarySimilitudeShimura.Over F v) φ, IsFrob F o.P φ → ∃ D : Multiset ℂ,
        (AutomorphyLiftingStatement.gen R φ⁻¹).val.charpoly.map ι.toRingHom = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (Gv + D)) ∧
      ∀ (o : UnitarySimilitudeShimura.Over F v), ∀ t ∈ Ine o.P ⊓ Gal F, IsNilpotent ((AutomorphyLiftingStatement.gen R t).val - 1)) :
    ∃ r : Rep N (Ol p), UnitaryTraceFormula.AtS ι E₀ (S : Set (Pl F)) (fun w => (a w).map (· * (SymplecticTransfer.qv w : ℂ) ^ ((N : ℂ) / 2))) r ∧
      (∀ (o : UnitarySimilitudeShimura.Over F v) φ, IsFrob F o.P φ → (AutomorphyLiftingStatement.gen r φ⁻¹).val.charpoly.map ι.toRingHom = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol Gv) ∧
      ∀ (o : UnitarySimilitudeShimura.Over F v), ∀ t ∈ Ine o.P ⊓ Gal F, IsNilpotent ((AutomorphyLiftingStatement.gen r t).val - 1) := by
  have hR' : ∀ i, ∃ R : Rep (2 * N) (Ol p), IsRep (Gal F) R ∧ (i ≤ 2 * N + 1 →
      UnitaryTraceFormula.AtS ι E₀ (S : Set (Pl F)) (fun w => a w + (b w).map (· * z w ^ i)) R ∧
      (∀ (o : UnitarySimilitudeShimura.Over F v) φ, IsFrob F o.P φ → ∃ D : Multiset ℂ,
        (AutomorphyLiftingStatement.gen R φ⁻¹).val.charpoly.map ι.toRingHom = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (Gv + D)) ∧
      ∀ (o : UnitarySimilitudeShimura.Over F v), ∀ t ∈ Ine o.P ⊓ Gal F, IsNilpotent ((AutomorphyLiftingStatement.gen R t).val - 1)) := fun i => by
    by_cases hi : i ≤ 2 * N + 1
    · obtain ⟨R, h⟩ := hR i hi
      exact ⟨R, h.1.1, fun _ => h⟩
    · refine ⟨1, ⟨fun _ _ _ _ => by simp, ?_⟩, fun h => absurd h hi⟩
      exact (continuousOn_const (c := (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) (Ql p)))).congr
        fun g _ => by simp [AutomorphyLiftingStatement.gen]
  choose R hRr hRa using hR'
  have h0 : 0 ≤ 2 * N + 1 := Nat.zero_le _
  obtain ⟨a', b', A, B, hab', sA, -, htr, ⟨I, P, hPI, hI⟩, -⟩ := hDiv (Ql p) ↥(Gal F) (2 * N) (chr hs)
    (fun i => AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH (hom_gen (hRr i)))
    (fun e he h1 => by
      obtain ⟨_, w, v, φ, ⟨hw, hsp⟩, hφ, rfl⟩ := DenseFrobeniusTraceRelation.dn_ne hB S
      have := congrArg (fun f => ((f ⟨φ⁻¹, inv_mem hφ.1⟩ : (Ql p)ˣ) : Ql p)) h1
      simp only [MonoidHom.pow_apply, MonoidHom.one_apply, Units.val_pow_eq_pow_val, Units.val_one,
        chr_val hs] at this
      have := congrArg ι this
      rw [map_pow, UnitaryTraceFormula.HeckePolynomialLimits.character_inv_frobenius_eq ι (hz w v hw hsp) hφ, map_one] at this
      exact (hab w hw).2.2.2.2 e he this)
    (fun i hi U hU => (((hRa i hi).1.2.1 U fun g hg => hU ⟨g, hg⟩).imp fun _ h => ⟨fun g => h.1 g g.2, h.2⟩))
    (fun i hi g => by
      rw [chr_val hs]
      exact DenseFrobeniusTraceRelation.rel ι hB hs hz (R := R) (fun j hj => (hRa j hj).1) hi g g.2)
  have hA : ∀ i ≤ 2 * N + 1, ∀ g : ↥(Gal F),
      (AutomorphyLiftingStatement.gen (R i) (g : G)).val.trace = (A g).trace + (AutomorphyLiftingStatement.gen s (g : G)).val 0 0 ^ i * (B g).trace :=
    fun i hi g => by rw [← chr_val hs]; exact htr i hi g
  have hF := fun (w : Pl F) (o : UnitarySimilitudeShimura.Over F w) (hw : w ∉ S) (hsp : UnitarySimilitudeShimura.SplitE E₀ w) (φ : G)
      (hφ : IsFrob F o.P φ) =>
    FrobeniusCharpolyRoots.frobA ι hs hz (fun j hj => (hRa j hj).1) hA hP o hw hsp (hab w hw).2.2.1 (hab w hw).2.2.2.2 hφ
  have ha' : a' = N := by
    obtain ⟨_, w, o, φ, ⟨hw, hsp⟩, hφ, rfl⟩ := DenseFrobeniusTraceRelation.dn_ne hB S
    obtain ⟨Ms, hM⟩ := ex_pol (A ⟨φ⁻¹, inv_mem hφ.1⟩)
    have e := hF w o hw hsp φ hφ
    rw [hM, UnitarySimilitudeShimura.SemisimpleMatrixFamilies.pol_map] at e
    have e2 := congrArg Multiset.card (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_inj e)
    rw [Multiset.card_map, Multiset.card_map, (hab w hw).1] at e2
    rw [← AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_card hM, e2]
  have hb' : b' ≤ 2 * N + 1 := by omega
  have hca : a' ≤ Gv.card := by omega
  have hFv := fun (o : UnitarySimilitudeShimura.Over F v) (φ : G) (hφ : IsFrob F o.P φ) =>
    FrobeniusPowerSumSeparation.frobenius_charpoly_separation_at_place ι hRr hs (hzv o) hz0 hzv1 hG0 hb' hca hA hP hφ (fun i hi => (hRa i hi).2.1 o φ hφ)
  subst ha'
  exact UnipotentSummandConstruction.buildI ι sA (hRr 0) (fun w o hw hsp => ((hRa 0 h0).1.2.2 w o hw hsp).1) hPI hI
    (fun w o hw hsp φ hφ => hF w o hw hsp φ hφ) hFv (fun o t ht => (hRa 0 h0).2.2 o t ht)

end WeightedShifting.IwahoriTwistFamilyCore
end
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace WeightedShifting.TwistedUnipotentInertia
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

def th (c : Rep 1 (Ol p)) : G → (Ol p)ˣ := fun g => Matrix.GeneralLinearGroup.det (c g)

lemma th_val (c : Rep 1 (Ol p)) (g : G) : ((th c g : Ol p) : Ql p) = (AutomorphyLiftingStatement.gen c g).val 0 0 := by
  simp [th, AutomorphyLiftingStatement.gen]

lemma tw_frob {n : ℕ} {r : Rep n (Ol p)} {c : Rep 1 (Ol p)} {P : Ideal Zb} {y : ℂ}
    (hc : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F P c (X - C y)) {φ : G} (hφ : IsFrob F P φ) {L : Multiset ℂ}
    (h : (AutomorphyLiftingStatement.gen r φ⁻¹).val.charpoly.map ι.toRingHom = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol L) :
    (AutomorphyLiftingStatement.gen (TensorProductLifting.tw r (th c)) φ⁻¹).val.charpoly.map ι.toRingHom = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (L.map (· * y)) := by
  rw [AutomorphicRepresentationsGL.gen_tw, UnitaryTraceFormula.HeckePolynomialLimits.charpoly_smul_map_eq ι h, th_val, UnitaryTraceFormula.HeckePolynomialLimits.character_inv_frobenius_eq ι hc hφ]

lemma tw_nil {n : ℕ} {r : Rep n (Ol p)} {c : Rep 1 (Ol p)} {P : Ideal Zb} {H : ℂ[X]}
    (hc : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F P c H) {s : G} (hs : s ∈ Ine P ⊓ Gal F) (h : IsNilpotent ((AutomorphyLiftingStatement.gen r s).val - 1)) :
    IsNilpotent ((AutomorphyLiftingStatement.gen (TensorProductLifting.tw r (th c)) s).val - 1) := by
  have a7 : th c s = 1 := by simp [th, hc.1 s hs]
  rw [AutomorphicRepresentationsGL.gen_tw, a7]
  simpa using h

theorem tw_at {E₀ : Fld} {n : ℕ} {S : Set (Pl F)} {lam : Pl F → Multiset ℂ} {y : Pl F → ℂ} {r : Rep n (Ol p)}
    {c : Rep 1 (Ol p)} (hr : UnitaryTraceFormula.AtS ι E₀ S lam r) (hc : IsRep (Gal F) c)
    (hF : ∀ (w : Pl F) (v : UnitarySimilitudeShimura.Over F w), w ∉ S → UnitarySimilitudeShimura.SplitE E₀ w → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F v.P c (X - C (y w))) :
    UnitaryTraceFormula.AtS ι E₀ S (fun w => (lam w).map (· * y w)) (TensorProductLifting.tw r (th c)) := by
  obtain ⟨r1, s1, f1⟩ := hr
  have hθ : TensorProductLifting.IsCh (Gal F) (th c) := by
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · simp only [th, hc.1 a ha b hb, map_mul]
    · have e : (fun g => ((th c g : Ol p) : Ql p)) = fun g => (AutomorphyLiftingStatement.gen c g).val 0 0 := funext (th_val c)
      rw [e]
      exact (continuous_id.matrix_elem 0 0).comp_continuousOn hc.2
  have θ0 : ∀ g, ((th c g : Ol p) : Ql p) ≠ 0 := fun g h => (th c g).ne_zero (Subtype.ext h)
  refine ⟨AutomorphicRepresentationsGL.rep_tw r1 hθ, AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.semisimple_of_scalar_multiple (R := AutomorphyLiftingStatement.gen r)
    (fun g _ => ⟨_, θ0 g, AutomorphicRepresentationsGL.gen_tw r (th c) g⟩) s1, fun w v hw hs => ?_⟩
  have Fr := f1 w v hw hs
  have Fc := hF w v hw hs
  refine ⟨fun g hg => ?_, fun φ hφ => ?_⟩
  · have a6 : AutomorphyLiftingStatement.gen r g = 1 := by rw [AutomorphyLiftingStatement.gen, Fr.1 g hg, map_one]
    have a7 : th c g = 1 := by simp [th, Fc.1 g hg]
    refine UnitarySimilitudeShimura.FromSplitPrimes.gen_inj (Units.ext ?_)
    change (AutomorphyLiftingStatement.gen (TensorProductLifting.tw r (th c)) g).val = _
    rw [AutomorphicRepresentationsGL.gen_tw, a6, a7]
    simp
  · have e6 : (AutomorphyLiftingStatement.gen r φ⁻¹).val.charpoly.map ι.toRingHom =
        AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol ((lam w).map ((SymplecticTransfer.qv w : ℂ) ^ (((n : ℂ) - 1) / 2) * ·)) := by
      rw [Fr.2 φ hφ]; exact UnitaryTraceFormula.HeckePolynomialLimits.HP_map _ _ _
    rw [tw_frob ι Fc hφ e6, UnitaryTraceFormula.HeckePolynomialLimits.HP_map]
    change AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol _ = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol _
    congr 1
    simp only [Multiset.map_map, Function.comp_def]
    refine Multiset.map_congr rfl fun a _ => ?_
    ring

end WeightedShifting.TwistedUnipotentInertia
end
end
