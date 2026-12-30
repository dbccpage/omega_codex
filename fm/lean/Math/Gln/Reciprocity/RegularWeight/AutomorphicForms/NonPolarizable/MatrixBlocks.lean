import Mathlib
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.QuadraticCuspidal
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.LevelsAndLattices
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.GlobalIwasawa
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.CupInjective
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.DoubleSumReindexing
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J.BlockExtensionByZero
open Matrix
variable {δ : Type} [Fintype δ] [DecidableEq δ]

theorem sum_sub {M : Type} [AddCommMonoid M] (P : δ → Prop) [DecidablePred P] (g : δ → M) (hg : ∀ j, ¬ P j → g j = 0) :
    ∑ j : {j // P j}, g j.1 = ∑ j, g j := by
  rw [← Fintype.sum_subtype_add_sum_subtype P g]
  have : ∑ j : {j // ¬ P j}, g j.1 = 0 := Finset.sum_eq_zero fun j _ => hg j.1 j.2
  rw [this, add_zero]

variable {S M : Type} [Semiring S] [AddCommMonoid M] [Module S M]

def extendByZeroSubtype (P : δ → Prop) [DecidablePred P] : ({i // P i} → M) →ₗ[S] (δ → M) where
  toFun v i := if h : P i then v ⟨i, h⟩ else 0
  map_add' v w := funext fun i => by by_cases h : P i <;> simp [h]
  map_smul' c v := funext fun i => by by_cases h : P i <;> simp [h]

def restrictToSubtype (P : δ → Prop) : (δ → M) →ₗ[S] ({i // P i} → M) where
  toFun u i := u i.1
  map_add' u w := rfl
  map_smul' c u := rfl

def extendByZeroBetweenSubtypes (P Q : δ → Prop) [DecidablePred P] : ({i // P i} → M) →ₗ[S] ({i // Q i} → M) where
  toFun v i := if h : P i.1 then v ⟨i.1, h⟩ else 0
  map_add' v w := funext fun i => by by_cases h : P i.1 <;> simp [h]
  map_smul' c v := funext fun i => by by_cases h : P i.1 <;> simp [h]

def subtypeRestrict (P Q : δ → Prop) (hPQ : ∀ i, P i → Q i) : ({i // Q i} → M) →ₗ[S] ({i // P i} → M) where
  toFun u i := u ⟨i.1, hPQ _ i.2⟩
  map_add' u w := rfl
  map_smul' c u := rfl

theorem extendByZeroSubtype_apply (P : δ → Prop) [DecidablePred P] (v : {i // P i} → M) (i : δ) :
    extendByZeroSubtype (S := S) P v i = if h : P i then v ⟨i, h⟩ else 0 := rfl
theorem extendByZeroBetweenSubtypes_apply (P Q : δ → Prop) [DecidablePred P] (v : {i // P i} → M) (i : {i // Q i}) :
    extendByZeroBetweenSubtypes (S := S) P Q v i = if h : P i.1 then v ⟨i.1, h⟩ else 0 := rfl

section mat
variable {R : Type} [CommRing R]

theorem inc_mulVec (P Q : δ → Prop) [DecidablePred P] [DecidablePred Q] (hPQ : ∀ i, P i → Q i) (A B : Matrix δ δ R)
    (h : ∀ i j, Q i → P j → B i j = if P i then A i j else 0) (v : {i // P i} → R) :
    extendByZeroBetweenSubtypes (S := R) P Q ((A.submatrix Subtype.val Subtype.val) *ᵥ v) =
      (B.submatrix Subtype.val Subtype.val) *ᵥ (extendByZeroBetweenSubtypes (S := R) P Q v) := by
  funext i
  rw [extendByZeroBetweenSubtypes_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, extendByZeroBetweenSubtypes_apply]
  have e : ∑ j : {j // Q j}, B i.1 j.1 * (if h : P j.1 then v ⟨j.1, h⟩ else 0) =
      ∑ j : δ, (if h : P j then B i.1 j * v ⟨j, h⟩ else 0) := by
    rw [← sum_sub Q (fun j => if h : P j then B i.1 j * v ⟨j, h⟩ else 0) ?_]
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : P j.1 <;> simp [hj]
    · intro j hj
      simp [show ¬ P j from fun h' => hj (hPQ j h')]
  rw [e]
  by_cases hi : P i.1
  · rw [dif_pos hi, ← sum_sub P _ (fun j hj => dif_neg hj)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dif_pos j.2, h i.1 j.1 i.2 j.2, if_pos hi]
  · rw [dif_neg hi]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : P j
    · rw [dif_pos hj, h i.1 j i.2 hj, if_neg hi, zero_mul]
    · rw [dif_neg hj]

theorem res_mulVec (P Q : δ → Prop) [DecidablePred P] [DecidablePred Q] (hPQ : ∀ i, P i → Q i) (A B : Matrix δ δ R)
    (h : ∀ i j, P i → Q j → A i j = if P j then B i j else 0) (u : {i // Q i} → R) :
    subtypeRestrict (S := R) P Q hPQ ((A.submatrix Subtype.val Subtype.val) *ᵥ u) =
      (B.submatrix Subtype.val Subtype.val) *ᵥ (subtypeRestrict (S := R) P Q hPQ u) := by
  funext i
  show ∑ j : {j // Q j}, A i.1 j.1 * u j = ∑ j : {j // P j}, B i.1 j.1 * u ⟨j.1, hPQ _ j.2⟩
  have e1 : ∑ j : {j // Q j}, A i.1 j.1 * u j =
      ∑ j : {j // Q j}, (if h : P j.1 then B i.1 j.1 * u ⟨j.1, hPQ _ h⟩ else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : P j.1
    · rw [dif_pos hj, h i.1 j.1 i.2 j.2, if_pos hj]
    · rw [dif_neg hj, h i.1 j.1 i.2 j.2, if_neg hj, zero_mul]
  rw [e1, sum_sub Q (fun j => if h : P j then B i.1 j * u ⟨j, hPQ _ h⟩ else 0)
    (fun j hj => dif_neg fun h' => hj (hPQ j h')), ← sum_sub P _ (fun j hj => dif_neg hj)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dif_pos j.2]

theorem ext_mulVec (P : δ → Prop) [DecidablePred P] (A B : Matrix δ δ R)
    (h : ∀ i j, P j → B i j = if P i then A i j else 0) (v : {i // P i} → R) :
    extendByZeroSubtype (S := R) P ((A.submatrix Subtype.val Subtype.val) *ᵥ v) = B *ᵥ (extendByZeroSubtype (S := R) P v) := by
  funext i
  rw [extendByZeroSubtype_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, extendByZeroSubtype_apply]
  have e : ∑ j : δ, B i j * (if h : P j then v ⟨j, h⟩ else 0) = ∑ j : δ, (if h : P j then B i j * v ⟨j, h⟩ else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : P j <;> simp [hj]
  rw [e]
  by_cases hi : P i
  · rw [dif_pos hi, ← sum_sub P _ (fun j hj => dif_neg hj)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dif_pos j.2, h i j.1 j.2, if_pos hi]
  · rw [dif_neg hi]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : P j
    · rw [dif_pos hj, h i j hj, if_neg hi, zero_mul]
    · rw [dif_neg hj]

theorem restrictToSubtype_mulVec (P : δ → Prop) [DecidablePred P] (A B : Matrix δ δ R)
    (h : ∀ i j, P i → A i j = if P j then B i j else 0) (u : δ → R) :
    restrictToSubtype (S := R) P (A *ᵥ u) = (B.submatrix Subtype.val Subtype.val) *ᵥ (restrictToSubtype (S := R) P u) := by
  funext i
  show ∑ j : δ, A i.1 j * u j = ∑ j : {j // P j}, B i.1 j.1 * u j.1
  have e1 : ∑ j : δ, A i.1 j * u j = ∑ j : δ, (if P j then B i.1 j * u j else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : P j
    · rw [if_pos hj, h i.1 j i.2, if_pos hj]
    · rw [if_neg hj, h i.1 j i.2, if_neg hj, zero_mul]
  rw [e1, ← sum_sub P _ (fun j hj => if_neg hj)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [if_pos j.2]
end mat
end NonPolarizableAndCovers.J.BlockExtensionByZero
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level)
open AutomorphicCohomology (coefficientCohomology coefficientModule)
open WeightedShifting (Kills Ok)
open AutomorphyLiftingStatement (Ol)
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NonPolarizableAndCovers.J.BlockTriangularLevelVanishing
open BlockExtensionByZero
variable {p : ℕ} [Fact p.Prime] {Γ δ : Type} [Group Γ] [Fintype δ] [DecidableEq δ]

def blockM (M : Γ →* Matrix δ δ (Ol p)) (P : δ → Prop) [DecidablePred P] (hst : ∀ γ i j, P j → ¬ P i → M γ i j = 0) :
    Γ →* Matrix {i // P i} {i // P i} (Ol p) where
  toFun γ := (M γ).submatrix Subtype.val Subtype.val
  map_one' := by
    ext i j
    rw [map_one, submatrix_apply, one_apply, one_apply]
    simp [Subtype.ext_iff]
  map_mul' γ γ' := by
    refine Matrix.ext fun i j => ?_
    rw [map_mul, submatrix_apply, mul_apply, mul_apply]
    exact (sum_sub P (fun l => M γ i.1 l * M γ' l j.1) (fun l hl => by rw [hst γ' l j.1 j.2 hl, mul_zero])).symm

theorem flaggedMatrixRep_apply {ε : Type} [Fintype ε] [DecidableEq ε] (k : ℕ) (M : Γ →* Matrix ε ε (Ol p)) (γ : Γ) (v : ε → Ok p k) :
    mRep p k M γ v = ((M γ).map (algebraMap (Ol p) (Ok p k))) *ᵥ v := by
  simp [mRep, Matrix.toLin'_apply]

theorem blk_apply (M : Γ →* Matrix δ δ (Ol p)) (P : δ → Prop) [DecidablePred P] (hst : ∀ γ i j, P j → ¬ P i → M γ i j = 0)
    (k : ℕ) (γ : Γ) (v : {i // P i} → Ok p k) :
    mRep p k (blockM M P hst) γ v = (((M γ).map (algebraMap (Ol p) (Ok p k))).submatrix Subtype.val Subtype.val) *ᵥ v := by
  rw [flaggedMatrixRep_apply]; rfl

section dev
variable {T 𝒢 : Type} [CommRing T] [Algebra (Ol p) T] [Group 𝒢] {L : Level (Ol p) 𝒢} (a : L.Act T) (ι : Γ →* 𝒢)
  (W V : Γ →* Matrix δ δ (Ol p)) (β : δ → ℕ)

theorem block_eq_zero_of_lt (hβ : ∀ γ i j, (β i = β j → W γ i j = V γ i j) ∧ (β i ≠ β j → V γ i j = 0) ∧ (β j < β i → W γ i j = 0))
    (t : ℕ) : ∀ γ i j, β j < t → ¬ β i < t → W γ i j = 0 := fun γ i j hj hi => (hβ γ i j).2.2 (by omega)

theorem block_eq_zero_of_eq (hβ : ∀ γ i j, (β i = β j → W γ i j = V γ i j) ∧ (β i ≠ β j → V γ i j = 0) ∧ (β j < β i → W γ i j = 0))
    (t : ℕ) : ∀ γ i j, β j = t → ¬ β i = t → V γ i j = 0 := fun γ i j hj hi => (hβ γ i j).2.1 (by omega)

theorem kill_level (hβ : ∀ γ i j, (β i = β j → W γ i j = V γ i j) ∧ (β i ≠ β j → V γ i j = 0) ∧ (β j < β i → W γ i j = 0))
    (I : Ideal T) (k n : ℕ) (hV : Kills I (coefficientCohomology a (mRep p k V) ι n)) (t : ℕ) :
    Kills (I ^ Fintype.card {i // β i = t}) (coefficientCohomology a (mRep p k (blockM V (fun i => β i = t) (block_eq_zero_of_eq W V β hβ t))) ι n) := by
  have h1 : Kills I (coefficientCohomology a (mRep p k (blockM V (fun i => β i = t) (block_eq_zero_of_eq W V β hβ t))) ι n) := by
    intro s hs z
    have := SplitAnnihilationAdditivity.kill_split a ι (mRep p k (blockM V (fun i => β i = t) (block_eq_zero_of_eq W V β hβ t))) (fun _ : Unit => mRep p k V)
      (fun _ => extendByZeroSubtype (S := Ol p) (fun i => β i = t)) (fun _ => restrictToSubtype (S := Ol p) (fun i => β i = t)) ?_ ?_ 1 ?_ I n
      (fun _ => hV) s hs z
    · rwa [map_one, one_mul] at this
    · intro _ γ v
      rw [blk_apply, flaggedMatrixRep_apply]
      refine ext_mulVec (R := Ok p k) _ _ _ (fun i j hj => ?_) v
      by_cases hi : β i = t
      · rw [if_pos hi]
      · rw [if_neg hi, Matrix.map_apply, block_eq_zero_of_eq W V β hβ t γ i j hj hi, map_zero]
    · intro _ γ v
      rw [blk_apply, flaggedMatrixRep_apply]
      refine restrictToSubtype_mulVec (R := Ok p k) _ _ _ (fun i j hi => ?_) v
      by_cases hj : β j = t
      · rw [if_pos hj]
      · rw [if_neg hj, Matrix.map_apply, (hβ γ i j).2.1 (by omega), map_zero]
    · intro v
      refine funext fun i => ?_
      simp [restrictToSubtype, extendByZeroSubtype_apply, i.2]
  by_cases hc : Fintype.card {i // β i = t} = 0
  · rw [hc, pow_zero, Ideal.one_eq_top]
    have he : IsEmpty {i // β i = t} := Fintype.card_eq_zero_iff.1 hc
    exact ShortExactAnnihilation.kill_sub _ (fun v w => ArithmeticGroupCohomology.Fn.ext (a := a) fun g => funext fun i => (IsEmpty.false i).elim) n
  · exact fun s hs z => h1 s (Ideal.pow_le_self hc hs) z

end dev
end NonPolarizableAndCovers.J.BlockTriangularLevelVanishing
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level)
open AutomorphicCohomology (coefficientCohomology coefficientModule)
open WeightedShifting (Kills Ok)
open AutomorphyLiftingStatement (Ol)
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NonPolarizableAndCovers.J.BlockDevissageAnnihilation
open BlockExtensionByZero BlockTriangularLevelVanishing
variable {p : ℕ} [Fact p.Prime] {Γ δ : Type} [Group Γ] [Fintype δ] [DecidableEq δ]
  {T 𝒢 : Type} [CommRing T] [Algebra (Ol p) T] [Group 𝒢] {L : Level (Ol p) 𝒢} (a : L.Act T) (ι : Γ →* 𝒢)
  (W V : Γ →* Matrix δ δ (Ol p)) (β : δ → ℕ)

theorem kill_step (hβ : ∀ γ i j, (β i = β j → W γ i j = V γ i j) ∧ (β i ≠ β j → V γ i j = 0) ∧ (β j < β i → W γ i j = 0))
    (k n t : ℕ) (A B : Ideal T) (hA : Kills A (coefficientCohomology a (mRep p k (blockM W (fun i => β i < t) (block_eq_zero_of_lt W V β hβ t))) ι n))
    (hB : Kills B (coefficientCohomology a (mRep p k (blockM V (fun i => β i = t) (block_eq_zero_of_eq W V β hβ t))) ι n)) :
    Kills (A * B) (coefficientCohomology a (mRep p k (blockM W (fun i => β i < t + 1) (block_eq_zero_of_lt W V β hβ (t + 1)))) ι n) := by
  have hE : ∀ i, β i = t → β i < t + 1 := fun i h => by omega
  have hD : ∀ i, β i < t → β i < t + 1 := fun i h => by omega
  refine ShortExactAnnihilation.kills_mul_of_shortExact (ShortExactAnnihilation.shortExact_coefficients_of_split a ι (mRep p k (blockM W (fun i => β i < t) (block_eq_zero_of_lt W V β hβ t)))
    (mRep p k (blockM W (fun i => β i < t + 1) (block_eq_zero_of_lt W V β hβ (t + 1)))) (mRep p k (blockM V (fun i => β i = t) (block_eq_zero_of_eq W V β hβ t)))
    (extendByZeroBetweenSubtypes (S := Ol p) (fun i => β i < t) (fun i => β i < t + 1)) (subtypeRestrict (S := Ol p) (fun i => β i = t) (fun i => β i < t + 1) hE)
    ?_ ?_ ?_ (subtypeRestrict (S := Ol p) (fun i => β i < t) (fun i => β i < t + 1) hD)
    (extendByZeroBetweenSubtypes (S := Ol p) (fun i => β i = t) (fun i => β i < t + 1)) ?_ ?_ ?_) n A B hA hB
  · intro γ v
    rw [blk_apply, blk_apply]
    refine inc_mulVec (R := Ok p k) _ _ hD _ _ (fun i j hi hj => ?_) v
    by_cases hi' : β i < t
    · rw [if_pos hi']
    · rw [if_neg hi', Matrix.map_apply, block_eq_zero_of_lt W V β hβ t γ i j hj hi', map_zero]
  · intro γ v
    rw [blk_apply, blk_apply]
    refine res_mulVec (R := Ok p k) _ _ hE _ _ (fun i j hi hj => ?_) v
    by_cases hj' : β j = t
    · rw [if_pos hj', Matrix.map_apply, Matrix.map_apply, (hβ γ i j).1 (by omega)]
    · rw [if_neg hj', Matrix.map_apply, (hβ γ i j).2.2 (by omega), map_zero]
  · intro x
    funext i
    show (if h : β i.1 < t then x ⟨i.1, h⟩ else 0) = 0
    exact dif_neg (by have h := i.2; omega)
  · intro x
    funext i
    show (if h : β i.1 < t then x ⟨i.1, h⟩ else 0) = x i
    rw [dif_pos i.2]
  · intro x
    funext i
    show (if h : β i.1 = t then x ⟨i.1, h⟩ else 0) = x i
    rw [dif_pos i.2]
  · intro x
    funext i
    show (if h : β i.1 < t then x ⟨i.1, hD _ h⟩ else 0) + (if h : β i.1 = t then x ⟨i.1, hE _ h⟩ else 0) = x i
    by_cases h1 : β i.1 < t
    · rw [dif_pos h1, dif_neg (by omega), add_zero]
    · rw [dif_neg h1, dif_pos (by have h := i.2; omega), zero_add]

theorem card_step (t : ℕ) :
    Fintype.card {i // β i < t} + Fintype.card {i // β i = t} ≤ Fintype.card {i // β i < t + 1} := by
  rw [← Fintype.card_sum]
  refine Fintype.card_le_of_injective (Sum.elim (fun i => (⟨i.1, by have h := i.2; omega⟩ : {i // β i < t + 1}))
    (fun i => ⟨i.1, by have h := i.2; omega⟩)) ?_
  rintro (⟨x, hx⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩) h <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h
  · subst h; rfl
  · subst h; omega
  · subst h; omega
  · subst h; rfl

theorem kill_all (hβ : ∀ γ i j, (β i = β j → W γ i j = V γ i j) ∧ (β i ≠ β j → V γ i j = 0) ∧ (β j < β i → W γ i j = 0))
    (I : Ideal T) (k n : ℕ) (hV : Kills I (coefficientCohomology a (mRep p k V) ι n)) : ∀ t,
    Kills (I ^ (Fintype.card {i // β i < t} + 1)) (coefficientCohomology a (mRep p k (blockM W (fun i => β i < t) (block_eq_zero_of_lt W V β hβ t))) ι n)
  | 0 => fun s _ z => ShortExactAnnihilation.kill_sub _ (fun v w => ArithmeticGroupCohomology.Fn.ext (a := a) fun g => funext fun (i : {i // β i < 0}) =>
      (Nat.not_lt_zero _ i.2).elim) n s trivial z
  | t + 1 => by
    have h := kill_step a ι W V β hβ k n t _ _ (kill_all hβ I k n hV t) (BlockTriangularLevelVanishing.kill_level a ι W V β hβ I k n hV t)
    rw [← pow_add] at h
    have hc := card_step β t
    exact fun s hs z => h s (Ideal.pow_le_pow_right (by omega) hs) z

theorem kills_pow_card_succ_cohW (hβ : ∀ γ i j, (β i = β j → W γ i j = V γ i j) ∧ (β i ≠ β j → V γ i j = 0) ∧ (β j < β i → W γ i j = 0))
    (I : Ideal T) (k n : ℕ) (hV : Kills I (coefficientCohomology a (mRep p k V) ι n)) :
    Kills (I ^ (Fintype.card δ + 1)) (coefficientCohomology a (mRep p k W) ι n) := by
  obtain ⟨t, hall⟩ : ∃ t, ∀ i, β i < t :=
    ⟨_, fun i => Nat.lt_succ_of_le (Finset.le_sup (f := β) (Finset.mem_univ i))⟩
  have h := kill_all a ι W V β hβ I k n hV t
  have h2 : Kills (I ^ (Fintype.card δ + 1)) (coefficientCohomology a (mRep p k (blockM W (fun i => β i < t) (block_eq_zero_of_lt W V β hβ t))) ι n) :=
    fun s hs z => h s (Ideal.pow_le_pow_right (by have := Fintype.card_subtype_le (fun i => β i < t); omega) hs) z
  intro s hs z
  have := SplitAnnihilationAdditivity.kill_split a ι (mRep p k W) (fun _ : Unit => mRep p k (blockM W (fun i => β i < t) (block_eq_zero_of_lt W V β hβ t)))
    (fun _ => restrictToSubtype (S := Ol p) (fun i => β i < t)) (fun _ => extendByZeroSubtype (S := Ol p) (fun i => β i < t)) ?_ ?_ 1 ?_ _ n
    (fun _ => h2) s hs z
  · rwa [map_one, one_mul] at this
  · intro _ γ v
    rw [flaggedMatrixRep_apply, blk_apply]
    exact restrictToSubtype_mulVec (R := Ok p k) _ _ _ (fun i j hi => by rw [if_pos (hall j)]) v
  · intro _ γ v
    rw [blk_apply, flaggedMatrixRep_apply]
    exact ext_mulVec (R := Ok p k) _ _ _ (fun i j hj => by rw [if_pos (hall i)]) v
  · intro v
    refine funext fun i => ?_
    simp [restrictToSubtype, extendByZeroSubtype_apply, hall i]

end NonPolarizableAndCovers.J.BlockDevissageAnnihilation
end
end
section
open scoped Matrix Classical
open MvPolynomial
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J.CauchyBinetCommonDenominator
open Matrix Finset
section cb
variable {K : Type} [CommRing K] {r R : ℕ}
theorem det_mul_eq_sum_fun_submatrix (A : Matrix (Fin r) (Fin R) K) (B : Matrix (Fin R) (Fin r) K) :
    (A * B).det = ∑ f : Fin r → Fin R, (∏ j, B (f j) j) * (A.submatrix id f).det := by
  simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun σ _ => ?_
  simp only [Finset.prod_mul_distrib, Matrix.submatrix_apply, id]
  ring
def increasingCompPerm (x : Inc r R × Equiv.Perm (Fin r)) : Fin r → Fin R := x.1.1 ∘ x.2
theorem increasingCompPerm_injective : Function.Injective (increasingCompPerm (r := r) (R := R)) := by
  rintro ⟨⟨g, hg⟩, σ⟩ ⟨⟨g', hg'⟩, σ'⟩ h
  simp only [increasingCompPerm] at h
  have hr : Set.range g = Set.range g' := by
    rw [← σ.surjective.range_comp g, ← σ'.surjective.range_comp g', h]
  have hgg : g = g' := (hg.range_inj hg').1 hr
  subst hgg
  have : σ = σ' := Equiv.ext fun j => hg.injective (congrFun h j)
  subst this; rfl
theorem exists_increasingCompPerm_eq (f : Fin r → Fin R) (hf : Function.Injective f) : ∃ x, increasingCompPerm x = f := by
  have hs : (Finset.univ.image f).card = r := by rw [Finset.card_image_of_injective _ hf]; simp
  have hmem : ∀ j, ∃ k, (Finset.univ.image f).orderEmbOfFin hs k = f j := fun j => by
    have : f j ∈ Set.range ((Finset.univ.image f).orderEmbOfFin hs) := by
      rw [Finset.range_orderEmbOfFin]; simp
    exact this
  choose σf hσf using hmem
  have hσi : Function.Injective σf := fun a b h => hf (by rw [← hσf a, ← hσf b, h])
  refine ⟨(⟨_, ((Finset.univ.image f).orderEmbOfFin hs).strictMono⟩,
    Equiv.ofBijective σf (Finite.injective_iff_bijective.mp hσi)), funext fun j => ?_⟩
  simp [increasingCompPerm, hσf]
theorem cauchy_binet_increasing (A : Matrix (Fin r) (Fin R) K) (B : Matrix (Fin R) (Fin r) K) :
    (A * B).det = ∑ g : Inc r R, (A.submatrix id g.1).det * (B.submatrix g.1 id).det := by
  let F : (Fin r → Fin R) → K := fun f => (∏ j, B (f j) j) * (A.submatrix id f).det
  have h1 : ∑ g : Inc r R, (A.submatrix id g.1).det * (B.submatrix g.1 id).det =
      ∑ x : Inc r R × Equiv.Perm (Fin r), F (increasingCompPerm x) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Matrix.det_apply' (B.submatrix g.1 id), Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [F, increasingCompPerm]
    rw [show A.submatrix id (g.1 ∘ σ) = (A.submatrix id g.1).submatrix id σ from rfl, Matrix.det_permute']
    simp only [Matrix.submatrix_apply, id, Function.comp]
    ring
  rw [h1, det_mul_eq_sum_fun_submatrix, ← Finset.sum_image (fun x _ y _ h => increasingCompPerm_injective h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro f _ hf
  have hni : ¬ Function.Injective f := fun hi => hf (by
    obtain ⟨x, hx⟩ := exists_increasingCompPerm_eq f hi; exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, f a = f b ∧ a ≠ b := by
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨a, b, h, h'⟩ := hni; exact ⟨a, b, h, h'⟩
  show (∏ j, B (f j) j) * (A.submatrix id f).det = 0
  rw [Matrix.det_zero_of_column_eq hne (fun i => by simp [hab]), mul_zero]
theorem det_sub_one (e e' : Inc r R) :
    ((1 : Matrix (Fin R) (Fin R) K).submatrix e.1 e'.1).det = if e = e' then 1 else 0 := by
  by_cases h : e = e'
  · subst h; rw [if_pos rfl, Matrix.submatrix_one _ e.2.injective, Matrix.det_one]
  rw [if_neg h]
  obtain ⟨k, hk⟩ : ∃ k, ∀ l, e.1 k ≠ e'.1 l := by
    by_contra hc
    push Not at hc
    apply h
    have hsub : Finset.univ.image e.1 ⊆ Finset.univ.image e'.1 := by
      intro y hy
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨l, hl⟩ := hc k
      exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, hl.symm⟩
    have hc1 : (Finset.univ.image e.1).card = r := by rw [Finset.card_image_of_injective _ e.2.injective]; simp
    have hc2 : (Finset.univ.image e'.1).card = r := by rw [Finset.card_image_of_injective _ e'.2.injective]; simp
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hc1, hc2])
    have hr : Set.range e.1 = Set.range e'.1 := by
      have := congrArg (fun s : Finset (Fin R) => (s : Set (Fin R))) heq
      simpa [Finset.coe_image] using this
    exact Subtype.ext ((e.2.range_inj e'.2).1 hr)
  exact Matrix.det_eq_zero_of_row_eq_zero k fun l => by simp [hk l]
end cb
section cmp
variable {K : Type} [CommRing K] {G : Type} [Group G] {δ : Type} [Fintype δ] [DecidableEq δ] {R : ℕ}
def inverseCompoundTensor (A : G →* Matrix (Fin R) (Fin R) K) (V : G →* Matrix δ δ K) (r : ℕ) :
    G →* Matrix (Inc r R × δ) (Inc r R × δ) K where
  toFun x := fun a b => ((A x⁻¹).submatrix b.1.1 a.1.1).det * V x a.2 b.2
  map_one' := by
    ext ⟨e', i⟩ ⟨e, j⟩
    simp only [inv_one, map_one, det_sub_one, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : e' = e <;> by_cases h2 : i = j <;> simp [h1, h2, eq_comm]
  map_mul' x y := by
    ext a b
    show _ = ∑ c : Inc r R × δ, (((A x⁻¹).submatrix c.1.1 a.1.1).det * V x a.2 c.2) *
      (((A y⁻¹).submatrix b.1.1 c.1.1).det * V y c.2 b.2)
    rw [Fintype.sum_prod_type]
    simp only [_root_.mul_inv_rev, map_mul]
    have e1 : (A y⁻¹ * A x⁻¹).submatrix b.1.1 a.1.1 = (A y⁻¹).submatrix b.1.1 id * (A x⁻¹).submatrix id a.1.1 := by
      ext i j; simp [Matrix.mul_apply]
    rw [e1, cauchy_binet_increasing, Matrix.mul_apply, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp]
    ring
theorem inverseCompoundTensor_apply (A : G →* Matrix (Fin R) (Fin R) K) (V : G →* Matrix δ δ K) (r : ℕ) (x : G) (e' : Inc r R) (i : δ)
    (e : Inc r R) (j : δ) : inverseCompoundTensor A V r x (e', i) (e, j) = ((A x⁻¹).submatrix e.1 e'.1).det * V x i j := rfl
end cmp
section inv
variable {σ α : Type} {K : Type} [CommRing K]
theorem inv_poly (u v : α → σ → K) (d : α → K) (Dp : MvPolynomial σ K) (hD : ∀ x, d x = eval (v x) Dp)
    (gs : σ → MvPolynomial σ K) (hg : ∀ x s, u x s * d x = eval (v x) (gs s)) (P : MvPolynomial σ K) :
    ∃ (k : ℕ) (Q : MvPolynomial σ K), ∀ x, eval (u x) P * d x ^ k = eval (v x) Q := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun x => by simp⟩
  | add p q hp hq =>
    obtain ⟨k1, Q1, h1⟩ := hp
    obtain ⟨k2, Q2, h2⟩ := hq
    refine ⟨k1 + k2, Q1 * Dp ^ k2 + Q2 * Dp ^ k1, fun x => ?_⟩
    rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hD, ← h1, ← h2]; ring
  | mul_X p s hp =>
    obtain ⟨k, Q, h⟩ := hp
    refine ⟨k + 1, Q * gs s, fun x => ?_⟩
    rw [map_mul, map_mul, eval_X, ← h, ← hg]; ring
theorem unif {ι : Type} [Fintype ι] (v : α → σ → K) (d : α → K) (Dp : MvPolynomial σ K) (hD : ∀ x, d x = eval (v x) Dp)
    (f : ι → α → K) (h : ∀ i, ∃ (k : ℕ) (Q : MvPolynomial σ K), ∀ x, f i x * d x ^ k = eval (v x) Q) :
    ∃ (m : ℕ) (Q : ι → MvPolynomial σ K), ∀ i x, f i x * d x ^ m = eval (v x) (Q i) := by
  choose k Q hQ using h
  refine ⟨Finset.univ.sup k, fun i => Q i * Dp ^ (Finset.univ.sup k - k i), fun i x => ?_⟩
  have hk : k i ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ i)
  rw [map_mul, map_pow, ← hD, ← hQ, mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
end inv
end NonPolarizableAndCovers.J.CauchyBinetCommonDenominator
end
end
section
open scoped NumberField Matrix Classical
open MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLq)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J.ProductGLCoordinateRing
open Matrix Finset NonPolarizableAndCovers.J.CauchyBinetCommonDenominator
section pts
variable {T : Type} [Fintype T] [DecidableEq T] {b c : ℕ}
abbrev BlockPairVariables (T : Type) (b c : ℕ) : Type := (T × Fin b × Fin b) ⊕ (T × Fin c × Fin c)
abbrev GeneralLinearFamilyPairs (T : Type) (b c : ℕ) : Type := (T → GL (Fin b) ℂ) × (T → GL (Fin c) ℂ)
def pt (x : GeneralLinearFamilyPairs T b c) : BlockPairVariables T b c → ℂ := Sum.elim (fun z => (x.1 z.1).val z.2.1 z.2.2) fun z => (x.2 z.1).val z.2.1 z.2.2
def dt (x : GeneralLinearFamilyPairs T b c) : ℂ := (∏ τ, (x.1 τ).val.det) * ∏ τ, (x.2 τ).val.det
def LeftVariableMatrix (T : Type) (c : ℕ) (τ : T) : Matrix (Fin b) (Fin b) (MvPolynomial (BlockPairVariables T b c) ℂ) := fun i j => X (Sum.inl (τ, i, j))
def RightVariableMatrix (T : Type) (b : ℕ) (τ : T) : Matrix (Fin c) (Fin c) (MvPolynomial (BlockPairVariables T b c) ℂ) := fun i j => X (Sum.inr (τ, i, j))
def GenericDeterminantProduct (T : Type) [Fintype T] (b c : ℕ) : MvPolynomial (BlockPairVariables T b c) ℂ := (∏ τ, (LeftVariableMatrix T c τ).det) * ∏ τ, (RightVariableMatrix T b τ).det
theorem mapMatrix_eval_leftVariableMatrix (x : GeneralLinearFamilyPairs T b c) (τ : T) : (eval (pt x)).mapMatrix (LeftVariableMatrix T c τ) = (x.1 τ).val := by
  ext i j; simp [LeftVariableMatrix, pt]
theorem mapMatrix_eval_rightVariableMatrix (x : GeneralLinearFamilyPairs T b c) (τ : T) : (eval (pt x)).mapMatrix (RightVariableMatrix T b τ) = (x.2 τ).val := by
  ext i j; simp [RightVariableMatrix, pt]
theorem eval_det_leftVariableMatrix (x : GeneralLinearFamilyPairs T b c) (τ : T) : eval (pt x) (LeftVariableMatrix T c τ).det = (x.1 τ).val.det := by
  rw [RingHom.map_det, mapMatrix_eval_leftVariableMatrix]
theorem eval_det_rightVariableMatrix (x : GeneralLinearFamilyPairs T b c) (τ : T) : eval (pt x) (RightVariableMatrix T b τ).det = (x.2 τ).val.det := by
  rw [RingHom.map_det, mapMatrix_eval_rightVariableMatrix]
theorem eval_adjugate_leftVariableMatrix (x : GeneralLinearFamilyPairs T b c) (τ : T) (i j : Fin b) : eval (pt x) ((LeftVariableMatrix T c τ).adjugate i j) = (x.1 τ).val.adjugate i j := by
  rw [← mapMatrix_eval_leftVariableMatrix x τ, ← RingHom.map_adjugate]; rfl
theorem eval_adjugate_rightVariableMatrix (x : GeneralLinearFamilyPairs T b c) (τ : T) (i j : Fin c) : eval (pt x) ((RightVariableMatrix T b τ).adjugate i j) = (x.2 τ).val.adjugate i j := by
  rw [← mapMatrix_eval_rightVariableMatrix x τ, ← RingHom.map_adjugate]; rfl
theorem ev_Dp (x : GeneralLinearFamilyPairs T b c) : dt x = eval (pt x) (GenericDeterminantProduct T b c) := by
  simp only [GenericDeterminantProduct, dt, map_mul, map_prod, eval_det_leftVariableMatrix, eval_det_rightVariableMatrix]
theorem gl_inv {n : ℕ} (g : GL (Fin n) ℂ) (i j : Fin n) : (g⁻¹).val i j * g.val.det = g.val.adjugate i j := by
  have hu : IsUnit g.val.det := (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, mul_comm, ← mul_assoc,
    Ring.mul_inverse_cancel _ hu, one_mul]
theorem gl_det_inv {n : ℕ} (g : GL (Fin n) ℂ) : (g⁻¹).val.det * g.val.det = 1 := by
  rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
theorem dt_inv_mul_dt (x : GeneralLinearFamilyPairs T b c) : dt x⁻¹ * dt x = 1 := by
  have e : dt x⁻¹ * dt x = (∏ τ, ((x.1 τ)⁻¹.val.det * (x.1 τ).val.det)) * ∏ τ, ((x.2 τ)⁻¹.val.det * (x.2 τ).val.det) := by
    show (∏ τ, ((x.1 τ)⁻¹).val.det) * (∏ τ, ((x.2 τ)⁻¹).val.det) * ((∏ τ, (x.1 τ).val.det) * ∏ τ, (x.2 τ).val.det) = _
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
  rw [e]; simp only [gl_det_inv, Finset.prod_const_one, mul_one]
def gs (T : Type) [Fintype T] [DecidableEq T] (b c : ℕ) : BlockPairVariables T b c → MvPolynomial (BlockPairVariables T b c) ℂ :=
  Sum.elim (fun z => (LeftVariableMatrix T c z.1).adjugate z.2.1 z.2.2 * (∏ τ ∈ univ.erase z.1, (LeftVariableMatrix T c τ).det) * ∏ τ, (RightVariableMatrix T b τ).det)
    fun z => (∏ τ, (LeftVariableMatrix T c τ).det) * ((RightVariableMatrix T b z.1).adjugate z.2.1 z.2.2 * ∏ τ ∈ univ.erase z.1, (RightVariableMatrix T b τ).det)
theorem pt_inv_mul_dt_eq_eval_gs (x : GeneralLinearFamilyPairs T b c) (s : BlockPairVariables T b c) : pt x⁻¹ s * dt x = eval (pt x) (gs T b c s) := by
  rcases s with ⟨τ, i, j⟩ | ⟨τ, i, j⟩
  · show ((x.1 τ)⁻¹).val i j * dt x = _
    simp only [gs, Sum.elim_inl, map_mul, map_prod, eval_adjugate_leftVariableMatrix, eval_det_leftVariableMatrix, eval_det_rightVariableMatrix, dt]
    rw [← Finset.mul_prod_erase univ (fun τ => (x.1 τ).val.det) (mem_univ τ), ← gl_inv]; ring
  · show ((x.2 τ)⁻¹).val i j * dt x = _
    simp only [gs, Sum.elim_inr, map_mul, map_prod, eval_adjugate_rightVariableMatrix, eval_det_leftVariableMatrix, eval_det_rightVariableMatrix, dt]
    rw [← Finset.mul_prod_erase univ (fun τ => (x.2 τ).val.det) (mem_univ τ), ← gl_inv]; ring
theorem inv_pt (P : MvPolynomial (BlockPairVariables T b c) ℂ) :
    ∃ (k : ℕ) (Q : MvPolynomial (BlockPairVariables T b c) ℂ), ∀ x : GeneralLinearFamilyPairs T b c, eval (pt x⁻¹) P * dt x ^ k = eval (pt x) Q :=
  inv_poly (fun x => pt x⁻¹) pt dt (GenericDeterminantProduct T b c) ev_Dp (gs T b c) pt_inv_mul_dt_eq_eval_gs P
end pts
end NonPolarizableAndCovers.J.ProductGLCoordinateRing
end
end
section
open scoped NumberField Matrix Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J.CompoundMatrixPolynomialEntries
open Matrix Finset NonPolarizableAndCovers.J.CauchyBinetCommonDenominator NonPolarizableAndCovers.J.ProductGLCoordinateRing
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
def iO : Ol p →+* ℂ := ι.toRingHom.comp (Ol p).toSubring.subtype
theorem cpt_one {n : ℕ} : NonPolarizableAndCovers.J.cpt (1 : GLq F n) = 1 := funext fun τ => by simp [NonPolarizableAndCovers.J.cpt]
theorem cpt_inv {n : ℕ} (g : GLq F n) : NonPolarizableAndCovers.J.cpt g⁻¹ = (NonPolarizableAndCovers.J.cpt g)⁻¹ := funext fun τ => by simp [NonPolarizableAndCovers.J.cpt]
variable {a : Pl F} {b c : ℕ} {Γ₁ : Subgroup (GLq F b)} {Γ₂ : Subgroup (GLq F c)} {δ : Type} [Fintype δ] [DecidableEq δ]
theorem isAlgebraicLatticeAt_comp_inl (V : Γ₁ × Γ₂ →* Matrix δ δ (Ol p)) (hV : IsAlgebraicLatticeProdAt ι a V) : IsAlgebraicLatticeAt ι a (V.comp (MonoidHom.inl _ _)) := by
  obtain ⟨R, m, P, hP, h1, h2⟩ := hV
  refine ⟨R.comp (MonoidHom.inl _ _), m, fun i j => bind₁ (Sum.elim X fun z => if z.2.1 = z.2.2 then 1 else 0) (P i j),
    fun x i j => ?_, fun x hx => h1 _ fun τ hτ => ⟨hx τ hτ, rfl⟩, fun γ => ?_⟩
  · have e := hP (x, 1) i j
    have h1d : (∏ τ, ((1 : (F →+* ℂ) → GL (Fin c) ℂ) τ).val.det) = 1 := by simp
    rw [h1d, mul_one] at e
    rw [MonoidHom.comp_apply, MonoidHom.inl_apply, e]
    rw [show eval (fun z => (x z.1).val z.2.1 z.2.2) (bind₁ (Sum.elim X fun z => if z.2.1 = z.2.2 then (1 : MvPolynomial _ ℂ) else 0) (P i j)) =
      eval (fun s => eval (fun z => (x z.1).val z.2.1 z.2.2) (Sum.elim X (fun z => if z.2.1 = z.2.2 then (1 : MvPolynomial _ ℂ) else 0) s)) (P i j)
      from eval₂Hom_bind₁ _ _ _ _]
    congr 1
    congr 1
    funext s
    rcases s with s | s
    · simp
    · simp [Matrix.one_apply]
  · have e := h2 (γ, 1)
    rw [MonoidHom.comp_apply, MonoidHom.inl_apply, e, MonoidHom.comp_apply, MonoidHom.inl_apply]
    show R (NonPolarizableAndCovers.J.cpt γ.1, NonPolarizableAndCovers.J.cpt ((1 : Γ₂) : GLq F c)) = R (NonPolarizableAndCovers.J.cpt γ.1, 1)
    rw [OneMemClass.coe_one, cpt_one]
theorem isAlgebraicLatticeAt_comp_inr (V : Γ₁ × Γ₂ →* Matrix δ δ (Ol p)) (hV : IsAlgebraicLatticeProdAt ι a V) : IsAlgebraicLatticeAt ι a (V.comp (MonoidHom.inr _ _)) := by
  obtain ⟨R, m, P, hP, h1, h2⟩ := hV
  refine ⟨R.comp (MonoidHom.inr _ _), m, fun i j => bind₁ (Sum.elim (fun z => if z.2.1 = z.2.2 then 1 else 0) X) (P i j),
    fun x i j => ?_, fun x hx => h1 _ fun τ hτ => ⟨rfl, hx τ hτ⟩, fun γ => ?_⟩
  · have e := hP (1, x) i j
    have h1d : (∏ τ, ((1 : (F →+* ℂ) → GL (Fin b) ℂ) τ).val.det) = 1 := by simp
    rw [h1d, one_mul] at e
    rw [MonoidHom.comp_apply, MonoidHom.inr_apply, e]
    rw [show eval (fun z => (x z.1).val z.2.1 z.2.2) (bind₁ (Sum.elim (fun z => if z.2.1 = z.2.2 then (1 : MvPolynomial _ ℂ) else 0) X) (P i j)) =
      eval (fun s => eval (fun z => (x z.1).val z.2.1 z.2.2) (Sum.elim (fun z => if z.2.1 = z.2.2 then (1 : MvPolynomial _ ℂ) else 0) X s)) (P i j)
      from eval₂Hom_bind₁ _ _ _ _]
    congr 1
    congr 1
    funext s
    rcases s with s | s
    · simp [Matrix.one_apply]
    · simp
  · have e := h2 (1, γ)
    rw [MonoidHom.comp_apply, MonoidHom.inr_apply, e, MonoidHom.comp_apply, MonoidHom.inr_apply]
    show R (NonPolarizableAndCovers.J.cpt ((1 : Γ₁) : GLq F b), NonPolarizableAndCovers.J.cpt γ.1) = R (1, NonPolarizableAndCovers.J.cpt γ.1)
    rw [OneMemClass.coe_one, cpt_one]
theorem cmp_poly {T : Type} [Fintype T] [DecidableEq T] {R r : ℕ} (RA : GeneralLinearFamilyPairs T b c →* Matrix (Fin R) (Fin R) ℂ)
    (RV : GeneralLinearFamilyPairs T b c →* Matrix δ δ ℂ) (mA mV : ℕ) (PA : Fin R → Fin R → MvPolynomial (BlockPairVariables T b c) ℂ)
    (PV : δ → δ → MvPolynomial (BlockPairVariables T b c) ℂ) (hPA' : ∀ x i j, RA x i j * dt x ^ mA = eval (pt x) (PA i j))
    (hPV' : ∀ x i j, RV x i j * dt x ^ mV = eval (pt x) (PV i j)) :
    ∃ (m : ℕ) (Q : (Inc r R × δ) → (Inc r R × δ) → MvPolynomial (BlockPairVariables T b c) ℂ),
      ∀ x a b, inverseCompoundTensor RA RV r x a b * dt x ^ m = eval (pt x) (Q a b) := by
  have key : ∀ idx : (Inc r R × δ) × (Inc r R × δ), ∃ (k : ℕ) (Q : MvPolynomial (BlockPairVariables T b c) ℂ),
      ∀ x, inverseCompoundTensor RA RV r x idx.1 idx.2 * dt x ^ k = eval (pt x) Q := by
    rintro ⟨⟨e', i⟩, ⟨e, j⟩⟩
    obtain ⟨k, Q, hQ⟩ := inv_pt (T := T) (b := b) (c := c) (Matrix.det (Matrix.of fun k l => PA (e.1 k) (e'.1 l)))
    refine ⟨k + mV, Q * GenericDeterminantProduct T b c ^ (mA * r) * PV i j, fun x => ?_⟩
    have hent : (RA x⁻¹).submatrix e.1 e'.1 =
        (dt x ^ mA) • (eval (pt x⁻¹)).mapMatrix (Matrix.of fun k l => PA (e.1 k) (e'.1 l)) := by
      ext k l
      show RA x⁻¹ (e.1 k) (e'.1 l) = dt x ^ mA * eval (pt x⁻¹) (PA (e.1 k) (e'.1 l))
      rw [← hPA' x⁻¹]
      calc RA x⁻¹ (e.1 k) (e'.1 l) = RA x⁻¹ (e.1 k) (e'.1 l) * (dt x⁻¹ * dt x) ^ mA := by
            rw [dt_inv_mul_dt, one_pow, mul_one]
        _ = _ := by ring
    have hd : ((RA x⁻¹).submatrix e.1 e'.1).det = dt x ^ (mA * r) * eval (pt x⁻¹) (Matrix.det (Matrix.of fun k l => PA (e.1 k) (e'.1 l))) := by
      rw [hent, Matrix.det_smul, Fintype.card_fin, ← pow_mul, RingHom.map_det]
    dsimp only
    rw [inverseCompoundTensor_apply]
    rw [hd, map_mul, map_mul, map_pow, ← ev_Dp, ← hQ, ← hPV', pow_add]
    ring
  obtain ⟨m, Q', hQ'⟩ := unif (α := GeneralLinearFamilyPairs T b c) (σ := BlockPairVariables T b c) (K := ℂ) (ι := (Inc r R × δ) × (Inc r R × δ)) pt dt (GenericDeterminantProduct T b c) ev_Dp
    (fun idx x => inverseCompoundTensor RA RV r x idx.1 idx.2) key
  exact ⟨m, fun a b => Q' (a, b), fun x a b => hQ' (a, b) x⟩
end NonPolarizableAndCovers.J.CompoundMatrixPolynomialEntries
end
end
section
open scoped NumberField Matrix Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J.CompoundMatrixAlgebraicity
open Matrix Finset NonPolarizableAndCovers.J.CauchyBinetCommonDenominator NonPolarizableAndCovers.J.ProductGLCoordinateRing NonPolarizableAndCovers.J.CompoundMatrixPolynomialEntries
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
variable {a : Pl F} {b c : ℕ} {Γ₁ : Subgroup (GLq F b)} {Γ₂ : Subgroup (GLq F c)} {δ : Type} [Fintype δ] [DecidableEq δ]
theorem cmp_triv {T : Type} {R r : ℕ} (RA : GeneralLinearFamilyPairs T b c →* Matrix (Fin R) (Fin R) ℂ) (RV : GeneralLinearFamilyPairs T b c →* Matrix δ δ ℂ) (x : GeneralLinearFamilyPairs T b c)
    (hi : RA x⁻¹ = 1) (hv : RV x = 1) : inverseCompoundTensor RA RV r x = 1 := by
  rw [← map_one (inverseCompoundTensor RA RV r)]
  ext ⟨e', i⟩ ⟨e, j⟩
  rw [inverseCompoundTensor_apply, inverseCompoundTensor_apply, hi, hv, inv_one, map_one, map_one]
theorem isAlgebraicLatticeProdAt_inverseCompoundTensor (V : Γ₁ × Γ₂ →* Matrix δ δ (Ol p)) (hV : IsAlgebraicLatticeProdAt ι a V) (R r : ℕ)
    (A : Γ₁ × Γ₂ →* Matrix (Fin R) (Fin R) (Ol p)) (hA : IsAlgebraicLatticeProdAt ι a A) : IsAlgebraicLatticeProdAt ι a (inverseCompoundTensor A V r) := by
  obtain ⟨RV, mV, PV, hPV, hV1, hV2⟩ := hV
  obtain ⟨RA, mA, PA, hPA, hA1, hA2⟩ := hA
  obtain ⟨m, Q, hQ⟩ := cmp_poly (r := r) RA RV mA mV PA PV hPA hPV
  refine ⟨inverseCompoundTensor RA RV r, m, Q, hQ, fun x hx => cmp_triv RA RV x
    (hA1 x⁻¹ fun τ hτ => by obtain ⟨h1, h2⟩ := hx τ hτ; exact ⟨by simp [h1], by simp [h2]⟩) (hV1 x hx), fun γ => ?_⟩
  have hA2' : ∀ γ, (A γ).map (iO ι) = RA (NonPolarizableAndCovers.J.cpt γ.1.1, NonPolarizableAndCovers.J.cpt γ.2.1) := hA2
  have hV2' : ∀ γ, (V γ).map (iO ι) = RV (NonPolarizableAndCovers.J.cpt γ.1.1, NonPolarizableAndCovers.J.cpt γ.2.1) := hV2
  have hg : ((NonPolarizableAndCovers.J.cpt (γ⁻¹).1.1, NonPolarizableAndCovers.J.cpt (γ⁻¹).2.1) : GeneralLinearFamilyPairs (F →+* ℂ) b c) = (NonPolarizableAndCovers.J.cpt γ.1.1, NonPolarizableAndCovers.J.cpt γ.2.1)⁻¹ :=
    Prod.ext (by simp [cpt_inv]) (by simp [cpt_inv])
  ext ⟨e', i⟩ ⟨e, j⟩
  rw [Matrix.map_apply, inverseCompoundTensor_apply, inverseCompoundTensor_apply]
  show (iO ι) (((A γ⁻¹).submatrix e.1 e'.1).det * V γ i j) = _
  have hv := congrFun (congrFun (hV2' γ) i) j
  rw [Matrix.map_apply] at hv
  rw [map_mul, RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, hA2' γ⁻¹, hg, hv]
theorem algebraicLatticeClosure : AlgebraicLatticeClosure₂ := by
  intro F _ _ p _ ι S a _ _ _ b c Γ₁ Γ₂ δ _ _ V hV
  exact ⟨isAlgebraicLatticeAt_comp_inl ι V hV, isAlgebraicLatticeAt_comp_inr ι V hV, fun R r A hA => ⟨inverseCompoundTensor A V r, isAlgebraicLatticeProdAt_inverseCompoundTensor ι V hV R r A hA,
    fun x e' i e j => inverseCompoundTensor_apply A V r x e' i e j⟩⟩
end NonPolarizableAndCovers.J.CompoundMatrixAlgebraicity
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
theorem algebraicLatticeClosure_holds : NonPolarizableAndCovers.J.AlgebraicLatticeClosure₂ := NonPolarizableAndCovers.J.CompoundMatrixAlgebraicity.algebraicLatticeClosure
end NonPolarizableAndCovers.J
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa)
open WeightedShifting (HeckeRingGLAwayS LeviHeckeRing hyperspecialAwayLevel IxG)
noncomputable section
namespace NonPolarizableAndCovers.J
namespace SatakePartAnnihilation
theorem sat_part (hSat : WeightedShifting.GlobalSatakeParabolic) {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {b c : ℕ}
    {S : Finset (Pl F)} (hp : UnitaryTraceFormula.ovP F p ⊆ S) (A : (hyperspecialAwayLevel p (b + c) S).Act (HeckeRingGLAwayS p (b + c) S))
    (A₁ : (hyperspecialAwayLevel p b S).Act (HeckeRingGLAwayS p b S)) (A₂ : (hyperspecialAwayLevel p c S).Act (HeckeRingGLAwayS p c S)) (hA : WeightedShifting.IsSphG p A) (hA₁ : WeightedShifting.IsSphG p A₁)
    (hA₂ : WeightedShifting.IsSphG p A₂) :
    ((hyperspecialAwayLevel p (b + c) S).K.comap (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (b + c) b).subtype).map (AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks _ b c) =
      (hyperspecialAwayLevel p b S).K.prod (hyperspecialAwayLevel p c S).K ∧
    ∃ o : HeckeRingGLAwayS p (b + c) S → MonoidAlgebra (Ol p) (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (b + c) b),
      (∀ t, A.op t - MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (b + c) b).subtype (o t) ∈ (hyperspecialAwayLevel p (b + c) S).ideal) ∧
      ∀ t, (WeightedShifting.ProductHeckeAction.prodAct (K₁ := (hyperspecialAwayLevel p b S).K) (K₂ := (hyperspecialAwayLevel p c S).K) A₁ A₂).op (WeightedShifting.parabolicSatake p b c S t) -
        MonoidAlgebra.mapDomain (AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks _ b c) (o t) ∈ (Level.triv (Ol p) ((hyperspecialAwayLevel p b S).K.prod (hyperspecialAwayLevel p c S).K)).ideal := by
  let B := WeightedShifting.ProductHeckeAction.prodAct (K₁ := (hyperspecialAwayLevel p b S).K) (K₂ := (hyperspecialAwayLevel p c S).K) A₁ A₂
  have g₁ : ∀ x : IxG b S, B.op (X (Sum.inl x)) - MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (ArithmeticGroupCohomology.dbl (Ol p) (ArithmeticGroupCohomology.localToAdelicGL x.1.1)
      (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin b)) (if x.2.2 then UnitaryTraceFormula.tk x.1.1 b x.2.1 else (UnitaryTraceFormula.tk x.1.1 b x.2.1)⁻¹)) ∈
      (Level.triv (Ol p) ((hyperspecialAwayLevel p b S).K.prod (hyperspecialAwayLevel p c S).K)).ideal := fun x => by
    have h1 := WeightedShifting.ProductHeckeAction.prodAct_inl (K₁ := (hyperspecialAwayLevel p b S).K) (K₂ := (hyperspecialAwayLevel p c S).K) A₁ A₂ (X x)
    have h2 := WeightedShifting.ProductHeckeAlgebra.il_mem_prod_ideal (hyperspecialAwayLevel p b S).K (hyperspecialAwayLevel p c S).K (hA₁ x)
    rw [rename_X] at h1
    convert add_mem h1 h2 using 1
    rw [map_sub]; simp only [WeightedShifting.ProductHeckeAlgebra.monoidAlgebraInl_apply]; abel
  have g₂ : ∀ x : IxG c S, B.op (X (Sum.inr x)) - MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (ArithmeticGroupCohomology.dbl (Ol p) (ArithmeticGroupCohomology.localToAdelicGL x.1.1)
      (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin c)) (if x.2.2 then UnitaryTraceFormula.tk x.1.1 c x.2.1 else (UnitaryTraceFormula.tk x.1.1 c x.2.1)⁻¹)) ∈
      (Level.triv (Ol p) ((hyperspecialAwayLevel p b S).K.prod (hyperspecialAwayLevel p c S).K)).ideal := fun x => by
    have h1 := WeightedShifting.ProductHeckeAction.prodAct_inr (K₁ := (hyperspecialAwayLevel p b S).K) (K₂ := (hyperspecialAwayLevel p c S).K) A₁ A₂ (X x)
    have h2 := WeightedShifting.ProductHeckeAlgebra.ir_mem_prod_ideal (hyperspecialAwayLevel p b S).K (hyperspecialAwayLevel p c S).K (hA₂ x)
    rw [rename_X] at h1
    convert add_mem h1 h2 using 1
    rw [map_sub]; simp only [WeightedShifting.ProductHeckeAlgebra.ir_eq_mapDomain_inr]; abel
  exact hSat F p b c S A B (AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks _ b c) hp (AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks_spec _ b c) hA g₁ g₂
end SatakePartAnnihilation
end NonPolarizableAndCovers.J
end
end
section
open scoped Classical
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLq)
open WeightedShifting (Kills Ok)
noncomputable section
namespace NonPolarizableAndCovers.J
namespace ParabolicLevelAnnihilation
theorem parS_empty (R : Type) [CommRing R] (N : ℕ) : AutomorphicCohomology.standardParabolic R N ∅ = ⊤ := by
  simp [AutomorphicCohomology.standardParabolic]
theorem parS_le_parJ (R : Type) [CommRing R] (N b : ℕ) (σ : Finset ℕ) : AutomorphicCohomology.standardParabolic R N (insert b σ) ≤ AutomorphicCohomology.parJ R N b :=
  iInf₂_le b (Finset.mem_insert_self b σ)
variable {p : ℕ} [Fact p.Prime]
def padicIntToIntegers : ℤ_[p] →+* Ol p :=
  RingHom.codRestrict (algebraMap ℤ_[p] (Ql p)) (Ol p) fun y => AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 (by
    have : algebraMap ℤ_[p] (Ql p) y = algebraMap ℚ_[p] (Ql p) (y : ℚ_[p]) := rfl
    rw [this, PadicAlgCl.norm_extends]; exact y.2)
theorem coe_padicIntToIntegers (y : ℤ_[p]) : ((padicIntToIntegers y : Ol p) : Ql p) = algebraMap ℚ_[p] (Ql p) (y : ℚ_[p]) := rfl
theorem sub_mem_span (k : ℕ) (z : ℤ_[p]) : z - (((PadicInt.toZModPow k z).val : ℕ) : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ k} := by
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
theorem smul_val (k : ℕ) (z : ℤ_[p]) (y : Ok p k) : (((PadicInt.toZModPow k z).val : ℕ) : Ol p) • y = padicIntToIntegers z • y := by
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (sub_mem_span k z)
  have e : padicIntToIntegers z = (((PadicInt.toZModPow k z).val : ℕ) : Ol p) + padicIntToIntegers u * ((p ^ k : ℕ) : Ol p) := by
    rw [← map_natCast padicIntToIntegers, ← map_natCast (padicIntToIntegers (p := p)) (p ^ k), ← map_mul, ← map_add, Nat.cast_pow, hu]; ring_nf
  rw [e, add_smul, mul_smul, WeightedShifting.AnnihilationModPrimePower.prime_pow_smul_eq_zero, smul_zero, add_zero]
theorem via_pi (k : ℕ) (δ : Type) : WeightedShifting.Via (fun z : ZMod (p ^ k) => (z.val : Ol p)) (δ → Ok p k) := by
  obtain ⟨h1, h2⟩ := WeightedShifting.AnnihilationModPrimePower.via_zmod_val_Ok p k
  exact ⟨fun x => funext fun i => h1 (x i), fun a b x =>
    ⟨funext fun i => (h2 a b (x i)).1, funext fun i => (h2 a b (x i)).2⟩⟩
theorem kills_equiv {T X Y : Type} [CommRing T] [AddCommGroup X] [Module T X] [AddCommGroup Y] [Module T Y]
    (e : X ≃ₗ[T] Y) {I : Ideal T} (h : Kills I X) : Kills I Y := fun t ht y => by
  rw [← e.apply_symm_apply y, ← map_smul, h t ht, map_zero]
section coef
variable {S T 𝒢 Γ N N' : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] [AddCommGroup N] [Module S N]
  [AddCommGroup N'] [Module S N'] {K : Subgroup 𝒢}
theorem kills_coef (hC : AutomorphicCohomology.CohIso) (a : (Level.triv S K).Act T) (ι : Γ →* 𝒢) (ρ : Representation S Γ N)
    (ρ' : Representation S Γ N') (u : N ≃ₗ[S] N') (hu : ∀ γ x, u (ρ γ x) = ρ' γ (u x)) (I : Ideal T) (n : ℕ)
    (h : Kills I (AutomorphicCohomology.coefficientCohomology a ρ ι n)) : Kills I (AutomorphicCohomology.coefficientCohomology a ρ' ι n) := by
  let φ : ArithmeticGroupCohomology.Fn a N ≃ₗ[T] ArithmeticGroupCohomology.Fn a N' := LinearEquiv.ofLinearMap (WeightedShifting.ReductionKernelSection.fnLin a u.toLinearMap)
    (WeightedShifting.ReductionKernelSection.fnLin a u.symm.toLinearMap)
    (LinearMap.ext fun F => ArithmeticGroupCohomology.Fn.ext fun g => u.apply_symm_apply _)
    (LinearMap.ext fun F => ArithmeticGroupCohomology.Fn.ext fun g => u.symm_apply_apply _)
  obtain ⟨e⟩ := hC.1 T Γ Γ (MulEquiv.refl Γ) (AutomorphicCohomology.coefficientModule a ρ ι) (AutomorphicCohomology.coefficientModule a ρ' ι) φ
    (fun γ x => ArithmeticGroupCohomology.Fn.ext (a := a) fun g => hu γ _) n
  exact kills_equiv e h
end coef
theorem kills_sub {F : Fld} [NumberField F] [IsCMField F] {n : ℕ} {S : Finset (AdelicSymplecticBasics.Pl F)}
    (A : (WeightedShifting.hyperspecialAwayLevel p n S).Act (WeightedShifting.HeckeRingGLAwayS p n S)) {Γ Γ' Γ₀ : Subgroup (GLq F n)} (e : Γ = Γ') (h : Γ ≤ Γ₀) (h' : Γ' ≤ Γ₀)
    {δ : Type} [Fintype δ] [DecidableEq δ] (W : Γ₀ →* Matrix δ δ (Ol p)) (k q : ℕ) (I : Ideal (WeightedShifting.HeckeRingGLAwayS p n S))
    (hk : Kills I (TorsionLatticeCohomology A h W k q)) : Kills I (TorsionLatticeCohomology A h' W k q) := by
  subst e; exact hk
end ParabolicLevelAnnihilation
end NonPolarizableAndCovers.J
end
end
section
open scoped Classical
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open WeightedShifting (Kills Ok)
noncomputable section
namespace NonPolarizableAndCovers.J
namespace CurryingEquivalence
variable {p : ℕ} [Fact p.Prime]
def curEq (R : Type) [CommRing R] (X Y M : Type) [AddCommGroup M] [Module R M] : (X × Y → M) ≃ₗ[R] (X → Y → M) where
  toFun f e i := f (e, i)
  invFun g x := g x.1 x.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
theorem curEq_apply (R : Type) [CommRing R] (X Y M : Type) [AddCommGroup M] [Module R M] (f : X × Y → M) (e : X) (i : Y) :
    curEq R X Y M f e i = f (e, i) := rfl
theorem det_map (k : ℕ) {r R : ℕ} (M : Matrix (Fin R) (Fin R) ℤ_[p]) (e e' : Inc r R) (y : Ok p k) :
    ((((M.map (PadicInt.toZModPow k)).submatrix e.1 e'.1).det.val : ℕ) : Ol p) • y =
      algebraMap (Ol p) (Ok p k) (((M.map ParabolicLevelAnnihilation.padicIntToIntegers).submatrix e.1 e'.1).det) * y := by
  rw [Matrix.submatrix_map, Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, ParabolicLevelAnnihilation.smul_val, Algebra.smul_def]
variable {G δ : Type} [Group G] [Fintype δ] [DecidableEq δ] {r R : ℕ}
theorem curEq_mRep_equivariant (k : ℕ) (Vg : G →* Matrix δ δ (Ol p)) (Ag : G →* Matrix (Fin R) (Fin R) ℤ_[p])
    (V'g : G →* Matrix (Inc r R × δ) (Inc r R × δ) (Ol p))
    (hV' : ∀ g e' i e j, V'g g (e', i) (e, j) = (((Ag g⁻¹).map ParabolicLevelAnnihilation.padicIntToIntegers).submatrix e.1 e'.1).det * Vg g i j)
    (ρ' : Representation (Ol p) G (Inc r R → δ → Ok p k))
    (hρ' : ∀ γ f e', ρ' γ f e' = ∑ e : Inc r R, (fun z : ZMod (p ^ k) => (z.val : Ol p))
      ((((PadicInt.toZModPow k).mapMatrix.toMonoidHom.comp Ag) γ⁻¹).submatrix e.1 e'.1).det • mRep p k Vg γ (f e))
    (γ : G) (f : Inc r R × δ → Ok p k) : curEq (Ol p) _ _ _ (mRep p k V'g γ f) = ρ' γ (curEq (Ol p) _ _ _ f) := by
  funext e' i
  rw [hρ', curEq_apply]
  simp only [curEq_apply, mRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.restrictScalars_apply,
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_apply, Pi.smul_apply,
    Fintype.sum_prod_type, hV', MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, RingHom.mapMatrix_apply,
    Finset.smul_sum, det_map, map_mul, mul_assoc]
end CurryingEquivalence
end NonPolarizableAndCovers.J
end
end
section
open scoped Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLq GLa rationalToAdelicGL₅)
open WeightedShifting (HeckeRingGLAwayS LeviHeckeRing Kills Ok hyperspecialAwayLevel)
noncomputable section
namespace NonPolarizableAndCovers.J
namespace LeviAnnihilation
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)} {a : Pl F} {b c : ℕ}
  {o : Pl F → Fin (b + c) → ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {R : ℕ}
theorem levi_kill (hCoh : AutomorphicCohomology.CohIso) (hPartsDef24 : ProductAnnihilationWithCoefficients)
    (V : maximalLevel b S a (firstBlockOrders o) × maximalLevel c S a (oR o) →* Matrix δ δ (Ol p))
    (Aℤ : maximalLevel b S a (firstBlockOrders o) × maximalLevel c S a (oR o) →* Matrix (Fin R) (Fin R) ℤ_[p])
    (V' : ∀ r : ℕ, maximalLevel b S a (firstBlockOrders o) × maximalLevel c S a (oR o) →* Matrix (Inc r R × δ) (Inc r R × δ) (Ol p))
    (hV' : ∀ r x e' i e j, V' r x (e', i) (e, j) = (((Aℤ x⁻¹).map ParabolicLevelAnnihilation.padicIntToIntegers).submatrix e.1 e'.1).det * V x i j)
    (D k : ℕ) (m : Pl F → ℕ) (σ : Finset ℕ) (A₁ : (hyperspecialAwayLevel p b S).Act (HeckeRingGLAwayS p b S)) (A₂ : (hyperspecialAwayLevel p c S).Act (HeckeRingGLAwayS p c S))
    (I₁ : Ideal (HeckeRingGLAwayS p b S)) (I₂ : Ideal (HeckeRingGLAwayS p c S))
    (h₁ : lev b S m a (firstBlockOrders o) ⊓ AutomorphicCohomology.standardParabolic F b ∅ ≤ maximalLevel b S a (firstBlockOrders o)) (h₂ : lev c S m a (oR o) ⊓ AutomorphicCohomology.standardParabolic F c σ ≤ maximalLevel c S a (oR o))
    (hl : lev b S m a (firstBlockOrders o) ≤ maximalLevel b S a (firstBlockOrders o))
    (hk : ∀ r ≤ D, ∀ j ≤ D, Kills I₁ (TorsionLatticeCohomology A₁ h₁ ((V' r).comp (MonoidHom.inl _ _)) k j) ∧
      Kills I₂ (TorsionLatticeCohomology A₂ h₂ ((V' r).comp (MonoidHom.inr _ _)) k j))
    (q : ℕ) (hq : q ≤ D) (r : ℕ) (hr : r ≤ q)
    (ρ' : Representation (Ol p) (↥(lev b S m a (firstBlockOrders o)) × ↥(lev c S m a (oR o) ⊓ AutomorphicCohomology.standardParabolic F c σ)) (Inc r R → δ → Ok p k))
    (hρ' : ∀ γ f e', ρ' γ f e' = ∑ e : Inc r R, (fun z : ZMod (p ^ k) => (z.val : Ol p))
      ((((PadicInt.toZModPow k).mapMatrix.toMonoidHom.comp
        (Aℤ.comp ((Subgroup.inclusion hl).prodMap (Subgroup.inclusion h₂)))) γ⁻¹).submatrix e.1 e'.1).det •
        mRep p k (V.comp ((Subgroup.inclusion hl).prodMap (Subgroup.inclusion h₂))) γ (f e))
    (i : ℕ) (hi : i ≤ q) :
    Kills (((I₁.map (rename Sum.inl) ⊔ I₂.map (rename Sum.inr)) ^ (2 * D + 2)).comap (WeightedShifting.parabolicSatake p b c S))
      (AutomorphicCohomology.coefficientCohomology (WeightedShifting.AnnihilationModPrimePower.compAct (WeightedShifting.ProductHeckeAction.prodAct (K₁ := (hyperspecialAwayLevel p b S).K) (K₂ := (hyperspecialAwayLevel p c S).K) A₁ A₂)
        (WeightedShifting.parabolicSatake p b c S)) ρ' (((rationalToAdelicGL₅ F b).comp (lev b S m a (firstBlockOrders o)).subtype).prodMap
          ((rationalToAdelicGL₅ F c).comp (lev c S m a (oR o) ⊓ AutomorphicCohomology.standardParabolic F c σ).subtype)) i) := by
  set xM := (Subgroup.inclusion hl).prodMap (Subgroup.inclusion h₂) with hxM
  have e1 : (mRep p k ((V' r).comp xM)).comp (MonoidHom.inl _ _) =
      mRep p k (((V' r).comp (MonoidHom.inl _ _)).comp (Subgroup.inclusion hl)) := by
    show mRep p k (((V' r).comp xM).comp (MonoidHom.inl _ _)) = _
    congr 1
  have e2 : (mRep p k ((V' r).comp xM)).comp (MonoidHom.inr _ _) =
      mRep p k (((V' r).comp (MonoidHom.inr _ _)).comp (Subgroup.inclusion h₂)) := by
    show mRep p k (((V' r).comp xM).comp (MonoidHom.inr _ _)) = _
    congr 1
  have hP := hPartsDef24 (Ol p) (HeckeRingGLAwayS p b S) (HeckeRingGLAwayS p c S) (LeviHeckeRing p b c S) (GLa F b) (GLa F c) ↥(lev b S m a (firstBlockOrders o))
    ↥(lev c S m a (oR o) ⊓ AutomorphicCohomology.standardParabolic F c σ) (Inc r R × δ → Ok p k) (hyperspecialAwayLevel p b S).K (hyperspecialAwayLevel p c S).K
    ((rationalToAdelicGL₅ F b).comp (lev b S m a (firstBlockOrders o)).subtype) ((rationalToAdelicGL₅ F c).comp (lev c S m a (oR o) ⊓ AutomorphicCohomology.standardParabolic F c σ).subtype)
    A₁ A₂ (WeightedShifting.ProductHeckeAction.prodAct (K₁ := (hyperspecialAwayLevel p b S).K) (K₂ := (hyperspecialAwayLevel p c S).K) A₁ A₂) (rename Sum.inl).toRingHom
    (rename Sum.inr).toRingHom I₁ I₂ (mRep p k ((V' r).comp xM)) i
    (fun t => WeightedShifting.ProductHeckeAction.prodAct_inl (K₁ := (hyperspecialAwayLevel p b S).K) (K₂ := (hyperspecialAwayLevel p c S).K) A₁ A₂ t)
    (fun t => WeightedShifting.ProductHeckeAction.prodAct_inr (K₁ := (hyperspecialAwayLevel p b S).K) (K₂ := (hyperspecialAwayLevel p c S).K) A₁ A₂ t)
    (fun j hj => by
      rw [e1]
      exact ParabolicLevelAnnihilation.kills_sub A₁ (by rw [ParabolicLevelAnnihilation.parS_empty, inf_top_eq]) h₁ hl _ k j I₁
        (hk r (hr.trans hq) j (hj.trans (hi.trans hq))).1)
    (fun j hj => by
      rw [e2]
      exact (hk r (hr.trans hq) j (hj.trans (hi.trans hq))).2)
  have hP' := WeightedShifting.AnnihilationModPrimePower.kills_comp _ (WeightedShifting.parabolicSatake p b c S) _ _ i _
    (WeightedShifting.AnnihilationModPrimePower.kills_mono (I := (Ideal.map (rename Sum.inl).toRingHom I₁ ⊔ Ideal.map (rename Sum.inr).toRingHom I₂) ^ (2 * D + 2))
      (Ideal.pow_le_pow_right (by omega)) hP)
  refine ParabolicLevelAnnihilation.kills_coef hCoh _ _ _ ρ' (CurryingEquivalence.curEq (Ol p) _ _ _) (fun γ f => ?_) _ i hP'
  refine CurryingEquivalence.curEq_mRep_equivariant k (V.comp xM) (Aℤ.comp xM) ((V' r).comp xM) (fun g e' i' e j => ?_) ρ' hρ' γ f
  simp only [MonoidHom.comp_apply, map_inv]
  exact hV' r _ e' i' e j
end LeviAnnihilation
end NonPolarizableAndCovers.J
end
end
section
open scoped Classical Matrix
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLq GLa rationalToAdelicGL₅)
open WeightedShifting (HeckeRingGLAwayS LeviHeckeRing Kills Ok hyperspecialAwayLevel)
noncomputable section
namespace NonPolarizableAndCovers.J
namespace CocycleFacePart
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)} {a : Pl F} {b c : ℕ}
  {o : Pl F → Fin (b + c) → ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {R : ℕ}
theorem cocycle_mul_toZModPow {G H Hb : Type} [Group G] [Group H] [Group Hb] (π : G →* H) (xM : H →* Hb)
    (Aℤ : Hb →* Matrix (Fin R) (Fin R) ℤ_[p]) (k : ℕ) (y : G → Fin R → ZMod (p ^ k))
    (hy : ∀ g h, y (g * h) = y g + (Aℤ (xM (π g))).map (PadicInt.toZModPow k) *ᵥ y h) :
    ∀ g h, y (g * h) = y g + ((PadicInt.toZModPow k).mapMatrix.toMonoidHom.comp (Aℤ.comp xM)) (π g) *ᵥ y h := hy
theorem face_part (hFace : FaceVanishingWithCoefficients) (V : maximalLevel b S a (firstBlockOrders o) × maximalLevel c S a (oR o) →* Matrix δ δ (Ol p))
    (Aℤ : maximalLevel b S a (firstBlockOrders o) × maximalLevel c S a (oR o) →* Matrix (Fin R) (Fin R) ℤ_[p]) (k : ℕ) (m : Pl F → ℕ) (σ : Finset ℕ)
    (A : (hyperspecialAwayLevel p (b + c) S).Act (HeckeRingGLAwayS p (b + c) S))
    (I : Ideal (HeckeRingGLAwayS p (b + c) S)) (q : ℕ)
    (hl : lev b S m a (firstBlockOrders o) ≤ maximalLevel b S a (firstBlockOrders o)) (h₂ : lev c S m a (oR o) ⊓ AutomorphicCohomology.standardParabolic F c σ ≤ maximalLevel c S a (oR o))
    (oo : HeckeRingGLAwayS p (b + c) S → MonoidAlgebra (Ol p) (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (b + c) b))
    (ho₁ : ∀ t, A.op t - MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (b + c) b).subtype (oo t) ∈ (hyperspecialAwayLevel p (b + c) S).ideal)
    {K' : Subgroup (GLa F b × GLa F c)} (aM : (Level.triv (Ol p) K').Act (HeckeRingGLAwayS p (b + c) S))
    (hKm : ((hyperspecialAwayLevel p (b + c) S).K.comap (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (b + c) b).subtype).map (AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks _ b c) = K')
    (haM : ∀ t, aM.op t - MonoidAlgebra.mapDomain (AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks _ b c) (oo t) ∈ (Level.triv (Ol p) K').ideal)
    (ιP : ↥(lev (b + c) S m a o ⊓ AutomorphicCohomology.standardParabolic F (b + c) (insert b (σ.image (b + ·)))) →* AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (b + c) b)
    (π : ↥(lev (b + c) S m a o ⊓ AutomorphicCohomology.standardParabolic F (b + c) (insert b (σ.image (b + ·)))) →*
      ↥(lev b S m a (firstBlockOrders o)) × ↥(lev c S m a (oR o) ⊓ AutomorphicCohomology.standardParabolic F c σ))
    (y : ↥(lev (b + c) S m a o ⊓ AutomorphicCohomology.standardParabolic F (b + c) (insert b (σ.image (b + ·)))) → Fin R → ZMod (p ^ k))
    (hιP : ∀ γ, (ιP γ).1 = rationalToAdelicGL₅ F (b + c) γ.1)
    (hy : ∀ g h x, x.1.1 = (π g).1.1 → x.2.1 = (π g).2.1 → y (g * h) = y g + (Aℤ x).map (PadicInt.toZModPow k) *ᵥ y h)
    (hPD : WeightedShifting.ParabolicLeviDatum ιP (((rationalToAdelicGL₅ F b).comp (lev b S m a (firstBlockOrders o)).subtype).prodMap
      ((rationalToAdelicGL₅ F c).comp (lev c S m a (oR o) ⊓ AutomorphicCohomology.standardParabolic F c σ).subtype))
      π (AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks _ b c) ((hyperspecialAwayLevel p (b + c) S).K.comap (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (b + c) b).subtype) p y)
    (hkill : ∀ r ≤ q, ∀ ρ' : Representation (Ol p) (↥(lev b S m a (firstBlockOrders o)) × ↥(lev c S m a (oR o) ⊓ AutomorphicCohomology.standardParabolic F c σ))
          (Inc r R → δ → Ok p k),
          (∀ γ f e', ρ' γ f e' = ∑ e : Inc r R, (fun z : ZMod (p ^ k) => (z.val : Ol p))
            ((((PadicInt.toZModPow k).mapMatrix.toMonoidHom.comp
              (Aℤ.comp ((Subgroup.inclusion hl).prodMap (Subgroup.inclusion h₂)))) γ⁻¹).submatrix e.1 e'.1).det •
              mRep p k (V.comp ((Subgroup.inclusion hl).prodMap (Subgroup.inclusion h₂))) γ (f e)) →
          ∀ i ≤ q, Kills I (AutomorphicCohomology.coefficientCohomology aM ρ' (((rationalToAdelicGL₅ F b).comp (lev b S m a (firstBlockOrders o)).subtype).prodMap
            ((rationalToAdelicGL₅ F c).comp (lev c S m a (oR o) ⊓ AutomorphicCohomology.standardParabolic F c σ).subtype)) i)) :
    Kills (I ^ (q + 1)) (AutomorphicCohomology.coefficientCohomology A (mRep p k ((V.comp ((Subgroup.inclusion hl).prodMap (Subgroup.inclusion h₂))).comp π))
      ((rationalToAdelicGL₅ F (b + c)).comp (lev (b + c) S m a o ⊓ AutomorphicCohomology.standardParabolic F (b + c) (insert b (σ.image (b + ·)))).subtype) q) := by
  subst hKm
  have hF := hFace _ _ _ _ _ _ _ _ _ π ιP _ (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (b + c) b).subtype (AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks _ b c)
    (hyperspecialAwayLevel p (b + c) S).K A oo aM p k R y
    ((PadicInt.toZModPow k).mapMatrix.toMonoidHom.comp (Aℤ.comp ((Subgroup.inclusion hl).prodMap (Subgroup.inclusion h₂))))
    (fun z : ZMod (p ^ k) => (z.val : Ol p)) (mRep p k (V.comp ((Subgroup.inclusion hl).prodMap (Subgroup.inclusion h₂))))
    I q Fact.out (WeightedShifting.AnnihilationModPrimePower.pow_zmod p k) (ParabolicLevelAnnihilation.via_pi k δ) Subtype.val_injective
    (fun g => WeightedShifting.GlobalIwasawaProof.globalIwasawaDecomposition_holds F p b c S g) ho₁ haM (cocycle_mul_toZModPow π ((Subgroup.inclusion hl).prodMap (Subgroup.inclusion h₂)) Aℤ k y
      (fun g g' => hy g g' _ (Subgroup.coe_inclusion hl (π g).1) (Subgroup.coe_inclusion h₂ (π g).2))) hPD hkill
  exact WeightedShifting.AnnihilationModPrimePower.kills_eq A _ (MonoidHom.ext fun γ => hιP γ) _ q hF
end CocycleFacePart
end NonPolarizableAndCovers.J
end
end
section
open scoped Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLq GLa rationalToAdelicGL₅)
open WeightedShifting (HeckeRingGLAwayS Kills hyperspecialAwayLevel)
noncomputable section
namespace NonPolarizableAndCovers.J
namespace InclusionDevissagePart
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)} {a : Pl F} {b c : ℕ}
  {o : Pl F → Fin (b + c) → ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
theorem incl_incl {G : Type} [Group G] {H K L : Subgroup G} (h₁ : H ≤ K) (h₂ : K ≤ L) (x : H) :
    Subgroup.inclusion h₂ (Subgroup.inclusion h₁ x) = Subgroup.inclusion (h₁.trans h₂) x := rfl
theorem devissage_parabolic_level (devissage_on_support_dimension : CoefficientDevissage) (W : maximalLevel (b + c) S a o →* Matrix δ δ (Ol p))
    (W' : ↥(maximalLevel (b + c) S a o ⊓ AutomorphicCohomology.parJ F (b + c) b) →* Matrix δ δ (Ol p))
    (V : maximalLevel b S a (firstBlockOrders o) × maximalLevel c S a (oR o) →* Matrix δ δ (Ol p)) (Xb Yb : Matrix δ δ (Ol p)) (e : ℕ) (β : δ → ℕ)
    (hYX : Yb * Xb = (p : Ol p) ^ e • (1 : Matrix δ δ (Ol p))) (hVβ : ∀ x i j, β i ≠ β j → V x i j = 0)
    (hWW : ∀ γ, Xb * W ⟨γ.1, γ.2.1⟩ = W' γ * Xb ∧ W ⟨γ.1, γ.2.1⟩ * Yb = Yb * W' γ ∧ (∀ i j, β j < β i → W' γ i j = 0) ∧
      ∀ x, IsDiagonalBlockPair γ.1 x.1.1 x.2.1 → ∀ i j, β i = β j → W' γ i j = V x i j)
    (k : ℕ) (m : Pl F → ℕ) (σ : Finset ℕ) (A : (hyperspecialAwayLevel p (b + c) S).Act (HeckeRingGLAwayS p (b + c) S))
    (h : lev (b + c) S m a o ⊓ AutomorphicCohomology.standardParabolic F (b + c) (insert b (σ.image (b + ·))) ≤ maximalLevel (b + c) S a o)
    (hl : lev b S m a (firstBlockOrders o) ≤ maximalLevel b S a (firstBlockOrders o)) (h₂ : lev c S m a (oR o) ⊓ AutomorphicCohomology.standardParabolic F c σ ≤ maximalLevel c S a (oR o))
    (π : ↥(lev (b + c) S m a o ⊓ AutomorphicCohomology.standardParabolic F (b + c) (insert b (σ.image (b + ·)))) →*
      ↥(lev b S m a (firstBlockOrders o)) × ↥(lev c S m a (oR o) ⊓ AutomorphicCohomology.standardParabolic F c σ))
    (hπ : ∀ γ, IsDiagonalBlockPair γ.1 (π γ).1.1 (π γ).2.1) (I : Ideal (HeckeRingGLAwayS p (b + c) S)) (q : ℕ)
    (hK : Kills I (AutomorphicCohomology.coefficientCohomology A (mRep p k ((V.comp ((Subgroup.inclusion hl).prodMap (Subgroup.inclusion h₂))).comp π))
      ((rationalToAdelicGL₅ F (b + c)).comp (lev (b + c) S m a o ⊓ AutomorphicCohomology.standardParabolic F (b + c) (insert b (σ.image (b + ·)))).subtype) q)) :
    Kills (Ideal.span {(p : HeckeRingGLAwayS p (b + c) S) ^ e} * I ^ (Fintype.card δ + 1)) (TorsionLatticeCohomology A h W k q) := by
  have hΓ : lev (b + c) S m a o ⊓ AutomorphicCohomology.standardParabolic F (b + c) (insert b (σ.image (b + ·))) ≤
      maximalLevel (b + c) S a o ⊓ AutomorphicCohomology.parJ F (b + c) b :=
    le_inf h (inf_le_right.trans (ParabolicLevelAnnihilation.parS_le_parJ _ _ _ _))
  have hW : ∀ γ, W ⟨(Subgroup.inclusion hΓ γ).1, (Subgroup.inclusion hΓ γ).2.1⟩ = (W.comp (Subgroup.inclusion h)) γ :=
    fun γ => congrArg W (incl_incl hΓ (inf_le_left : maximalLevel (b + c) S a o ⊓ AutomorphicCohomology.parJ F (b + c) b ≤ _) γ)
  have hD := devissage_on_support_dimension p (HeckeRingGLAwayS p (b + c) S) (GLa F (b + c)) _ δ (hyperspecialAwayLevel p (b + c) S) A
    ((rationalToAdelicGL₅ F (b + c)).comp (lev (b + c) S m a o ⊓ AutomorphicCohomology.standardParabolic F (b + c) (insert b (σ.image (b + ·)))).subtype)
  have h2 := (hD (W'.comp (Subgroup.inclusion hΓ)) I k q).2
    ((V.comp ((Subgroup.inclusion hl).prodMap (Subgroup.inclusion h₂))).comp π) β (fun γ i j => by
      obtain ⟨-, -, htri, hbl⟩ := hWW (Subgroup.inclusion hΓ γ)
      have hb : IsDiagonalBlockPair (Subgroup.inclusion hΓ γ).1 ((Subgroup.inclusion hl).prodMap (Subgroup.inclusion h₂) (π γ)).1.1
          ((Subgroup.inclusion hl).prodMap (Subgroup.inclusion h₂) (π γ)).2.1 := by
        have e1 : (((Subgroup.inclusion hl).prodMap (Subgroup.inclusion h₂) (π γ)).1 : GLq F b) = (π γ).1.1 :=
          Subgroup.coe_inclusion hl (π γ).1
        have e2 : (((Subgroup.inclusion hl).prodMap (Subgroup.inclusion h₂) (π γ)).2 : GLq F c) = (π γ).2.1 :=
          Subgroup.coe_inclusion h₂ (π γ).2
        rw [e1, e2, Subgroup.coe_inclusion]
        exact hπ γ
      exact ⟨hbl _ hb i j, hVβ _ i j, htri i j⟩) hK
  exact (hD (W.comp (Subgroup.inclusion h)) ((I ^ (Fintype.card δ + 1))) k q).1 Unit (fun _ => δ) (fun _ => W'.comp (Subgroup.inclusion hΓ))
    (fun _ => Xb) (fun _ => Yb) e (fun _ γ => by
      obtain ⟨h1, h2, -, -⟩ := hWW (Subgroup.inclusion hΓ γ)
      rw [hW] at h1 h2
      exact ⟨h1, h2⟩) (by rw [Fintype.sum_unique]; exact hYX) (fun _ => h2)
end InclusionDevissagePart
end NonPolarizableAndCovers.J
end
end
section
open scoped Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLq GLa rationalToAdelicGL₅)
open WeightedShifting (HeckeRingGLAwayS LeviHeckeRing Kills Ok hyperspecialAwayLevel IxG)
noncomputable section
namespace NonPolarizableAndCovers.J
theorem parabolicAnnihilationOfInputs_holds : ParabolicAnnihilationOfInputs := by
  intro hAlt hSat hIw hCoh hRes hFace hPartsDef24 devissage_on_support_dimension hLB hBrn hAlgC hUnipotentCrossedHomAtLevel F _ _ p _ ι S a hS hp ha b c o δ _ _ W D hb hc hW
  obtain ⟨W', V, Xb, Yb, e, β, hV, hYX, hVβ, hWW⟩ := hBrn F p ι S a hS hp ha b c o δ W hW
  obtain ⟨R, Aℤ, ⟨A', hA'alg, hA'A⟩, hPW⟩ := hUnipotentCrossedHomAtLevel F p ι S a hS hp ha b c o hb hc
  have hAC := hAlgC F p ι S a hS hp ha b c (maximalLevel b S a (firstBlockOrders o)) (maximalLevel c S a (oR o))
  choose V' hV'alg hV'f using fun r : ℕ => (hAC δ V hV).2.2 R r A' hA'alg
  have hAz : ∀ x, A' x = (Aℤ x).map ParabolicLevelAnnihilation.padicIntToIntegers := fun x => Matrix.ext fun i j => Subtype.ext (by
    rw [Matrix.map_apply, ParabolicLevelAnnihilation.coe_padicIntToIntegers, hA'A])
  have hV'z : ∀ r x e' i e j, V' r x (e', i) (e, j) = (((Aℤ x⁻¹).map ParabolicLevelAnnihilation.padicIntToIntegers).submatrix e.1 e'.1).det * V x i j :=
    fun r x e' i e j => by rw [hV'f, hAz]
  refine ⟨Fin (D + 1), inferInstance, fun r => Inc r.val R × δ, fun _ => inferInstance, fun _ => inferInstance,
    fun r => (V' r.val).comp (MonoidHom.inl _ _), fun r => (V' r.val).comp (MonoidHom.inr _ _), e,
    (2 * D + 2) * (D + 1) * (Fintype.card δ + 1),
    fun r => ⟨(hAC _ (V' r.val) (hV'alg r.val)).1, (hAC _ (V' r.val) (hV'alg r.val)).2.1⟩, ?_⟩
  intro k m₀ m σ A A₁ A₂ I₁ I₂ h h₁ h₂ hk hDeepLevelStatement hA hA₁ hA₂ hK q hq
  have hl : lev b S m a (firstBlockOrders o) ≤ maximalLevel b S a (firstBlockOrders o) :=
    (hLB F p ι S a hS hp ha b (firstBlockOrders o) (fun _ => 0) m (fun _ => Nat.zero_le _)).1
  obtain ⟨hKm, oo, ho₁, ho₂⟩ := SatakePartAnnihilation.sat_part hSat hp A A₁ A₂ hA hA₁ hA₂
  obtain ⟨ιP, π, y, hιP, hπ, hy, hPD⟩ := hPW k m₀ m σ (AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks _ b c) hk hDeepLevelStatement (AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks_spec _ b c)
  have hkk : ∀ r ≤ D, ∀ j ≤ D, Kills I₁ (TorsionLatticeCohomology A₁ h₁ ((V' r).comp (MonoidHom.inl _ _)) k j) ∧
      Kills I₂ (TorsionLatticeCohomology A₂ h₂ ((V' r).comp (MonoidHom.inr _ _)) k j) := fun r hr j hj => hK ⟨r, by omega⟩ j hj
  have hF := CocycleFacePart.face_part hFace V Aℤ k m σ A
    (((I₁.map (rename Sum.inl) ⊔ I₂.map (rename Sum.inr)) ^ (2 * D + 2)).comap (WeightedShifting.parabolicSatake p b c S)) q hl h₂ oo ho₁
    (WeightedShifting.AnnihilationModPrimePower.compAct (WeightedShifting.ProductHeckeAction.prodAct (K₁ := (hyperspecialAwayLevel p b S).K) (K₂ := (hyperspecialAwayLevel p c S).K) A₁ A₂) (WeightedShifting.parabolicSatake p b c S))
    hKm ho₂ ιP π y hιP hy hPD (fun r hr ρ' hρ' i hi =>
      LeviAnnihilation.levi_kill hCoh hPartsDef24 V Aℤ V' hV'z D k m σ A₁ A₂ I₁ I₂ h₁ h₂ hl hkk q hq r hr ρ' hρ' i hi)
  have hDv := InclusionDevissagePart.devissage_parabolic_level devissage_on_support_dimension W W' V Xb Yb e β hYX hVβ hWW k m σ A h hl h₂ π hπ _ q hF
  refine WeightedShifting.AnnihilationModPrimePower.kills_mono (Ideal.mul_mono_right ?_) hDv
  rw [pow_mul]
  apply Ideal.pow_right_mono
  calc ((I₁.map (rename Sum.inl) ⊔ I₂.map (rename Sum.inr)).comap (WeightedShifting.parabolicSatake p b c S)) ^ ((2 * D + 2) * (D + 1))
      ≤ ((I₁.map (rename Sum.inl) ⊔ I₂.map (rename Sum.inr)).comap (WeightedShifting.parabolicSatake p b c S)) ^ ((2 * D + 2) * (q + 1)) :=
        Ideal.pow_le_pow_right (Nat.mul_le_mul_left _ (by omega))
    _ = (((I₁.map (rename Sum.inl) ⊔ I₂.map (rename Sum.inr)).comap (WeightedShifting.parabolicSatake p b c S)) ^ (2 * D + 2)) ^ (q + 1) :=
        pow_mul _ _ _
    _ ≤ _ := Ideal.pow_right_mono (Ideal.le_comap_pow _ _) _
end NonPolarizableAndCovers.J
end
end
