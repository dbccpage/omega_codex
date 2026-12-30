import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.CharacterHodgeTateWeights
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.DecompositionGroupTwist
section

open scoped Matrix Classical
open PadicHodge

namespace EichlerShimuraIwahori
namespace StepWeightBounds
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}
open ShrunkSubgroupWeightSum LocalCharacterIngredients StepCharacterWeights StepCharacterOrderMonotone SortedClassesGeneric

variable {H : Subgroup (Γ p)} {C : LRep p m} {J : Matrix (Fin m) (Fin m) ℤ} {G : ℕ} {χ' χ : Fin n₀ → Γ p → (Qp p)ˣ}
  {c Ks : ℕ} {cls : Γ p → Fin Ks} (I : LocalChoiceData H C J G χ' χ c Ks cls)

def bA : ℕ := ∑ δ ∈ I.T, ∑ x, ((I.a' δ x).natAbs + (aE I.a' I.a δ x).natAbs)
def bZ : ℕ := ∑ δ ∈ I.T, ∑ j, (I.ez j δ).natAbs

theorem bound_eq_add : weightBound₂ I = bA I + bZ I + m * G := by
  simp only [weightBound₂, bA, bZ, Finset.sum_add_distrib]

theorem rep (δ : Γ p) : ∃ δ' ∈ I.T, Classicality.SameFixedFieldEmbedding I.H' δ δ' := by
  obtain ⟨δ', ⟨h1, h2⟩, -⟩ := I.emb.rep δ; exact ⟨δ', h1, h2⟩

theorem a'_le (δ : Γ p) (x : Fin n₀) : (I.a' δ x).natAbs + (aE I.a' I.a δ x).natAbs ≤ bA I := by
  obtain ⟨δ', h1, h2⟩ := rep I δ
  have hs := CharacterHodgeTateInvariance.sameEmbedding_mono₂ I.le h2
  rw [(wt_eq I hs).1, aE_eq_of_sameEmbedding I hs]
  exact (Finset.single_le_sum (f := fun x => (I.a' δ' x).natAbs + (aE I.a' I.a δ' x).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)).trans
    (Finset.single_le_sum (f := fun δ => ∑ x, ((I.a' δ x).natAbs + (aE I.a' I.a δ x).natAbs))
      (fun _ _ => Nat.zero_le _) h1)

theorem natAbs_ez_le_bZ (δ : Γ p) (j : Fin m) : (I.ez j δ).natAbs ≤ bZ I := by
  obtain ⟨δ', h1, h2⟩ := rep I δ
  rw [I.eqOfSameRestriction j δ δ' h2]
  exact (Finset.single_le_sum (f := fun j => (I.ez j δ').natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun δ => ∑ j, (I.ez j δ).natAbs) (fun _ _ => Nat.zero_le _) h1)

theorem a'_abs (δ : Γ p) (x : Fin n₀) : |I.a' δ x| ≤ bA I := by
  have h := a'_le I δ x
  rw [Int.abs_eq_natAbs]; exact_mod_cast (by omega : (I.a' δ x).natAbs ≤ bA I)

theorem abs_aE_le (δ : Γ p) (x : Fin n₀) : |aE I.a' I.a δ x| ≤ bA I := by
  have h := a'_le I δ x
  rw [Int.abs_eq_natAbs]; exact_mod_cast (by omega : (aE I.a' I.a δ x).natAbs ≤ bA I)

theorem aS_abs (k : ℕ) (x : Fin n₀) (δ : Γ p) : |aS I k x δ| ≤ bA I := by
  rcases aS_cls I k δ with e | e
  · have e' : aS I k x δ = I.a' δ x := congrFun e x
    rw [e']; exact a'_abs I δ x
  · have e' : aS I k x δ = aE I.a' I.a δ x := congrFun e x
    rw [e']; exact abs_aE_le I δ x

theorem abs_dth_le_two_mul_bA (k : Fin Ks) (x : Fin n₀) (δ : Γ p) : |auxiliaryDerivationDatum cls I.a' I.a k x δ| ≤ 2 * bA I := by
  unfold auxiliaryDerivationDatum
  split_ifs
  · have h1 := a'_abs I δ x
    have h2 := abs_aE_le I δ x
    calc |aE I.a' I.a δ x - I.a' δ x| ≤ |aE I.a' I.a δ x| + |I.a' δ x| := abs_sub _ _
      _ ≤ 2 * bA I := by linarith
  · simp

theorem abs_wP_le_add (k : Fin Ks) (δ : Γ p) (l : Fin (n₀ * m)) : |wP I k δ l| ≤ bA I + m * G := by
  have h1 := aS_abs I k.val (oS I k l).1 δ
  have h2 : (((oS I k l).2.val * G : ℕ) : ℤ) ≤ m * G := by
    have := (oS I k l).2.2; push_cast; nlinarith
  have h3 : (0 : ℤ) ≤ (((oS I k l).2.val * G : ℕ) : ℤ) := by positivity
  unfold wP
  rw [abs_le] at h1 ⊢; constructor <;> linarith [h1.1, h1.2]

theorem sum_abs_le {N : ℕ} (s : Finset (Fin N)) (f : Fin N → ℤ) (M : ℤ) (hM : 0 ≤ M) (h : ∀ l ∈ s, |f l| ≤ M) :
    |∑ l ∈ s, f l| ≤ N * M := by
  calc |∑ l ∈ s, f l| ≤ ∑ l ∈ s, |f l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ s, M := Finset.sum_le_sum h
    _ = s.card * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * M := by
      have : (s.card : ℤ) ≤ N := by
        have := Finset.card_le_univ s; simp only [Fintype.card_fin] at this; exact_mod_cast this
      nlinarith

end
end StepWeightBounds
end EichlerShimuraIwahori
end
section

open scoped Matrix Classical
open PadicHodge

namespace EichlerShimuraIwahori
namespace StepWeightAbsBounds
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}
open ShrunkSubgroupWeightSum LocalCharacterIngredients StepCharacterWeights StepCharacterOrderMonotone SortedClassesGeneric StepWeightBounds

variable {H : Subgroup (Γ p)} {C : LRep p m} {J : Matrix (Fin m) (Fin m) ℤ} {G : ℕ} {χ' χ : Fin n₀ → Γ p → (Qp p)ˣ}
  {c Ks : ℕ} {cls : Γ p → Fin Ks} (I : LocalChoiceData H C J G χ' χ c Ks cls)

theorem cnt_sum (S : SemistableCompatibility.WeightChangeStepData p n₀ m) (i : ℕ) (d : Fin n₀ → ℤ) :
    ∑ x, (S.cnt i x : ℤ) * d x = ∑ l ∈ Finset.univ.filter (fun l : Fin (n₀ * m) => l.val < i), d (S.blk l) := by
  rw [← Finset.sum_fiberwise (Finset.univ.filter fun l : Fin (n₀ * m) => l.val < i) S.blk]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => d x) (fun l hl => by rw [(Finset.mem_filter.1 hl).2]),
    Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
  rfl

theorem sw_sub_ewt_eq_sw_sub_etaWeight (k : Fin Ks) (k' : ℕ) (i : ℕ) (δ : Γ p) :
    PeriodModule.partialWeightSum ((step I k).wt k' δ) i - (step I k).shiftedStepWeight k' i δ = PeriodModule.partialWeightSum (wP I k δ) i - etaWeight I k i δ := by
  have h1 : PeriodModule.partialWeightSum ((step I k).wt k' δ) i = PeriodModule.partialWeightSum (wP I k δ) i +
      k' * ∑ l ∈ Finset.univ.filter (fun l : Fin (n₀ * m) => l.val < i), (step I k).dθ ((step I k).blk l) δ := by
    simp only [PeriodModule.partialWeightSum, SemistableCompatibility.WeightChangeStepData.wt, Finset.mul_sum, ← Finset.sum_filter]
    rw [← Finset.sum_add_distrib]; rfl
  have h2 : (step I k).shiftedStepWeight k' i δ = etaWeight I k i δ +
      k' * ∑ l ∈ Finset.univ.filter (fun l : Fin (n₀ * m) => l.val < i), (step I k).dθ ((step I k).blk l) δ := by
    simp only [SemistableCompatibility.WeightChangeStepData.shiftedStepWeight]; rw [cnt_sum]; rfl
  rw [h1, h2]; ring

theorem bA_le_bnd : bA I ≤ weightBound₂ I := by rw [bound_eq_add]; omega
theorem mul_le_bound₂ : m * G ≤ weightBound₂ I := by rw [bound_eq_add]; omega
theorem bZ_le_bnd : bZ I ≤ weightBound₂ I := by rw [bound_eq_add]; omega

theorem abs_etaWeight_le (k : Fin Ks) (i : ℕ) (δ : Γ p) : |etaWeight I k i δ| ≤ (n₀ * m : ℕ) * (weightBound₂ I : ℤ) := by
  unfold etaWeight
  split_ifs
  · refine sum_abs_le _ _ _ (by positivity) fun l _ => ?_
    have h1 := aS_abs I k.val (oS I k l).1 δ
    have h2 : |I.ez (oS I k l).2 δ| ≤ bZ I := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast natAbs_ez_le_bZ I δ (oS I k l).2
    have := bound_eq_add I
    calc |aS I k.val (oS I k l).1 δ + I.ez (oS I k l).2 δ| ≤ |aS I k.val (oS I k l).1 δ| + |I.ez (oS I k l).2 δ| :=
          abs_add_le _ _
      _ ≤ weightBound₂ I := by push_cast [this]; have : (0 : ℤ) ≤ m * G := by positivity
                               linarith
  · simp; positivity

theorem wt_abs (k : Fin Ks) (k' : ℕ) (hk : k' ≤ 1) (δ : Γ p) (l : Fin (n₀ * m)) :
    |(step I k).wt k' δ l| ≤ 3 * (weightBound₂ I : ℤ) := by
  have h1 := abs_wP_le_add I k δ l
  have h2 := abs_dth_le_two_mul_bA I k ((step I k).blk l) δ
  have h3 : (bA I : ℤ) ≤ weightBound₂ I := by exact_mod_cast bA_le_bnd I
  have h4 : ((m * G : ℕ) : ℤ) ≤ weightBound₂ I := by exact_mod_cast mul_le_bound₂ I
  have hk' : (k' : ℤ) ≤ 1 := by exact_mod_cast hk
  have hk0 : (0 : ℤ) ≤ k' := by positivity
  simp only [SemistableCompatibility.WeightChangeStepData.wt]
  change |wP I k δ l + k' * auxiliaryDerivationDatum cls I.a' I.a k ((step I k).blk l) δ| ≤ _
  have h5 : |(k' : ℤ) * auxiliaryDerivationDatum cls I.a' I.a k ((step I k).blk l) δ| ≤ 2 * bA I := by
    rw [abs_mul, abs_of_nonneg hk0]; nlinarith [abs_nonneg (auxiliaryDerivationDatum cls I.a' I.a k ((step I k).blk l) δ)]
  push_cast at h4
  have h6 : (bA I : ℤ) + m * G ≤ weightBound₂ I := by have := bound_eq_add I; push_cast [this]; have : (0 : ℤ) ≤ bZ I := by positivity
                                                      linarith
  calc _ ≤ |wP I k δ l| + |(k' : ℤ) * auxiliaryDerivationDatum cls I.a' I.a k ((step I k).blk l) δ| := abs_add_le _ _
    _ ≤ 3 * (weightBound₂ I : ℤ) := by linarith

end
end StepWeightAbsBounds
end EichlerShimuraIwahori
end
section

open scoped Matrix Classical
open PadicHodge

namespace EichlerShimuraIwahori
namespace PoleInequalitiesBox
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}
open ShrunkSubgroupWeightSum LocalCharacterIngredients StepCharacterWeights StepCharacterOrderMonotone SortedClassesGeneric StepWeightBounds StepWeightAbsBounds

variable {H : Subgroup (Γ p)} {C : LRep p m} {J : Matrix (Fin m) (Fin m) ℤ} {G : ℕ} {χ' χ : Fin n₀ → Γ p → (Qp p)ˣ}
  {c Ks : ℕ} {cls : Γ p → Fin Ks} (I : LocalChoiceData H C J G χ' χ c Ks cls)

theorem abs_sw_le {N : ℕ} (w : Fin N → ℤ) (i : ℕ) (M : ℤ) (hM : 0 ≤ M) (h : ∀ l, |w l| ≤ M) : |PeriodModule.partialWeightSum w i| ≤ N * M := by
  unfold PeriodModule.partialWeightSum
  exact sum_abs_le _ _ M hM fun l _ => by split_ifs <;> simp [h l, hM]

theorem abs_wP_le_bound (k : Fin Ks) (δ : Γ p) (l : Fin (n₀ * m)) : |wP I k δ l| ≤ weightBound₂ I := by
  have h1 := abs_wP_le_add I k δ l
  have := bound_eq_add I
  have h0 : (0 : ℤ) ≤ bZ I := by positivity
  push_cast [this]; linarith

theorem g_eq : ((step I k).g : ℤ) = (n₀ * m : ℕ) * (8 * (weightBound₂ I : ℤ) + 2 * (n₀ * m : ℕ) + 2) := by
  simp only [step, gS]; push_cast; ring

theorem base_nonneg (k : Fin Ks) (i : ℕ) (δ : Γ p) : 0 ≤ ((gS I : ℕ) : ℤ) + PeriodModule.partialWeightSum (wP I k δ) i - etaWeight I k i δ := by
  have h1 := abs_sw_le (wP I k δ) i (weightBound₂ I) (by positivity) (abs_wP_le_bound I k δ)
  have h2 := abs_etaWeight_le I k i δ
  have hN : (0 : ℤ) ≤ (n₀ * m : ℕ) := by positivity
  have hb : (0 : ℤ) ≤ weightBound₂ I := by positivity
  rw [abs_le] at h1 h2
  simp only [gS]; push_cast at *
  nlinarith

theorem step_kB_eq_of_cls_eq (k : Fin Ks) (k' : ℕ) (hk : k' ≤ 1) (i : ℕ) (δ : Γ p) (hi : 1 ≤ i) (hi' : i ≤ n₀ * m)
    (hδ : cls δ = k) : ((step I k).kB i δ : ℤ) = (step I k).g + PeriodModule.partialWeightSum ((step I k).wt k' δ) i - (step I k).shiftedStepWeight k' i δ := by
  have e : (step I k).kB i δ = ((gS I : ℤ) + PeriodModule.partialWeightSum (wP I k δ) i - etaWeight I k i δ).toNat := by
    simp only [step]; rw [if_pos ⟨hδ, hi, hi'⟩]
  rw [e, Int.toNat_of_nonneg (base_nonneg I k i δ), add_sub_assoc, add_sub_assoc, sw_sub_ewt_eq_sw_sub_etaWeight]; rfl

theorem step_kB_eq_zero_of_cls_ne (k : Fin Ks) (i : ℕ) (δ : Γ p) (hδ : ¬ cls δ = k) : (step I k).kB i δ = 0 := by
  simp only [step]; rw [if_neg (fun h => hδ h.1)]

theorem abs_ewt_le (k : Fin Ks) (k' : ℕ) (hk : k' ≤ 1) (i : ℕ) (δ : Γ p) :
    |(step I k).shiftedStepWeight k' i δ| ≤ 3 * ((n₀ * m : ℕ) * (weightBound₂ I : ℤ)) := by
  have h1 := abs_etaWeight_le I k i δ
  have h2 : |∑ l ∈ Finset.univ.filter (fun l : Fin (n₀ * m) => l.val < i), (step I k).dθ ((step I k).blk l) δ| ≤
      (n₀ * m : ℕ) * (2 * (weightBound₂ I : ℤ)) :=
    sum_abs_le _ _ _ (by positivity) fun l _ => (abs_dth_le_two_mul_bA I k _ δ).trans (by have := bA_le_bnd I; push_cast; omega)
  have e : (step I k).shiftedStepWeight k' i δ = etaWeight I k i δ +
      k' * ∑ l ∈ Finset.univ.filter (fun l : Fin (n₀ * m) => l.val < i), (step I k).dθ ((step I k).blk l) δ := by
    simp only [SemistableCompatibility.WeightChangeStepData.shiftedStepWeight]; rw [cnt_sum]; rfl
  rw [e]
  have hk' : (k' : ℤ) ≤ 1 := by exact_mod_cast hk
  have hk0 : (0 : ℤ) ≤ k' := by positivity
  have h3 : |(k' : ℤ) * ∑ l ∈ Finset.univ.filter (fun l : Fin (n₀ * m) => l.val < i), (step I k).dθ ((step I k).blk l) δ|
      ≤ (n₀ * m : ℕ) * (2 * (weightBound₂ I : ℤ)) := by
    rw [abs_mul, abs_of_nonneg hk0]
    nlinarith [abs_nonneg (∑ l ∈ Finset.univ.filter (fun l : Fin (n₀ * m) => l.val < i),
      (step I k).dθ ((step I k).blk l) δ)]
  calc _ ≤ |etaWeight I k i δ| + _ := abs_add_le _ _
    _ ≤ _ := by linarith

theorem pole_strong (k : Fin Ks) (k' : ℕ) (hk : k' ≤ 1) (i : ℕ) (δ : Γ p) (T' : Finset (Fin (n₀ * m))) :
    (step I k).shiftedStepWeight k' i δ ≤ (step I k).g + ∑ l ∈ T', (step I k).wt k' δ l := by
  have h1 := abs_ewt_le I k k' hk i δ
  have h2 := sum_abs_le T' ((step I k).wt k' δ) (3 * (weightBound₂ I : ℤ)) (by positivity) fun l _ => wt_abs I k k' hk δ l
  rw [g_eq I]
  rw [abs_le] at h1 h2
  have hN : (0 : ℤ) ≤ (n₀ * m : ℕ) := by positivity
  have hb : (0 : ℤ) ≤ weightBound₂ I := by positivity
  nlinarith

theorem pole_off (k : Fin Ks) (i : ℕ) (δ : Γ p) (hi' : i ≤ n₀ * m) :
    (step I k).ew i δ ≤ (step I k).g + i * (step I k).lo δ := by
  have h1 := abs_etaWeight_le I k i δ
  rw [abs_le] at h1
  change etaWeight I k i δ ≤ _
  rw [g_eq I]
  simp only [step]
  have hi : (i : ℤ) ≤ (n₀ * m : ℕ) := by exact_mod_cast hi'
  have hN : (0 : ℤ) ≤ (n₀ * m : ℕ) := by positivity
  have hb : (0 : ℤ) ≤ weightBound₂ I := by positivity
  have hi0 : (0 : ℤ) ≤ i := by positivity
  nlinarith

theorem box (k : Fin Ks) (δ : Γ p) (l : Fin (n₀ * m)) :
    (step I k).lo δ + (n₀ * m : ℕ) ≤ (step I k).w δ l ∧ (step I k).w δ l + (n₀ * m : ℕ) ≤ (step I k).hi δ := by
  have h := abs_wP_le_bound I k δ l
  rw [abs_le] at h
  simp only [step]
  constructor <;> linarith [h.1, h.2]

end
end PoleInequalitiesBox
end EichlerShimuraIwahori
end
section

open scoped Matrix Classical
open PadicHodge

namespace EichlerShimuraIwahori
namespace StepGenericity
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}
open ShrunkSubgroupWeightSum LocalCharacterIngredients StepCharacterWeights StepCharacterOrderMonotone SortedClassesGeneric StepWeightBounds StepWeightAbsBounds PoleInequalitiesBox

variable {H : Subgroup (Γ p)} {C : LRep p m} {J : Matrix (Fin m) (Fin m) ℤ} {G : ℕ} {χ' χ : Fin n₀ → Γ p → (Qp p)ˣ}
  {c Ks : ℕ} {cls : Γ p → Fin Ks} (I : LocalChoiceData H C J G χ' χ c Ks cls)

theorem step_bet_pow_ne_p_pow_mul (hm : m = 1) (k : Fin Ks) (k' : ℕ) (hk : k' ≤ 1) (f : ℕ) (hf : 0 < f) (l l' : Fin (n₀ * m))
    (hl : l ≠ l') : (step I k).twistedFrobeniusEigenvalue k' l ^ f ≠ (p : Qp p) ^ f * (step I k).twistedFrobeniusEigenvalue k' l' ^ f := by
  subst hm
  have hx : (oS I k l).1 ≠ (oS I k l').1 := fun h => hl ((oS I k).injective (Prod.ext h (Subsingleton.elim _ _)))
  have hj : (oS I k l).2 = (oS I k l').2 := Subsingleton.elim _ _
  have hγ : I.γ (oS I k l).2 ≠ 0 := I.hζ _ |>.2.2.1
  obtain ⟨B, hBd⟩ : ∃ B : Fin n₀ → Qp p, B = fun x => bS I k.val x * I.bθ k x ^ k' := ⟨_, rfl⟩
  have hB : SemistableCompatibility.IsGenericFrobeniusValues B I.β := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    · simpa [hBd] using genB_bS I k
    · simpa [hBd] using genB_bS_mul I k
  have hB0 : ∀ y, B y ≠ 0 := fun y => by
    rw [hBd]; exact mul_ne_zero (crystallineChar_chS I k.val y).2.2.1 (pow_ne_zero _ (I.hθ k y).2.2.1)
  have e : ∀ l₀, (step I k).twistedFrobeniusEigenvalue k' l₀ = B (oS I k l₀).1 * I.γ (oS I k l₀).2 := fun l₀ => by
    simp only [SemistableCompatibility.WeightChangeStepData.twistedFrobeniusEigenvalue, step, SemistableCompatibility.WeightChangeStepData.blk, hBd]; ring
  rw [e, e, hj]
  intro h
  apply pow_ne_prime_pow_mul_pow_of_genB hB hB0 hx hf
  have hγ' : I.γ (oS I k l').2 ^ f ≠ 0 := pow_ne_zero _ (hj ▸ hγ)
  apply mul_right_cancel₀ hγ'
  calc B (oS I k l).1 ^ f * I.γ (oS I k l').2 ^ f = (B (oS I k l).1 * I.γ (oS I k l').2) ^ f := (mul_pow _ _ _).symm
    _ = (p : Qp p) ^ f * (B (oS I k l').1 * I.γ (oS I k l').2) ^ f := h
    _ = (p : Qp p) ^ f * B (oS I k l').1 ^ f * I.γ (oS I k l').2 ^ f := by rw [mul_pow]; ring

theorem step_properties (hSO : SemistableCompatibility.T.StepPropertiesOfData p) (hL : SemistableCompatibility.T.SemistableLocalLaws) (hTB : SemistableCompatibility.T.TupleTensorBasePointSingle p (n₀ := n₀) (m := m))
    (hTC : SemistableCompatibility.T.TuplePeriodsTwistInvariant p (n₀ := n₀) (m := m)) (hTA : SemistableCompatibility.T.TupleSortedAdmissible p (n₀ := n₀) (m := m)) (hBC : SemistableCompatibility.T.BasePointConjInvariant p)
    (hAC : SemistableCompatibility.T.AdmConj p) (hcls : ∀ δ, ∀ s ∈ H, cls (δ * s) = cls δ)
    (hcls2 : ∀ δ δ', cls δ = cls δ' → Classicality.SameFixedFieldEmbedding H δ δ') (k : Fin Ks) : (step I k).Ok I.H' (fun _ => C) c := by
  have hinv : ∀ δ, ∀ s ∈ I.H', ∀ x, auxiliaryDerivationDatum cls I.a' I.a k x (δ * s) = auxiliaryDerivationDatum cls I.a' I.a k x δ := fun δ s hs x => by
    simp only [auxiliaryDerivationDatum, aE, hcls δ s (I.le hs), (a'_inv I hs).1, (a'_inv I hs).2]
  have hwP : ∀ δ, ∀ s ∈ I.H', wP I k (δ * s) = wP I k δ := fun δ s hs => by
    funext l; simp only [wP, aS_inv I k.val hcls hs]
  have hew : ∀ δ, ∀ s ∈ I.H', ∀ i, etaWeight I k i (δ * s) = etaWeight I k i δ := fun δ s hs i => by
    simp only [etaWeight, aS_inv I k.val hcls hs, ez_mul_of_mem I hs]
  refine hSO n₀ m (step I k) I.H' C J G c I.γ I.β I.blk I.lev (bS I k.val) (fun x δ => aS I k.val x δ) I.Eθ I.fEθ
    hL hTB hTC hTA hBC hAC I.op I.gC I.gD I.chain I.γeq I.mB I.mL I.emb (fun x => crystallineChar_chS I k.val x)
    (fun x => I.hθ k x) (fun x δ hδ => dth_eq_zero_of_cls_ne I k x δ hδ) (fun x => I.vθ k x) (fun x => I.cong k x) (genB_bS I k)
    (genB_bS_mul I k) (ordMono I k) (fun δ hδ k' hk' => sort_cls I hcls2 k δ hδ k' hk')
    (fun δ _ => inj_off I k δ) (fun l => rfl) (fun δ l => by simp [step, wP])
    (fun i hi => crystallineChar_eta I k i hi) ?_ (fun k' hk i δ hi hi' hδ => step_kB_eq_of_cls_eq I k k' hk i δ hi hi' hδ)
    (fun k' hk i δ T' _ _ => pole_strong I k k' hk i δ T') (fun i δ hδ => step_kB_eq_zero_of_cls_ne I k i δ hδ)
    (fun i δ _ hi' _ => pole_off I k i δ hi') (fun δ l _ => box I k δ l)
    (fun hm k' hk f hf x y hxy => step_bet_pow_ne_p_pow_mul I hm k k' hk f hf x y hxy)
  intro δ s hs
  refine ⟨by simp only [step, hcls δ s (I.le hs)], fun x => ⟨aS_inv I k.val hcls hs x, hinv δ s hs x⟩,
    fun i => ⟨hew δ s hs i, ?_⟩, rfl, rfl⟩
  simp only [step, hcls δ s (I.le hs), hwP δ s hs, hew δ s hs]

end
end StepGenericity
end EichlerShimuraIwahori
end
section

open scoped Matrix Classical
open PadicHodge

namespace EichlerShimuraIwahori
namespace SwapPointRelationStatements
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}
open ShrunkSubgroupWeightSum LocalCharacterIngredients StepCharacterWeights

def StepSwaps : Prop := ∀ (H : Subgroup (Γ p)) (C : LRep p m) (J : Matrix (Fin m) (Fin m) ℤ) (G : ℕ)
  (χ' χ : Fin n₀ → Γ p → (Qp p)ˣ) (c Ks : ℕ) (cls : Γ p → Fin Ks) (I : LocalChoiceData H C J G χ' χ c Ks cls),
  SemistableCompatibility.T.TupleSwapConnected p (n₀ := n₀) (m := m) → SemistableCompatibility.T.AdmConj p → SemistableCompatibility.T.AdjacentSwapOrders p →
  (∀ k : Fin Ks, k.val = 0 → ∀ H' ≤ I.H', IsOpen (H' : Set (Γ p)) → ∀ f, PeriodModule.RDx H' f → ∀ α,
    SemistableCompatibility.IsStableFlagFrobeniusEigenvalues H' f ((step I k).pt (fun _ => C) 0) α → SemistableCompatibility.SwapPath ((p : Qp p) ^ f) α fun l => (step I k).twistedFrobeniusEigenvalue 0 l ^ f) ∧
  ∀ (k k' : Fin Ks), k'.val = k.val + 1 → ∀ f, 0 < f →
    SemistableCompatibility.SwapPath ((p : Qp p) ^ f) (fun l => (step I k).twistedFrobeniusEigenvalue 1 l ^ f) fun l => (step I k').twistedFrobeniusEigenvalue 0 l ^ f

def PtT : Prop := ∀ (H : Subgroup (Γ p)) (C : LRep p m) (J : Matrix (Fin m) (Fin m) ℤ) (G : ℕ)
  (χ' χ : Fin n₀ → Γ p → (Qp p)ˣ) (c Ks : ℕ) (cls : Γ p → Fin Ks) (I : LocalChoiceData H C J G χ' χ c Ks cls),
  SemistableCompatibility.T.SemistableLocalLaws → SemistableCompatibility.T.MonodromyDatumPoints p → SemistableCompatibility.T.TupleGenericOfChainMonodromy p → (∀ δ, ∀ s ∈ H, cls (δ * s) = cls δ) →
  ∀ (k : Fin Ks) (s : ℕ), s ≤ 1 →
    (∀ δ, HasHT I.H' ((step I k).pt (fun _ => C) s) δ (Finset.univ.val.map ((step I k).wt s δ))) ∧
    Crys I.H' (dgL ((step I k).chi s)) ∧ SSt I.H' ((step I k).pt (fun _ => C) s) ∧
    IsIntegralRepOn I.H' ((step I k).pt (fun _ => C) s) ∧ SemistableCompatibility.TyL (SemistableCompatibility.reindexedKronecker₂ 1 J) I.H' ((step I k).pt (fun _ => C) s) ∧
    ∀ H'' ≤ I.H', IsOpen (H'' : Set (Γ p)) → SemistableCompatibility.IsWeilDeligneGeneric H'' ((step I k).pt (fun _ => C) s)

def EndpointRelations : Prop := ∀ (H : Subgroup (Γ p)) (C : LRep p m) (J : Matrix (Fin m) (Fin m) ℤ) (G : ℕ)
  (χ' χ : Fin n₀ → Γ p → (Qp p)ˣ) (c Ks : ℕ) (cls : Γ p → Fin Ks) (I : LocalChoiceData H C J G χ' χ c Ks cls),
  SemistableCompatibility.T.SemistableLocalLaws → PhiModuleTheory.P.Same p → PhiModuleTheory.P.PDp p → (∀ δ, ∀ s ∈ H, cls (δ * s) = cls δ) →
  (∀ k : Fin Ks, k.val = 0 → SemistableCompatibility.OrbitConnected (SemistableCompatibility.reindexedKronecker₂ 1 J) (SemistableCompatibility.sumCharTensor χ' fun _ => C) ((step I k).pt (fun _ => C) 0)) ∧
  (∀ k : Fin Ks, k.val + 1 = Ks → SemistableCompatibility.OrbitConnected (SemistableCompatibility.reindexedKronecker₂ 1 J) ((step I k).pt (fun _ => C) 1) (SemistableCompatibility.sumCharTensor χ fun _ => C)) ∧
  (∀ k : Fin Ks, k.val = 0 → Rel (dgL χ') (dgL ((step I k).chi 0))) ∧
  (∀ k : Fin Ks, k.val + 1 = Ks → Rel (dgL ((step I k).chi 1)) (dgL χ))

def TupleGenericData : Prop := ∀ (H : Subgroup (Γ p)) (C : LRep p m) (J : Matrix (Fin m) (Fin m) ℤ) (G : ℕ)
  (χ' χ : Fin n₀ → Γ p → (Qp p)ˣ) (c Ks : ℕ) (cls : Γ p → Fin Ks) (I : LocalChoiceData H C J G χ' χ c Ks cls),
  SemistableCompatibility.T.CrystallineCharacterLaws₂ p → SemistableCompatibility.T.MonodromyDatumPoints p → SemistableCompatibility.T.GenDat p → (∀ δ, ∀ s ∈ H, cls (δ * s) = cls δ) →
  ∀ (k : Fin Ks) (s : ℕ), s ≤ 1 → SemistableCompatibility.GenData I.H' C ((step I k).chi s)

end
end SwapPointRelationStatements
end EichlerShimuraIwahori
end
section

open scoped Matrix Classical
open PadicHodge

namespace EichlerShimuraIwahori
namespace LocalDataAssembly
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open ShrunkSubgroupWeightSum LocalCharacterIngredients StepCharacterWeights StepCharacterOrderMonotone StepGenericity SwapPointRelationStatements

theorem localDataAtPlaceWithRelations_of (n₀ m : ℕ) (hC : SemistableCompatibility.T.CrystallineCharacterLaws₂ p) (hL : SemistableCompatibility.T.SemistableLocalLaws) (hRN : SemistableCompatibility.T.MonodromyDatumPoints p) (hGC : SemistableCompatibility.T.GoodChain p)
    (hTB : SemistableCompatibility.T.TupleTensorBasePointSingle p (n₀ := n₀) (m := m)) (hTC : SemistableCompatibility.T.TuplePeriodsTwistInvariant p (n₀ := n₀) (m := m))
    (hTA : SemistableCompatibility.T.TupleSortedAdmissible p (n₀ := n₀) (m := m)) (hBC : SemistableCompatibility.T.BasePointConjInvariant p) (hAC : SemistableCompatibility.T.AdmConj p)
    (hTS : SemistableCompatibility.T.TupleSwapConnected p (n₀ := n₀) (m := m)) (hSO' : SemistableCompatibility.T.AdjacentSwapOrders p) (hGT : SemistableCompatibility.T.TupleGenericOfChainMonodromy p) (hGD : SemistableCompatibility.T.GenDat p)
    (hSa : PhiModuleTheory.P.Same p) (hPD : PhiModuleTheory.P.PDp p) (hSO : SemistableCompatibility.T.StepPropertiesOfData p) (hA : StepSwaps (p := p) (n₀ := n₀) (m := m))
    (hB : PtT (p := p) (n₀ := n₀) (m := m)) (hRl : EndpointRelations (p := p) (n₀ := n₀) (m := m))
    (hD : TupleGenericData (p := p) (n₀ := n₀) (m := m)) : SemistableCompatibility.T.LocalDataAtPlaceWithRelations p (n₀ := n₀) (m := m) := by
  intro H C J G χ' χ c Ks cls hKs hG hT' hT hcls hcls2
  obtain ⟨I⟩ := CharacterDataExistence.nonempty_ing_of_admissible (c := c) hC hL hGC hG hT' hT hcls
  obtain ⟨hA0, hA1⟩ := hA H C J G χ' χ c Ks cls I hTS hAC hSO'
  obtain ⟨hR1, hR2, hR3, hR4⟩ := hRl H C J G χ' χ c Ks cls I hL hSa hPD hcls
  have hP := hB H C J G χ' χ c Ks cls I hL hRN hGT hcls
  have hGn := hD H C J G χ' χ c Ks cls I hC hRN hGD hcls
  refine ⟨I.H', fun _ => C, step I, rfl, I.le, I.op, ⟨hKs, fun k => step_properties I hSO hL hTB hTC hTA hBC hAC hcls hcls2 k,
    fun δ => ⟨cls δ, rfl, fun k h => h.symm⟩, ?_, hA0, hA1⟩, fun k δ => Iff.rfl,
    fun k δ => ⟨(hP k 0 (Nat.zero_le 1)).1 δ, (hP k 1 le_rfl).1 δ⟩, hR1, hR2, hR3, hR4,
    fun k s hs => (hP k s hs).2.1, fun k => ⟨hGn k 0 (Nat.zero_le 1), hGn k 1 le_rfl⟩, ?_⟩
  · intro k k' hk x h _
    change chS I k'.val x h = chS I k.val x h * I.θ k x h ^ 1
    rw [hk, chS_succ_eq_mul, pow_one]
  · intro k P hPm
    rcases hPm with rfl | hPm
    · exact (hP k 0 (Nat.zero_le 1)).2.2
    · rw [Set.mem_singleton_iff] at hPm; subst hPm; exact (hP k 1 le_rfl).2.2

end
end LocalDataAssembly
end EichlerShimuraIwahori
end
section

namespace SemistableCompatibility

theorem localDataAtPlaceWithRelations_of (p : ℕ) [Fact p.Prime] (n₀ m : ℕ) (hC : T.CrystallineCharacterLaws₂ p) (hL : T.SemistableLocalLaws) (hRN : T.MonodromyDatumPoints p)
    (hGC : T.GoodChain p) (hTB : T.TupleTensorBasePointSingle p (n₀ := n₀) (m := m)) (hTC : T.TuplePeriodsTwistInvariant p (n₀ := n₀) (m := m))
    (hTA : T.TupleSortedAdmissible p (n₀ := n₀) (m := m)) (hBC : T.BasePointConjInvariant p) (hAC : T.AdmConj p)
    (hTS : T.TupleSwapConnected p (n₀ := n₀) (m := m)) (hSO' : T.AdjacentSwapOrders p) (hGT : T.TupleGenericOfChainMonodromy p) (hGD : T.GenDat p)
    (hSa : PhiModuleTheory.P.Same p) (hPD : PhiModuleTheory.P.PDp p) (hSO : T.StepPropertiesOfData p) (hA : EichlerShimuraIwahori.SwapPointRelationStatements.StepSwaps (p := p) (n₀ := n₀) (m := m))
    (hB : EichlerShimuraIwahori.SwapPointRelationStatements.PtT (p := p) (n₀ := n₀) (m := m)) (hRl : EichlerShimuraIwahori.SwapPointRelationStatements.EndpointRelations (p := p) (n₀ := n₀) (m := m))
    (hD : EichlerShimuraIwahori.SwapPointRelationStatements.TupleGenericData (p := p) (n₀ := n₀) (m := m)) : T.LocalDataAtPlaceWithRelations p (n₀ := n₀) (m := m) :=
  EichlerShimuraIwahori.LocalDataAssembly.localDataAtPlaceWithRelations_of n₀ m hC hL hRN hGC hTB hTC hTA hBC hAC hTS hSO' hGT hGD hSa hPD hSO hA hB hRl hD

end SemistableCompatibility

end
