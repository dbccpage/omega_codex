import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.NormalisedFrobeniusValue
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.EmbeddingsAndPlaces
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.FrobeniusInertiaField
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.LocalDataOverP
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.NonpolarisedIwahoriLifting
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.DualBlock
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.IsomorphismInvariance
section

open scoped Matrix Classical Pointwise
open PadicHodge PadicHodge.Z

noncomputable section
namespace SemistableCompatibility
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}
def IsAdmissibleCharacterTuple (H : Subgroup (Γ p)) (m G : ℕ) (χ : Fin n₀ → Γ p → (Qp p)ˣ) : Prop :=
  ∃ a : Γ p → Fin n₀ → ℤ, PhiModuleTheory.P.Chr H χ a ∧ IsIntegralRepOn H (dgL χ) ∧ (∀ γ, Function.Injective (a γ)) ∧
    (∀ k, 0 < k → k < n₀ → ¬ PhiModuleTheory.P.Brk a k) ∧ (m = 1 ∨ TwoCl m G a)
namespace T
variable (p)
def LocalDataAtPlaceWithRelations : Prop := ∀ (H : Subgroup (Γ p)) (C : LRep p m) (J : Matrix (Fin m) (Fin m) ℤ) (G : ℕ)
  (χ' χ : Fin n₀ → Γ p → (Qp p)ˣ) (c Ks : ℕ) (cls : Γ p → Fin Ks), 0 < Ks → IsRealisedByMonodromyDatum H C J G → IsAdmissibleCharacterTuple H m G χ' → IsAdmissibleCharacterTuple H m G χ →
  (∀ δ, ∀ s ∈ H, cls (δ * s) = cls δ) → (∀ δ δ', cls δ = cls δ' → Classicality.SameFixedFieldEmbedding H δ δ') →
  ∃ (H' : Subgroup (Γ p)) (C' : Fin n₀ → LRep p m) (S : Fin Ks → WeightChangeStepData p n₀ m), C' = (fun _ => C) ∧ H' ≤ H ∧
    IsOpen (H' : Set (Γ p)) ∧ LocalWeightChangeData H' C' c Ks S ∧ (∀ k δ, (S k).IsB δ ↔ cls δ = k) ∧
    (∀ k : Fin Ks, ∀ δ, HasHT H' ((S k).pt C' 0) δ (Finset.univ.val.map ((S k).wt 0 δ)) ∧
      HasHT H' ((S k).pt C' 1) δ (Finset.univ.val.map ((S k).wt 1 δ))) ∧
    (∀ k : Fin Ks, k.val = 0 → OrbitConnected (reindexedKronecker₂ 1 J) (sumCharTensor χ' fun _ => C) ((S k).pt C' 0)) ∧
    (∀ k : Fin Ks, k.val + 1 = Ks → OrbitConnected (reindexedKronecker₂ 1 J) ((S k).pt C' 1) (sumCharTensor χ fun _ => C)) ∧
    (∀ k : Fin Ks, k.val = 0 → Rel (dgL χ') (dgL ((S k).chi 0))) ∧
    (∀ k : Fin Ks, k.val + 1 = Ks → Rel (dgL ((S k).chi 1)) (dgL χ)) ∧
    (∀ k : Fin Ks, ∀ s ≤ 1, Crys H' (dgL ((S k).chi s))) ∧
    (∀ k : Fin Ks, GenData H' C ((S k).chi 0) ∧ GenData H' C ((S k).chi 1)) ∧
    ∀ k : Fin Ks, ∀ P ∈ ({(S k).pt C' 0, (S k).pt C' 1} : Set (LRep p (n₀ * m))), SSt H' P ∧ IsIntegralRepOn H' P ∧
      TyL (reindexedKronecker₂ 1 J) H' P ∧ ∀ H'' ≤ H', IsOpen (H'' : Set (Γ p)) → IsWeilDeligneGeneric H'' P
def CrystallineWeightChangeAtP : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : CharactersWithLocalConditions.Fld) (μ μ' : LocalLiftingRing.HodgeTateWeightFamily l) (R R' : AutomorphyLiftingStatement.Rep (n * 1) (AutomorphyLiftingStatement.Ol l)) (lo hi : ℤ),
  1 < n → FiniteDimensional ℚ K → AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal K) R → AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal K) R' → DeRhamReciprocity.IsPotCrystallineWithWeights K μ R → DeRhamReciprocity.IsPotCrystallineWithWeights K μ' R' →
  DworkFamily.IsRegularHodgeTate (n * 1) μ → DeRhamReciprocity.IsBreakFreeDiagonalisable R → DeRhamReciprocity.IsBreakFreeDiagonalisable R' → (∀ j, ∀ x ∈ μ j + μ' j, lo ≤ x ∧ x ≤ hi) →
  WeightChangeHypothesisAtL K R' R μ' μ (FramedDeformation.crystallineBoxCondition l (n * 1) lo hi)
def CrystallineLocalConditionsAtPOfInputs : Prop := (∀ (p : ℕ) [Fact p.Prime] (n₀ : ℕ), LocalDataAtPlaceWithRelations p (n₀ := n₀) (m := 1)) →
  (∀ (p : ℕ) [Fact p.Prime], BaseL2 p) → FramedDeformation.T.CrystallineFamilies → FramedDeformation.T.BoxLaw → (∀ (p : ℕ) [Fact p.Prime], GenericEigenvalueElement p) → SemistableLocalLaws →
  (∀ (p : ℕ) [Fact p.Prime], PhiModuleTheory.P.Same p) → CrystallineWeightChangeAtP
end T
end SemistableCompatibility
end
end
section

open scoped Classical
open PadicHodge

namespace SemistableCompatibility.EigenvalueProductRelation
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ : ℕ}

theorem ps (bu : Fin n₀ → (Qp p)ˣ) (k : ℕ) (a : Fin n₀) :
    ∏ c, bu c ^ ((Pi.single a 1 : Fin n₀ → ℤ) c * (k : ℤ)) = bu a ^ k := by
  rw [Finset.prod_eq_single a (fun c _ hc => by rw [Pi.single_eq_of_ne hc, zero_mul, zpow_zero]) (by simp),
    Pi.single_eq_same, one_mul, zpow_natCast]

theorem prod_e (bu : Fin n₀ → (Qp p)ˣ) (k : ℕ) (a a' : Fin n₀) :
    ∏ c, bu c ^ ((Pi.single a 1 - Pi.single a' 1 : Fin n₀ → ℤ) c * (k : ℤ)) = bu a ^ k / bu a' ^ k := by
  simp only [Pi.sub_apply, sub_mul, zpow_sub, ← div_eq_mul_inv]
  rw [Finset.prod_div_distrib, ps, ps]

theorem psub (F G : ℕ →₀ ℤ) (u : ℕ → (Qp p)ˣ) (k : ℕ) :
    (F - G).prod (fun x n => u x ^ (n * (k : ℤ))) =
      F.prod (fun x n => u x ^ (n * (k : ℤ))) / G.prod (fun x n => u x ^ (n * (k : ℤ))) := by
  rw [sub_eq_add_neg, Finsupp.prod_add_index' (fun _ => by simp) (fun x b1 b2 => by rw [add_mul, zpow_add]),
    Finsupp.prod_neg_index (fun _ => by simp), div_eq_mul_inv, ← Finsupp.prod_inv]
  simp only [neg_mul, zpow_neg]

theorem prod_f (βu : ℕ → (Qp p)ˣ) (k : ℕ) (B B' : ℕ) :
    (Finsupp.single B (1 : ℤ) - Finsupp.single B' 1).prod (fun x n => βu x ^ (n * (k : ℤ))) = βu B ^ k / βu B' ^ k := by
  rw [psub, Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), one_mul, zpow_natCast,
    zpow_natCast]

theorem prime_zpow_injective {x y : ℤ} (h : (p : Qp p) ^ x = (p : Qp p) ^ y) : x = y := by
  have h1 : ‖(p : Qp p)‖ ^ x = ‖(p : Qp p)‖ ^ y := by rw [← norm_zpow, ← norm_zpow, h]
  exact zpow_right_injective₀ (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
    (ne_of_lt DefiniteUnitaryGroup.norm_prime_lt_one₇) h1

end
end SemistableCompatibility.EigenvalueProductRelation

namespace SemistableCompatibility.EigenvalueProductRelation
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ : ℕ}
open scoped Classical
open PadicHodge

theorem gen_eq {b : Fin n₀ → Qp p} {β : ℕ → Qp p} (hG : IsGenericFrobeniusValues b β) (hb : ∀ a, b a ≠ 0) {a a' : Fin n₀}
    {B B' k : ℕ} (hβ : β B ≠ 0) (hβ' : β B' ≠ 0) (hk : 0 < k) {j : ℤ}
    (h : (b a * β B) ^ k = (p : Qp p) ^ j * (b a' * β B') ^ k) : a = a' ∧ B = B' := by
  let β2 : ℕ → Qp p := fun x => if β x = 0 then 1 else β x
  have h2 : ∀ x, β2 x ≠ 0 := fun x => by
    simp only [β2]; split_ifs with hx
    · exact one_ne_zero
    · exact hx
  let bu : Fin n₀ → (Qp p)ˣ := fun c => Units.mk0 (b c) (hb c)
  let βu : ℕ → (Qp p)ˣ := fun x => Units.mk0 (β2 x) (h2 x)
  have hsupp : ∀ x ∈ (Finsupp.single B (1 : ℤ) - Finsupp.single B' 1).support, β x ≠ 0 := fun x hx => by
    rcases Finset.mem_union.1 (Finsupp.support_sub hx) with h1 | h1
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h1)]; exact hβ
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h1)]; exact hβ'
  have E1 : ∏ c, b c ^ ((Pi.single a 1 - Pi.single a' 1 : Fin n₀ → ℤ) c * (k : ℤ)) =
      ((∏ c, bu c ^ ((Pi.single a 1 - Pi.single a' 1 : Fin n₀ → ℤ) c * (k : ℤ)) : (Qp p)ˣ) : Qp p) := by
    rw [Units.coe_prod]
    exact Finset.prod_congr rfl fun c _ => by rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
  have E2 : ∏ x ∈ (Finsupp.single B (1 : ℤ) - Finsupp.single B' 1).support,
      β x ^ ((Finsupp.single B (1 : ℤ) - Finsupp.single B' 1 : ℕ →₀ ℤ) x * (k : ℤ)) =
      (((Finsupp.single B (1 : ℤ) - Finsupp.single B' 1).prod fun x n => βu x ^ (n * (k : ℤ)) : (Qp p)ˣ) : Qp p) := by
    rw [Finsupp.prod, Units.coe_prod]
    exact Finset.prod_congr rfl fun x hx => by
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]; simp only [β2, if_neg (hsupp x hx)]
  obtain ⟨he, he'⟩ := hG (Pi.single a 1 - Pi.single a' 1) (Finsupp.single B 1 - Finsupp.single B' 1) k j hk (by
    rw [E1, E2, prod_e, prod_f]
    simp only [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_mk0, bu, βu, β2, if_neg hβ, if_neg hβ']
    have hY : (b a' * β B') ^ k ≠ 0 := pow_ne_zero _ (mul_ne_zero (hb a') hβ')
    rw [div_mul_div_comm, ← mul_pow, ← mul_pow, h, mul_div_assoc, div_self hY, mul_one])
  have ha : a = a' := by
    by_contra hne
    have := congrFun he a
    rw [Pi.sub_apply, Pi.single_eq_of_ne hne] at this
    simp at this
  refine ⟨ha, ?_⟩
  have := sub_eq_zero.1 he'
  exact (Finsupp.single_left_inj one_ne_zero).1 this

theorem lam_rel {b : Fin n₀ → Qp p} {β : ℕ → Qp p} (hG : IsGenericFrobeniusValues b β) (hb : ∀ a, b a ≠ 0) {a a' : Fin n₀}
    {B B' L L' f : ℕ} (hf : 0 < f) (hβ : β B ≠ 0) (hβ' : β B' ≠ 0) {k0 : ℤ}
    (h : (b a * (β B * (p : Qp p) ^ L)) ^ f = (p : Qp p) ^ ((f : ℤ) * k0) * (b a' * (β B' * (p : Qp p) ^ L')) ^ f) :
    a = a' ∧ B = B' ∧ (L : ℤ) = k0 + L' := by
  have hp : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : ∀ (c : Qp p) (M : ℕ), (c * (p : Qp p) ^ M) ^ f = c ^ f * (p : Qp p) ^ ((f : ℤ) * M) := fun c M => by
    rw [show ((f : ℤ) * M) = ((M * f : ℕ) : ℤ) by push_cast; ring, zpow_natCast, mul_pow, pow_mul]
  rw [← mul_assoc, ← mul_assoc, e, e] at h
  have hX : (b a * β B) ^ f = (p : Qp p) ^ ((f : ℤ) * k0 + f * L' - f * L) * (b a' * β B') ^ f := by
    rw [zpow_sub₀ hp, zpow_add₀ hp]
    have hP : (p : Qp p) ^ ((f : ℤ) * L) ≠ 0 := zpow_ne_zero _ hp
    field_simp
    linear_combination h
  obtain ⟨rfl, rfl⟩ := gen_eq hG hb hβ hβ' hf hX
  refine ⟨rfl, rfl, ?_⟩
  have hX0 : (b a * β B) ^ f ≠ 0 := pow_ne_zero _ (mul_ne_zero (hb a) hβ)
  have h3 : (p : Qp p) ^ ((f : ℤ) * L) = (p : Qp p) ^ ((f : ℤ) * k0 + f * L') := by
    rw [zpow_add₀ hp]
    have := h
    rw [mul_left_comm] at this
    exact mul_left_cancel₀ hX0 this
  have h4 := prime_zpow_injective h3
  have hf' : (f : ℤ) ≠ 0 := by exact_mod_cast hf.ne'
  have : (f : ℤ) * L = f * (k0 + L') := by rw [h4]; ring
  exact mul_left_cancel₀ hf' this

end
end SemistableCompatibility.EigenvalueProductRelation
end
section

noncomputable section
namespace SemistableCompatibility
namespace SwapWeightOrder

def relativePermutationWeight {N : ℕ} (s t : Equiv.Perm (Fin N)) : ℕ := ∑ a : Fin N, (a : ℕ) * (t.symm (s a) : ℕ)

theorem wgt_le_cube {N : ℕ} (s t : Equiv.Perm (Fin N)) : relativePermutationWeight s t ≤ N * N * N := by
  unfold relativePermutationWeight
  calc ∑ a : Fin N, (a : ℕ) * (t.symm (s a) : ℕ) ≤ ∑ _a : Fin N, N * N :=
        Finset.sum_le_sum fun a _ => Nat.mul_le_mul a.isLt.le (t.symm (s a)).isLt.le
    _ = N * N * N := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

theorem wgt_mul_adjacent_swap {N : ℕ} (s t : Equiv.Perm (Fin N)) (i j : Fin N) (hij : j.val = i.val + 1) :
    relativePermutationWeight (s * Equiv.swap i j) t + (t.symm (s j) : ℕ) = relativePermutationWeight s t + (t.symm (s i) : ℕ) := by
  have hne : i ≠ j := by intro h; rw [h] at hij; omega
  have e1 : relativePermutationWeight (s * Equiv.swap i j) t = ∑ a : Fin N, (Equiv.swap i j a : ℕ) * (t.symm (s a) : ℕ) := by
    unfold relativePermutationWeight
    exact Fintype.sum_equiv (Equiv.swap i j) _ _ (fun a => by simp [Equiv.Perm.mul_apply])
  rw [e1]; unfold relativePermutationWeight
  have hj : j ∈ (Finset.univ : Finset (Fin N)).erase i := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj]
  have hrest : ∑ a ∈ ((Finset.univ : Finset (Fin N)).erase i).erase j, (Equiv.swap i j a : ℕ) * (t.symm (s a) : ℕ)
      = ∑ a ∈ ((Finset.univ : Finset (Fin N)).erase i).erase j, (a : ℕ) * (t.symm (s a) : ℕ) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_erase, Finset.mem_erase] at ha
    rw [Equiv.swap_apply_of_ne_of_ne ha.2.1 ha.1]
  rw [hrest, Equiv.swap_apply_left, Equiv.swap_apply_right, hij]
  ring

theorem swap_lt {N : ℕ} (i j a b : Fin N) (hij : j.val = i.val + 1) (hab : a.val ≠ j.val ∨ b.val ≠ i.val)
    (h : Equiv.swap i j a < Equiv.swap i j b) : a < b := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def] at h
  split_ifs at h <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

end SwapWeightOrder

open SwapWeightOrder in
theorem linExt {p : ℕ} [Fact p.Prime] : SemistableCompatibility.T.LinExt p := by
  intro N R q lam s t _hR hgen hs ht _hinj
  suffices key : ∀ k, ∀ s0 : Equiv.Perm (Fin N), N * N * N - relativePermutationWeight s0 t = k →
      (∀ i j, Relation.TransGen R (s0 i) (s0 j) → i < j) → SwapPath q (lam ∘ s0) (lam ∘ t) from
    key _ s rfl hs
  clear hs s
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro s hk hs
  by_cases hst : s = t
  · subst hst; exact Relation.ReflTransGen.refl
  obtain ⟨i, j, hij, hdesc⟩ : ∃ i j : Fin N, j.val = i.val + 1 ∧ t.symm (s j) < t.symm (s i) := by
    by_contra hno
    push Not at hno
    apply hst
    rcases N with _ | n
    · exact Equiv.ext fun a => a.elim0
    have hmono : StrictMono (fun a => t.symm (s a)) := by
      refine Fin.strictMono_iff_lt_succ.2 fun a => lt_of_le_of_ne (hno _ _ (by simp)) ?_
      intro h
      exact (Fin.castSucc_lt_succ (i := a)).ne (s.injective (t.symm.injective h))
    have hid := hmono.eq_id
    refine Equiv.ext fun a => ?_
    have h := congrFun hid a
    simp only [id] at h
    calc s a = t (t.symm (s a)) := (t.apply_symm_apply _).symm
      _ = t a := by rw [h]
  have hnot1 : ¬ Relation.TransGen R (s i) (s j) := by
    intro h
    have := ht (t.symm (s i)) (t.symm (s j)) (by simpa using h)
    exact absurd this (lt_asymm hdesc)
  have hnot2 : ¬ Relation.TransGen R (s j) (s i) := by
    intro h
    have := hs j i h
    rw [Fin.lt_def] at this; omega
  have hxy : s i ≠ s j := by
    intro h
    have := s.injective h
    rw [this] at hij; omega
  obtain ⟨g1, g2, g3⟩ := hgen _ _ hxy hnot1 hnot2
  have hs' : ∀ a b, Relation.TransGen R ((s * Equiv.swap i j) a) ((s * Equiv.swap i j) b) → a < b := by
    intro a b hab
    have hab' : Relation.TransGen R (s (Equiv.swap i j a)) (s (Equiv.swap i j b)) := hab
    by_cases hc : a = j ∧ b = i
    · obtain ⟨rfl, rfl⟩ := hc
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left] at hab'
      exact absurd hab' hnot1
    · refine swap_lt i j a b hij ?_ (hs _ _ hab')
      by_contra hc'
      push Not at hc'
      exact hc ⟨Fin.ext hc'.1, Fin.ext hc'.2⟩
  have hw := wgt_mul_adjacent_swap s t i j hij
  have hw2 := wgt_le_cube (s * Equiv.swap i j) t
  have hd : (t.symm (s j) : ℕ) < t.symm (s i) := hdesc
  refine Relation.ReflTransGen.head (b := lam ∘ (s * Equiv.swap i j)) ⟨i, j, hij, rfl, g1, g2, g3⟩ ?_
  refine ih (N * N * N - relativePermutationWeight (s * Equiv.swap i j) t) ?_ (s * Equiv.swap i j) rfl hs'
  generalize N * N * N = M at *
  omega

end SemistableCompatibility
end
end
section

open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

namespace SemistableCompatibility.GenericFibreConjugation
noncomputable section
variable {p N : ℕ} [Fact p.Prime]

theorem gen_one {K : Fld} {R' : Rep N (Ol p)} (h : IsHom (Gal K) R') : gen R' 1 = 1 := by
  have e := h 1 (Gal K).one_mem 1 (Gal K).one_mem
  rw [mul_one] at e
  have e2 : R' 1 = 1 := by
    have := congrArg (fun x => (R' 1)⁻¹ * x) e
    simpa using this.symm
  simp [gen, e2]

theorem gen_conj {K : Fld} {R' : Rep N (Ol p)} (h : IsHom (Gal K) R') {s c : G} (hs : s ∈ Gal K)
    (hc : c ∈ Gal K) : gen R' (s * c * s⁻¹) = gen R' s * gen R' c * (gen R' s)⁻¹ := by
  have hg := DeRhamReciprocity.F.LocalFrobeniusWeights.CharpolyRootPowers.gen_hom h
  have hi : gen R' s⁻¹ = (gen R' s)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← hg s hs s⁻¹ ((Gal K).inv_mem hs), mul_inv_cancel, gen_one h]
  rw [hg _ ((Gal K).mul_mem hs hc) _ ((Gal K).inv_mem hs), hg s hs c hc, hi]

theorem move {K Z L' : Fld} (hZ : (Gal Z).Normal) (hKZ : K ≤ Z) {R' : Rep N (Ol p)} (rep : IsHom (Gal K) R')
    {P₀ P : Ideal Zb} (hP₀ : P₀.IsMaximal) {j₀ j : Qb →+* Ql p} (h₀ : Ind j₀ P₀) (hsame : Same K P₀ P)
    (hj : Ind j P) (hloc : loc L' P ≤ Gal Z) :
    ∃ (γ : Γ p) (X : GL (Fin N) (Qp p)), (∀ g ∈ localGaloisComap j L' P, γ⁻¹ * g * γ ∈ localGaloisComap j₀ Z P₀) ∧
      ∀ g ∈ localGaloisComap j L' P, localPullbackRep j R' g = X * localPullbackRep j₀ R' (γ⁻¹ * g * γ) * X⁻¹ := by
  obtain ⟨s, hs, rfl⟩ := hsame
  have hj' : Ind (j.comp (s : Qb →+* Qb)) P₀ := PadicHodge.Ind.smul hj
  obtain ⟨γ, eγ⟩ := LarsenPink.exists_gal hP₀ h₀ hj'
  have key : ∀ δ : Γ p, res j₀ (γ⁻¹ * δ * γ) = s⁻¹ * res j δ * s := fun δ => by
    rw [← LarsenPink.res_conj eγ δ, PadicHodge.res_comp]
  have inZ : ∀ δ ∈ localGaloisComap j L' (s • P₀), res j₀ (γ⁻¹ * δ * γ) ∈ Gal Z := fun δ hδ => by
    rw [key]
    have := hZ.conj_mem _ (hloc hδ) s⁻¹
    rwa [inv_inv] at this
  refine ⟨γ, gen R' s, fun δ hδ => (LarsenPink.mem_localGaloisSubgroup_iff h₀).2 (inZ δ hδ), fun δ hδ => ?_⟩
  have e : res j δ = s * res j₀ (γ⁻¹ * δ * γ) * s⁻¹ := by rw [key]; group
  show gen R' (res j δ) = gen R' s * gen R' (res j₀ (γ⁻¹ * δ * γ)) * (gen R' s)⁻¹
  rw [e]
  exact gen_conj rep hs (IntermediateField.fixingSubgroup_le hKZ (inZ δ hδ))

end
end SemistableCompatibility.GenericFibreConjugation
end
section

open scoped Matrix Classical Pointwise
open PadicHodge PadicHodge.Z

noncomputable section
namespace SemistableCompatibility
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}
def WeightChangeStepData.tw (S : WeightChangeStepData p n₀ m) (κ : Γ p → (Qp p)ˣ) (u : Qp p) : WeightChangeStepData p n₀ m :=
  { S with χ := fun a h => S.χ a h * κ h, β := fun l => S.β l * u, η := fun i h => S.η i h * κ h ^ i }
def LocalWeightChangeConclusion (H' : Subgroup (Γ p)) (C : LRep p m) (C' : Fin n₀ → LRep p m) (J : Matrix (Fin m) (Fin m) ℤ)
    (χ' χ : Fin n₀ → Γ p → (Qp p)ˣ) (c Ks : ℕ) (cls : Γ p → Fin Ks) (S : Fin Ks → WeightChangeStepData p n₀ m) : Prop :=
    IsOpen (H' : Set (Γ p)) ∧ LocalWeightChangeData H' C' c Ks S ∧ (∀ k δ, (S k).IsB δ ↔ cls δ = k) ∧
    (∀ k : Fin Ks, ∀ δ, HasHT H' ((S k).pt C' 0) δ (Finset.univ.val.map ((S k).wt 0 δ)) ∧
      HasHT H' ((S k).pt C' 1) δ (Finset.univ.val.map ((S k).wt 1 δ))) ∧
    (∀ k : Fin Ks, k.val = 0 → OrbitConnected (reindexedKronecker₂ 1 J) (sumCharTensor χ' fun _ => C) ((S k).pt C' 0)) ∧
    (∀ k : Fin Ks, k.val + 1 = Ks → OrbitConnected (reindexedKronecker₂ 1 J) ((S k).pt C' 1) (sumCharTensor χ fun _ => C)) ∧
    (∀ k : Fin Ks, k.val = 0 → Rel (dgL χ') (dgL ((S k).chi 0))) ∧
    (∀ k : Fin Ks, k.val + 1 = Ks → Rel (dgL ((S k).chi 1)) (dgL χ)) ∧
    (∀ k : Fin Ks, ∀ s ≤ 1, Crys H' (dgL ((S k).chi s))) ∧
    (∀ k : Fin Ks, GenData H' C ((S k).chi 0) ∧ GenData H' C ((S k).chi 1)) ∧
    ∀ k : Fin Ks, ∀ P ∈ ({(S k).pt C' 0, (S k).pt C' 1} : Set (LRep p (n₀ * m))), SSt H' P ∧ IsIntegralRepOn H' P ∧
      TyL (reindexedKronecker₂ 1 J) H' P ∧ ∀ H'' ≤ H', IsOpen (H'' : Set (Γ p)) → IsWeilDeligneGeneric H'' P
namespace T
variable (p)
def TwU : Prop := ∀ (H' : Subgroup (Γ p)) (C : LRep p m) (J : Matrix (Fin m) (Fin m) ℤ) (χ' χ : Fin n₀ → Γ p → (Qp p)ˣ)
  (c Ks : ℕ) (cls : Γ p → Fin Ks) (S : Fin Ks → WeightChangeStepData p n₀ m) (κ : Γ p → (Qp p)ˣ) (u : Qp p),
  IsIntegralCrystallineCharacter ⊤ κ u (fun _ => 0) → (∀ g, ‖((κ g : (Qp p)ˣ) : Qp p) - 1‖ ≤ ‖(p : Qp p)‖ ^ 2) →
  SSt H' C → IsIntegralRepOn H' C → TyL J H' C →
  LocalWeightChangeConclusion H' C (fun _ => C) J χ' χ c Ks cls S → LocalWeightChangeConclusion H' C (fun _ => C) J χ' χ c Ks cls fun k => (S k).tw κ u
def UnramifiedCharLargePrimeDegree : Prop := ∀ D : ℕ, ∃ (κ : Γ p → (Qp p)ˣ) (u : Qp p), IsIntegralCrystallineCharacter ⊤ κ u (fun _ => 0) ∧
  (∀ g, ‖((κ g : (Qp p)ˣ) : Qp p) - 1‖ ≤ ‖(p : Qp p)‖ ^ 2) ∧
  (∀ (e : ℤ) (U : Subgroup (Γ p)), IsOpen (U : Set (Γ p)) → ∃ g ∈ U, κ g ≠ epsL g ^ e) ∧
  ∀ g, κ g ≠ 1 → ∀ x : Qp p, x ≠ 0 → (minpoly ℚ_[p] x).natDegree ≤ D →
    ((κ g : (Qp p)ˣ) : Qp p) ^ 2 * x ∉ Set.range (algebraMap ℚ_[p] (Qp p))
end T
end SemistableCompatibility
end
end
section

open scoped Matrix Classical
open PadicHodge

namespace SemistableCompatibility.TupleTwistSwap
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}

theorem sumCharTensor_tw (χ : Fin n₀ → Γ p → (Qp p)ˣ) (κ : Γ p → (Qp p)ˣ) (C : Fin n₀ → LRep p m) (g : Γ p) :
    (sumCharTensor (fun a h => χ a h * κ h) C g).val = ((κ g : (Qp p)ˣ) : Qp p) • (sumCharTensor χ C g).val := by
  ext i j
  simp only [sumCharTensor, Units.coe_map, MonoidHom.coe_comp, Function.comp_apply, Matrix.smul_apply, smul_eq_mul]
  simp [Matrix.blockDiagonal'_apply, Matrix.reindex_apply]
  split_ifs <;> simp [mul_comm, mul_assoc]

theorem dgL_mul_val {n : ℕ} (χ : Fin n → Γ p → (Qp p)ˣ) (κ : Γ p → (Qp p)ˣ) (g : Γ p) :
    (dgL (fun a h => χ a h * κ h) g).val = ((κ g : (Qp p)ˣ) : Qp p) • (dgL χ g).val := by
  ext i j
  simp [dgL, Matrix.diagonal_apply]
  split_ifs <;> simp [mul_comm]

variable (S : WeightChangeStepData p n₀ m) (κ : Γ p → (Qp p)ˣ) (u : Qp p)

theorem chi_tw (k : ℕ) : (S.tw κ u).chi k = fun a h => S.chi k a h * κ h := by
  funext a h
  simp only [WeightChangeStepData.chi, WeightChangeStepData.tw]
  exact mul_right_comm _ _ _

theorem pt_tw (C : Fin n₀ → LRep p m) (k : ℕ) : (S.tw κ u).pt C k = sumCharTensor (fun a h => S.chi k a h * κ h) C := by
  rw [WeightChangeStepData.pt, chi_tw]

theorem eta_tw (k i : ℕ) (h : Γ p) : (S.tw κ u).eta k i h = S.eta k i h * κ h ^ i := by
  simp only [WeightChangeStepData.eta, WeightChangeStepData.tw, WeightChangeStepData.cnt, WeightChangeStepData.blk]
  exact mul_right_comm _ _ _

theorem bet_twist (k : ℕ) (l : Fin (n₀ * m)) : (S.tw κ u).twistedFrobeniusEigenvalue k l = S.twistedFrobeniusEigenvalue k l * u := by
  simp only [WeightChangeStepData.twistedFrobeniusEigenvalue, WeightChangeStepData.tw, WeightChangeStepData.blk]
  ring

theorem p_lt : ‖(p : Qp p)‖ < 1 := DefiniteUnitaryGroup.norm_prime_lt_one₇

theorem p2_lt : ‖(p : Qp p)‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) p_lt (by norm_num)

theorem norm_one' {x : Qp p} (h : ‖x - 1‖ ≤ ‖(p : Qp p)‖ ^ 2) : ‖x‖ = 1 := by
  have h1 : ‖x - 1‖ ≠ ‖(1 : Qp p)‖ := by rw [norm_one]; exact ne_of_lt (h.trans_lt p2_lt)
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1
  rw [sub_add_cancel, norm_one] at this
  rw [this]; exact max_eq_right (h.trans p2_lt.le)

theorem inv_near {x : (Qp p)ˣ} (h : ‖(x : Qp p) - 1‖ ≤ ‖(p : Qp p)‖ ^ 2) :
    ‖((x⁻¹ : (Qp p)ˣ) : Qp p) - 1‖ ≤ ‖(p : Qp p)‖ ^ 2 := by
  have e : ((x⁻¹ : (Qp p)ˣ) : Qp p) - 1 = -((x : Qp p) - 1) * ((x⁻¹ : (Qp p)ˣ) : Qp p) := by
    rw [neg_mul, sub_mul, Units.mul_inv, one_mul]; ring
  rw [e, norm_mul, norm_neg, Units.val_inv_eq_inv_val, norm_inv, norm_one' h, inv_one, mul_one]
  exact h

theorem swap_scale {N : ℕ} {q c : Qp p} (hc : c ≠ 0) {α β : Fin N → Qp p} (h : SwapPath q α β) :
    SwapPath q (fun l => α l * c) (fun l => β l * c) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨i, j, hij, e, h1, h2, h3⟩ := hs
    refine ih.tail ⟨i, j, hij, ?_, ?_, ?_, ?_⟩
    · rw [e]; rfl
    · exact fun h => h1 (mul_right_cancel₀ hc h)
    · exact fun h => h2 (mul_right_cancel₀ hc (by simp only at h; rw [h]; ring))
    · exact fun h => h3 (mul_right_cancel₀ hc (by simp only at h; rw [h]; ring))

theorem prod_tw {N : ℕ} (β : Fin N → Qp p) (u : Qp p) {i : ℕ} (hi : i ≤ N) :
    (∏ l : Fin N, if l.val < i then β l * u else 1) = (∏ l : Fin N, if l.val < i then β l else 1) * u ^ i := by
  have e : ∀ l : Fin N, (if l.val < i then β l * u else 1) = (if l.val < i then β l else 1) * (if l.val < i then u else 1) :=
    fun l => by split_ifs <;> simp
  rw [Finset.prod_congr rfl fun l _ => e l, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  have : (Finset.univ.filter fun l : Fin N => l.val < i) = (Finset.univ : Finset (Fin i)).map (Fin.castLEEmb hi) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun h => ⟨⟨l.val, h⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

end
end SemistableCompatibility.TupleTwistSwap
end
section

open scoped Matrix Classical
open PadicHodge

namespace SemistableCompatibility.ScalarTwistIntegral
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def u11 {R : Type} [CommRing R] (m : GL (Fin 1) R) : Rˣ :=
  ⟨m.val 0 0, m⁻¹.val 0 0, by simpa [Matrix.mul_apply] using congrFun (congrFun (Units.mul_inv m) 0) 0,
    by simpa [Matrix.mul_apply] using congrFun (congrFun (Units.inv_mul m) 0) 0⟩

def scU {R : Type} [CommRing R] (c : Rˣ) (M : GL (Fin n) R) : GL (Fin n) R :=
  Units.map (Matrix.scalar (Fin n) : R →+* Matrix (Fin n) (Fin n) R).toMonoidHom c * M

theorem scU_val {R : Type} [CommRing R] (c : Rˣ) (M : GL (Fin n) R) : (scU c M).val = (c : R) • M.val := by
  simp [scU, Matrix.smul_eq_diagonal_mul]

theorem map_smul' {R S : Type} [CommRing R] [CommRing S] (F : R →+* S) (c : R) (M : Matrix (Fin n) (Fin n) R) :
    (c • M).map F = F c • M.map F := by
  ext i j; simp

theorem dBs_of_character_twist {x x' : LRep p n} {κ : Γ p → (Qp p)ˣ} {δ : Γ p} {w : Fin n → ℤ}
    (hκ : PhiModuleTheory.T.DBs (ch1 κ) δ ![0]) (e : ∀ g, (x' g).val = ((κ g : (Qp p)ˣ) : Qp p) • (x g).val)
    (h : PhiModuleTheory.T.DBs x δ w) : PhiModuleTheory.T.DBs x' δ w := by
  obtain ⟨U, M, hU, hM⟩ := h
  obtain ⟨V, m, hV, hm⟩ := hκ
  refine ⟨U ⊓ V, scU (u11 m) M, hU.inter hV, fun g hg => ?_⟩
  have h1 := hM g hg.1
  have h2 := congrFun (congrFun (hm g hg.2) 0) 0
  simp [Matrix.mul_apply, dgL] at h2
  rw [e g, scU_val, map_smul' (σDp g)]
  have a1 : (((κ g : (Qp p)ˣ) : Qp p) • (x g).val).map (fun x => G.fD p (δ⁻¹ x)) =
      G.fD p (δ⁻¹ ((κ g : (Qp p)ˣ) : Qp p)) • (x g).val.map (fun x => G.fD p (δ⁻¹ x)) := by
    ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  rw [a1, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul, h1]
  congr 1

theorem hodgeTate_twist_weight_zero {x x' : LRep p n} {κ : Γ p → (Qp p)ˣ} {δ : Γ p} {w : Fin n → ℤ}
    (hκ : W.HasWeightEigenbasis₂ (ch1 κ) δ ![0]) (e : ∀ g, (x' g).val = ((κ g : (Qp p)ˣ) : Qp p) • (x g).val)
    (h : W.HasWeightEigenbasis₂ x δ w) : W.HasWeightEigenbasis₂ x' δ w := by
  obtain ⟨U, M, hU, hM⟩ := h
  obtain ⟨V, m, hV, hm⟩ := hκ
  refine ⟨U ⊓ V, scU (u11 m) M, hU.inter hV, fun g hg => ?_⟩
  have h1 := hM g hg.1
  have h2 := congrFun (congrFun (hm g hg.2) 0) 0
  simp [Matrix.mul_apply, dgL] at h2
  rw [e g, scU_val, map_smul' (σC g), map_smul' (W.cI δ), Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, smul_smul, h1]
  congr 1

theorem rep_tw {H : Subgroup (Γ p)} {x x' : LRep p n} {κ : Γ p → (Qp p)ˣ} (hx : IsRepL H x)
    (hκ : IsRepL H (ch1 κ)) (e : ∀ g, (x' g).val = ((κ g : (Qp p)ˣ) : Qp p) • (x g).val) : IsRepL H x' := by
  refine ⟨hx.1, fun a ha b hb => Units.ext ?_, ?_⟩
  · rw [Units.val_mul, e, e, e, hx.2.1 a ha b hb, Units.val_mul, LocalCharacterContinuity.chr_mul hκ a ha b hb, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
  · exact ((LocalCharacterContinuity.chr_cont hκ).smul hx.2.2).congr fun g _ => e g

theorem int_tw {H : Subgroup (Γ p)} {x x' : LRep p n} {κ : Γ p → (Qp p)ˣ} (hx : IsIntegralRepOn H x)
    (hκ : ∀ g ∈ H, ‖((κ g : (Qp p)ˣ) : Qp p)‖ ≤ 1) (e : ∀ g, (x' g).val = ((κ g : (Qp p)ˣ) : Qp p) • (x g).val) :
    IsIntegralRepOn H x' := fun g hg i j => by
  rw [e g, Matrix.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_one₀ (hκ g hg) (norm_nonneg _) (hx g hg i j)

end
end SemistableCompatibility.ScalarTwistIntegral
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace SemistableCompatibility
namespace TangentMonotone

theorem tanAt_mono {l : ℕ} [Fact l.Prime] {m : ℕ} (C : FramedDeformation.LocalRepCondition l m) {k : Fld} {P : Ideal Zb}
    {σ : Rep m (Ol l)} {t t' : ℕ} (h : C.TanAt k P σ t) (ht : t ≤ t') : C.TanAt k P σ t' :=
  fun E R ρ I y hS hI hy => (h E R ρ I y hS hI hy).trans (by omega)

end TangentMonotone

theorem tanAtS_of (hBS : T.BoxSLaw) : T.TanAtS := by
  intro l _ N lo hi k P σ hlh hAt hR hB hG
  obtain ⟨-, -, -, hTan⟩ := hBS l N lo hi hlh
  obtain ⟨hc, M, hM, hb⟩ := hB
  have hd : PadicHodge.D.dR N l k P σ M := hM
  have hcard : ∀ j, Induces j P → (M j).card = N := fun j hj => by
    have x := hM.2 j hj
    exact x.2.card (PadicHodge.W.isHodgeTateLocal_of_deRham x.1)
  have bd := (FramedDeformation.AcSt.termBd_holds l N k P σ M hAt hR hd hcard).1
  exact TangentMonotone.tanAt_mono _ (hTan k P σ M ⟨hc, M, hM, hb⟩ hd hG).2 bd

end SemistableCompatibility
end
end
