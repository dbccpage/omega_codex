import Mathlib
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.Defs
import Mathlib.Topology.Algebra.OpenSubgroup
section
noncomputable section
namespace WeightedShifting
namespace ShuffledRefinement

theorem emb_lt {m n : ℕ} (s : Finset (Fin m)) (h : s.card = n) (j : Fin n) (k : ℕ) :
    ((s.orderEmbOfFin h j : Fin m) : ℕ) < k ↔ (j : ℕ) < (s.filter fun x : Fin m => (x : ℕ) < k).card := by
  set e := s.orderEmbOfFin h with he
  set T := Finset.univ.filter fun i : Fin n => ((e i : Fin m) : ℕ) < k with hTd
  have hT : (s.filter fun x : Fin m => (x : ℕ) < k) = T.map e.toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, hTd,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hx, hk⟩
      have hr : x ∈ Set.range e := by rw [he, Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨j, rfl⟩ := hr
      exact ⟨j, hk, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨s.orderEmbOfFin_mem h j, hj⟩
  rw [hT, Finset.card_map]
  constructor
  · intro hj
    have hs : Finset.Iic j ⊆ T := fun i hi => by
      rw [Finset.mem_Iic] at hi
      simp only [hTd, Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_le_of_lt (Fin.le_iff_val_le_val.1 (e.monotone hi)) hj
    have := Finset.card_le_card hs
    rw [Fin.card_Iic] at this
    omega
  · intro hj
    by_contra hc
    have hs : T ⊆ Finset.Iio j := fun i hi => by
      simp only [hTd, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Finset.mem_Iio]
      by_contra hij
      push_neg at hij
      have := Fin.le_iff_val_le_val.1 (e.monotone hij)
      omega
    have := Finset.card_le_card hs
    rw [Fin.card_Iio] at this
    omega

theorem card_lt {m : ℕ} (k : ℕ) (hk : k ≤ m) : (Finset.univ.filter fun x : Fin m => (x : ℕ) < k).card = k := by
  have e : (Finset.univ.filter fun x : Fin m => (x : ℕ) < k).map Fin.valEmbedding = Finset.range k := by
    ext n
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hn
      exact ⟨⟨n, by omega⟩, hn, rfl⟩
  rw [← Finset.card_map, e, Finset.card_range]

theorem card_compl_lt {m : ℕ} (s : Finset (Fin m)) (k : ℕ) (hk : k ≤ m) :
    (sᶜ.filter fun x : Fin m => (x : ℕ) < k).card = k - (s.filter fun x : Fin m => (x : ℕ) < k).card := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun x : Fin m => (x : ℕ) < k) (fun x => x ∈ s)
  rw [card_lt k hk] at h
  have e1 : ((Finset.univ.filter fun x : Fin m => (x : ℕ) < k).filter fun x => x ∈ s) =
      s.filter fun x : Fin m => (x : ℕ) < k := by
    ext x; simp [and_comm]
  have e2 : ((Finset.univ.filter fun x : Fin m => (x : ℕ) < k).filter fun x => ¬ x ∈ s) =
      sᶜ.filter fun x : Fin m => (x : ℕ) < k := by
    ext x; simp [and_comm]
  rw [e1, e2] at h
  omega

section shuffle
variable {a b : ℕ}

theorem card_cc (c : Finset (Fin (a + b))) (hc : c.card = a) : cᶜ.card = b := by
  rw [Finset.card_compl, Fintype.card_fin, hc]; omega

def shF (c : Finset (Fin (a + b))) (hc : c.card = a) : Fin a ⊕ Fin b → Fin (a + b) := Sum.elim (c.orderEmbOfFin hc) (cᶜ.orderEmbOfFin (card_cc c hc))

theorem shF_injective (c : Finset (Fin (a + b))) (hc : c.card = a) : Function.Injective (shF c hc) := by
  rintro (i | i) (j | j) h <;> simp only [shF, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg Sum.inl ((c.orderEmbOfFin hc).injective h)
  · exfalso
    have h1 := c.orderEmbOfFin_mem hc i
    have h2 := cᶜ.orderEmbOfFin_mem (card_cc c hc) j
    rw [h] at h1
    exact (Finset.mem_compl.1 h2) h1
  · exfalso
    have h1 := c.orderEmbOfFin_mem hc j
    have h2 := cᶜ.orderEmbOfFin_mem (card_cc c hc) i
    rw [← h] at h1
    exact (Finset.mem_compl.1 h2) h1
  · exact congrArg Sum.inr ((cᶜ.orderEmbOfFin (card_cc c hc)).injective h)

def shE (c : Finset (Fin (a + b))) (hc : c.card = a) : Fin a ⊕ Fin b ≃ Fin (a + b) :=
  Equiv.ofBijective (shF c hc) ((Fintype.bijective_iff_injective_and_card _).2 ⟨shF_injective c hc, by simp⟩)

def shuffledPositionEquiv (c : Finset (Fin (a + b))) (hc : c.card = a) : (Fin a ⊕ Fin b) ⊕ (Fin a ⊕ Fin b) ≃ Fin (2 * (a + b)) :=
  (Equiv.sumCongr (shE c hc) finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr (two_mul (a + b)).symm))

theorem shuffledPositionEquiv_inl_inl (c : Finset (Fin (a + b))) (hc : c.card = a) (j : Fin a) : ((shuffledPositionEquiv c hc (Sum.inl (Sum.inl j)) : Fin _) : ℕ) = (c.orderEmbOfFin hc j : ℕ) := by
  simp [shuffledPositionEquiv, shE, shF]

theorem pos_lr (c : Finset (Fin (a + b))) (hc : c.card = a) (j : Fin b) :
    ((shuffledPositionEquiv c hc (Sum.inl (Sum.inr j)) : Fin _) : ℕ) = (cᶜ.orderEmbOfFin (card_cc c hc) j : ℕ) := by
  simp [shuffledPositionEquiv, shE, shF]

theorem pos_r (c : Finset (Fin (a + b))) (hc : c.card = a) (z : Fin a ⊕ Fin b) : a + b ≤ ((shuffledPositionEquiv c hc (Sum.inr z) : Fin _) : ℕ) := by
  simp [shuffledPositionEquiv]

def ent (α₁ : Fin (2 * a) → ℂ) (α₂ : Fin (2 * b) → ℂ) : (Fin a ⊕ Fin b) ⊕ (Fin a ⊕ Fin b) → ℂ
  | Sum.inl (Sum.inl j) => α₁ ⟨j, by have := j.isLt; omega⟩
  | Sum.inl (Sum.inr j) => α₂ ⟨j, by have := j.isLt; omega⟩
  | Sum.inr (Sum.inl j) => α₁ ⟨a + j, by have := j.isLt; omega⟩
  | Sum.inr (Sum.inr j) => α₂ ⟨b + j, by have := j.isLt; omega⟩

def shuffledRefinement₂ (c : Finset (Fin (a + b))) (hc : c.card = a) (α₁ : Fin (2 * a) → ℂ) (α₂ : Fin (2 * b) → ℂ) : Fin (2 * (a + b)) → ℂ := fun i => ent α₁ α₂ ((shuffledPositionEquiv c hc).symm i)

theorem half_prod {M : Type} [CommMonoid M] (n : ℕ) (h : Fin (2 * n) → M) :
    Finset.univ.prod h = (∏ j : Fin n, h ⟨j, by have := j.isLt; omega⟩) *
      ∏ j : Fin n, h ⟨n + j, by have := j.isLt; omega⟩ := by
  rw [← (finCongr (two_mul n).symm).prod_comp, Fin.prod_univ_add]
  rfl

theorem prod_comp_alp (c : Finset (Fin (a + b))) (hc : c.card = a) (α₁ : Fin (2 * a) → ℂ) (α₂ : Fin (2 * b) → ℂ) {M : Type} [CommMonoid M] (f : ℂ → M) :
    ∏ i, f (shuffledRefinement₂ c hc α₁ α₂ i) = (∏ i, f (α₁ i)) * ∏ i, f (α₂ i) := by
  unfold shuffledRefinement₂
  rw [(shuffledPositionEquiv c hc).symm.prod_comp (fun z => f (ent α₁ α₂ z)), half_prod a (fun i => f (α₁ i)),
    half_prod b (fun i => f (α₂ i))]
  simp only [Fintype.prod_sum_type, ent]
  exact mul_mul_mul_comm _ _ _ _

theorem alp_ne_zero (c : Finset (Fin (a + b))) (hc : c.card = a) {α₁ : Fin (2 * a) → ℂ} {α₂ : Fin (2 * b) → ℂ} (h1 : ∀ i, α₁ i ≠ 0) (h2 : ∀ i, α₂ i ≠ 0) (i : Fin (2 * (a + b))) : shuffledRefinement₂ c hc α₁ α₂ i ≠ 0 := by
  unfold shuffledRefinement₂
  rcases (shuffledPositionEquiv c hc).symm i with (j | j) | (j | j) <;> simp only [ent] <;> simp [h1, h2]
end shuffle

end ShuffledRefinement
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
namespace RefinementOmegaProduct
open ShuffledRefinement

theorem prod_shuffledRefinement_pow {a b : ℕ} (c : Finset (Fin (a + b))) (hc : c.card = a) (α₁ : Fin (2 * a) → ℂ)
    (α₂ : Fin (2 * b) → ℂ) (k : ℕ) (hk : k ≤ a + b) :
    ∏ i, shuffledRefinement₂ c hc α₁ α₂ i ^ (if (i : ℕ) < k then (1 : ℤ) else 0) =
      (∏ i, α₁ i ^ (if (i : ℕ) < (c.filter fun x : Fin (a + b) => (x : ℕ) < k).card then (1 : ℤ) else 0)) *
      ∏ i, α₂ i ^ (if (i : ℕ) < k - (c.filter fun x : Fin (a + b) => (x : ℕ) < k).card then (1 : ℤ) else 0) := by
  have h1 : (c.filter fun x : Fin (a + b) => (x : ℕ) < k).card ≤ a := by
    exact (Finset.card_le_card (Finset.filter_subset _ c)).trans hc.le
  have h2 := card_compl_lt c k hk
  have h3 : (cᶜ.filter fun x : Fin (a + b) => (x : ℕ) < k).card ≤ b := by
    exact (Finset.card_le_card (Finset.filter_subset _ cᶜ)).trans (card_cc c hc).le
  have e1 : ∀ j : Fin a, ¬ a + (j : ℕ) < (c.filter fun x : Fin (a + b) => (x : ℕ) < k).card := fun j => by omega
  have e2 : ∀ j : Fin b, ¬ b + (j : ℕ) < k - (c.filter fun x : Fin (a + b) => (x : ℕ) < k).card :=
    fun j => by omega
  have r1 : ∀ z : Fin a ⊕ Fin b, ¬ (((shuffledPositionEquiv c hc (Sum.inr z)) : Fin _) : ℕ) < k := fun z => by
    have := pos_r c hc z; omega
  unfold shuffledRefinement₂
  rw [← (shuffledPositionEquiv c hc).prod_comp]
  simp only [Equiv.symm_apply_apply]
  rw [half_prod a, half_prod b, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [r1, e1, e2, if_false, zpow_zero, Finset.prod_const_one, mul_one, ent, shuffledPositionEquiv_inl_inl, pos_lr, emb_lt]
  rw [h2]
end RefinementOmegaProduct
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
namespace PolynomialVanishingIntegers
open Finset Matrix

theorem vandermonde_coeff_eq_zero {R : Type*} [CommRing R] (htf : ∀ (n : ℕ) (s : R), n ≠ 0 → (n : R) * s = 0 → s = 0)
    (d : ℕ) (c : Fin (d + 1) → R) (h : ∀ t : Fin (d + 1), ∑ k : Fin (d + 1), ((t : ℕ) : R) ^ (k : ℕ) * c k = 0) :
    ∀ k, c k = 0 := by
  set V := Matrix.vandermonde (fun i : Fin (d + 1) => ((i : ℕ) : R)) with hV
  have h1 : V *ᵥ c = 0 := by
    funext t
    simp only [Matrix.mulVec, dotProduct, hV, Matrix.vandermonde_apply, Pi.zero_apply]
    exact h t
  have h2 : V.det • c = 0 := by
    calc V.det • c = (V.adjugate * V) *ᵥ c := by
          rw [Matrix.adjugate_mul]
          funext k
          simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
      _ = V.adjugate *ᵥ (V *ᵥ c) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h1, Matrix.mulVec_zero]
  have hdet : V.det = ((∏ i : Fin (d + 1), ∏ j ∈ Ioi i, ((j : ℕ) - (i : ℕ)) : ℕ) : R) := by
    rw [hV, Matrix.det_vandermonde, Nat.cast_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [Nat.cast_prod]
    refine prod_congr rfl fun j hj => ?_
    rw [Nat.cast_sub (le_of_lt (Fin.lt_def.1 (mem_Ioi.1 hj)))]
  have hne : (∏ i : Fin (d + 1), ∏ j ∈ Ioi i, ((j : ℕ) - (i : ℕ))) ≠ 0 := by
    refine prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j hj => ?_
    have := Fin.lt_def.1 (mem_Ioi.1 hj)
    omega
  intro k
  have h3 := congrFun h2 k
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hdet] at h3
  exact htf _ _ hne h3

theorem quotient_torsionFree {T : Type*} [CommRing T] (A : Ideal T)
    (hA : ∀ (n : ℕ) (t : T), n ≠ 0 → (n : T) * t ∈ A → t ∈ A) :
    ∀ (n : ℕ) (s : T ⧸ A), n ≠ 0 → (n : T ⧸ A) * s = 0 → s = 0 := by
  intro n s hn hs
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  rw [← map_natCast (Ideal.Quotient.mk A), ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hs
  exact Ideal.Quotient.eq_zero_iff_mem.2 (hA n s hn hs)

theorem step {T : Type*} [CommRing T] (A : Ideal T)
    (hA : ∀ (n : ℕ) (t : T), n ≠ 0 → (n : T) * t ∈ A → t ∈ A) (a x y : T) (d : ℕ) (hd : d ≠ 0)
    (h : ∀ t : ℕ, a * ((t : T) * y + x) ^ d ∈ A) : a * y * x ^ (d - 1) ∈ A := by
  set c : Fin (d + 1) → T ⧸ A := fun k => Ideal.Quotient.mk A (a * y ^ (k : ℕ) * x ^ (d - k) * (d.choose k : T))
    with hc0
  have hc : ∀ t : Fin (d + 1), ∑ k : Fin (d + 1), ((t : ℕ) : T ⧸ A) ^ (k : ℕ) * c k = 0 := by
    intro t
    have h0 := Ideal.Quotient.eq_zero_iff_mem.2 (h t)
    rw [add_pow, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range, map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hc0, map_mul, map_pow, map_natCast, mul_pow]
    ring
  have h1 := vandermonde_coeff_eq_zero (quotient_torsionFree A hA) d c hc ⟨1, by omega⟩
  simp only [hc0, Nat.choose_one_right, pow_one, Ideal.Quotient.eq_zero_iff_mem] at h1
  refine hA d _ hd ?_
  have e : (d : T) * (a * y * x ^ (d - 1)) = a * y * x ^ (d - 1) * (d : T) := by ring
  rw [e]
  exact h1

theorem pow_le_of_forall_pow_mem {T : Type*} [CommRing T] (I A : Ideal T) (M : ℕ)
    (hA : ∀ (n : ℕ) (t : T), n ≠ 0 → (n : T) * t ∈ A → t ∈ A) (hI : ∀ Q ∈ I, Q ^ M ∈ A) : I ^ M ≤ A := by
  have key : ∀ j, j ≤ M → ∀ x ∈ I, ∀ a ∈ I ^ j, a * x ^ (M - j) ∈ A := by
    intro j
    induction j with
    | zero =>
      intro _ x hx a _
      simpa using A.mul_mem_left a (hI x hx)
    | succ j ih =>
      intro hj x hx a ha
      rw [pow_succ] at ha
      refine Submodule.mul_induction_on ha (fun p hp q hq => ?_) (fun u w hu hw => ?_)
      · have hs := step A hA p x q (M - j) (by omega) fun t =>
          ih (by omega) _ (I.add_mem (I.mul_mem_left _ hq) hx) p hp
        have e : M - j - 1 = M - (j + 1) := by omega
        rw [e] at hs
        exact hs
      · rw [add_mul]
        exact A.add_mem hu hw
  intro a ha
  simpa using key M le_rfl 0 I.zero_mem a ha

end PolynomialVanishingIntegers
end WeightedShifting
end
end
section
open SymplecticTransfer
noncomputable section
namespace WeightedShifting
namespace AveragingFixedVectors
variable {H : Type} [Group H] {X : Type}

theorem rightTranslate_mul₁₃ (a b : H) (f : H → X) : rt (a * b) f = rt a (rt b f) := by
  funext g; simp [rt, mul_assoc]

theorem rightTranslate_one₂₀ (f : H → X) : rt (1 : H) f = f := by
  funext g; simp [rt]

def stab (f : H → X) : Subgroup H where
  carrier := {h | rt h f = f}
  mul_mem' {a b} ha hb := by
    change rt (a * b) f = f
    change rt a f = f at ha
    change rt b f = f at hb
    rw [rightTranslate_mul₁₃, hb, ha]
  one_mem' := rightTranslate_one₂₀ f
  inv_mem' {a} ha := by
    change rt a f = f at ha
    change rt a⁻¹ f = f
    conv_lhs => rw [← ha]
    rw [← rightTranslate_mul₁₃, inv_mul_cancel, rightTranslate_one₂₀]

theorem lift_fix [TopologicalSpace H] [IsTopologicalGroup H] [AddCommGroup X] [Module ℂ X] {A : Submodule ℂ (H → X)} (hA : IsRightInvariantSpace A) (hs : ∀ f ∈ A, FSmooth f)
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] (π : Representation ℂ H Y) (T : (H → X) →ₗ[ℂ] Y)
    (hT : ∀ g, ∀ f ∈ A, T (rt g f) = π g (T f)) (J : Subgroup H) (hJ : IsCompact (J : Set H))
    (y : Y) (hy : y ∈ A.map T) (hfix : ∀ j ∈ J, π j y = y) :
    ∃ f ∈ A, (∀ j ∈ J, rt j f = f) ∧ T f = y := by
  obtain ⟨f0, hf0, rfl⟩ := hy
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ
  let K : Subgroup J := (stab f0).subgroupOf J
  have hK : IsOpen (K : Set J) := (hs f0 hf0).preimage continuous_subtype_val
  have hfin : Finite (J ⧸ K) := Subgroup.quotient_finite_of_isOpen K hK
  let _ : Fintype (J ⧸ K) := Fintype.ofFinite _
  have hrep : ∀ c : J ⧸ K, ∀ x : J, (x : J ⧸ K) = c →
      rt (x : H) f0 = rt ((Quotient.out c : J) : H) f0 := by
    intro c x hx
    have e1 : (x : J ⧸ K) = ((Quotient.out c : J) : J ⧸ K) := by rw [hx, QuotientGroup.out_eq']
    have hk : x⁻¹ * Quotient.out c ∈ K := QuotientGroup.eq.1 e1
    have e2 : ((Quotient.out c : J) : H) = (x : H) * ((x⁻¹ * Quotient.out c : J) : H) := by simp
    have e3 : rt ((x⁻¹ * Quotient.out c : J) : H) f0 = f0 := hk
    rw [e2, rightTranslate_mul₁₃, e3]
  have hSA : (∑ c : J ⧸ K, rt ((Quotient.out c : J) : H) f0) ∈ A :=
    Submodule.sum_mem _ fun c _ => hA _ _ hf0
  have hTS : T (∑ c : J ⧸ K, rt ((Quotient.out c : J) : H) f0) = (Fintype.card (J ⧸ K) : ℂ) • T f0 := by
    rw [map_sum]
    calc ∑ c : J ⧸ K, T (rt ((Quotient.out c : J) : H) f0) = ∑ _c : J ⧸ K, T f0 :=
          Finset.sum_congr rfl fun c _ => (hT _ _ hf0).trans (hfix _ (Quotient.out c : J).2)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have hinv : ∀ j ∈ J, rt j (∑ c : J ⧸ K, rt ((Quotient.out c : J) : H) f0) =
      ∑ c : J ⧸ K, rt ((Quotient.out c : J) : H) f0 := by
    intro j hj
    have lin : rt j (∑ c : J ⧸ K, rt ((Quotient.out c : J) : H) f0) =
        ∑ c : J ⧸ K, rt (j * ((Quotient.out c : J) : H)) f0 := by
      funext g; simp [rt, Finset.sum_apply, mul_assoc]
    rw [lin]
    refine Fintype.sum_equiv (MulAction.toPerm (⟨j, hj⟩ : J)) _ _ fun c => ?_
    have e : (((⟨j, hj⟩ : J) * Quotient.out c : J) : J ⧸ K) = MulAction.toPerm (⟨j, hj⟩ : J) c := by
      rw [MulAction.toPerm_apply]
      conv_rhs => rw [← QuotientGroup.out_eq' c]
      rw [MulAction.Quotient.smul_mk]
      rfl
    rw [← hrep _ _ e]
    rfl
  have hc : (Fintype.card (J ⧸ K) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨(Fintype.card (J ⧸ K) : ℂ)⁻¹ • ∑ c : J ⧸ K, rt ((Quotient.out c : J) : H) f0,
    A.smul_mem _ hSA, fun j hj => ?_, ?_⟩
  · have e : rt j ((Fintype.card (J ⧸ K) : ℂ)⁻¹ • ∑ c : J ⧸ K, rt ((Quotient.out c : J) : H) f0) =
        (Fintype.card (J ⧸ K) : ℂ)⁻¹ • rt j (∑ c : J ⧸ K, rt ((Quotient.out c : J) : H) f0) := rfl
    rw [e, hinv j hj]
  · rw [map_smul, hTS, smul_smul, inv_mul_cancel₀ hc, one_smul]

end AveragingFixedVectors
end WeightedShifting
end
end
