import Mathlib

namespace ShtukaTheory.Lang
open Finset

variable {X G : Type} [AddCommGroup G]

def Gen (r : ℕ) (G : Type) [AddCommGroup G] : Prop := ∃ g : (Fin r → ℤ) →+ G, Function.Surjective g

theorem Gen.map {r : ℕ} [AddCommGroup X] (h : Gen r X) (f : X →+ G) (hf : Function.Surjective f) : Gen r G :=
  let ⟨g, hg⟩ := h; ⟨f.comp g, hf.comp hg⟩

theorem Gen.index_le {r : ℕ} (h : Gen r G) {m : ℤ} (hm : m ≠ 0) :
    (zsmulAddGroupHom m : G →+ G).range.index ≤ m.natAbs ^ r := by
  obtain ⟨g, hg⟩ := h
  have := Nat.card_le_card_of_surjective
    (fun b : Fin r → Fin m.natAbs => (QuotientAddGroup.mk (g fun k => b k) : G ⧸ (zsmulAddGroupHom m : G →+ G).range)) (by
      rintro ⟨x⟩
      obtain ⟨b, rfl⟩ := hg x
      refine ⟨fun k => ⟨(b k % m).toNat, ?_⟩, QuotientAddGroup.eq.2 ⟨g fun k => b k / m, ?_⟩⟩
      · have := Int.emod_lt (b k) hm; have := Int.emod_nonneg (b k) hm; omega
      · rw [← map_neg, ← map_add, zsmulAddGroupHom_apply, ← map_zsmul]
        congr 1; ext k
        have := Int.emod_add_mul_ediv (b k) m
        simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.neg_apply, Int.toNat_of_nonneg (Int.emod_nonneg (b k) hm)]
        linarith)
  simpa [AddSubgroup.index] using this

theorem Gen.card_le [Finite G] {r : ℕ} (h : Gen r G) {m : ℤ} (hm : m ≠ 0) (y : G) (s : Finset G)
    (hs : ∀ x ∈ s, m • x = y) : #s ≤ m.natAbs ^ r := by
  obtain rfl | ⟨a, ha⟩ := s.eq_empty_or_nonempty
  · simp
  refine le_trans ?_ (h.index_le hm)
  rw [AddSubgroup.index_range, ← Nat.card_eq_finsetCard]
  exact Nat.card_le_card_of_injective (fun x => ⟨x - a, by simp [smul_sub, hs _ x.2, hs a ha]⟩)
    fun x x' e => Subtype.ext (by simpa using e)

def Free (f : X → G) (B : ℕ) (s : Finset X) : Prop :=
  ∀ b : X → ℤ, (∀ x ∈ s, |b x| < B) → ∑ x ∈ s, b x • f x = 0 → ∀ x ∈ s, b x = 0

variable {f : X → G} {B r : ℕ} {s : Finset X}

theorem Free.list (h : Free f B s) {J : Type} [Fintype J] (e : J ≃ s) (b : J → ℤ) (hb : ∀ j, |b j| < B)
    (h0 : ∑ j, b j • f (e j) = 0) : b = 0 := by
  classical
  ext j
  simpa using h (fun x => if h : x ∈ s then b (e.symm ⟨x, h⟩) else 0) (fun x hx => by simpa [hx] using hb _)
    (by rw [← sum_coe_sort, ← e.sum_comp]; simpa using h0) (e j) (e j).2

theorem Free.pow_le [Finite G] (h : Free f B s) : B ^ #s ≤ Nat.card G := by
  classical
  simpa using Nat.card_le_card_of_injective (fun b : s → Fin B => ∑ j, (b j : ℤ) • f j) fun b b' e => by
    have := h.list (.refl _) (fun j => b j - b' j) (fun j => by rw [abs_lt]; omega)
      (by simpa [sub_smul, sub_eq_zero] using e)
    ext j
    have := congrFun this j
    simp only [Pi.zero_apply] at this
    omega

variable [Finite G] [DecidableEq G] [DecidableEq X]

theorem Free.extend (hG : Gen r G) (hB : 0 < B) (h : Free f B s) (Ξ : Finset X) :
    ∃ t, s ⊆ t ∧ t ⊆ s ∪ Ξ ∧ Free f B t ∧ #(Ξ.image f) ≤ (2 * B) ^ (#t + (r + 1)) := by
  classical
  obtain ⟨t, ht, mx⟩ := exists_max_image {t ∈ (s ∪ Ξ).powerset | s ⊆ t ∧ Free f B t} card ⟨s, mem_filter.2 ⟨mem_powerset.2 subset_union_left, subset_rfl, h⟩⟩
  simp only [mem_filter, mem_powerset] at ht mx
  refine ⟨t, ht.2.1, ht.1, ht.2.2, ?_⟩
  let A : Finset ℤ := Ioc (-B) B
  have cA : #A = 2 * B := by simp only [A, Int.card_Ioc]; omega
  have mA {b : ℤ} (h : |b| < B) : b ∈ A := by rw [abs_lt] at h; simp only [A, mem_Ioc]; omega
  have rel : ∀ y ∈ Ξ.image f, ∃ c ∈ (A.erase 0) ×ˢ Fintype.piFinset fun _ : t => A, c.1 • y = ∑ x, c.2 x • f x := by
    simp only [forall_mem_image, mem_product, mem_erase, Fintype.mem_piFinset]
    intro x hx
    have A1 : 1 ∈ A := by simp only [A, mem_Ioc]; omega
    by_cases xt : x ∈ t
    · refine ⟨(1, fun y => if y = ⟨x, xt⟩ then 1 else 0), ⟨⟨one_ne_zero, A1⟩, fun y => ?_⟩, by simp⟩
      dsimp only; split_ifs
      exacts [A1, mA (by simpa)]
    have nf : ¬ Free f B (insert x t) := fun k => by
      have := mx _ ⟨insert_subset (mem_union_right _ hx) ht.1, ht.2.1.trans (subset_insert _ _), k⟩
      rw [card_insert_of_notMem xt] at this; omega
    simp only [Free, not_forall] at nf
    obtain ⟨b, hb, e, z, hz, ne⟩ := nf
    rw [sum_insert xt] at e
    refine ⟨(b x, fun y => -b y), ⟨⟨fun k : b x = 0 => ne ?_, mA (hb _ (by simp))⟩,
      fun y => mA (by simpa using hb y (by simp))⟩, ?_⟩
    · obtain rfl | hz := mem_insert.1 hz
      exacts [k, ht.2.2 b (fun y hy => hb y (by simp [hy])) (by simpa [k] using e) z hz]
    · dsimp only
      rw [sum_coe_sort t fun y => (-b y) • f y]
      simpa [eq_neg_iff_add_eq_zero] using e
  choose! c hc e using rel
  refine (card_le_mul_card_image_of_maps_to hc ((2 * B) ^ r) fun a ha => ?_).trans ?_
  · simp only [mem_product, mem_erase, A, mem_Ioc] at ha
    refine (hG.card_le ha.1.1 (∑ x, a.2 x • f x) _ fun y hy => ?_).trans (Nat.pow_le_pow_left (by omega) _)
    obtain ⟨hy', rfl⟩ := mem_filter.1 hy
    exact e y hy'
  · have : #(A.erase 0) ≤ 2 * B := cA ▸ card_erase_le
    simp only [card_product, Fintype.card_piFinset, cA, prod_const, card_univ, Fintype.card_coe]
    calc _ ≤ (2 * B) ^ r * (2 * B * (2 * B) ^ #t) := by gcongr
      _ = _ := by ring

theorem exists_free (hG : Gen r G) (hB : 0 < B) (f : X → G) (q : ℕ) (Ξ : ℕ → Finset X) :
    ∃ (s : Finset X) (l : X → ℕ), Free f B s ∧ (∀ x ∈ s, l x < q ∧ x ∈ Ξ (l x)) ∧
      ∏ j ∈ range q, #((Ξ j).image f) ≤ (2 * B) ^ (∑ x ∈ s, (l x + 1) + q * (r + 1)) := by
  induction q generalizing Ξ with
  | zero => exact ⟨∅, 0, by simp [Free], by simp, by simp⟩
  | succ q ih =>
    obtain ⟨s, l, h, hl, le⟩ := ih fun j => Ξ (j + 1)
    obtain ⟨t, st, ts, ht, le'⟩ := h.extend hG hB (Ξ 0)
    refine ⟨t, fun x => if x ∈ s then l x + 1 else 0, ht, fun x hx => ?_, ?_⟩
    · by_cases xs : x ∈ s
      · simpa [xs] using hl x xs
      · simpa [xs] using ts hx
    · rw [prod_range_succ']
      refine (Nat.mul_le_mul le le').trans_eq ?_
      rw [← pow_add, sum_add_distrib (s := t), sum_ite_mem, inter_eq_right.2 st]
      simp only [sum_const, smul_eq_mul]
      congr 1; ring

end ShtukaTheory.Lang
