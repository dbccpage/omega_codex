import Mathlib

namespace ShtukaTheory.Gluing
open Finset

variable {A : Type} [AddCommGroup A] [Finite A] {r : ℕ}

variable (A) in
def Gen (r : ℕ) : Prop := ∃ e : Fin r → A, ∀ a, ∃ z : Fin r → ℤ, ∑ k, z k • e k = a

theorem Gen.card_ker (h : Gen A r) {b : ℤ} (hb : b ≠ 0) : Nat.card (zsmulAddGroupHom b : A →+ A).ker ≤ b.natAbs ^ r := by
  obtain ⟨e, h⟩ := h
  rw [← AddSubgroup.index_range, AddSubgroup.index]
  refine (Nat.card_le_card_of_surjective (fun z : Fin r → Fin b.natAbs => QuotientAddGroup.mk (∑ k, (z k : ℤ) • e k)) ?_).trans
    (by simp)
  rintro ⟨a⟩
  obtain ⟨z, rfl⟩ := h a
  refine ⟨fun k => ⟨(z k % b).toNat, by have := Int.emod_lt (z k) hb; omega⟩, QuotientAddGroup.eq.2 ⟨∑ k, (z k / b) • e k, ?_⟩⟩
  simp only [zsmulAddGroupHom_apply, smul_sum, smul_smul, Int.toNat_of_nonneg (Int.emod_nonneg _ hb), eq_neg_add_iff_add_eq,
    ← sum_add_distrib, ← add_smul, Int.emod_add_mul_ediv]

theorem Gen.card_le (h : Gen A r) {b : ℤ} (hb : b ≠ 0) {T : Finset A} {y : A} (e : ∀ a ∈ T, b • a = y) :
    T.card ≤ b.natAbs ^ r := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨a₀, m⟩
  · simp
  refine le_trans ?_ (h.card_ker hb)
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_le_card_of_injective (fun a => ⟨a.1 - a₀, by simp [smul_sub, e a a.2, e a₀ m]⟩) fun a b h => by simpa using h

def Indep {J : ℕ} (B : ℤ) (f : Fin J → A) : Prop := ∀ b : Fin J → ℤ, (∀ j, |b j| < B) → ∑ j, b j • f j = 0 → b = 0

theorem Gen.exists_indep (h : Gen A r) {T : Finset A} {B : ℕ} (hB : 0 < B) :
    ∀ J, (2 * B) ^ J * B ^ r < T.card → ∃ f : Fin J → A, (∀ j, f j ∈ T) ∧ Indep B f
  | 0, _ => ⟨finZeroElim, finZeroElim, fun _ _ _ => Subsingleton.elim _ _⟩
  | J + 1, big => by
    classical
    obtain ⟨f, m, ind⟩ := h.exists_indep (T := T) hB J (lt_of_le_of_lt (by gcongr; omega) big)
    by_contra no
    refine big.not_ge ?_
    let box := Fintype.piFinset fun _ : Fin (J + 1) => Ico (-B : ℤ) B
    have sub : T ⊆ box.biUnion fun b => {a ∈ T | b 0 ≠ 0 ∧ b 0 • a = -∑ j : Fin J, b j.succ • f j} := fun a ha => by
      obtain ⟨b, lt, e, ne⟩ : ∃ b : Fin (J + 1) → ℤ, (∀ j, |b j| < B) ∧ ∑ j, b j • (Fin.cons a f : _ → A) j = 0 ∧ b ≠ 0 := by
        by_contra! k
        exact no ⟨Fin.cons a f, Fin.cases ha m, k⟩
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at e
      refine mem_biUnion.2 ⟨b, Fintype.mem_piFinset.2 fun j => mem_Ico.2 ⟨(abs_lt.1 (lt j)).1.le, (abs_lt.1 (lt j)).2⟩,
        mem_filter.2 ⟨ha, fun z => ne ?_, eq_neg_of_add_eq_zero_left e⟩⟩
      exact funext <| Fin.cases z (congrFun (ind (fun j => b j.succ) (fun _ => lt _) (by simpa [z] using e)))
    refine (card_le_card sub).trans <| (card_biUnion_le_card_mul _ _ (B ^ r) fun b hb => ?_).trans ?_
    · by_cases z : b 0 = 0
      · simp [z]
      have := mem_Ico.1 (Fintype.mem_piFinset.1 hb 0)
      exact (h.card_le z fun a ha => (mem_filter.1 ha).2.2).trans (Nat.pow_le_pow_left (by omega) _)
    · simp only [box, Fintype.card_piFinset, prod_const, Int.card_Ico, card_univ, Fintype.card_fin]
      gcongr; omega

end ShtukaTheory.Gluing
