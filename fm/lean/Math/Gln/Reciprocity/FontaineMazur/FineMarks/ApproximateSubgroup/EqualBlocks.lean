import Gln.Reciprocity.FontaineMazur.Traces.Uniform

noncomputable section

open Function Set
open scoped Pointwise

namespace FontaineMazurTheory.Fine

structure IsBlocks {Ω α : Type} (r : Ω → α) (d : ℕ) (κ : Ω → ℕ) : Prop where
  card : ∀ x, Nat.card {y // κ y = κ x} = d
  two : ∃ c : Ω → Prop, ∀ x y, κ x = κ y → (c x ↔ c y) → r x = r y
  near : ∀ x y m, r x = r y → Nat.card {z // r z = r x} ≤ m * d → κ y ≤ κ x + m

theorem isBlocks_of_monotone {n d : ℕ} {r : Fin n → ℕ} (mono : Monotone r) (pos : 0 < d) (dvd : d ∣ n)
    (ge : ∀ x, d ≤ Nat.card {y // r y = r x}) : IsBlocks r d fun x => x / d := by
  have card : ∀ p : Fin n → Prop, ∀ [DecidablePred p], Nat.card {y // p y} = (Finset.univ.filter p).card :=
    fun p _ => by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let first (x : Fin n) : Fin n := ⟨x / d * d, (Nat.div_mul_le_self _ _).trans_lt x.2⟩
  refine ⟨fun x => ?_, ⟨fun x => r x = r (first x), fun x y e h => ?_⟩, fun x y m e h => ?_⟩
  · have le : x / d * d + d ≤ n := by
      have := Nat.div_lt_div_of_lt_of_dvd dvd x.2
      have := Nat.div_mul_cancel dvd
      nlinarith
    rw [card, ← Finset.card_map Fin.valEmbedding]
    convert Nat.card_Ico (x / d * d) (x / d * d + d) using 2
    · ext y
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
        Finset.mem_Ico]
      constructor
      · rintro ⟨y, e, rfl⟩
        rw [Nat.div_eq_iff pos] at e
        omega
      · exact fun h => ⟨⟨y, by omega⟩, (Nat.div_eq_iff pos).2 (by simp only; omega), rfl⟩
    · omega
  · wlog le : r x ≤ r y generalizing x y
    · exact (this y x e.symm h.symm (not_le.1 le).le).symm
    have same : first y = first x := by simp [first, e]
    simp only [same] at h
    by_contra ne
    have lt : r (first x) < r x :=
      (mono (show first x ≤ x from Nat.div_mul_le_self _ _)).lt_of_ne fun e => ne (by grind)
    have := (ge x).trans ((card _).trans_le (Finset.card_le_card (t := Finset.Ioo (first x) y) fun z hz => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact Finset.mem_Ioo.2 ⟨mono.reflect_lt (by omega), mono.reflect_lt (by omega)⟩))
    have := (Nat.div_eq_iff pos).1 e.symm
    simp only [Fin.card_Ioo, first] at *
    omega
  · have := (Finset.card_le_card (s := Finset.Icc x y) fun z hz => by
      have := mono (Finset.mem_Icc.1 hz).1
      have := mono (Finset.mem_Icc.1 hz).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega).trans ((card _).ge.trans h)
    rw [Fin.card_Icc] at this
    rw [← Nat.add_mul_div_right _ _ pos]
    exact Nat.div_le_div_right (by omega)

theorem exists_isBlocks {Ω α : Type} [Finite Ω] [Countable α] (r : Ω → α) {d : ℕ} (pos : 0 < d)
    (dvd : d ∣ Nat.card Ω) (ge : ∀ x, d ≤ Nat.card {y // r y = r x}) : ∃ κ, IsBlocks r d κ := by
  obtain ⟨code, inj⟩ := exists_injective_nat α
  obtain ⟨e, mono⟩ : ∃ e : Fin (Nat.card Ω) ≃ Ω, Monotone fun x => code (r (e x)) :=
    ⟨(Tuple.sort _).trans (Finite.equivFin Ω).symm,
      Tuple.monotone_sort fun x => code (r ((Finite.equivFin Ω).symm x))⟩
  have card x : Nat.card {y // code (r (e y)) = code (r x)} = Nat.card {y // r y = r x} :=
    Nat.card_congr (e.subtypeEquiv fun _ => inj.eq_iff)
  have h := isBlocks_of_monotone mono pos dvd fun x => (ge _).trans (card _).ge
  obtain ⟨c, hc⟩ := h.two
  refine ⟨fun x => e.symm x / d, fun x => ?_, ⟨fun x => c (e.symm x), fun x y h h' => ?_⟩,
    fun x y m eq le => h.near _ _ m (by simp [eq]) (by rwa [card, e.apply_symm_apply])⟩
  · exact (Nat.card_congr (e.symm.subtypeEquiv fun _ => .rfl)).trans (h.card (e.symm x))
  · simpa using inj (hc _ _ h h')

variable {A : Type} [AddCommGroup A] [Finite A] {S : Set A}

structure IsCentres (S : Set A) (r : A → A) : Prop where
  add : ∀ x, ∀ s ∈ S, r (r x + s) = r x
  sub_mem : ∀ x, x - r x ∈ S ∪ (S - S)

theorem exists_isCentres (hS : S.Nonempty) : ∃ r, IsCentres S r := by
  obtain ⟨X, apart, max⟩ := (toFinite {X : Set A |
    ∀ x ∈ X, ∀ y ∈ X, ∀ s ∈ S, ∀ s' ∈ S, x + s = y + s' → x = y}).exists_maximal ⟨∅, by simp⟩
  have (a : A) : ∃ x ∈ X, a - x ∈ S ∪ (S - S) ∧ ∀ y ∈ X, a - y ∈ S → x = y := by
    by_cases! h : ∃ x ∈ X, a - x ∈ S
    · obtain ⟨x, hx, mem⟩ := h
      exact ⟨x, hx, .inl mem, fun y hy mem' => apart x hx y hy _ mem _ mem' (by abel)⟩
    suffices ∃ x ∈ X, a - x ∈ S - S from
      this.imp fun x hx => ⟨hx.1, .inr hx.2, fun y hy mem => (h y hy mem).elim⟩
    by_contra! far
    have ne : ∀ x ∈ X, ∀ s ∈ S, ∀ s' ∈ S, x + s ≠ a + s' := fun x hx s hs s' hs' e =>
      far x hx ⟨s, hs, s', hs', by grind⟩
    refine ne a (max (y := insert a X) ?_ (subset_insert _ _) (mem_insert _ _)) _ hS.some_mem _ hS.some_mem rfl
    rintro x (rfl | hx) y (rfl | hy) s hs s' hs' e
    exacts [rfl, (ne _ hy _ hs' _ hs e.symm).elim, (ne _ hx _ hs _ hs' e).elim, apart x hx y hy s hs s' hs' e]
  choose r mem sub eq using this
  exact ⟨r, fun x s hs => eq _ _ (mem x) (by simpa), sub⟩

theorem IsCentres.le_card {r : A → A} (h : IsCentres S r) (x : A) : S.ncard ≤ Nat.card {y // r y = r x} :=
  Nat.card_le_card_of_injective (fun s : S => ⟨r x + s, h.add x s s.2⟩) fun _ _ e =>
    Subtype.ext (by simpa using e)

theorem IsCentres.card_le {r : A → A} (h : IsCentres S r) (x : A) :
    Nat.card {y // r y = r x} ≤ (S ∪ (S - S)).ncard :=
  Nat.card_le_card_of_injective (β := ↥(S ∪ (S - S))) (fun y => ⟨y - r y, h.sub_mem y⟩) fun a b e =>
    Subtype.ext (by simpa [a.2, b.2] using e)

def blockLength (S : Set A) : ℕ := Nat.findGreatest (· ∣ Nat.card A) S.ncard

theorem blockLength_dvd (hS : S.Nonempty) : blockLength S ∣ Nat.card A :=
  Nat.findGreatest_spec (P := (· ∣ Nat.card A)) (m := 1) ((ncard_pos).2 hS) (one_dvd _)

theorem blockLength_pos (hS : S.Nonempty) : 0 < blockLength S :=
  Nat.pos_of_dvd_of_pos (blockLength_dvd hS) Nat.card_pos

theorem le_mul_blockLength (hS : S.Nonempty) {ℓ : ℕ} (pos : 0 < ℓ)
    (h : ∀ p : ℕ, p.Prime → p ∣ Nat.card A → p ≤ ℓ) : S.ncard ≤ ℓ * blockLength S := by
  obtain ⟨m, e⟩ := blockLength_dvd hS
  obtain rfl | ne := eq_or_ne m 1
  · have := ncard_le_card S
    nlinarith
  obtain ⟨p, hp, dvd⟩ := Nat.exists_prime_and_dvd ne
  by_contra! lt
  have le := h p hp (e ▸ dvd.mul_left _)
  have : blockLength S * p ≤ blockLength S :=
    Nat.le_findGreatest (P := (· ∣ Nat.card A)) (by nlinarith) (e ▸ mul_dvd_mul_left _ dvd)
  nlinarith [hp.two_le, blockLength_pos hS]

irreducible_def gaugeOf (S : Set A) : A → ℕ :=
  Classical.epsilon fun κ => ∃ r, IsCentres S r ∧ IsBlocks r (blockLength S) κ

theorem gaugeOf_spec (hS : S.Nonempty) : ∃ r, IsCentres S r ∧ IsBlocks r (blockLength S) (gaugeOf S) := by
  obtain ⟨r, hr⟩ := exists_isCentres hS
  obtain ⟨κ, hκ⟩ := exists_isBlocks r (blockLength_pos hS) (blockLength_dvd hS) fun x =>
    (Nat.findGreatest_le _).trans (hr.le_card x)
  rw [gaugeOf]
  exact Classical.epsilon_spec (p := fun κ => ∃ r, IsCentres S r ∧ IsBlocks r (blockLength S) κ) ⟨κ, r, hr, hκ⟩

end FontaineMazurTheory.Fine
