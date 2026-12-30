import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Ensemble

namespace GaussianFoundations.Points.Construction.Flat.Fills
variable {T T' α β : Type*} {lo hi : T → α} {lo' hi' : T' → α} {A B C : α}

theorem chain (s : ℕ → α) (n : ℕ) : Fills (fun i : Fin n => s i) (fun i => s (i + 1)) (s 0) (s n) := ⟨n, .refl _, s, by simp⟩

theorem single [Unique T] (A B : α) : Fills (fun _ : T => A) (fun _ => B) A B :=
  ⟨1, .ofUnique .., fun i => if i = 0 then A else B, by simp⟩

theorem empty [IsEmpty T] : Fills lo hi A A := ⟨0, Equiv.equivOfIsEmpty .., fun _ => A, by simp⟩

theorem congr (h : Fills lo hi A B) (e : T ≃ T') (l : ∀ t, lo' (e t) = lo t) (u : ∀ t, hi' (e t) = hi t) : Fills lo' hi' A B :=
  let ⟨n, f, s, h⟩ := h; ⟨n, f.trans e, s, by simpa [l, u] using h⟩

theorem map (h : Fills lo hi A B) (f : α → β) : Fills (fun t => f (lo t)) (fun t => f (hi t)) (f A) (f B) :=
  let ⟨n, e, s, a, b, h⟩ := h; ⟨n, e, f ∘ s, by simp [a, b, h]⟩

theorem sum (h : Fills lo hi A B) (k : Fills lo' hi' B C) : Fills (Sum.elim lo lo') (Sum.elim hi hi') A C := by
  obtain ⟨n, e, s, rfl, rfl, h⟩ := h
  obtain ⟨m, f, r, b, rfl, k⟩ := k
  let u i := if i ≤ n then s i else r (i - n)
  have l {i} (h : i ≤ n) : u i = s i := by simp [u, h]
  have g i : u (n + i) = r i := by cases i <;> simp [u, b]
  refine ⟨n + m, finSumFinEquiv.symm.trans (e.sumCongr f), u, l n.zero_le, g m, fun i => ?_⟩
  induction i using Fin.addCases with
  | left i => simp [h, l i.2.le, l (i := i + 1) i.2]
  | right i => simp [k, add_assoc, g]

theorem sigma {R : T → Type*} {l u : ∀ t, R t → α} (h : Fills lo hi A B) (k : ∀ t, Fills (l t) (u t) (lo t) (hi t)) :
    Fills (fun p : Σ t, R t => l p.1 p.2) (fun p => u p.1 p.2) A B := by
  obtain ⟨n, e, s, rfl, rfl, h⟩ := h
  suffices ∀ n (e : Fin n → T), (∀ i, lo (e i) = s i ∧ hi (e i) = s (i + 1)) →
    Fills (fun p : Σ i, R (e i) => l _ p.2) (fun p => u _ p.2) (s 0) (s n) from (this n e h).congr e.sigmaCongrLeft (fun _ => rfl) fun _ => rfl
  intro n e h
  induction n with
  | zero => exact empty
  | succ n ih =>
    have last := k (e (.last n))
    rw [(h _).1, (h _).2] at last
    refine ((ih (fun i => e i.castSucc) fun i => h _).sum last).congr
      (.ofBijective (Sum.elim (fun p => ⟨p.1.castSucc, p.2⟩) fun r => ⟨.last n, r⟩) ⟨?_, ?_⟩) (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)
    · rintro (⟨i, _⟩ | _) (⟨j, _⟩ | _) <;> simp [(Fin.castSucc_ne_last _).symm]
    · rintro ⟨i, r⟩
      induction i using Fin.lastCases
      exacts [⟨.inr r, rfl⟩, ⟨.inl ⟨_, r⟩, rfl⟩]

theorem prod {l u : T → T' → α} (h : Fills lo hi A B) (k : ∀ t, Fills (l t) (u t) (lo t) (hi t)) :
    Fills (fun p : T × T' => l p.1 p.2) (fun p => u p.1 p.2) A B := (h.sigma k).congr (.sigmaEquivProd ..) (fun _ => rfl) fun _ => rfl

theorem sum_sub [Fintype T] [AddCommGroup β] (h : Fills lo hi A B) (f : α → β) : ∑ t, (f (hi t) - f (lo t)) = f B - f A := by
  obtain ⟨n, e, s, rfl, rfl, h⟩ := h
  rw [← e.sum_comp, ← Finset.sum_range_sub (fun i => f (s i)), Finset.sum_range]; simp only [h]

theorem exists_monotone [Preorder α] (h : Fills lo hi A B) (l : ∀ t, lo t ≤ hi t) :
    ∃ (n : ℕ) (e : Fin n ≃ T) (s : ℕ → α), Monotone s ∧ s 0 = A ∧ (∀ i ≥ n, s i = B) ∧ ∀ i, lo (e i) = s i ∧ hi (e i) = s (i + 1) := by
  obtain ⟨n, e, s, rfl, rfl, h⟩ := h
  refine ⟨n, e, fun i => s (min i n), monotone_nat_of_le_succ fun i => ?_, by simp, by simp +contextual, by simp [h]⟩
  rcases lt_or_ge i n with k | k
  · simpa [h, k.le, Nat.succ_le_of_lt k] using l (e ⟨i, k⟩)
  · simp [k, k.trans i.le_succ]

theorem le [Preorder α] (h : Fills lo hi A B) (l : ∀ t, lo t ≤ hi t) : A ≤ B ∧ ∀ t, A ≤ lo t ∧ hi t ≤ B := by
  obtain ⟨n, e, s, m, rfl, b, h⟩ := h.exists_monotone l
  rw [← b n le_rfl]
  exact ⟨m n.zero_le, e.surjective.forall.2 fun i => ⟨(h i).1 ▸ m (Nat.zero_le _), (h i).2 ▸ m i.2⟩⟩

end GaussianFoundations.Points.Construction.Flat.Fills
