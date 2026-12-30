import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Product.GradientFlowStep

namespace SteinbergRankThree.Descent.Product
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Nullstellensatz.Shadow

variable {L : Lin} [World L] {R : Set Site} {a b a' b' : GaussianFoundations.Flag (L.Sub Unit)} {A B A' B' Y : L.Sub Unit} {τ δ s t : ℝ}

theorem ht_corner (q : IsSubbundlePair A B) (q' : IsSubbundlePair A' B') (o : On R A) (p : On R B) (o' : On Rᶜ A') (p' : On Rᶜ B') (h : SlopesLe 0 A B s)
    (h' : SlopesLe 0 A' B' t) (y : Bdl Y) (l : Y ≤ A ⊔ B') (l' : Y ≤ B ⊔ A') : ht (Y ⊓ (A ⊔ A')) - ht Y ≤ (s + t) * (rk Y - rk (Y ⊓ (A ⊔ A'))) := by
  have u := Bdl.sup q.1 q'.1
  have z := Bdl.sup y u
  have i : Indep A B' := by indep
  have j : Indep A A' := by indep
  have a := slopesLe_zero.1 ((adds_layer q q').le h h') _ (Bdl.inf z q'.2)
  have b := (adds_layer (isSubbundlePair_bot q.1) q').ht_eq
  have m X : A' ⊔ X ⊓ B' = (X ⊔ A') ⊓ B' := by rw [sup_comm X, sup_inf_assoc_of_le _ q'.le]
  simp only [Lin.Sub.pow_unit, bot_inf_eq, sup_bot_eq, ht_bot, rk_bot] at a b
  simp only [m] at a b
  have a := a (by order) (by have := q.le; order)
  have e : Y ⊔ (A ⊔ A') ⊔ B' = A ⊔ B' := by have := q'.le; order
  have c := ht_sup_add_inf z q'.2
  have d := rk_sup_add_inf (Y ⊔ (A ⊔ A')) B'
  have f := rk_sup_add_inf (A ⊔ A') B'
  rw [e] at c d; rw [sup_assoc, sup_eq_right.2 q'.le] at f
  linear_combination a + b + c + ht_sup_add_inf y u + j.ht_sup q.1 q'.1 - i.ht_sup q.1 q'.2 + (s + t) * (d - f + rk_sup_add_inf Y (A ⊔ A'))

def Refines (δ : ℝ) (a b : GaussianFoundations.Flag (L.Sub Unit)) : Prop := ∀ j : ℤ, ∃ β, a (j * δ) ≤ b β ∧ ∀ t > β, b t ≤ a ((j + 1) * δ)

theorem Next.slopes (h : Next R τ δ b a) {j : ℤ} (l : a (j * δ) ≤ b s) : SlopesLe 0 (a ((j + 1) * δ)) (a (j * δ)) (((j + 1) * δ - s) / τ) :=
  slopesLe_zero.2 fun Z z lo hi => by
    have := (h.best_succ j).le z
    rw [div_mul_eq_mul_div, le_div_iff₀ (h.best 0).pos]; unfold tilted at this; linarith [le_meanOn_sub lo (hi.trans l)]

theorem Next.tensor (h : Next R τ δ b a) (h' : Next Rᶜ τ δ b' a') (r : Refines δ a b) (r' : Refines δ a' b') (y : Bdl Y) :
    (b + b').meanOn Y - τ * ht Y ≤ (a + a').meanOn Y + 2 * δ * rk Y := by
  have d := h.pos
  have τ0 := (h.best 0).pos
  have fin := Set.Finite.image2 (· ⊔ ·) h.simple.isFinite h'.simple.isFinite
  induction e : {U ∈ Set.image2 (· ⊔ ·) (Set.range a) (Set.range a') | ¬Y ≤ U}.ncard using Nat.strong_induction_on generalizing Y with | _ N ih
  by_cases z : Y = ⊥
  · simp [z]
  obtain ⟨_, ⟨j, k, rfl, no⟩, min⟩ := Int.exists_least_of_bdd (P := fun n => ∃ j k : ℤ, j + k = n ∧ ¬Y ≤ a ((j + 1) * δ) ⊔ a' ((k + 1) * δ)) (by
    obtain ⟨s, u⟩ := h.simple.isFinite.exists_top
    obtain ⟨t, v⟩ := h'.simple.isFinite.exists_top
    have c {a : GaussianFoundations.Flag (L.Sub Unit)} {s} {j : ℤ} (u : a s = ⊤) (no : ¬Y ≤ a ((j + 1) * δ)) : ⌊s / δ⌋ < j + 1 :=
      Int.floor_lt.2 ((div_lt_iff₀ d).2 (not_le.1 fun l => no (le_top.trans (u ▸ a.step_le (mod_cast l)))))
    refine ⟨⌊s / δ⌋ + ⌊t / δ⌋, fun n ⟨j, k, e, no⟩ => ?_⟩
    have := c u (no ∘ le_sup_of_le_left); have := c v (no ∘ le_sup_of_le_right); omega) (by
    obtain ⟨s, u⟩ := h.simple.isFinite.exists_bot
    obtain ⟨t, v⟩ := h'.simple.isFinite.exists_bot
    exact ⟨_, ⌈s / δ⌉ - 1, ⌈t / δ⌉ - 1, rfl, by simpa [← h.grid, ← h'.grid, u, v]⟩)
  have low (m n : ℤ) (l : m + n ≤ j + k + 1) : Y ≤ a (m * δ) ⊔ a' (n * δ) := by
    by_contra no; have := min _ ⟨m - 1, n - 1, rfl, by simpa⟩; omega
  have mem : Y ≤ (a + a') (j * δ + k * δ) := le_glb fun u => by
    rw [h.grid, h'.grid]; refine low _ _ (Int.lt_add_one_iff.1 ?_)
    have : u / δ + (j * δ + k * δ - u) / δ = j + k := by field_simp; ring
    rify; linarith [Int.ceil_lt_add_one (u / δ), Int.ceil_lt_add_one ((j * δ + k * δ - u) / δ)]
  obtain ⟨β, l, g⟩ := r j
  obtain ⟨β', l', g'⟩ := r' k
  have c := ht_corner ⟨h.simple.bdl _, h.simple.bdl _, h.succ_le j⟩ ⟨h'.simple.bdl _, h'.simple.bdl _, h'.succ_le k⟩ (h.on _) (h.on _) (h'.on _) (h'.on _)
    (h.slopes l) (h'.slopes l') y (by simpa using low (j + 1) k (by omega)) (by simpa using low j (k + 1) (by omega))
  set U := a ((j + 1) * δ) ⊔ a' ((k + 1) * δ)
  have ih := ih _ (e ▸ Set.ncard_lt_ncard ⟨fun V v => ⟨v.1, fun l => v.2 (inf_le_of_left_le l)⟩,
    fun s => (@s U ⟨Set.mem_image2_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩, no⟩).2 inf_le_right⟩ (fin.sep _)) (Y := Y ⊓ U)
    (Bdl.inf y (Bdl.sup (h.simple.bdl _) (h'.simple.bdl _))) rfl
  rw [← add_div, div_mul_eq_mul_div, le_div_iff₀ τ0] at c
  linarith [le_meanOn_sub (inf_le_left : Y ⊓ U ≤ Y) mem, meanOn_sub_le_mul (y := b + b') (s := β + β') (inf_le_left : Y ⊓ U ≤ Y) fun t l =>
    le_inf inf_le_right (inf_le_of_left_le ((add_le_sup b b' (a := (t + β - β') / 2) (b := (t + β' - β) / 2) (by linarith)).trans
      (sup_le_sup (g _ (by linarith)) (g' _ (by linarith)))))]

end SteinbergRankThree.Descent.Product
