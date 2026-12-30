import Gln.GaussianModel.RankTwo.Leaf.GreenFunction.ExponentConvexSet
import Gln.GaussianModel.RankTwo.Leaf.Jensen.Degree

noncomputable section
namespace RankTwoForms.Leaf.Green
open GaussianFoundations Filter Topology Finset MeasureTheory
open GaussianFoundations.Motives (Qbar)

variable {τ : Maass.Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} (V : Place 𝓕 K) {a b a' b' : ℚ}

def levelDifferenceQuotient (w x : Qbar) (a b : ℚ) : ℝ := (V.level w b x - V.level w a x) / (b - a)

theorem levelDifferenceQuotient_mem_Icc (l : a < b) (w x) : levelDifferenceQuotient V w x a b ∈ Set.Icc 0 1 := by
  have p : (0 : ℝ) < b - a := by simpa
  have := V.level_le w b x
  rw [levelDifferenceQuotient, V.level_eq_min_level l.le, Set.mem_Icc, le_div_iff₀ p, div_le_iff₀ p]; grind

theorem levelDifferenceQuotient_anti (l : a < b) (l' : a' < b') (i : a ≤ a') (j : b ≤ b') (w x) : levelDifferenceQuotient V w x a' b' ≤ levelDifferenceQuotient V w x a b := by
  obtain h | h := le_total (V.level w b' x) a'
  · simpa [levelDifferenceQuotient, V.level_eq_min_level l'.le, h] using (levelDifferenceQuotient_mem_Icc V l w x).1
  have m := (levelDifferenceQuotient_mem_Icc V l' w x).2
  simp only [levelDifferenceQuotient, V.level_eq_min_level l'.le, V.level_eq_min_level j, V.level_eq_min_level (l.le.trans j)] at m ⊢
  rify at l l' i j
  rw [min_eq_left (i.trans h)]
  obtain k | k := le_total (V.level w b' x) b
  · rw [min_eq_left h, min_eq_right k, div_le_div_iff₀] <;> nlinarith
  · rwa [min_eq_left k, div_self (sub_pos.2 l).ne']

theorem forest {H : Heights 𝓕} (jensen : V.Jensen H) {J : Type} [Fintype J] {n m} (C : Chain m) {w : J → Qbar} {P : J → ℚ → Ultrafilter Pt}
    {W : Option (J × Fin m) → Pt → ℝ} (d : V.Degree H n W) (o : ∀ j t, V.Over (P j t) (w j) t) (p : Pairwise fun j l => ∀ i, V.radius (C.a i) ≤ V.abs (w j - w l)) :
    ∑ j, C.zeros (fun i t => ∫ θ, value (P j t) (fun z => W (some (j, i)) z - W none z) θ) ≤ n := by
  classical
  let t (g : J × Fin m × Bool) := bif g.2.2 then C.b g.2.1 else C.a g.2.1
  let S (j : J) (v : J × Fin m × Bool → ℝ) : Fin (m + 1) → ℝ := Fin.snoc (fun i => (v (j, i, true) - v (j, i, false)) / (C.b i - C.a i)) 0
  have lin (j i v) : ∑ g, S j (Pi.single g 1) i * v g = S j v i := by
    cases i using Fin.lastCases <;> simp [S, div_mul_eq_mul_div, ← sum_div, sub_mul, Pi.single_apply]
  have tel (G : Fin (m + 1) → ℝ) : ∑ i : Fin m, (G i.castSucc - G i.succ) = G 0 - G (.last m) := by
    rw [sum_sub_distrib]; linarith [Fin.sum_univ_succ G, Fin.sum_univ_castSucc G]
  have := d.jensen jensen (s := univ) (t := t) none some (u := univ) (c := fun b g => S b.1 (Pi.single g 1) b.2.castSucc - S b.1 (Pi.single g 1) b.2.succ)
    (a := 0) (b := 1) (fun g _ => o g.1 _) fun b _ => by
      have this (i) : ∑ g, S b.1 (Pi.single g 1) i = 0 := by cases i using Fin.lastCases <;> simp [S, ← sum_div]
      simp [this]
  simp only [sub_mul, sum_sub_distrib (s := (univ : Finset (J × Fin m × Bool))), lin] at this
  simp only [Fintype.sum_prod_type, tel] at this
  convert this (fun ⟨j, i⟩ _ x => sub_nonneg.2 ?_) (fun x => ?_) using 2 with j
  · let f (i t) := ∫ θ, value (P j t) (fun z => W (some (j, i)) z - W none z) θ
    have e (l i t) : ∫ θ, value (P l t) (fun z => W none z - W (some (j, i)) z) θ = -∫ θ, value (P l t) (fun z => W (some (j, i)) z - W none z) θ := by
      simp [← integral_neg]
    have := tel fun i => S j (fun g => Matrix.vecCons 0 f i (t g)) i
    rw [show S j (fun g => Matrix.vecCons 0 f 0 (t g)) = 0 by ext i; cases i using Fin.lastCases <;> simp [S]] at this
    rw [← sub_eq_zero, Chain.zeros, ← sum_sub_distrib]
    refine .trans (sum_congr rfl fun i _ => ?_) (this.trans (by simp [S]))
    simp only [e, Matrix.cons_val_succ]
    cases i.succ using Fin.lastCases <;> simp [S, f, t, -value_sub] <;> ring
  · simp
  · have := i.castSucc_le_succ
    dsimp only; generalize i.succ = k at this
    cases k using Fin.lastCases <;> simp only [S, Fin.snoc_castSucc, Fin.snoc_last]
    exacts [(levelDifferenceQuotient_mem_Icc V (C.lt i) ..).1, levelDifferenceQuotient_anti V (C.lt _) (C.lt _) (C.mono.1 this) (C.mono.2 this) ..]
  · cases (0 : Fin (m + 1)) using Fin.lastCases with
    | last => simp
    | cast i =>
    simp only [S, Fin.snoc_castSucc, Fin.snoc_last, sub_zero]
    have z (j) (h : V.radius (C.a i) ≤ V.abs (w j - x)) : levelDifferenceQuotient V (w j) x (C.a i) (C.b i) = 0 := by
      simp [levelDifferenceQuotient, Place.level, -Real.rpow_neg_natCast, ← Place.radius.eq_1, h, h.trans' (b := V.radius (C.a i)) (c := V.radius (C.b i)) (by simp [(C.lt i).le])]
    change ∑ j, levelDifferenceQuotient V (w j) x (C.a i) (C.b i) ≤ 1
    by_cases! h : ∀ j, V.radius (C.a i) ≤ V.abs (w j - x)
    · simp [z, h]
    obtain ⟨j, h⟩ := h
    rw [Fintype.sum_eq_single j fun l n => z l (by have := (p n i).trans (V.abs_sub_le_max _ x _); rw [V.abs.map_sub x] at this; grind only [max_def])]
    exact (levelDifferenceQuotient_mem_Icc V (C.lt i) ..).2

end RankTwoForms.Leaf.Green
