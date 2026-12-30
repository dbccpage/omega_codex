import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.GenericPointFamily

noncomputable section

namespace SteinbergForms.HodgeMetricFramesVote

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset

variable {Ω : Lin} [Tensor Ω] {ι J : Type} [Finite ι] [Fintype J] [LinearOrder J] {R : Set Site} {Δ Δ' T K : Ω.Sub Unit} {X X' : J → Ω.Sub Unit} {e : ℝ}

def earlier (j : J) : Finset J := {i | i < j}

def below (Δ : Ω.Sub Unit) (X : J → Ω.Sub Unit) (j : J) : Ω.Sub Unit := Δ ⊔ (earlier j).sup X

theorem sum_earlier (h : Finset J → ℝ) : ∑ j, (h (insert j (earlier j)) - h (earlier j)) = h univ - h ∅ := by
  unfold earlier
  induction (univ : Finset J) using induction_on_max with
  | empty => simp
  | insert a s l ih =>
    rw [sum_insert fun m => (l a m).false, sum_congr rfl fun j m => by rw [filter_insert, ite_eq_right (l j m).not_gt], ih, filter_insert, ite_eq_right (lt_irrefl a),
      filter_true_of_mem l]
    ring

theorem sum_excess_below_eq_excess_sup (Δ) (X : J → Ω.Sub Unit) : ∑ j, exc (X j) (below Δ X j) = exc (univ.sup X) Δ := by
  simpa [exc, below, sup_comm Δ, sup_assoc] using sum_earlier fun s => rk (s.sup X ⊔ Δ)

omit [Tensor Ω] in
theorem le_below (X : J → Ω.Sub Unit) {i j} (l : i < j) : Δ ⊔ X i ≤ below Δ X j := sup_le_sup_left (le_sup (by simpa [earlier])) _

omit [LinearOrder J] in
theorem sum_le_card (p : 0 ≤ e) {s : Finset J} {f : J → ℝ} (h : ∀ j ∈ s, f j ≤ e) : ∑ j ∈ s, f j ≤ Fintype.card J * e := by
  grw [sum_le_card_nsmul s f e h, nsmul_eq_mul, card_le_univ]

theorem excess_below_le_card_mul (h : ∀ j, exc (X j) (Δ ⊔ X' j) ≤ e) (j) : exc (below Δ X j) (below Δ X' j) ≤ Fintype.card J * e := by
  refine le_trans ?_ (sum_le_card (s := earlier j) ((exc_nonneg ..).trans (h j)) fun j _ => h j)
  unfold below
  induction earlier j using cons_induction with
  | empty => simp
  | cons a s _ ih => grw [sup_cons, sup_cons, sum_cons, sup_left_comm, sup_sup_distrib_left Δ (X' a), excess_sup_sup, ih]

theorem below_inf_le (d : Indep Δ T) (x : ∀ j, Indep (X j) T) (l : Δ ≤ Δ') (j) : below Δ X j ⊓ T ≤ below Δ' (X · ⊓ T) j := by
  rw [below, d.sup_inf (isProduct_inf.indep_finsetSup fun j _ => x j), isProduct_inf.finsetSup fun j _ => x j]
  exact sup_le_sup_right (inf_le_left.trans l) _

theorem excess_relations_le₃ {f : Ω.Map ι Unit} {C D : Ω.Sub Unit} (o : On Rᶜ f.graph) (c : On Rᶜ C) (t : On R T) (k : On R K) (l : K ≤ T) (d : C ⊓ T ≤ D) :
    exc (T.pow ι ⊓ f.preimage D) (f.preimage C ⊔ K.pow ι) ≤ exc (f.range ⊓ K) D + exc f.range C * exc T K - exc (f.range ⊓ T) D := by
  have e {K} (k : On R K) (l : K ≤ T) : exc (K.pow ι) (T.pow ι ⊓ f.preimage D) = exc (f.range ⊓ K) D := by
    rw [inf_comm, Jets.excess_inf_of_le₅ (pow_mono l), excess_preimage_eq_excess_image₂, image_pow (by sites), pow_unit]
  have a := excess_mul_pow (X := ⊤) (Y := f.preimage C) (by sites) (by sites) t k
  rw [top_inf_eq, top_inf_eq, excess_preimage_eq_excess_image₂, excess_of_ge₂ (sup_le inf_le_right (pow_mono l))] at a
  have b : f.preimage C ⊓ T.pow ι ≤ T.pow ι ⊓ f.preimage D := le_inf inf_le_right <| by
    rw [← Lin.Map.image_le_iff, inf_comm, f.image_inf_preimage, image_pow (by sites), pow_unit]; order
  grw [excess_mono₃ le_rfl (sup_le_sup_right (inf_le_left (b := T.pow ι)) _), excess_swap₂, excess_sup_le₂, excess_eq_zero₂.2 b, e k l, ← e t le_rfl,
    excess_of_ge₂ (a := T.pow ι) inf_le_left]
  linarith

theorem sum_relations {ι : J → Type} [∀ j, Finite (ι j)] {f : ∀ j, Ω.Map (ι j) Unit} {Φ D : Ω.Sub Unit} {s : Finset J} {m μ δ : ℝ}
    (o : ∀ j, On Rᶜ (f j).graph) (r : ∀ j, (f j).range = X j) (d : On Rᶜ (Δ ⊔ Φ)) (t : On R T) (k : On R K) (l : K ≤ T) (p : 0 ≤ e)
    (inside : ∀ j ∈ s, exc (X j ⊓ K) (below (Δ ⊔ D) (X · ⊓ T) j) ≤ e) (outside : ∀ j ∉ s, exc (X j) (below (Δ ⊔ Φ) X j) ≤ e)
    (plain : exc (univ.sup X) (Δ ⊔ Φ) = m) (twist : exc (univ.sup X ⊓ T) (Δ ⊔ D ⊔ Φ) = m * μ) (cell : exc T K ≤ μ + δ) :
    let Q j := T.pow (ι j) ⊓ (f j).preimage (below (Δ ⊔ D) (X · ⊓ T) j); let P j := (f j).preimage (below (Δ ⊔ Φ) X j)
    ∑ j ∈ s, (exc (K.pow _) (Q j) + exc (Q j) (P j ⊔ K.pow _)) ≤ 3 * (Fintype.card J * e) + m * δ ∧ m - Fintype.card J * e ≤ ∑ j ∈ s, exc ⊤ (P j) := by
  intro Q P
  have x (j) : On Rᶜ (X j) := r j ▸ Class.HasMap.image (o j) (Class.top _)
  have i (j) := (On.indep_compl t (x j)).symm
  have le := below_inf_le (Δ' := Δ ⊔ D ⊔ Φ) (On.indep_compl t d).symm i (by order)
  have m₀ : 0 ≤ m := plain ▸ exc_nonneg ..
  rw [isProduct_inf.finsetSup fun j _ => i j] at twist
  rw [← sum_excess_below_eq_excess_sup, ← sum_add_sum_compl s] at plain twist
  have a := sum_le_card p fun j m => outside j (mem_compl.1 m)
  have b := sum_le_card p fun j m => ((excess_mono₃ le_rfl (le j)).trans (excess_inf_right_le ..)).trans (outside j (mem_compl.1 m))
  refine ⟨?_, by simp only [P, excess_preimage_eq_excess_image₂, r]; linarith⟩
  have H (j) (m : j ∈ s) : exc (K.pow _) (Q j) + exc (Q j) (P j ⊔ K.pow _) ≤
      2 * e + exc (X j) (below (Δ ⊔ Φ) X j) * exc T K - exc (X j ⊓ T) (below (Δ ⊔ D ⊔ Φ) (X · ⊓ T) j) := by
    have u := (excess_mono₃ (a := Q j) (inf_le_inf_left _ ((f j).preimage_mono (sup_le_sup_right le_sup_left _))) le_rfl).trans
      (excess_relations_le₃ (o j) (Class.sup _ d (Class.finsetSup _ fun j _ => x j)) t k l (le j))
    have v : exc (X j ⊓ K) (below (Δ ⊔ D ⊔ Φ) (X · ⊓ T) j) ≤ e := (excess_mono₃ le_rfl (sup_le_sup_right le_sup_left _)).trans (inside j m)
    have w : exc (K.pow _) (Q j) ≤ e := by
      unfold Q; rw [inf_comm, Jets.excess_inf_of_le₅ (pow_mono l), excess_preimage_eq_excess_image₂, image_pow (by sites [o j]), pow_unit, r]; exact inside j m
    rw [r] at u
    unfold P; unfold below at *; linarith
  have c : (∑ j ∈ s, exc (X j) (below (Δ ⊔ Φ) X j)) * exc T K ≤ m * (μ + δ) :=
    mul_le_mul (plain ▸ le_add_of_nonneg_right (sum_nonneg fun _ _ => exc_nonneg ..)) cell (exc_nonneg ..) m₀
  grw [sum_le_sum H, sum_sub_distrib, sum_add_distrib, ← sum_mul (a := exc T K), ← mul_sum, sum_le_card p fun _ _ => le_rfl]
  linarith

theorem dist_preimage {g : Ω.Map Unit ι} {Q P : Ω.Sub ι} (o : On Rᶜ g.graph) (p : On Rᶜ P) (k : On R K) (l : K ≤ T) :
    dist (T ⊓ g.preimage Q) K ≤ rk (g.preimage P) + (exc (K.pow ι) Q + exc Q (P ⊔ K.pow ι)) := by
  have i : g.image K ≤ K.pow ι := by simpa using (image_pow (f := g) (Q := K) (by sites)).trans_le inf_le_right
  have a : exc K (T ⊓ g.preimage Q) ≤ exc (K.pow ι) Q := by grw [inf_comm, Jets.excess_inf_of_le₅ l, excess_preimage_eq_excess_image₂, i]
  have b : exc (g.preimage (P ⊔ K.pow ι)) K = rk (g.preimage P) * (1 - rk K) := by
    have := excess_sup_pow₂ (X := g.range) (X' := P) (Q := K) (by sites) (by sites)
    rw [exc, ← sup_sup_distrib_right, sup_assoc, ← exc] at this
    rw [excess_of_ge₂ (Lin.Map.image_le_iff.1 (i.trans le_sup_right)), g.rk_preimage, g.rk_preimage, this]; simp; ring
  grw [dist_eq_excess_add_excess, a, excess_mono₃ inf_le_right le_rfl, excess_triangle₄ _ (g.preimage (P ⊔ K.pow ι)) K, g.excess_preimage_le₄, b]
  linarith [mul_nonneg (rk_nonneg (g.preimage P)) (rk_nonneg K)]

end SteinbergForms.HodgeMetricFramesVote
