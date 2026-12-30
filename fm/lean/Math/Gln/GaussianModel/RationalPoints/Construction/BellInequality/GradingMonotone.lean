import Gln.GaussianModel.RationalPoints.Construction.BellInequality.OneSheaf

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub MeasureTheory Galois Poincare Finset
open Zeros (Spectrum)
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] {ι U : Type} [Finite ι] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] {K K₀ : Lin}
  [Ranked K] [Ranked K₀]

theorem excess_inf_grading_le (gr : Spec K₀ K) (Y T : K.Sub ι) (Y₀ T₀) :
    exc (Y ⊓ T) (gr (Y₀ ⊓ T₀)) ≤ exc Y (gr Y₀) + exc T (gr T₀) + (rk (Y₀ ⊔ T₀) - rk (Y ⊔ T)) := by
  have := (excess_mono₃ (gr.inf_le Y₀ T₀) le_rfl).trans (excess_inf_inf _ _ Y T)
  rw [excess_swap₂ (Y ⊓ T), excess_swap₂ Y, excess_swap₂ T] at this
  linarith [rk_sup_add_inf Y T, rk_sup_add_inf Y₀ T₀, gr.rk_eq Y₀, gr.rk_eq T₀, gr.rk_eq (Y₀ ⊓ T₀)]

variable [Module k K.M] [Linear k K] [Module k K₀.M] [Linear k K₀] {F : FlatSheaf k U K} {F₀ : FlatSheaf k U K₀} {N N₀ : Submodule ℝ S.N} [IsProbeSpace N]
  [IsProbeSpace N₀] {G₀ : F₀.Values N₀} {G : F.Values N} {A μ δ φ s b ρ d d₀ : ℝ} {v : U} {e : S.N} {m₀ : e ∈ N₀} {m : e ∈ N} 
  {γ : Label K₀ Chern} {g : Label K Chern} {gr : Spec K₀ K} {gr' : Spec G₀.lin G.lin}

theorem Cells.splits (C : Cells g.law δ) (h : ∀ {B}, MeasurableSet B → g.law (_root_.frontier B) = 0 → G.sheaf.Whole (G.Φ (g B)) (G.Φ (g Bᶜ))) :
    C.Splits ι (g.image G.Φ) := fun r c X => (Label.cuts_iff (C.measurable r)).2 ((h (C.measurable r) (C.frontier r c)).split X).ge

theorem Compares.le (h : Compares G₀ G A μ v m₀ m γ g gr gr') {C₀ : Cells γ.law δ} {C : Cells g.law δ} {Y Y' : G.lin.Sub ι} {Y₀ Y₀' : G₀.lin.Sub ι}
    {Q Q' Q₀ Q₀'} {β β₀ R₀ : Chern → ℝ} (n : C.Near (g.image G.Φ) Y Q d) (n' : C.Near (g.image G.Φ) Y' Q' d) (n₀ : C₀.Near (γ.image G₀.Φ) Y₀ Q₀ d₀)
    (n₀' : C₀.Near (γ.image G₀.Φ) Y₀' Q₀' d₀)
    (o : ∀ r ∈ C.names, G.sheaf.TestLe (v, (φ + r (0, 2) / ‖e‖ ^ 2) • ⟨e, m⟩) (s - r (0, 1)) b (β r) (Q r ⊔ Q' r))
    (o₀ : ∀ r ∈ C₀.names, G₀.sheaf.Optimal (v, (φ + r (0, 2) / ‖e‖ ^ 2) • ⟨e, m₀⟩) (0, ⟨e, m₀⟩) (s - r (0, 1)) b (Q₀ r ⊔ Q₀' r) (β₀ r) (R₀ r))
    (total : ∑ r ∈ C₀.names, R₀ r ≤ ρ) (small : ∀ r ∈ C₀.names, |r (0, 1)| ≤ s) (hs : 0 < s) (hb : 0 ≤ b) (hμ : 0 ≤ μ) (p : 0 < δ) (l : δ ≤ 1) :
    ∑ r ∈ C₀.names, β₀ r ≤ ∑ r ∈ C.names, β r + δ * (3 + 200 / ‖e‖ ^ 4) * ρ + 2 * Nat.card ι * ((s + 2) * δ + μ / s ^ 3) +
      b * (2 * d + 2 * d₀ + exc Y (gr' Y₀) + exc Y' (gr' Y₀')) := by
  let X := C₀.glue (γ.image G₀.Φ) fun r => Q₀ r ⊔ Q₀' r
  have sp := C.splits (ι := ι) h.whole
  have sp₀ := C₀.splits (ι := ι) h.whole₀
  have z (r c x) := Class.pow (κ := ι) _ ((h.whole₀ (C₀.measurable r) (C₀.frontier r c)).neutral x)
  have f (x) : G₀.sheaf.Fin x X := Class.finsetSup _ fun r c => Class.inf _ ((o₀ r c).fin x) (G₀.sheaf.fin_of_neutral (z r c x))
  obtain ⟨fin, deg⟩ := h.degree C₀ C φ s hs p.le p l (fun _ => f _) (C₀.glue_le (γ.image G₀.Φ) _)
  let X₀ r := X ⊓ (G₀.Φ (γ (C₀.cell r))).pow ι
  have part (r) (c : r ∈ C₀.names) : X₀ r = (Q₀ r ⊔ Q₀' r) ⊓ (G₀.Φ (γ (C₀.cell r))).pow ι := C₀.part_glue _ _ c
  have low (r c x) : G₀.sheaf.ht x (X₀ r) ≤ G₀.sheaf.ht x (Q₀ r ⊔ Q₀' r) := part r c ▸ G₀.sheaf.ht_inf_neutral ((o₀ r c).fin x) (z r c x)
  have nn (x : Chern → _) : 0 ≤ ∑ r ∈ C₀.names, G₀.sheaf.ht (x r) (X₀ r) :=
    sum_nonneg fun r c => G₀.sheaf.ht_nonneg (Class.inf _ (f _) (G₀.sheaf.fin_of_neutral (z r c _)))
  have inside {r Y} (c : r ∈ C₀.names) (l : Y ≤ Q₀ r ⊔ Q₀' r) : C₀.part (γ.image G₀.Φ) Y r ≤ X := (inf_le_inf_right _ l).trans ((part r c).ge.trans inf_le_left)
  have ex : ∑ r ∈ C.names, exc (Q r ⊔ Q' r) (gr' X ⊓ (G.Φ (g (C.cell r))).pow ι) ≤ _ := (sum_le_sum fun r _ => excess_sup_le₂ ..).trans <| sum_add_distrib.trans_le <|
    add_le_add (n.sum_excess_part_graded_le n₀ sp sp₀ gr' fun r c => inside c le_sup_left) (n'.sum_excess_part_graded_le n₀' sp sp₀ gr' fun r c => inside c le_sup_right)
  have a₁ := sum_le_sum fun r c => o r c (fin r c)
  have a₂ : ∑ r ∈ C₀.names, (G₀.sheaf.ht (v, (φ + r (0, 2) / ‖e‖ ^ 2) • ⟨e, m₀⟩) (X₀ r) + (s - r (0, 1)) * rk (X₀ r) + β₀ r) ≤ 0 := sum_nonpos fun r c => by
    linarith [(o₀ r c).eq, low r c (v, (φ + r (0, 2) / ‖e‖ ^ 2) • ⟨e, m₀⟩),
      mul_le_mul_of_nonneg_left (rk_mono ((part r c).trans_le inf_le_left)) (sub_nonneg.2 (le_of_abs_le (small r c)))]
  have a₃ := (sum_le_sum fun r c => (low r c _).trans (o₀ r c).left).trans total
  have a₄ := (sum_le_sum fun r c => (low r c _).trans (o₀ r c).right).trans total
  have a₅ : ∑ r ∈ C₀.names, (s - r (0, 1)) * rk (X₀ r) ≤ 2 * s * Nat.card ι := by
    grw [← rk_le_card X, ← excess_bot₂ X, ← sp₀.sum_excess_part_le, mul_sum]
    exact sum_le_sum fun r c => mul_le_mul (by linarith [abs_le.1 (small r c)]) (excess_bot₂ _).ge (rk_nonneg _) (by positivity)
  have hρ := (nn _).trans a₄
  rw [show 100 * δ ^ 2 / (δ * ‖e‖ ^ 4) = δ * (100 / ‖e‖ ^ 4) by field_simp] at deg
  simp only [sum_add_distrib, sum_sub_distrib, sum_neg_distrib, ← mul_sum, X₀] at deg a₁ a₂ a₃ a₄ a₅
  have u : δ * (δ * ρ + δ * (100 / ‖e‖ ^ 4) * ρ + Nat.card ι * (2 * δ + μ / s ^ 3)) ≤ _ := mul_le_of_le_one_left (by positivity) l
  linear_combination deg + a₁ + a₂ + (2 * δ + δ ^ 2) * a₃ + (1 + δ) * δ * (100 / ‖e‖ ^ 4) * a₄ + δ * a₅ + b * ex + u

end GaussianFoundations.Points.Construction
