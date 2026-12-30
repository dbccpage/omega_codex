import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.WeightedChains.Piece
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.WeightedChains.Weighted

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Remark
open SlopeInstability DegreeData Finset
open scoped ENNReal
variable {α D E : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [AddCommGroup E] [Module ℝ E] {X : Directions D E} {V : DegreeData α X}
  (c : Chain V.Fin) {P : Mixture D} {χ : D → D → ℝ}

def height (p : Module.Dual ℝ E) (j : ℕ) (Y : α) : ℝ := V.along p (c j) - V.along p Y + p (V.chern c j) * (rk Y - rk (c j))

variable {c} [CompleteSpace α] [FiniteDimensional ℝ E] [Nonempty D]

theorem sum_le (h : V.Cools χ) (fin : V.FiniteMeanSquareSlope c) (pos : P.Positive X.forms) (v : D) {a : ℝ} (p : 0 < a) {T : Finset ℕ} (sub : T ⊆ range c.n)
    {Y Y' : ℕ → α} {μ : ℕ → ℝ} (y : ∀ j ∈ T, Between V.Fin (c j) (c (j + 1)) (Y j)) (y' : ∀ j ∈ T, Between V.Fin (c j) (c (j + 1)) (Y' j))
    (low : ∀ j ∈ T, ∀ Z, Between V.Fin (c j) (c (j + 1)) Z → μ j ≤ height c (X.mix (P + .dirac v)) j Z + a * dist Z (Y' j)) :
    2 * a * ∑ j ∈ T, (μ j - c.rank j - 3 * (height c (X.mix P) j (Y j) + height c (X.ev v) j (Y' j)) - 9 / 2 * a * dist (Y j) (Y' j)) ≤
      2 * (1 + a) * V.instability c (X.mix (P + .dirac v)) + 2 * P.eval (V.disc c χ v) + V.disc c χ v v := by
  let A j := if j ∈ T then Y' j else c j
  have b j : Between V.Fin (c j) (c (j + 1)) (A j) := by simp only [A]; split_ifs with m; exacts [y' j m, ⟨c.mem j, le_rfl, c.le_succ j⟩]
  obtain ⟨W, l, add, deg, mean⟩ := exists_adds c (fun j => (b j).1) (fun j => (b j).2) (fun j => (b j).3) (b := 3 * a) (by positivity)
  let d (Q : Mixture D) j := tilt (V.along (X.mix Q)) (X.mix Q (V.chern c j))
  let I j := pieceMeanSquareSlope V.Fin (d (P + .dirac v) j) (c j) (c (j + 1))
  let H Q j := pieceMeanSquareSlope V.Fin (fun Z => d Q j Z + 3 * a * rk (A j ⊓ Z)) (c j) (c (j + 1))
  have centre Q j (m : j ∈ range c.n) := pieceMeanSquareSlope_centre (c.mem j) (c.mem (j + 1)) (b j) (V.mul_chern c (X.mix Q) j) (mean j (mem_range.1 m))
  have f := fin.mix (P + .dirac v)
  have split j : pieceMeanSquareSlope V.Fin (V.along (X.mix (P + .dirac v))) (c j) (c (j + 1)) = I j + .ofReal (c.rank j * X.mix (P + .dirac v) (V.chern c j) ^ 2) := by
    rw [pieceMeanSquareSlope_eq_add (c.mem j) (c.mem _) (c.le_succ j) (V.mul_chern c _ j), pieceInstability_eq (c.mem j) (c.mem _) (c.le_succ j) (V.mul_chern c _ j)]; rfl
  have i j : I j ≠ ∞ := (ENNReal.add_ne_top.1 (split j ▸ ne_top_of_le_ne_top f (c.pieceMeanSquareSlope_le j))).1
  have instability : V.instability c (X.mix (P + .dirac v)) = ∑ j ∈ range c.n, (I j).toReal := by
    rw [instability, DegreeData.heat, Chain.heat, ENNReal.toReal_sum (ENNReal.sum_ne_top.1 f), DegreeData.mean, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [split, ENNReal.toReal_add (i j) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (mul_nonneg (c.rank_nonneg j) (sq_nonneg _)), add_sub_cancel_right]
  have upper j (m : j ∈ T) := pieceMeanSquareSlope_weight_le (μ := μ j) (c.mem j) (b j) p (i j) fun Z z => (low j m Z z).trans_eq
    (by simp only [height, d, tilt, A, m, ite_true]; ring)
  have plain j (m : j ∉ T) : H (P + .dirac v) j = I j := by
    have e : (rk (c (j + 1)) - rk (c j)) * 0 = d (P + .dirac v) j (c (j + 1)) - d (P + .dirac v) j (c j) := by
      have := V.mul_chern c (X.mix (P + .dirac v)) j
      simp only [d, tilt, Chain.rank] at this ⊢; linarith
    simp only [H, I]
    rw [pieceMeanSquareSlope_eq_add (c.mem j) (c.mem _) (c.le_succ j) e, pieceMeanSquareSlope_eq_add (c.mem j) (c.mem _) (c.le_succ j) (e.trans (by simp [A, m, c.le_succ])),
      pieceInstability_congr (d := d (P + .dirac v) j) (l := 0) (c.le_succ j) fun Z k _ => by simp [A, m, k]]
  have finite j : H (P + .dirac v) j ≠ ∞ := if m : j ∈ T then (upper j m).1 else plain j m ▸ i j
  have F : weightedHeat W c (P + .dirac v) ≠ ∞ := ENNReal.sum_ne_top.2 fun j m => (centre _ j m).1.2 (finite j)
  obtain ⟨F', le⟩ := weightedHeat_le h add pos F
  have finite' j (m : j ∈ range c.n) : H P j ≠ ∞ := (centre P j m).1.1 (ne_top_of_le_ne_top F' (c.pieceMeanSquareSlope_le j))
  simp only [rise_eq, Mixture.eval_dirac, X.mix_dirac, deg _ (V.along_bot _), DegreeData.mean] at le
  rw [weightedHeat, weightedHeat, Chain.heat, Chain.heat, ENNReal.toReal_sum fun j _ => ne_top_of_le_ne_top F (c.pieceMeanSquareSlope_le j),
    ENNReal.toReal_sum fun j _ => ne_top_of_le_ne_top F' (c.pieceMeanSquareSlope_le j)] at le
  rw [← inter_eq_right.2 sub, ← sum_ite_mem, instability]
  have key : ∀ {s t u w x z q r e e' : ℝ}, s + 2 * t + 2 * (u - e) + (w - e') ≤ x → z + x ≤ q + s + 2 * t + 2 * u + w → r = z → r ≤ q + 2 * e + e' := by grind
  refine key le ?_ rfl
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j n => ?_
  erw [(centre _ j n).2 (finite j), (centre _ j n).2 (finite' j n), ← V.mul_chern]
  have lin : X.mix (P + .dirac v) (V.chern c j) = X.mix P (V.chern c j) + X.ev v (V.chern c j) := by simp
  change _ + ((H _ j).toReal + c.rank j * _ + _) ≤ _ + ((H _ j).toReal + c.rank j * _ + _) + _ + _ + _
  rw [lin]
  split_ifs with m
  · have u : (H _ j).toReal ≤ _ * (I j).toReal + _ + _ * (c.rank j - _) := (upper j m).2
    have w := (ENNReal.ofReal_le_iff_le_toReal (finite' j n)).1 (le_pieceMeanSquareSlope_weight (y j m) (b j).2 (by positivity))
    simp only [show A j = Y' j from if_pos m, d, tilt, height] at u w ⊢; linarith
  · rw [plain j m, show A j = c j from if_neg m]
    nlinarith [(H P j).toReal_nonneg, (I j).toReal_nonneg]

end GaussianFoundations.Points.Construction.Flat.Remark
