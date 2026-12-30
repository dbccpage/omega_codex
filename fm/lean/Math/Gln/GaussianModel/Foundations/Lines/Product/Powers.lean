import Gln.GaussianModel.Foundations.Lines.Product.Plane
import Gln.GaussianModel.Foundations.Lines.Product.Smoothing

namespace GaussianFoundations.Lines.Product
open ENNReal
variable {N L : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r r' : N} {A : Line L r} {A' : Line L r'} {k l : Fin 8}
  {Y : L} {d w ε : ℝ}

theorem exists_powers [A'.Closed] (h : k ≠ l) (z : A.Point) (hε : 0 < ε) (hY : Lies {(r, k), (r', l)} Y)
    (hd : Y ≤ (A.tripod k).deg d) (hw : Y ≤ (A'.tripod l).deg w) (fin : ∀ b : A'.Point, ¬Y ≤ z.step k ε ⊔ b.step l ε)
    (inf : ¬Y ≤ z.step k ε ⊔ (A'.tripod l).deg (w - ε)) :
    ∃ w₀ > 0, ∀ n m : ℕ, ∃ Z, Lies {(r, k), (r', l)} Z ∧ Z ≤ (A.tripod k).deg (n * d + m * ε) ∧
      Z ≤ (A'.tripod l).deg (w₀ + n * (w + 5 * ε)) ∧ A.unit * A'.unit * (m * ε * (n * (w - ε))) ≤ rk {(r, k), (r', l)} Z ∧
      ∀ (a : A.Point) (b : A'.Point) c, Y ≤ total (a.step k) (b.step l) c → Z ≤ total (a.step k) (b.step l) (n * (c - 6 * ε)) := by
  obtain ⟨P⟩ := exists_mesh A A' h hε
  obtain ⟨hi, hj, _⟩ := P.apart
  have pos := pos_of_le_deg _ hw fun e => inf (e.trans_le bot_le)
  obtain ⟨w₀, p₀, gen⟩ := exists_generates hj hε (P.lies_value z hY) (P.value_le_deg z hw)
    (fun b => by rw [← P.copy_step', P.value_le_iff z Y (b.step l ε)]; exact fin b)
    (by rwa [← P.copy_deg', P.value_le_iff z Y ((A'.tripod l).deg (w - ε))])
  refine ⟨w₀, p₀, fun n m => ?_⟩
  obtain ⟨Z, hZ, fst, snd, layers, ord⟩ : ∃ Z, Lies {(r, k), (r', l)} Z ∧ Z ≤ (A.tripod k).deg (n * d + m * ε) ∧
      Z ≤ (A'.tripod l).deg (w₀ + n * (w + 5 * ε)) ∧
      (∀ v, (A'.tripod l).deg (w₀ + n * w) ⊓ ((A.tripod k).deg (m * ε) ⊓ z.step k v) ≤ Z ⊔ z.step k (v + ε)) ∧
      ∀ (a : A.Point) (b : A'.Point) c, Y ≤ total (a.step k) (b.step l) c → Z ≤ total (a.step k) (b.step l) (n * (c - 6 * ε)) := by
    induction n with
    | zero =>
      exact ⟨(A'.tripod l).deg w₀ ⊓ (A.tripod k).deg (m * ε), by legs, by simp, by simp,
        fun v => le_sup_of_le_left (inf_le_inf (by simp) inf_le_left), fun a b _ _ => by simp [((a.flag k).total (b.flag l)).top]⟩
    | succ n ih =>
      obtain ⟨Z, hZ, fst, snd, layers, ord⟩ := ih
      push_cast
      refine ⟨smooth A' P.j l ε (P.mul Y Z), by legs, ?_, ?_, fun v => ?_, fun a b c o => ?_⟩
      · exact (smooth_le_of_le hj (P.mul_deg hd fst)).trans ((A.tripod k).mono (by linarith))
      · exact (smooth_deg hj (P.mul_deg' hw snd)).trans ((A'.tripod l).mono (by linarith))
      · rw [add_one_mul, ← add_assoc]
        refine (inf_le_inf_right _ (gen _ (le_add_of_nonneg_right (by positivity)))).trans ?_
        rw [← smooth_inf hj, ← res_inf hj, inf_assoc]
        refine (smooth_mono (P.layer_le z (inf_le_of_right_le inf_le_right) (layers v) hY hZ)).trans ?_
        exact (smooth_sup hj).trans (sup_le_sup_left (smooth_le_of_le hj le_rfl) _)
      · refine (smooth_mono (P.mul_order a b o (ord a b c o) le_rfl)).trans ((smooth_iSup hj _).trans (iSup_le fun s => ?_))
        exact (le_inf (smooth_le_of_le hj inf_le_left) (smooth_step hj hε b inf_le_right)).trans (le_total_of_eq _ _ (by ring))
  refine ⟨Z, hZ, fst, snd, ?_, ord⟩
  have f : FinRank {(r, k), (r', l)} Z := .mono (by legs) (le_inf fst snd)
  have le := (excess_le_of_le_layers {(r, k), (r', l)} (z.flag k) hε.le m fun v _ _ => (inf_assoc ..).trans_le (layers v)).trans
    (excess_le_rank _ _ _)
  have u := A.unit_pos
  have u' := A'.unit_pos
  have dis : Disjoint ((A.tripod k).deg (m * ε)) (z.step k (m * ε)) := ((z.graded k).isCompl _).disjoint
  rw [excess_of_disjoint _ (dis.mono_left inf_le_right), rank_mul {(r', l)} {(r, k)}, Graded.rank_deg, Graded.rank_deg,
    ← ofReal_mul' (by rw [A.unit_eq]; positivity), ← ofReal_rk _ Z, ofReal_le_ofReal_iff (rk_nonneg _ _), A.unit_eq, A'.unit_eq] at le
  linarith [show 0 ≤ A.unit * A'.unit * (m * ε * (w₀ + n * ε)) by positivity]

end GaussianFoundations.Lines.Product
