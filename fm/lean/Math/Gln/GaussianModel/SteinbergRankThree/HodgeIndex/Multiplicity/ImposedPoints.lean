import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Multiplicity.Words
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.PointWeightCost.ImposingPoint

noncomputable section

namespace SteinbergRankThree.Hodge.Letters
open GaussianFoundations GaussianFoundations.Galois Maass Hulls

variable {Ω : Lin} [Tensor Ω] {V : Polarised Ω} {P : Points V.const V.field} {R : Round V.const V.field} {X Y : Sys Ω} {N A B : Ω.Sub Unit}
  {n r : ℕ} {s t a d e ε η o ρ : ℝ}

variable (P) in
def Packs (X : Sys Ω) (s : ℝ) (r : ℕ) (e ε : ℝ) : Prop := P.Saves X s r ((1 - e) * r * X.rank) (r * ε * X.rank)

theorem Packs.of_covers (h : Packs P Y s r e ε) (c : Sys.Covers V.const 0 X Y) (x : X.Over V.const V.field) (y : Y.Over V.const V.field) :
    Packs P X s r e ε := by
  intro M l Λ b m b0 l0 Λ0 d
  have h := h M l Λ b m b0 l0 Λ0 d
  have c := c M m.top (r * l) (by positivity)
  rw [(y.mul m).raw_eq_rank_mul_hull] at h
  have : (1 - e) * r * b - Λ * r * ε ≤ (Y * M).hull V.const (r * l) :=
    le_of_mul_le_mul_left (le_trans (by rw [Sys.rank_mul]; linarith) h) (y.mul m).pos
  rw [(x.mul m).raw_eq_rank_mul_hull]
  exact le_trans (by rw [Sys.rank_mul]; linarith) (mul_le_mul_of_nonneg_left (this.trans (by simpa using c)) (x.mul m).pos.le)

namespace Round.Counts
variable (h : R.Counts n ρ a t X)
include h

theorem le_rank (x : V.const X.source) : a * (1 - t - R.tail n 0) ≤ X.rank := by
  have := h 1 1 1 0 (Sys.Over.one (F := ⊤)).source zero_le_one zero_le_one fun Y _ _ _ => by
    simpa [Sys.raw, Sys.rank] using min_mul_le_unnormalisedHull (k := V.const) (N := Y.source) (A := Y.kernel) zero_le_one
  rw [mul_one, mul_one] at this
  simpa using this.trans (Sys.raw_le_mul_rank x zero_le_one)

theorem saves (H : ∀ Y ρ', Prods R.Letter n Y ρ' → ρ - R.D ≤ ρ' → Packs R.P Y s r e ε) (a0 : 0 ≤ a) (e0 : 0 ≤ e) (ε0 : 0 ≤ ε) (η0 : 0 ≤ η)
    (small : t + R.tail n 0 ≤ η) : R.P.Saves X s r ((1 - (e + η)) * r * a) (r * ε * a) := by
  intro M l Λ b m b0 l0 Λ0 d
  have m0 := m.pos
  obtain p | p := le_total (M.rank * ((1 - e) * r * b - Λ * r * ε)) 0
  · exact le_trans (by linarith [mul_le_mul_of_nonneg_left p a0, show 0 ≤ M.rank * η * r * a * b by positivity]) (Sys.unnormalised_nonneg (by positivity))
  refine le_trans ?_ (h M (r * l) _ 0 m.source (by positivity) p fun Y ρ' y le => by linarith [H Y ρ' y (by linarith) M l Λ b m b0 l0 Λ0 d])
  linarith [mul_le_mul_of_nonneg_left small (mul_nonneg a0 p), show 0 ≤ M.rank * η * r * a * (e * b + Λ * ε) by positivity]

end Round.Counts

variable [Complete Ω]

theorem saves_many {W : P.Pt → Ω.Sub Unit} (m : ℕ) (p : 0 < s) (n : V.const N) (ha : V.field A) (b : V.field B) (w : IsNew V.const W)
    (small : flaw P s B W ≤ d) (h : ∀ E : Finset P.Pt, E.card ≤ m → P.Saves (sys (N ⊓ E.inf W) A) s r t ε ∧ a ≤ exc (N ⊓ E.inf W) (A ⊔ B)) :
    P.Saves (sys N A) s (r + m) (t + m * a) (ε + m * d) := by
  classical
  induction m generalizing N with
  | zero => simpa using (h ∅ le_rfl).1
  | succ m ih =>
    have z := new_inf (new_const n) w
    have f := (flaw_le_flaw_of_le b b z w le_rfl le_rfl inf_le_right).trans small
    have g : a ≤ exc N (A ⊔ B) := by simpa using (h ∅ (by simp)).2
    rw [positiveOrderDefect_eq_defect p] at f
    refine (Points.saves_step p n ha b z (fun _ => inf_le_left) (.of_forall fun y => ih (z.mem y) fun E e => ?_)).mono le_rfl
      (by push_cast; linarith) (by push_cast; linarith)
    simpa only [Finset.inf_insert, Pi.inf_apply, inf_assoc] using h (insert y E) ((Finset.card_insert_le ..).trans (by omega))

theorem Round.Words.packs (h : R.Words n X o ρ) (p : 0 < s) (order : s ≤ (o - 2 * R.D) * R.s) (small : R.tail n 0 ≤ η) (e0 : 0 ≤ e)
    (tiny : 5 ^ n * R.ε ≤ ε) (H : ∀ Y ρ', Prods R.Letter n Y ρ' → ρ - R.D ≤ ρ' → Packs R.P Y s r e ε) : Packs R.P X s (r + R.m) (e + 3 * η) ε := by
  obtain ⟨T, N, A, W, B, h, pos, x, c⟩ := h
  have η0 := (R.tail_nonneg n 0).trans small
  have ε0 : 0 ≤ ε := le_trans (mul_nonneg (by positivity) R.ε_nonneg) tiny
  refine .of_covers ?_ c x (Sys.over_sys.2 ⟨h.source, h.kernel, pos⟩)
  rw [Packs, Sys.rank_sys]
  refine (saves_many (a := (1 - 3 * η) * exc N A) R.m p h.source h.kernel (h.large 0) (h.new 0)
    ((flaw_le_flaw_of_le (h.large 0) (h.large 0) (h.new 0) (h.new 0) (by simpa using order) le_rfl le_rfl).trans
      ((h.wordPositiveOrderDefectLe 0 0).trans (mul_le_mul_of_nonneg_right tiny pos.le)))
    fun E m => ⟨(h.counts E 0 m).saves (η := 3 * η) H pos.le e0 ε0 (by linarith) (by linarith), ?_⟩).mono le_rfl ?_ (by push_cast; linarith)
  · have r := (h.counts E 0 m).le_rank (Sys.source_mem_sys.2 (V.const.inf h.source (V.const.finsetInf fun y _ => h.mem _ y)))
    have e (K) := excess_inf_eq_add₂ K (B 0) A
    rw [inf_eq_right.2 (h.le 0)] at e
    rw [Sys.rank_sys] at r
    rw [sup_eq_right.2 (h.le 0)]
    linarith [e N, e (N ⊓ E.inf (W 0)), h.gain 0, mul_le_mul_of_nonneg_left small pos.le,
      excess_mono₃ (inf_le_inf_right (B 0) (inf_le_left : N ⊓ E.inf (W 0) ≤ N)) (le_refl A)]
  · push_cast; linarith [show 0 ≤ e * R.m * exc N A by positivity]

end SteinbergRankThree.Hodge.Letters
