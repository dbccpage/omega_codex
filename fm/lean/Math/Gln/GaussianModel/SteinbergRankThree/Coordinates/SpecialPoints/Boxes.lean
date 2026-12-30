import Gln.GaussianModel.SteinbergRankThree.Coordinates.SpecialPoints.Cube
import Gln.GaussianModel.SteinbergRankThree.Line.Sites.Pullback

noncomputable section

namespace SteinbergRankThree.Coordinates.Cube
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology SteinbergRankThree.Line

variable {F : Type} [Field F] [NumberField F] {v : Ideles.Place F} {A : (Fin 3 → Away v) → ℝ}

theorem exists_fits (c : Continuous A) {u} {y : Fin 3 → ℝ} (p : ∀ j, 0 ≤ y j) (l : ∑ j, y j < A u) :
    ∃ B : Fin 3 → Line.Div v, Fits A B ∧ ∀ j, B j (u j) = y j := by
  obtain ⟨V, o, s⟩ := isOpen_pi_iff'.1 (isOpen_lt (continuous_const (y := ∑ j, y j)) c) u l
  choose f a b k r using fun j => exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := u j)) (o j).1.isClosed_compl (by simpa using (o j).2)
  refine ⟨fun j => y j • divisor (f j) (r j · |>.1) (f j).2 (k j), fun x h => (Finset.sum_le_sum fun j _ => ?_).trans (s fun j _ => ?_).le, fun j => ?_⟩
  · simpa [p] using mul_le_of_le_one_right (p j) (r j _).2
  · by_contra n; simpa [b j n] using h j
  · simp [a j rfl, p]

theorem exists_boxes (c : Continuous A) {C} (k : IsCompact C) (z : ∀ u ∉ C, A u ≤ 0) {ε : ℝ} (p : 0 < ε) :
    ∃ s : Finset (Fin 3 → Line.Div v), (∀ B ∈ s, Fits A B) ∧
      ∀ u (y : Fin 3 → ℝ), 0 ≤ y → ∑ j, y j ≤ A u - ε → ∃ B ∈ s, ∀ j, y j + ε / 5 < B j (u j) := by
  obtain ⟨M, m⟩ := k.bddAbove_image c.continuousOn
  have h : IsCompact {q : (Fin 3 → Away v) × (Fin 3 → ℝ) | 0 ≤ q.2 ∧ ∑ j, q.2 j ≤ A q.1 - ε} := by
    refine (k.prod (isCompact_Icc (a := 0) (b := fun _ => M))).of_isClosed_subset
      ((isClosed_le continuous_const continuous_snd).and (isClosed_le (by fun_prop) (by fun_prop))) fun q ⟨a, b⟩ => ?_
    have n : q.1 ∈ C := by_contra fun n => by linarith [z _ n, Finset.sum_nonneg (s := .univ) fun j _ => (a j : 0 ≤ q.2 j)]
    exact ⟨n, a, fun j => by linarith [m ⟨_, n, rfl⟩, Finset.single_le_sum (fun j _ => (a j : 0 ≤ q.2 j)) (Finset.mem_univ j)]⟩
  obtain ⟨s, a, f, b⟩ := h.elim_finite_subcover_image (b := {B : Fin 3 → Line.Div v | Fits A B}) (c := fun B => ⋂ j, {q | q.2 j + ε / 5 < B j (q.1 j)})
    (fun B _ => isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) (by fun_prop)) fun q ⟨a, b⟩ => by
      obtain ⟨B, f, e⟩ := exists_fits c (u := q.1) (y := (q.2 · + ε / 4)) (fun j => add_nonneg (a j) (by positivity)) (by
        simp only [Fin.sum_univ_three] at b ⊢; linarith)
      exact Set.mem_biUnion f (Set.mem_iInter.2 fun j => by rw [Set.mem_ofPred, e]; linarith)
  exact ⟨f.toFinset, by simpa [Set.subset_def] using a, fun u y p l => by simpa using @b (u, y) ⟨p, l⟩⟩

theorem map_ker_pull {K L : Lin} [Tensor K] [Tensor L] [Complete K] [Complete L] {T : Fin 3 → Maass.Frame K (Shift v) (Away v)}
    {U : Fin 3 → Maass.Frame L (Shift v) (Away v)} (j : SitedFieldEmbedding L K) {e : ℝ} (p : 0 < e) {t} (h : ∀ i B, (T i).K (e • pull t B) = j ((U i).K B)) (A) :
    j (ker U A) = ker T fun u => e * A (t • u) := by
  refine map_ker T j (f := fun B => e • pull t B) (fun B => ⟨e⁻¹ • pull t⁻¹ B, ?_⟩) (by ext; simp) h fun B => ?_
  · ext; simp [p.le, p.ne']
  · refine (MulAction.toPerm (β := Fin 3 → Away v) t).forall_congr fun u => ?_
    simp [p, p.le, ← Finset.mul_sum]

end SteinbergRankThree.Coordinates.Cube
