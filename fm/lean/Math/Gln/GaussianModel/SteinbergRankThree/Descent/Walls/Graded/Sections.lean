import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Graded.SubquotientHull

noncomputable section
namespace SteinbergRankThree.Descent.Graded
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Pieces

variable {μ C η a w L Λ : ℝ}

theorem Layer.exists_raise {k : Lin} [Tensor k] [Complete k] {S : Surf k} {A B R : (Fun k).Sub Unit} (h : Layer S A B μ) (g : Gentle S B C) (m0 : 0 ≤ μ)
    (c0 : 0 ≤ C) (a0 : 0 ≤ a) (r : S.V.const R) : ∃ Y Y', S.V.Subsheaf Y ∧ A ≤ Y ∧ exc Y B ≤ exc R B ∧ a * exc Y A ≤ C * exc R B ∧
      height S Y + μ * rk Y ≤ height S A + μ * rk A ∧ Gentle S Y' (μ + a) ∧ R ⊓ Y' = R ⊓ Y := by
  have s := Surf.subsheaf_const r
  obtain ⟨Y, y, lo, hi, min⟩ := Descent.exists_raise h.1.1 (Class.sup _ h.1 s) le_sup_left (μ + a)
  have l := Layer.inf (μ := μ + a) ⟨y, Class.sup _ h.1 s, hi, fun Z z l u => by linarith [(min Z z (lo.trans l) u).1]⟩ s
  rw [inf_of_le_right (le_sup_right (a := A)), inf_comm] at l
  obtain ⟨Y', gentle⟩ := l.exists_gentle r
  have out : exc Y B ≤ exc R B := by rw [exc, exc]; exact sub_le_sub_right (rk_mono (by have := h.le; order)) _
  have low := (min A h.1 le_rfl le_sup_left).1
  refine ⟨Y, Y', y, lo, out, ?_, by linear_combination low + a * rk_mono lo, gentle⟩
  rw [exc, sup_of_le_left lo]
  linear_combination low + h.two g.layer y lo le_top + C * out + μ * exc_nonneg Y B

variable {K F : RankTwoForms.Ground} {e : K.Hom F} {N : (Fun F.k).Sub Unit} {A B Y Z : (Fun K.k).Sub Unit}

theorem Core.height_le (h : Core e N Z A B μ C η) (m0 : 0 ≤ μ) (c0 : 0 ≤ C) (y : K.S.V.Subsheaf Y) (lo : A ≤ Y)
    (low : height K.S Y + μ * rk Y ≤ height K.S A + μ * rk A) :
    height F.S (N ⊓ Fun.map e.emb Y) ≤ μ * exc N (Fun.map e.emb Y) + C * (exc N (Fun.map e.emb B) + exc Y B) := by
  have two := (h.layer.map e).two (h.top.map e).layer (Class.sup _ (Surf.subsheaf_const h.const) (subsheaf_map e y))
    (le_sup_of_le_right ((Fun.map e.emb).mono lo)) le_top
  have sub := height_submodular (Surf.subsheaf_const h.const) (subsheaf_map e y)
  have out : exc (N ⊔ Fun.map e.emb Y) (Fun.map e.emb B) ≤ exc Y B + exc N (Fun.map e.emb B) := by
    grw [Hulls.excess_sup_eq_add₅, (Fun.map e.emb).excess_hom_eq, excess_mono₃ (le_refl N) le_sup_left]
  rw [height_map e h.layer.1, (Fun.map e.emb).rk_eq] at two
  rw [height_map e y, height_const h.const] at sub
  linear_combination two + sub + low + C * out + μ * exc_nonneg (N ⊔ Fun.map e.emb Y) (Fun.map e.emb B) -
    μ * (exc.eq_1 N (Fun.map e.emb Y) - (Fun.map e.emb).rk_eq Y)

theorem Core.exists_wall (h : Core e N Z A B μ C η) (pos : 0 < (wild e N Z).rank) (m0 : 0 ≤ μ) (c0 : 0 ≤ C) (a0 : 0 < a) (e0 : 0 < η) (e1 : η ≤ 1 / 4)
    (big : (a + a + C / 2) ^ 2 < L) (l : 0 ≤ Λ) (w0 : 0 < w) (lt : w + 2 * Λ * η + 2 * L * η < F.S.V.hull (wild e N Z) (fun _ => a) Λ) :
    ∃ X Y : Sys _, F.S.Fixed X ∧ Y.IsSub F.S.V.const X ∧ Surf.dot (1, 0) (F.S.cls X) ≤ μ + 5 * a + 4 * (C + 5 * a) * η ∧ w * X.rank ≤ wide F.S Y a Λ ∧
      (∀ {M : Sys _} {Λ}, M.Over F.S.V.const F.S.V.field → 0 ≤ Λ →
        F.S.V.hull (wild e N Z * M) (fun _ => a) Λ ≤ F.S.V.hull (X * M) (fun _ => a) Λ + 2 * Λ * η) ∧
      (0 < Y.rank → ∀ ν ≥ μ + 6 * a, ∃ W, Wall e ν W ∧ F.S.cls W = F.S.cls Y) := by
  let j := Fun.map e.emb
  rw [Sys.rank_sys] at pos
  have x : (wild e N Z).Over F.S.V.const F.S.V.field := Sys.over_sys.2 ⟨h.const, field_map e h.field, pos⟩
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt (mul_pos a0 e0) (C + 6 * a)
  obtain ⟨N', Z', A, B, R, T, h, t, eq, r, out, many⟩ := h.exists_pad pos c0 a0 big l (by positivity) lt p
  generalize wild e N Z = X₀ at x eq
  replace pos : 0 < exc N' (j Z') := by simpa [← eq] using (t.mul x).pos
  obtain ⟨Y, Y', y, lo, hi, thin, low, g, same⟩ := h.layer.exists_raise h.top (by positivity) (by positivity) a0.le r
  have c1 : 0 ≤ C + 5 * a := by positivity
  replace thin : exc Y A ≤ η * exc N' (j Z') := le_of_mul_le_mul_left (by
    linear_combination thin + (C + 5 * a) * out + exc N' (j Z') * (small + a * p)) a0
  replace hi : exc Y B ≤ η * exc N' (j Z') := le_of_mul_le_mul_left (by
    linear_combination a * (hi + out) + exc N' (j Z') * (small + (C + 5 * a) * p)) a0
  have le := j.mono (h.le.trans lo)
  have above := excess_mono₃ (le_refl N') le
  have below : (1 - 2 * η) * exc N' (j Z') ≤ exc N' (j Y) := by linarith [h.share, exc_nonneg N' (j B), excess_triangle₄ N' (j Y) (j A), j.excess_hom_eq Y A]
  have half : exc N' (j Z') ≤ 2 * exc N' (j Y) := by linear_combination 2 * below + (4 * exc N' (j Z')) * e1
  have lost : exc (N' ⊓ j Y) (j Z') ≤ 2 * η * exc N' (j Z') := by have := Hulls.excess_inf_eq_add₂ N' (j Y) (j Z'); rw [inf_of_le_right le] at this; linarith
  have y0 : 0 < exc N' (j Y) := by linarith
  have nr := F.S.V.const.inf h.const (const_map e r)
  refine ⟨wild e N' Y, wild e (N' ⊓ j R) Y, Surf.fixed_sys.2 ⟨h.const, field_map e y.1, y0, Class.inf _ (Surf.subsheaf_const h.const) (subsheaf_map e y)⟩,
    Sys.isSub_sys nr inf_le_left _, ?_, ?_, fun {M Λ} m l => ?_, fun p ν u => ?_⟩
  · have deg := h.height_le (by positivity) c1 y lo low
    have b : exc N' (j B) ≤ η * exc N' (j Z') := by linarith [h.share, excess_mono₃ (le_refl N') (j.mono h.le)]
    rw [height, Surf.Chern.kernel h.const (field_map e y.1), Surf.dot_smul_right] at deg
    exact le_of_mul_le_mul_left (by linear_combination deg + (C + 5 * a) * (b + hi + (2 * η) * half)) y0
  · rw [Sys.rank_sys]
    refine wide_move nr (field_map e h.field) (field_map e y.1) a0 l (by positivity) (le_trans ?_ many)
    linear_combination w * above + Λ * (excess_mono₃ (inf_le_inf_right _ (inf_le_left (b := j R))) le_rfl).trans lost
  · have k := wide_le_add h.const (field_map e h.field) (field_map e y.1) pos y0 m a0 l
    have z := (hull_mem ((Sys.over_sys.2 ⟨h.const, field_map e y.1, y0⟩).mul m) (fun _ => a0) l).1
    have m0 := m.pos
    refine (hull_le_hull_mul (x.mul m) t a0 l).trans ?_
    rw [mul_comm, ← mul_assoc, ← eq]
    simp only [wide, Sys.rank_mul, Sys.rank_sys] at k
    exact le_of_mul_le_mul_left (by linear_combination k + M.rank * (Λ * lost + mul_le_mul_of_nonneg_right above z)) (mul_pos pos m0)
  have same : N' ⊓ j R ⊓ j Y' = N' ⊓ j R ⊓ j Y := by rw [inf_assoc, inf_assoc, ← Hom.map_inf, same, Hom.map_inf]
  exact ⟨_, ⟨_, Y', nr, g.1, (g.mono (by linarith)).2, by rwa [excess_eq_rank_sub_rank_inf₂, same, ← excess_eq_rank_sub_rank_inf₂, ← Sys.rank_sys], rfl⟩,
    Surf.cls_congr nr (field_map e g.1.1) (field_map e y.1) same⟩

end SteinbergRankThree.Descent.Graded
