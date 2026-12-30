import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Filtration

namespace FormsAsCovers.Summit.Closed
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Lin.Sub
open Prime.Yoneda (words)

variable {L : Lin} [Tensor L] [Complete L] [Products L] {R G : Set (Op L)} {a : Op L} {ε : ℝ}

theorem IsFrac.exists_numerator (m : IsFrac R ε a) (X : L.Sub Unit) :
    ∃ b ∈ R, ∀ Y, dist (img a X) (img b Y) ≤ 3 * ε + dist X Y ∧ dist (pre a X) (pre b Y) ≤ 3 * ε + dist X Y := by
  obtain ⟨S, c, oa, oi, op⟩ := Site.exists_large ((eventually_on a.graph).and ((eventually_on (img a X)).and (eventually_on (pre a X))))
  obtain ⟨σ, l, big, -, b, m, near⟩ := m S c
  have small Z : rk (Z ⊓ σ.ker) ≤ ε := (rk_mono inf_le_right).trans (by rw [Op.rk_ker]; linarith)
  have u : dist (img a X) (img (a * σ) X) ≤ ε := by
    rw [(Apart.commute ⟨S, Op.lies_iff.2 oa, l⟩).eq, img_mul, dist_comm, dist_eq_two_mul_excess, excess_eq_zero₂.2 (keeps_of_lies oi l), rk_img (a := σ), excess_eq_rank_sub_rank_inf₂]
    linarith [small (img a X)]
  have v : dist (pre a X) (pre (a * σ) X) ≤ ε := by
    rw [show pre (a * σ) X = pre σ (pre a X) by ext; simp, dist_eq_two_mul_excess, excess_eq_zero₂.2 (img_le_iff.1 (keeps_of_lies op l))]
    have := rk_mono (img_le_iff.2 (le_refl (pre σ (pre a X))))
    rw [rk_img, excess_eq_rank_sub_rank_inf₂] at this
    linarith [small (pre σ (pre a X))]
  refine ⟨b, m, fun Y => ⟨?_, ?_⟩⟩
  · grw [dist_triangle _ (img (a * σ) X), u, img, img, dist_map_le, dist_inf_inf, dist_comap_le, Op.dist_graph]; linarith
  · grw [dist_triangle _ (pre (a * σ) X), v, pre, pre, dist_map_le, dist_inf_inf, dist_comap_le, Op.dist_graph]; linarith

theorem built_of_isFrac (h : ∀ a ∈ G, IsFrac R ε a) (p : 0 ≤ ε) {c X} : Built G c X → ∃ Y, Built R c Y ∧ dist X Y ≤ 5 * ε * (3 ^ c - 1) := by
  rintro ⟨a, m, rfl⟩
  choose b mem l using fun w i => (h _ (m w i)).exists_numerator
  clear m
  induction c generalizing a b with
  | zero => exact ⟨_, ⟨(b · · ⊤), (mem · · _), rfl⟩, by simp [formula]⟩
  | succ c ih =>
  choose Y built near using fun i => ih (fun w => a (i :: w)) _ (fun _ => mem _) fun _ => l _
  choose y k e using built
  let X (i) := formula c fun w => a (i :: w)
  refine ⟨_, ⟨List.rec (fun i => b [] i (![X 0, X 1 ⊓ pre (a [] 2) (X 2), X 2] i)) fun i w _ => y i w, List.rec (fun _ => mem ..) fun _ _ _ => k _ _, rfl⟩, ?_⟩
  simp only [formula, e, Matrix.cons_val, X]
  grw [dist_sup_sup, (l _ _ _ _).1, (l _ _ _ _).1, dist_inf_inf, (l _ _ _ _).2, near, near, near, pow_succ]; linarith

theorem isFrac_words {R : ℕ → AddSubgroup (Op L)} (mono : Monotone R) (mul : ∀ {D a b}, a ∈ R D → b ∈ R D → a * b ∈ R (2 * D)) (p : 0 ≤ ε) {D} (h : ∀ a ∈ G, IsFrac (R D) ε a) (m) :
    ∀ a ∈ words G m, IsFrac (R (2 ^ m * D)) (4 ^ m * ε) a := by
  induction m with
  | zero => simpa [words]
  | succ m ih =>
  rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
  replace p : 0 ≤ 4 ^ m * ε := by positivity
  generalize 2 ^ m * D = D, 4 ^ m * ε = ε at ih p
  have prod {a b} : Beside (R D) ε a → Beside (R D) ε b → Beside (L := L) (R (2 * D)) (2 * ε) (a * b) := fun ⟨x, m, p⟩ ⟨y, n, q⟩ =>
    ⟨_, mul m n, by grw [norm_sub_le_norm_sub_add_norm_sub _ (x * b), ← sub_mul, ← mul_sub, rank_mul_le_left (a - x), rank_mul_le_right, p, q, two_mul]⟩
  have two {a b} (i : a ∈ words G m) (j : b ∈ words G m) (U) (c : Set.Countable U) : ∃ σ : Op L, Lies Uᶜ σ ∧ 1 - 4 * ε ≤ ‖σ‖ ∧ Beside (R (2 * D)) (4 * ε) σ ∧
      Beside (R (2 * D)) (4 * ε) ((a - b) * σ) ∧ Beside (R (2 * D)) (4 * ε) (a * b * σ) := by
    obtain ⟨S, few, o⟩ := exists_lies b
    obtain ⟨σ, off, big, x, y⟩ := ih a i _ (c.union few)
    obtain ⟨T, few, on⟩ := exists_lies σ
    obtain ⟨τ, far, large, u, v⟩ := ih b j _ (c.union few)
    have ap : σ ⫫ τ := ⟨T, on, far.mono (by simp)⟩
    obtain ⟨⟨s, ms, ls⟩, t, mt, lt⟩ := And.intro (prod y u) (prod v x)
    refine ⟨σ * τ, (lying _ _).mul_mem (off.mono (by simp)) (far.mono (by simp)), by rw [ap.rank_mul]; nlinarith [Laurent.rank_le_one σ, Laurent.rank_le_one τ],
      (prod x u).mono (by linarith), ⟨_, sub_mem ms mt, ?_⟩, ?_⟩
    · rw [sub_mul, sub_sub_sub_comm, ← mul_assoc, ap.commute.eq, ← mul_assoc]; linarith [norm_sub_le (a * σ * τ - s) (b * τ * σ - t)]
    rw [mul_assoc, (Apart.commute ⟨S, o, off.mono (by simp)⟩).left_comm, ← mul_assoc]; exact (prod y v).mono (by linarith)
  rintro _ ((k | ⟨a, i, b, j, rfl⟩) | ⟨a, i, b, j, rfl⟩) U c
  · have up {a} : Beside (R D) ε a → Beside (L := L) (R (2 * D)) (4 * ε) a := .imp fun _ h => ⟨mono (by omega) h.1, by linarith [h.2]⟩
    exact (ih _ k U c).imp fun _ ⟨a, b, c, d⟩ => ⟨a, by linarith, up c, up d⟩
  all_goals exact (two i j U c).imp (by tauto)

end FormsAsCovers.Summit.Closed
