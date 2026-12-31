import Gln.GaussianModel.FormsAsCovers.RankModules.Defs

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Finset

variable {L : Lin} [Tensor L] [Complete L] [Products L] {ι : Type} [Fintype ι] {A A' : Set (Op L)} {Q Q' : L.Sub Unit}
  {X X' : ℕ → L.Sub Unit} {n : ℕ} {ρ η d : ℝ}

theorem norm_one_sub_mul {p : Op L} (i : p * p = p) (a : Op L) : ‖(1 - p) * a‖ = exc a.range p.range := by
  rw [← Op.rk_range, ← img_range, rk_img, ← Op.range_one_sub (IsIdempotentElem.one_sub i), sub_sub_cancel]

theorem exists_idem_near {p : Op L} (i : p * p = p) (Y : L.Sub Unit) : ∃ q : Op L, q * q = q ∧ q.range = Y ∧ ‖q - p‖ ≤ dist p.range Y := by
  obtain ⟨f, k, rfl⟩ := exists_idem Y
  have a : (f + f * p * (1 - f)) * f = f := by simp [add_mul, mul_assoc, sub_mul, k]
  have b : f * (f + f * p * (1 - f)) = f + f * p * (1 - f) := by simp [mul_add, ← mul_assoc, k]
  refine ⟨f + f * p * (1 - f), by nth_rw 2 [← b]; rw [← mul_assoc, a, b],
    le_antisymm ((congrArg _ b).ge.trans Op.range_mul_le) ((congrArg _ a).ge.trans Op.range_mul_le), ?_⟩
  have e : f + f * p * (1 - f) - p = f * ((1 - p) * f) - (1 - f) * p := by noncomm_ring [k]
  rw [e, dist_eq_excess_add_excess, ← norm_one_sub_mul i, ← norm_one_sub_mul k]
  linarith [norm_sub_le (f * ((1 - p) * f)) ((1 - f) * p), rank_mul_le_right f ((1 - p) * f)]

omit [Tensor L] [Complete L] [Products L] in
theorem exists_grading_of {q : ℕ → Op L} (qi : ∀ l, q l * q l = q l) (qr : ∀ l, (q l).range = X l) (mono : Monotone X) (zero : X 0 = ⊥)
    (last : ∀ l, n ≤ l → X l = X n) : ∃ G : Grading ∅ (X n), G.n = n ∧ G.step = X ∧ ∀ l, G.e l = (1 - G.part l) * q (l + 1) := by
  let p (l : ℕ) : Op L := l.rec 0 fun l p => p + (1 - p) * q (l + 1)
  let e (l : ℕ) := (1 - p l) * q (l + 1)
  have s l : p (l + 1) = p l + (1 - p l) * q (l + 1) := rfl
  have sum l : ∑ i ∈ range l, e i = p l := by
    induction l with
    | zero => rfl
    | succ l h => rw [sum_range_succ, h]
  have qq {l m} (h : l ≤ m) : q m * q l = q l := (range_le_idem (qi m)).1 (by simpa only [qr] using mono h)
  have pq l : p l * q l = q l ∧ q l * p l = p l := by
    induction l with
    | zero => exact ⟨(range_le_idem (mul_zero 0)).1 (by simp [qr, zero]), mul_zero _⟩
    | succ l h =>
      have : q (l + 1) * p l = p l := by rw [← h.2, ← mul_assoc, qq l.le_succ]
      rw [s]; exact ⟨by simp [add_mul, sub_mul, mul_assoc, qi], by simp [mul_add, sub_mul, mul_sub, ← mul_assoc, qi, this]⟩
  have r l : (p l).range = X l := qr l ▸ le_antisymm ((pq l).2 ▸ Op.range_mul_le) ((pq l).1 ▸ Op.range_mul_le)
  have idem l : p l * p l = p l := by nth_rw 2 [← (pq l).2]; rw [← mul_assoc, (pq l).1, (pq l).2]
  have pp {l m} (h : l ≤ m) : p m * p l = p l := (range_le_idem (idem m)).1 (by simpa only [r] using mono h)
  have pp' {l m} (h : l ≤ m) : p l * p m = p l := by
    induction m, h using Nat.le_induction with
    | base => exact idem l
    | succ m _ h => rw [s]; simp [mul_add, ← mul_assoc, mul_sub, h]
  have d l : e l = p (l + 1) - p l := by rw [s, add_sub_cancel_left]
  refine ⟨⟨n, e, ⟨fun l => ?_, fun l m ne => ?_⟩, fun {l} h => ?_, by rw [sum, r], by simp⟩, rfl,
    funext fun l => by simp only [Grading.step, sum, r], fun l => by simp only [Grading.part, sum]; rfl⟩
  · simp only [IsIdempotentElem, d, mul_sub, sub_mul, idem, pp l.le_succ, pp' l.le_succ, sub_self, sub_zero]
  · obtain h | h := ne.lt_or_gt
    · simp (disch := omega) only [d, mul_sub, sub_mul, pp', sub_self]
    · simp (disch := omega) only [d, mul_sub, sub_mul, pp, sub_self]
  · simp only [e, sub_mul, one_mul, (range_le_idem (a := q (l + 1)) (idem l)).1 (by rw [qr, r, last l h, last (l + 1) (by omega)]), sub_self]

theorem exists_grading_near (G : Grading A Q) (le : G.n ≤ n) (mono : Monotone X) (zero : X 0 = ⊥) (last : ∀ l, n ≤ l → X l = X n)
    (near : ∀ l, dist (G.step l) (X l) ≤ ρ) : ∃ H : Grading ∅ (X n), H.n = n ∧ H.step = X ∧ ∀ a, ‖H.gr a - G.gr a‖ ≤ 4 * n ^ 2 * ρ := by
  choose q qi qr qn using fun l => exists_idem_near (G.part_idem (l := l)) (X l)
  obtain ⟨H, e, s, r⟩ := exists_grading_of qi qr mono zero last
  have pos : 0 ≤ ρ := dist_nonneg.trans (near 0)
  have part l : ‖H.part l - G.part l‖ ≤ l * ρ := by
    induction l with
    | zero => simp [Grading.part]
    | succ l h =>
      have g : G.part l * G.part (l + 1) = G.part l := by simp [G.part_succ, mul_add, G.part_mul_e]
      have : H.part (l + 1) - G.part (l + 1) = (1 - G.part l) * (1 - G.part (l + 1)) - (1 - H.part l) * (1 - q (l + 1)) := by
        rw [H.part_succ, r]; noncomm_ring [g]
      grw [this, rank_mul_sub_le, sub_sub_sub_cancel_left, sub_sub_sub_cancel_left, h, qn, G.range_part, near]
      simp [add_mul]
  have one l (h : l < n) : ‖H.e l - G.e l‖ ≤ 2 * n * ρ := by
    have : H.e l - G.e l = (H.part (l + 1) - G.part (l + 1)) - (H.part l - G.part l) := by simp only [Grading.part_succ]; abel
    grw [this, norm_sub_le, part, part, show l + 1 ≤ n from h, h.le]
    linarith
  refine ⟨H, e, s, fun a => ?_⟩
  rw [Grading.gr, Grading.gr, e, sum_subset (range_mono le) fun i _ h => by simp [G.zero (not_lt.1 (mem_range.not.1 h))], ← sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun _ => 4 * n * ρ) fun l m => ?_).trans (le_of_eq (by simp; ring))
  grw [rank_mul_sub_le, rank_mul_sub_le, one l (mem_range.1 m), sub_self, norm_zero]
  linarith

theorem nearIso_of_near {p p' q q' : Op L} {x x' y y' : ι → Op L} (h : NearIso η p p' x x') (i : q * q = q) (i' : q' * q' = q')
    (a : ‖q - p‖ ≤ d) (a' : ‖q' - p'‖ ≤ d) (b : ∀ i, ‖y i - x i‖ ≤ d) (b' : ∀ i, ‖y' i - x' i‖ ≤ d) :
    NearIso (η + 6 * (1 + Fintype.card ι) * d) q q' y y' := by
  obtain ⟨θ, e, l⟩ := h
  refine ⟨q' * θ * q, by rw [← mul_assoc, ← mul_assoc, i', mul_assoc, i], ?_⟩
  have t : ‖q' * θ * q - θ‖ ≤ 2 * d := by
    nth_rw 2 [← e]; grw [rank_mul_sub_le, rank_mul_sub_le, sub_self, norm_zero]; linarith
  generalize q' * θ * q = φ at t
  have c i : ‖φ * y i - y' i * φ‖ ≤ ‖θ * x i - x' i * θ‖ + 6 * d := by
    have : φ * y i - y' i * φ = θ * x i - x' i * θ + ((φ * y i - θ * x i) - (y' i * φ - x' i * θ)) := by abel
    grw [this, norm_add_le, norm_sub_le (_ - _), rank_mul_sub_le φ, rank_mul_sub_le (y' i), b, b']; linarith
  grw [sum_le_sum fun i _ => c i, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  linarith [norm_sub_norm_le q p, norm_sub_norm_le q' p', norm_sub_norm_le θ φ, norm_sub_rev θ φ]

theorem SameGraded.mono {a : ι → Op L} {η'} (h : SameGraded a η n X X') (l : η ≤ η') : SameGraded a η' n X X' :=
  let ⟨G, G', a, b, c, d, θ, e, h⟩ := h; ⟨G, G', a, b, c, d, θ, e, h.trans l⟩

theorem sameGraded_of_near {a : ι → Op L} {G : Grading A Q} {G' : Grading A' Q'} (le : G.n ≤ n) (le' : G'.n ≤ n)
    (h : NearIso η G.total G'.total (fun i => G.gr (a i)) fun i => G'.gr (a i)) (mono : Monotone X) (mono' : Monotone X') (zero : X 0 = ⊥)
    (zero' : X' 0 = ⊥) (last : ∀ l, n ≤ l → X l = X n) (last' : ∀ l, n ≤ l → X' l = X' n) (near : ∀ l, dist (G.step l) (X l) ≤ ρ)
    (near' : ∀ l, dist (G'.step l) (X' l) ≤ ρ) : SameGraded a (η + 6 * (1 + Fintype.card ι) * (4 * n ^ 2 * ρ)) n X X' := by
  obtain ⟨H, e, s, b⟩ := exists_grading_near G le mono zero last near
  obtain ⟨H', e', s', b'⟩ := exists_grading_near G' le' mono' zero' last' near'
  exact ⟨H, H', e, e', s, s', nearIso_of_near h H.total_idem H'.total_idem (by simpa using b 1) (by simpa using b' 1) (fun _ => b _) fun _ => b' _⟩

end FormsAsCovers.Labels
