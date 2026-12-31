import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Defs
import Gln.GaussianModel.FormsAsCovers.HallTheorem.RankRings
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Hull

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Matrix Finset Filter Topology
open FormsAsCovers.Hall (IsUnits entry entry_apply)

variable {S K R ι κ : Type} [Ring S] [OpField K] [OpField R] [Fintype ι] [Fintype κ] {v : S →+* K} {r : S →+* R} {x x' z : K} {y y' : R}

theorem rk_fold [DecidableEq ι] {E : ι → ι → R} (h : IsUnits E) (A : Matrix ι ι R) (c : ∀ a b i j, Commute (E a b) (A i j)) :
    Mx.rk A = Fintype.card ι * ‖∑ i, ∑ j, E i j * A i j‖ := by
  let S : Matrix ι ι R := .of fun i j => E j i
  have inv : S * S = 1 := by ext i k; simp [S, Matrix.mul_apply, h.mul, h.sum, Matrix.one_apply]
  have e : S * A * S = diagonal fun _ => ∑ i, ∑ j, E i j * A i j := by
    ext i l
    simp only [S, Matrix.mul_apply, of_apply, Finset.sum_mul, (c _ _ _ _).symm.right_comm, h.mul, diagonal_apply]
    split <;> simp [sum_comm (f := fun a b => E a b * A a b)]
  have le (A) : Mx.rk (S * A * S) ≤ Mx.rk A := (Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..)
  have := (le A).antisymm (by simpa [← Matrix.mul_assoc, inv, Matrix.mul_assoc A] using le (S * A * S))
  simpa [e, Mx.rk_diagonal] using this.symm

theorem norm_frobenius (a b c : R) : ‖a * b‖ + ‖b * c‖ ≤ ‖b‖ + ‖a * b * c‖ := by
  simpa [Mx.rk_diagonal] using Model.rk_frobenius (diagonal fun _ : Unit => a) (diagonal fun _ => b) (diagonal fun _ => c)

theorem exists_equation (b : R) : ∃ w : R, ∀ a, b ∣ a ↔ w * a = 0 := by
  obtain ⟨w, e⟩ := OpField.regular b
  exact ⟨1 - b * w, fun a => ⟨by rintro ⟨z, rfl⟩; simp [sub_mul, ← mul_assoc, e], fun h => ⟨w * a, by simpa [sub_mul, sub_eq_zero, mul_assoc] using h⟩⟩⟩

theorem dvd_of_norm_le {a b : R} (h : a ∣ b) (l : ‖a‖ ≤ ‖b‖) : b ∣ a := by
  obtain ⟨⟨w, e⟩, z, rfl⟩ := And.intro (exists_equation b) h
  have := norm_frobenius w a z
  rw [mul_assoc, (e _).1 dvd_rfl, norm_zero] at this
  exact (e _).2 (norm_le_zero_iff.1 (by linarith))

namespace Follows

theorem base (a) : Follows r (r a) := ⟨{a}, by simp, by simp⟩

theorem of {w : R} (k : ∀ e, e ∣ y * e → e ∣ y' * e → e ∣ w * e) : Follows r y → Follows r y' → Follows r w
  | ⟨_, a, p⟩, ⟨_, b, q⟩ => ⟨_, a.union b, fun e h => k e (p e fun _ m => h _ (.inl m)) (q e fun _ m => h _ (.inr m))⟩

theorem sub : Follows r y → Follows r y' → Follows r (y - y') := of fun _ a b => sub_mul y .. ▸ a.sub b

theorem mul : Follows r y → Follows r y' → Follows r (y * y') := of fun _ a b => mul_assoc y .. ▸ a.trans (mul_dvd_mul_left y b)

theorem inv {u : Rˣ} (h : Follows r u.1) : Follows r u⁻¹.1 := h.of (fun e a _ =>
  dvd_of_norm_le (by simpa using mul_dvd_mul_left u⁻¹.1 a) (rank_mul_le_right ..)) h

theorem limit {f : ℕ → R} (h : ∀ n, Follows r (f n)) (t : Tendsto f atTop (𝓝 y)) : Follows r y := by
  choose s c h using h
  refine ⟨_, Set.countable_iUnion c, fun e k => ?_⟩
  obtain ⟨w, q⟩ := exists_equation e
  exact (q _).2 (tendsto_nhds_unique ((t.mul_const e).const_mul w) (tendsto_const_nhds.congr fun n => ((q _).1 (h n e fun _ m => k _ (Set.mem_iUnion.2 ⟨n, m⟩))).symm))

end Follows

theorem Takes.eq (h : Takes v r x y) {p q} (e : x * v q = v p) : y * r q = r p := by simpa [e, sub_eq_zero] using h.near p q

theorem Takes.unique (h : Takes v r x y) (k : ∀ {p q}, x * v q = v p → y' * r q = r p) : y' = y := by
  obtain ⟨n, p, q, t, e, s⟩ := h.full
  rw [← mul_one y, ← mul_one y', ← s]; simp only [Finset.mul_sum, ← mul_assoc, h.eq (e _), k (e _)]

variable (v r) in
structure Specialises : Prop where
  le (a) : ‖r a‖ ≤ ‖v a‖
  units {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (M : ι → ι → K) : ∃ E : ι → ι → S, IsUnits E ∧ ∀ a b i j, Commute (v (E a b)) (M i j)
  split (x : K) : ∃ e, x * v e = 0 ∧ ‖1 - v e‖ ≤ ‖x‖

namespace Specialises
variable (h : Specialises v r)
include h

theorem rk_le [Nonempty ι] [Nonempty κ] (M : Matrix ι κ S) : Mx.rk (M.map r) ≤ Mx.rk (M.map v) := by
  classical
  inhabit ι; inhabit κ
  let N : Matrix (ι × κ) (ι × κ) S := M.submatrix Prod.fst Prod.snd
  obtain ⟨E, u, c⟩ := h.units (N.map v)
  refine (Mx.rk_submatrix_le (N.map r) (·, default) (default, ·)).trans (le_trans (b := Mx.rk (N.map v)) ?_ (Mx.rk_submatrix_le (M.map v) ..))
  rw [rk_fold (u.map v) _ c, rk_fold (u.map r) _ fun a b i j => by
    simpa [commute_iff_eq, sub_eq_zero, show v (E a b) * v (N i j) = _ from c a b i j] using h.le (E a b * N i j - N i j * E a b)]
  gcongr; simpa using h.le (∑ i, ∑ j, E i j * N i j)

theorem exists_split [DecidableEq ι] [Nonempty ι] (M : Matrix ι ι K) : ∃ N : Matrix ι ι S, M * N.map v = 0 ∧ Fintype.card ι ≤ Mx.rk M + Mx.rk (N.map r) := by
  obtain ⟨E, u, c⟩ := h.units M
  obtain ⟨e, z, l⟩ := h.split (∑ i, ∑ j, v (E i j) * M i j)
  refine ⟨.of fun i j => entry E i j e, ?_, ?_⟩
  · ext i k
    have := congrArg (entry (fun i j => v (E i j)) i k) z
    simp only [Finset.sum_mul, map_sum, (u.map v).entry_mul' fun a b => c a b _ _] at this
    simpa [mul_apply, entry_apply] using this
  have : ∑ i, ∑ j, E i j * entry E i j e = e := by simp [u.mul_entry, ← Finset.mul_sum, ← Finset.sum_mul, u.sum]
  rw [rk_fold (u.map v) _ c, rk_fold (u.map r) ((Matrix.of fun i j => entry E i j e).map r) fun a b i j => (u.commute a b i j e).map r, ← mul_add]
  simp only [map_apply, of_apply, ← map_mul, ← map_sum, this]
  have k := h.le (1 - e); have t := norm_le_norm_sub_add 1 (r e)
  simp only [map_sub, map_one, norm_one] at k t
  exact le_mul_of_one_le_right (by simp) (by linarith)

theorem of_full {n} {p q : Fin n → S} {t : Fin n → R} (e : ∀ j, x * v (q j) = v (p j)) (f : ∀ j, y * r (q j) = r (p j)) (s : ∑ j, r (q j) * t j = 1) : Takes v r x y := by
  refine ⟨fun p' q' => ?_, n, p, q, t, e, s⟩
  let M : Matrix (Fin 2) (Option (Fin n)) S := .of ![(·.elim q' q), (·.elim p' p)]
  have a : M.map v = !![1, 0; x, -1] * diagonal ![1, x * v q' - v p'] * Matrix.of ![fun j : Option (Fin n) => v (j.elim q' q), (·.elim 1 0)] := by
    ext i (_ | j) <;> fin_cases i <;> simp [M, mul_apply, e, -cons_mul]
  have b : diagonal ![1, y * r q' - r p'] = !![1, 0; y, -1] * (M.map r * Matrix.of fun j : Option (Fin n) => j.elim ![0, 1] fun j => ![t j, -(t j * r q')]) := by
    have u : ∑ j, r (p j) * t j = y := by simp [← f, mul_assoc, ← Finset.mul_sum, s]
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, mul_apply, -cons_mul, s, u, ← mul_assoc, ← Finset.sum_mul, sub_eq_add_neg]
  have := ((Mx.rk_mul_le_right ..).trans (Mx.rk_mul_le_left ..) |> (congrArg Mx.rk b).trans_le).trans <| (h.rk_le M).trans <|
    (congrArg Mx.rk a).trans_le ((Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..))
  simpa [Mx.rk_diagonal] using this

theorem base (a) : Takes v r (v a) (r a) := h.of_full (n := 1) (p := fun _ => a) (q := 1) (t := 1) (by simp) (by simp) (by simp)

theorem joint (k : ∀ {p p' q}, x * v q = v p → x' * v q = v p' → y * r q = r p ∧ y' * r q = r p') :
    ∃ (p p' q : Fin 3 → S) (t : Fin 3 → R), (∀ j, x * v (q j) = v (p j)) ∧ (∀ j, x' * v (q j) = v (p' j)) ∧ ∑ j, r (q j) * t j = 1 := by
  obtain ⟨N, z, l⟩ := h.exists_split (diagonal ![0, 1, 1] * !![0, 0, 0; x, -1, 0; x', 0, -1])
  have a j : x * v (N 0 j) = v (N 1 j) := by simpa [mul_apply, Fin.sum_univ_three, add_neg_eq_zero] using congrFun₂ z 1 j
  have b j : x' * v (N 0 j) = v (N 2 j) := by simpa [mul_apply, Fin.sum_univ_three, add_neg_eq_zero] using congrFun₂ z 2 j
  let Q : Matrix Unit (Fin 3) R := .of fun _ j => r (N 0 j)
  grw [Mx.rk_mul_le_left, Mx.rk_diagonal, show N.map r = Matrix.of (fun i (_ : Unit) => ![1, y, y'] i) * Q by
    ext i j; fin_cases i <;> simp [Q, mul_apply, k (a j) (b j)], Mx.rk_mul_le_right] at l
  have : 1 ≤ Mx.rk Q := by simp [Fin.sum_univ_three] at l; linarith
  obtain ⟨t, e⟩ : (1 : Unit → R) ∈ Mx.img Q := saturated_iff_fg.2 (Mx.fg_img Q) (show Rk ⊤ (Mx.img Q) = 0 by simpa [Mx.Rk_top_img]) trivial
  exact ⟨_, _, _, t, a, b, congrFun e ()⟩

theorem sub (a : Takes v r x y) (b : Takes v r x' y') : Takes v r (x - x') (y - y') := by
  obtain ⟨p, p', q, t, e, f, s⟩ := h.joint fun e f => ⟨a.eq e, b.eq f⟩
  exact h.of_full (p := p - p') (by simp [sub_mul, e, f]) (by simp [sub_mul, a.eq (e _), b.eq (f _)]) s

theorem mul (b : Takes v r x' y') (a : Takes v r x y) : Takes v r (x' * x) (y' * y) := by
  have k {p p' q} (e : x * v q = v p) (f : x' * x * v q = v p') : y' * y * r q = r p' := by rw [mul_assoc, e] at f; rw [mul_assoc, a.eq e, b.eq f]
  obtain ⟨p, p', q, t, e, f, s⟩ := h.joint fun e f => ⟨a.eq e, k e f⟩
  exact h.of_full f (fun j => k (e j) (f j)) s

theorem div {u : Rˣ} (a : Takes v r x u) (b : Takes v r (z * x) y) : Takes v r z (y * u⁻¹.1) := by
  obtain ⟨p, p', q, t, e, f, s⟩ := h.joint fun e f => ⟨a.eq e, b.eq f⟩
  refine h.of_full (p := p') (q := p) (t := (t · * u⁻¹.1)) (by simp [← e, ← f, mul_assoc]) (fun j => by simp [← a.eq (e j), ← b.eq (f j), mul_assoc]) ?_
  simp only [← mul_assoc, ← Finset.sum_mul, fun j => (a.eq (e j)).symm]; simp [mul_assoc, ← Finset.mul_sum, s]

theorem limit {f : ℕ → K} {g : ℕ → R} (k : ∀ n, Takes v r (f n) (g n)) (t : Tendsto f atTop (𝓝 x)) : ∃ y, Takes v r x y ∧ Tendsto g atTop (𝓝 y) := by
  obtain ⟨y, l⟩ := cauchySeq_tendsto_of_complete (u := g) <| Metric.cauchySeq_iff.2 fun ε p => (Metric.cauchySeq_iff.1 t.cauchySeq ε p).imp fun N c m a n b =>
    lt_of_le_of_lt (by simpa [dist_eq_norm] using (h.sub (k m) (k n)).near 0 1) (c m a n b)
  have good {p q} (e : x * v q = v p) : y * r q = r p := by
    simpa [e, sub_eq_zero] using le_of_tendsto_of_tendsto' ((l.mul_const (r q)).sub_const (r p)).norm ((t.mul_const (v q)).sub_const (v p)).norm fun n => (k n).near p q
  obtain ⟨p, _, q, t, e, -, s⟩ := h.joint fun e f => ⟨good e, good f⟩
  exact ⟨y, h.of_full e (good <| e ·) s, l⟩

end Specialises

end FormsAsCovers.Summit.Prime
