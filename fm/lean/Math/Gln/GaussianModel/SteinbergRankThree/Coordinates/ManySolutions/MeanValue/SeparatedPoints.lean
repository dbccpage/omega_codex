import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.MeanValue.HermiteBound
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.GridBounds
import Mathlib.Topology.Algebra.Polynomial

namespace SteinbergRankThree.Coordinates.Many.Mean
open Polynomial Finset Filter Topology Half

variable [Datum] {D : ℕ} {Q : Cl[X]} {ρ : ℝ}

structure IsLemniscate (D : ℕ) (Q : Cl[X]) : Prop where
  degree : Q.natDegree < D
  zero : Q.eval 0 ≠ 0
  le {t : Cl} : ‖t‖ ^ D = ‖Q.eval t‖ → ‖t‖ ≤ 2

structure Points (D : ℕ) (Q : Cl[X]) (ρ A : ℝ) (t : ℕ → Fin D → Cl) : Prop extends IsLemniscate D Q where
  pos : 0 < ρ
  le_one : ρ ≤ 1
  one_le : 1 ≤ A
  flat_zero : Flat 0 ρ Q
  flat (i j) : Flat (t i j) ρ Q
  far (i j) : Flat (t i j) ρ X
  norm_eq (i j) : ‖t i j‖ ^ D = ‖Q.eval (t i j)‖
  fibre (i) : ∃ u : Cl, ‖u‖ = 1 ∧ ∀ a, a ^ D = u * Q.eval a → ∃ j, t i j = a
  hermite {n k : ℕ} {c : ℝ} {f : Cl[X]} : 0 ≤ c → f.natDegree < n * (k * D) →
    (∀ (i : Fin k) j, Jet (t i j) ρ n (c * ‖Q.eval (t i j)‖ ^ (k * n)) f) → ∀ n', Jet 0 ρ n' (c * A ^ n * ‖Q.eval 0‖ ^ (k * n)) f

theorem exists_roots {f : Cl[X]} (m : f.Monic) (d : f.natDegree = D) : ∃ t : Fin D → Cl, f = ∏ j, (X - C (t j)) := by
  have s := IsAlgClosed.splits f
  obtain rfl : f.roots.toList.length = D := by simp [← d, s.natDegree_eq_card_roots]
  exact ⟨fun j => f.roots.toList[j.1], by rw [Fin.prod_univ_fun_getElem _ (X - C ·), Multiset.prod_map_toList, ← s.eq_prod_roots_of_monic m]⟩

theorem prod_le_pow_mul {s : Finset (Fin D)} {f : Fin D → Cl} {R : ℝ} (o : 1 ≤ R) (h : ∀ j, ‖f j‖ ≤ R) {j} (m : j ∈ s) :
    ‖∏ j ∈ s, f j‖ ≤ ‖f j‖ * R ^ D := by
  rw [norm_prod, ← mul_prod_erase _ _ m]; gcongr
  calc _ ≤ ∏ _j ∈ s.erase j, R := by gcongr; apply h
    _ ≤ _ := by rw [prod_const]; exact pow_le_pow_right₀ o (card_finset_fin_le _)

theorem exists_le_of_flat (p : 0 < ρ) (W : Cl[X]) : ∃ δ > 0, ∀ a, Flat a ρ W → δ ≤ ‖W.eval a‖ := by
  induction W using root_induction with
  | const c =>
    by_cases z : c = 0
    exacts [⟨1, one_pos, fun a h => (h.ne_zero p (by simpa)).elim⟩, ⟨‖c‖, by simpa, by simp⟩]
  | step g b h =>
    obtain ⟨δ, q, h⟩ := h
    refine ⟨δ * ρ, by positivity, fun a k => ?_⟩
    grw [h a (k.of_dvd (dvd_mul_right ..)), k b (by simp)]; simp

theorem exists_flat (h : IsLemniscate D Q) {u : ℕ → Cl} {t : ℕ → Fin D → Cl} (hu : Pairwise fun i j => ‖u i - u j‖ = 1)
    (e : ∀ i b, b ^ D - u i * Q.eval b = ∏ j, (b - t i j)) (le : ∀ i j, ‖t i j‖ ≤ 2) {W : Cl[X]} (n : W ≠ 0) :
    ∃ ρ > 0, ∀ᶠ i in cofinite, ∀ j, Flat (t i j) ρ W := by
  induction W using root_induction with
  | const c => exact ⟨1, one_pos, .of_forall fun i j b => by simp [C_ne_zero.1 n]⟩
  | step g b k =>
    obtain ⟨ρ, p, k⟩ := k (left_ne_zero_of_mul n)
    obtain ⟨δ, q, l⟩ : ∃ δ > 0, ∀ᶠ i in cofinite, δ ≤ ‖b ^ D - u i * Q.eval b‖ := by
      by_cases z : Q.eval b = 0
      · have : b ≠ 0 := by rintro rfl; exact h.zero z
        exact ⟨‖b ^ D‖, norm_pos_iff.2 (pow_ne_zero _ this), by simp [z]⟩
      refine ⟨‖Q.eval b‖, by positivity, eventually_cofinite.2 (Set.Subsingleton.finite fun i a j c => by_contra fun d => ?_)⟩
      have := (sub_le (le_max_right ..) (le_max_left ..)).trans_lt (max_lt (not_le.1 a) (not_le.1 c))
      simp [← sub_mul, hu d] at this
    obtain ⟨r, r₀, r₁⟩ := exists_between (show 0 < ρ ⊓ δ / (‖b‖ + 2) ^ D by positivity)
    rw [lt_inf_iff] at r₁
    refine ⟨r, r₀, ?_⟩
    filter_upwards [k, l] with i k l j
    refine ((k j).mono r₁.1.le).mul (flat_X_sub_C.2 (r₁.2.trans_le ?_))
    rw [div_le_iff₀ (by positivity), norm_sub_rev]
    exact (e i b ▸ l).trans (prod_le_pow_mul (f := fun j => b - t i j) (by linarith [norm_nonneg b])
      (fun j => norm_sub_le_of_le le_rfl (le i j)) (mem_univ j))

theorem exists_separated (h : IsLemniscate D Q) {u : ℕ → Cl} {t : ℕ → Fin D → Cl} (u₁ : ∀ i, ‖u i‖ = 1) (hu : Pairwise fun i j => ‖u i - u j‖ = 1)
    (e : ∀ i b, b ^ D - u i * Q.eval b = ∏ j, (b - t i j)) (root : ∀ i j, t i j ^ D = u i * Q.eval (t i j)) (le : ∀ i j, ‖t i j‖ ≤ 2) :
    ∃ ρ > 0, ∀ᶠ i in cofinite, Pairwise fun j j' => ρ ≤ ‖t i j - t i j'‖ := by
  let W : Cl[X] := C (D : Cl) * Q - X * derivative Q
  have D₀ : D ≠ 0 := h.degree.ne_bot
  obtain ⟨r, r₀, fl⟩ := exists_flat h hu e le (W := W) fun z => by simpa [W, D₀, h.zero] using congrArg (eval 0) z
  obtain ⟨δ, δ₀, hδ⟩ := exists_le_of_flat r₀ W
  refine ⟨δ / (2 * 2 ^ D), by positivity, fl.mono fun i fl j j' n => ?_⟩
  have k := Lagrange.eval_nodal_derivative_eval_node_eq (v := t i) (mem_univ j)
  rw [Lagrange.eval_nodal, show Lagrange.nodal univ (t i) = X ^ D - C (u i) * Q from Polynomial.funext (by simp [Lagrange.eval_nodal, e])] at k
  have : u i * W.eval (t i j) = t i j * ∏ j' ∈ univ.erase j, (t i j - t i j') := by
    rw [← k]; simp [W, derivative_X_pow]
    linear_combination -D * root i j - D * mul_pow_sub_one D₀ (t i j)
  replace := congrArg norm this
  rw [norm_mul, norm_mul, u₁, one_mul] at this
  beta_reduce
  grw [div_le_iff₀ (by positivity), hδ _ (fl j), this, le,
    prod_le_pow_mul one_le_two (fun _ => sub_le (le ..) (le ..)) (j := j') (by simpa using n.symm), mul_left_comm]

theorem hermite_fibres {k n : ℕ} {T : Fin k × Fin D → Cl} {c q : ℝ} {f : Cl[X]} (p : 0 < ρ) (o : ρ ≤ 1) (q₀ : 0 < q) (c₀ : 0 ≤ c)
    (S : Pairwise fun x y => ρ < ‖T x - T y‖) (far : ∀ x, ρ < ‖T x‖) (le : ∀ x, ‖T x‖ ≤ 2) (zero : ∀ i, ∏ j, ‖T (i, j)‖ = q)
    (other : ∀ x, ∀ i ≠ x.1, ∏ j, ‖T x - T (i, j)‖ = ‖T x‖ ^ D) (deg : f.natDegree < n * (k * D))
    (J : ∀ x, Jet (T x) ρ n (c * (‖T x‖ ^ D) ^ (k * n)) f) (n') : Jet 0 ρ n' (c * (2 ^ D / q / (ρ / 2) ^ D * (2 / ρ)) ^ n * q ^ (k * n)) f := by
  set A := 2 ^ D / q / (ρ / 2) ^ D
  refine (hermite (c := c * (A * q ^ k) ^ n) p (by positivity) S far le (by simpa) ?_ n').mono (le_of_eq (by ring))
  rintro ⟨i, j⟩
  refine (J _).mono ?_
  rw [mul_assoc, ← mul_pow, pow_mul]; gcongr
  rw [mul_right_comm, ← div_le_iff₀ (by positivity), ← div_pow, ← filter_ne', prod_filter, Fintype.prod_prod_type, ← Fin.prod_const,
    ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i), ← mul_assoc]
  gcongr ?_ * ∏ _ ∈ _, ?_ with i' m
  · calc _ ≤ 2 ^ D / q := by grw [le]
      _ = A * ∏ _j : Fin D, ρ / 2 := by rw [Fin.prod_const, div_mul_cancel₀ _ (by positivity)]
      _ ≤ _ := by
        gcongr with j'; split_ifs with n
        · exact div_le_div₀ (norm_nonneg _) (S n.symm).le (p.trans (far _)) (le _)
        · linarith
  · have n := ne_of_mem_erase m
    simp [n, zero, other (i, j) _ n]

theorem IsLemniscate.exists_points (h : IsLemniscate D Q) : ∃ ρ A t, Points D Q ρ A t := by
  obtain ⟨u, u₁, hu⟩ : ∃ u : ℕ → Cl, (∀ i, ‖u i‖ = 1) ∧ Pairwise fun i j => ‖u i - u j‖ = 1 := by
    obtain ⟨x, -, k⟩ := exists_nodes
    exact ⟨fun i => x (i + 1) - x 0, fun i => congrArg NNReal.toReal (k _ _ (by omega)),
      fun i j n => by simpa using congrArg NNReal.toReal (k (i + 1) (j + 1) (by omega))⟩
  have d (i) : (C (u i) * Q).natDegree < (X ^ D : Cl[X]).natDegree := (natDegree_C_mul_le ..).trans_lt (by simpa using h.degree)
  choose t ht using fun i => exists_roots ((monic_X_pow D).sub_of_left (degree_lt_degree (d i)))
    ((natDegree_sub_eq_left_of_natDegree_lt (d i)).trans (natDegree_X_pow D))
  have e (i b) : b ^ D - u i * Q.eval b = ∏ j, (b - t i j) := by simpa [eval_prod] using congrArg (eval b) (ht i)
  have root (i j) : t i j ^ D = u i * Q.eval (t i j) := by rw [← sub_eq_zero, e]; exact prod_eq_zero (mem_univ j) (sub_self _)
  have eq (i j) : ‖t i j‖ ^ D = ‖Q.eval (t i j)‖ := by simpa [u₁] using congrArg norm (root i j)
  have le (i j) := h.le (eq i j)
  obtain ⟨r, r₀, fl⟩ := exists_flat h hu e le (W := X * Q) (mul_ne_zero X_ne_zero fun z => h.zero (by simp [z]))
  obtain ⟨r', r₁, sep⟩ := exists_separated h u₁ hu e root le
  obtain ⟨N, H⟩ := eventually_atTop.1 (Nat.cofinite_eq_atTop ▸ fl.and sep)
  choose fl sep using fun i => H (i + N) (by omega)
  obtain ⟨ε, ε₀, f₀⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (Q.continuousAt.eventually_ne h.zero)
  obtain ⟨δ, δ₀, hδ⟩ := exists_le_of_flat r₀ Q
  obtain ⟨ρ, p, l₁, l₂, l₃, l₄, l₅⟩ : ∃ ρ > 0, ρ < 1 ∧ ρ < r ∧ ρ < r' ∧ ρ < ε ∧ ρ < δ / 2 ^ D := by
    simp only [← lt_inf_iff]; exact exists_between (by positivity)
  have other {i i'} (n : i ≠ i') (j) : ‖∏ j', (t (i + N) j - t (i' + N) j')‖ = ‖Q.eval (t (i + N) j)‖ := by
    rw [← e, root, ← sub_mul, norm_mul, hu (by omega), one_mul]
  have fQ (i j) := (fl i j).of_dvd (dvd_mul_left ..)
  have fX (i j) := ((fl i j).of_dvd (dvd_mul_right ..)).mono l₂.le
  refine ⟨ρ, 1 ⊔ 2 ^ D / ‖Q.eval 0‖ / (ρ / 2) ^ D * (2 / ρ), fun i => t (i + N), h, p, l₁.le, le_sup_left,
    fun b z => l₄.trans (not_le.1 fun l => f₀ (by simpa using l) z), fun i j => (fQ i j).mono l₂.le, fX, fun _ => eq _,
    fun i => ⟨u (i + N), u₁ _, fun a k => ?_⟩, fun {n k c f} c₀ deg J n' => ?_⟩
  · rw [← sub_eq_zero, e] at k; simpa [prod_eq_zero_iff, sub_eq_zero, eq_comm (a := a)] using k
  have H := hermite_fibres (T := fun x : Fin k × Fin D => t (x.1 + N) x.2) (n := n) (f := f) p l₁.le (norm_pos_iff.2 h.zero) c₀
  simp only [eq] at H
  refine (H ?_ (fun x => flat_X.1 (fX x.1 x.2)) (fun _ => le _ _) (fun i => ?_)
    (fun x i n => by rw [← norm_prod, other (Fin.val_ne_of_ne n.symm)]) deg (fun x => J x.1 x.2) n').mono (by gcongr c * ?_ ^ n * _; exact le_sup_right)
  · rintro ⟨i, j⟩ ⟨i', j'⟩ n
    obtain rfl | d := eq_or_ne i i'
    · exact l₃.trans_le (sep i (by simpa using n))
    refine l₅.trans_le ?_
    grw [div_le_iff₀ (by positivity), hδ _ (fQ i j), ← other (Fin.val_ne_of_ne d)]
    exact prod_le_pow_mul (f := fun j' => t (i + N) j - t (i' + N) j') one_le_two (fun _ => sub_le (le _ _) (le _ _)) (mem_univ j')
  · simpa [show D ≠ 0 from h.degree.ne_bot, u₁] using congrArg norm (e (i + N) 0).symm

end SteinbergRankThree.Coordinates.Many.Mean
