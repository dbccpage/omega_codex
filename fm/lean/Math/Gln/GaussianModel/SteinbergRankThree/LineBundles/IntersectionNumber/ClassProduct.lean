import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionNumber.FierzIdentity

noncomputable section

namespace SteinbergRankThree.Bundles.Number

open Finset Function

variable {V Λ T : Type*} [AddCommGroup Λ] [AddCommGroup T]

structure Form (wt : T →+ Λ) where
  map : T →+ Λ →+ Λ →+ Λ →+ Λ →+ ℝ
  swap₀ (δ ε x y z) : map δ (wt ε) x y z = map ε (wt δ) x y z
  swap₁ (δ w x y z) : map δ w x y z = map δ x w y z
  swap₂ (δ w x y z) : map δ w x y z = map δ w y x z
  swap₃ (δ w x y z) : map δ w x y z = map δ w x z y

def det (d : Fin 2 → V → V → ℤ) (u v w : V) : ℝ := d 0 u v * d 1 u w - d 1 u v * d 0 u w

variable [Fintype V]

theorem sum_five (F : (Fin 5 → V) → ℝ) : ∑ J, F J = ∑ u, ∑ v, ∑ w, ∑ x, ∑ y, F ![u, v, w, x, y] := by
  have e {n} (F : (Fin (n + 1) → V) → ℝ) : ∑ J, F J = ∑ u, ∑ J, F (Matrix.vecCons u J) := by
    rw [← (Fin.consEquiv fun _ => V).sum_comp, Fintype.sum_prod_type]; rfl
  simp only [e, Fintype.sum_subsingleton _ (![] : Fin 0 → V)]

namespace Form

variable {wt : T →+ Λ} (B : Form wt) (q : V → T)

theorem map_three {a b c a' b' c'} (u : B.map a = B.map (3 • a')) (v : B.map b = B.map (3 • b')) (w : B.map c = B.map (3 • c')) (x y) :
    B.map a (wt b) (wt c) x y = 27 * B.map a' (wt b') (wt c') x y := by
  rw [u, B.swap₀, v, B.swap₀, B.swap₁, B.swap₀, w, B.swap₀, B.swap₁]; simp; ring

def weight (J : Fin 5 → V) : ℝ := B.map (q (J 0)) (wt (q (J 1))) (wt (q (J 2))) (wt (q (J 3))) (wt (q (J 4)))

omit [Fintype V] in
theorem weight_perm (π : Equiv.Perm (Fin 5)) (J) : B.weight q (J ∘ π) = B.weight q J := by
  have m := (Equiv.Perm.mclosure_swap_castSucc_succ 4).ge (Submonoid.mem_top π)
  induction m using Submonoid.closure_induction generalizing J with
  | one => rfl
  | mul a b _ _ h k => exact (k (J ∘ a)).trans (h J)
  | mem _ m => obtain ⟨i, rfl⟩ := m; fin_cases i; exacts [B.swap₀ .., B.swap₁ .., B.swap₂ .., B.swap₃ ..]

def Kills (u v w : V) (n : V → ℤ) : Prop := ∀ x, B.map (q u) (wt (q v)) (wt (q w)) (wt (∑ a, n a • q a)) x = 0

variable {B q}

theorem Kills.sum {J : Fin 5 → V} {i j k v n} (h : B.Kills q (J i) (J j) (J k) n) (d : [i, j, k, v].Nodup) :
    ∑ x, B.weight q (update J v x) * n x = 0 := by
  obtain ⟨π, rfl, rfl, rfl, rfl⟩ : ∃ π : Equiv.Perm (Fin 5), π 0 = i ∧ π 1 = j ∧ π 2 = k ∧ π 3 = v := by
    obtain ⟨l, b⟩ : ∃ l, Bijective ![i, j, k, v, l] := by clear h; revert i j k v; decide +kernel
    exact ⟨.ofBijective _ b, rfl, rfl, rfl, rfl⟩
  refine .trans ?_ (h (wt (q (J (π 4)))))
  simp only [map_sum, AddMonoidHom.finsetSum_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [← B.weight_perm q π]; simp [weight, mul_comm]

variable (B q) in
structure IsJoint (d : Fin 3 → Fin 2 → V → V → ℤ) (P : Fin 2 → Fin 2 → Λ) : Prop where
  adds {J} : B.weight q J ≠ 0 → ∀ n a i j k, d n a (J j) (J k) = d n a (J i) (J k) - d n a (J i) (J j)
  one (u v w) : B.Kills q u v w 1
  unit {u v w} : det (d 0) u v w ≠ 0 → ∀ n a, B.Kills q u v w (d n a u)
  near (u a b x y z) : B.map (q u) (P a b) x y z = B.map (q u) (wt (∑ v, (d 1 a u v * d 2 b u v) • q v)) x y z

variable (B q) in
def IsArea (d : Fin 2 → V → V → ℤ) (f : V → V → V → ℝ) : Prop :=
  ∀ J, B.weight q J ≠ 0 → ∃ c, ∀ i j k, f (J i) (J j) (J k) = c * det d (J i) (J j) (J k)

variable {d : Fin 3 → Fin 2 → V → V → ℤ} {P : Fin 2 → Fin 2 → Λ} {f f' : V → V → V → ℝ}

theorem IsJoint.fierz (h : B.IsJoint q d P) (a : B.IsArea q (d 0) f) (a' : B.IsArea q (d 0) f') :
    3 * ∑ J, B.weight q J * (f (J 0) (J 1) (J 2) * det (d 1) (J 0) (J 1) (J 2) * (f' (J 0) (J 3) (J 4) * det (d 2) (J 0) (J 3) (J 4))) =
      ∑ J, B.weight q J * (f (J 0) (J 1) (J 2) * f' (J 0) (J 1) (J 2) * (det (d 1) (J 0) (J 3) (J 4) * det (d 2) (J 0) (J 3) (J 4))) := by
  let ev (f : V → V → V → ℝ) (J : Fin 5 → V) (A : Tri) := f (J A.1) (J A.2.1) (J A.2.2)
  let D (n u v) : ℝ × ℝ := (d n 0 u v, d n 1 u v)
  have sz (A : Tri) (n J) : A.size (D n) J = ev (det (d n)) J A := rfl
  let ω (J) := (∑ A, ev f J A * ev f' J A) / ∑ A, ev (det (d 0)) J A ^ 2
  have key {J} (m : B.weight q J ≠ 0) (A A') : ev f J A * ev f' J A' = ω J * (ev (det (d 0)) J A * ev (det (d 0)) J A') := by
    obtain ⟨c, e⟩ := a J m
    obtain ⟨c', e'⟩ := a' J m
    have k (A A') : ev f J A * ev f' J A' = c * c' * (ev (det (d 0)) J A * ev (det (d 0)) J A') := by simp only [ev, e, e']; ring
    by_cases z : ev (det (d 0)) J A = 0
    · simp [k, z]
    have p : 0 < ∑ A, ev (det (d 0)) J A ^ 2 := sum_pos' (fun _ _ => sq_nonneg _) ⟨A, mem_univ _, by positivity⟩
    simp only [ω, k, ← sq, ← mul_sum, mul_div_cancel_right₀ _ p.ne']
  have b : IsBalanced (fun J => B.weight q J * ω J) D := by
    refine ⟨fun π J => ?_, fun n J m i j k => ?_, fun {A v J} av z => ?_⟩
    · rw [weight_perm]
      exact congrArg _ (congrArg₂ (· / ·) ((π.prodCongr (π.prodCongr π)).sum_comp fun A => ev f J A * ev f' J A)
        ((π.prodCongr (π.prodCongr π)).sum_comp fun A => ev (det (d 0)) J A ^ 2))
    · simp [D, h.adds (left_ne_zero_of_mul m) n _ i j k]
    have s {n} (k : B.Kills q (J A.1) (J A.2.1) (J A.2.2) n) : ∑ x, B.weight q (update J v x) * ω (update J v x) * n x = 0 := by
      by_cases! w : ∀ x, B.weight q (update J v x) = 0
      · simp [w]
      obtain ⟨x, m⟩ := w
      have u (f x) : ev f (update J v x) A = ev f J A := by simp [ev, av.1, av.2.1, av.2.2]
      have o (a) : d 0 a (J A.1) (J A.1) = 0 := by simpa [av.1] using h.adds m 0 a A.1 A.1 A.1
      have := k.sum (v := v) <| by
        suffices A.1 ≠ A.2.1 ∧ A.1 ≠ A.2.2 ∧ A.2.1 ≠ A.2.2 by simp [this, av.1, av.2.1, av.2.2]
        refine ⟨?_, ?_, ?_⟩ <;> exact fun e => z (by simp [sz, ev, det, ← e, o, mul_comm])
      rw [← mul_zero (ev f J A * ev f' J A / ev (det (d 0)) J A ^ 2), ← this, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      by_cases m : B.weight q (update J v x) = 0
      · simp [m]
      have := key m A A
      simp only [u] at this; rw [this]; rw [sz] at z; field_simp
    exact ⟨by simpa using s (h.one _ _ _), fun n => Prod.ext (Prod.fst_sum.trans (s (h.unit z n 0))) (Prod.snd_sum.trans (s (h.unit z n 1)))⟩
  refine .trans (congrArg _ ?_) (b.fierz.trans ?_) <;> refine sum_congr rfl fun J _ => ?_ <;> by_cases m : B.weight q J = 0
  any_goals simp only [m, zero_mul]
  all_goals simp only [sz]
  · linear_combination B.weight q J * ev (det (d 1)) J (0, 1, 2) * ev (det (d 2)) J (0, 3, 4) * key m (0, 1, 2) (0, 3, 4)
  · linear_combination -B.weight q J * ev (det (d 1)) J (0, 3, 4) * ev (det (d 2)) J (0, 3, 4) * key m (0, 1, 2) (0, 1, 2)

theorem IsJoint.expand (h : B.IsJoint q d P) (u v w a b c e) : B.map (q u) (wt (q v)) (wt (q w)) (P a b) (P c e) =
    ∑ x, ∑ y, (d 1 a u x * d 2 b u x : ℝ) * (d 1 c u y * d 2 e u y * B.map (q u) (wt (q v)) (wt (q w)) (wt (q x)) (wt (q y))) := by
  have n (a b z) : B.map (q u) (wt (q v)) (wt (q w)) (P a b) z =
      ∑ x, (d 1 a u x * d 2 b u x : ℝ) * B.map (q u) (wt (q v)) (wt (q w)) z (wt (q x)) := by
    rw [B.swap₂, B.swap₁, h.near, B.swap₁, B.swap₂, B.swap₃]; simp
  rw [n]; exact sum_congr rfl fun x _ => by rw [n, mul_sum]

theorem IsJoint.exchange (h : B.IsJoint q d P) (a : B.IsArea q (d 0) f) (a' : B.IsArea q (d 0) f') :
    3 * ∑ u, ∑ v, ∑ w, ∑ x, ∑ y, f u v w * det (d 1) u v w * (f' u x y * det (d 2) u x y) *
        B.map (q u) (wt (q v)) (wt (q w)) (wt (q x)) (wt (q y)) =
      2 * ∑ u, ∑ v, ∑ w, f u v w * f' u v w *
        (B.map (q u) (wt (q v)) (wt (q w)) (P 0 0) (P 1 1) - B.map (q u) (wt (q v)) (wt (q w)) (P 0 1) (P 1 0)) := by
  have := h.fierz a a'
  rw [sum_five, sum_five] at this
  refine .trans ?_ (this.trans ?_)
  · congr! 6; exact mul_comm ..
  simp only [mul_sum]; congr! 3 with u _ v _ w _
  let m (x y) := B.map (q u) (wt (q v)) (wt (q w)) (wt (q x)) (wt (q y))
  rw [two_mul]; nth_rw 2 [B.swap₃ _ _ _ (P 0 0), B.swap₃ _ _ _ (P 0 1)]
  simp only [h.expand, ← sum_sub_distrib, mul_sum _ _ (f u v w * _), ← sum_add_distrib]; refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  change m x y * (f u v w * f' u v w * (det (d 1) u x y * det (d 2) u x y)) = _
  simp only [det, m]; ring

end Form

end SteinbergRankThree.Bundles.Number
