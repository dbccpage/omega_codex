import Gln.GaussianModel.MaassForms.Variety.Hull.CoveringsInclusions

namespace Maass.Sys
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Hulls

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {T U L R : Sys Ω} {ε δ μ q : ℝ}

def Inside (k : SubField Ω) (δ : ℝ) (T U L : Sys Ω) : Prop := ∃ (S : Set Site) (N A M B N' A' C K : Ω.Sub Unit),
  (On S N ∧ On S A ∧ On Sᶜ M ∧ On Sᶜ B) ∧ (sys N A = T ∧ sys M B = U ∧ sys N' A' = L) ∧ (k C ∧ k K ∧ C ≤ N ⊓ M ∧ C ≤ N' ⊔ K) ∧
    exc (N ⊓ M) (A ⊔ C) ≤ δ * (T.rank * U.rank) ∧ dist (C ⊓ (A ⊔ B)) (C ⊓ (N' ⊓ A' ⊔ K)) ≤ δ * (T.rank * U.rank) ∧
    L.rank ≤ (1 + δ) * (T.rank * U.rank)

theorem Inside.mono (h : Inside k ε T U L) (l : ε ≤ δ) : Inside k δ T U L := by
  obtain ⟨S, N, A, M, B, N', A', C, K, o, e, c, a, b, d⟩ := h
  have := mul_nonneg T.rank_nonneg U.rank_nonneg
  exact ⟨S, N, A, M, B, N', A', C, K, o, e, c, a.trans (by gcongr), b.trans (by gcongr), d.trans (by gcongr)⟩

namespace Inside
variable {N A W D M B C K : Ω.Sub Unit}

theorem excess_add_excess_le_dist_inf (N A D : Ω.Sub Unit) : exc (N ⊓ A) D + exc (N ⊓ D) A ≤ dist (N ⊓ A) (N ⊓ D) :=
  (add_le_add (excess_mono₃ le_rfl inf_le_right) (excess_mono₃ le_rfl inf_le_right)).trans (dist_eq_excess_add_excess ..).ge

theorem ranks (l : N ≤ W) (d : dist (N ⊓ A) (N ⊓ D) ≤ ε) (s : exc W (N ⊔ D) ≤ ε) : exc N A ≤ exc W D + ε ∧ exc W D ≤ exc N A + 2 * ε := by
  rw [sup_comm, exc_sup_eq_sub_of_le l] at s
  constructor <;> linarith [Hulls.excess_le_add_inf₂ N A D, Hulls.excess_le_add_inf₂ N D A, excess_add_excess_le_dist_inf N A D, exc_nonneg (N ⊓ A) D, exc_nonneg (N ⊓ D) A,
    excess_mono₃ l (le_refl D)]

theorem dist_le (m : C ≤ M) (n : C ≤ N ⊔ K) :
    dist (C ⊓ B) (C ⊓ (N ⊓ A ⊔ K)) ≤ dist (M ⊓ B) (M ⊓ D) + dist (N ⊓ A) (N ⊓ D) + 2 * exc K D := by
  have left (C X Y : Ω.Sub Unit) : dist (C ⊓ X) (C ⊓ Y) ≤ dist X Y := by simpa using dist_inf_inf C X C Y
  have right (X Y : Ω.Sub Unit) : dist (X ⊔ K) (Y ⊔ K) ≤ dist X Y := by simpa using dist_sup_sup X K Y K
  have e : dist D (D ⊔ K) = exc K D := by rw [dist_eq_excess_add_excess, excess_eq_zero₂.2 le_sup_left]; simp [exc, sup_comm]
  have a := left C (M ⊓ B) (M ⊓ D)
  have b := (left C _ _).trans (right (N ⊓ (D ⊔ K)) (N ⊓ A))
  rw [← inf_assoc, ← inf_assoc, inf_eq_left.2 m] at a
  rw [sup_comm (N ⊓ (D ⊔ K)), ← sup_inf_assoc_of_le _ le_sup_right, ← inf_assoc, sup_comm K, inf_eq_left.2 n] at b
  linarith [dist_triangle4 (C ⊓ B) (C ⊓ D) (C ⊓ (D ⊔ K)) (C ⊓ (N ⊓ A ⊔ K)), left C D (D ⊔ K), left N D (D ⊔ K),
    dist_triangle_left (N ⊓ (D ⊔ K)) (N ⊓ A) (N ⊓ D), dist_comm (N ⊓ A) (N ⊓ D)]

theorem exists_minimiser [Complete Ω] {Λ : ℝ} (w : (sys W D).Over k F) (n : (sys N A).Over k F) (l : N ≤ W) (p : 0 < Λ) (e0 : 0 ≤ ε)
    (d : dist (N ⊓ A) (N ⊓ D) ≤ ε * exc W D) (r : exc W D ≤ exc N A + 2 * (ε * exc W D)) (few : (sys W D).hull k (2 * Λ) ≤ (sys N A).hull k Λ + ε * Λ) :
    ∃ K, k K ∧ exc W (N ⊔ K) ≤ Λ * (4 * ε * exc W D) ∧ exc K D ≤ 4 * ε * exc W D := by
  obtain ⟨K, sub, min, -⟩ := Sys.exists_minimiser w.source (mul_nonneg zero_le_two p.le)
  obtain ⟨K, kk, lk, rfl⟩ := isSub_sys_iff.1 sub
  have raw := n.raw_eq_rank_mul_hull Λ
  simp only [w.raw_eq_rank_mul_hull, rank_sys, size_sys] at min
  simp only [rank_sys, raw_sys_eq_unnormalisedHull] at raw
  have a := (unnormalisedHull_le_add_inf (over_sys.1 n).1 p.le A D).trans (add_le_add (rawHull_le p.le kk) le_rfl)
  have b : exc N K = rk (N ⊔ K) - rk K := rfl
  have ⟨r0, h0⟩ := And.intro (exc_nonneg W D) (hull_nonneg (X := sys N A) (k := k) p.le)
  have key : exc W (N ⊔ K) + Λ * exc K D ≤ Λ * (4 * ε * exc W D) := by
    linear_combination a + b + excess_of_ge₂ (sup_le l lk) - min - raw + exc W D * few + Λ * (excess_add_excess_le_dist_inf N A D + d + exc_nonneg (N ⊓ A) D) +
      (sys N A).hull k Λ * r + 2 * ε * exc W D * n.hull_le p.le
  exact ⟨K, kk, by linear_combination key + Λ * exc_nonneg K D, le_of_mul_le_mul_left (by linear_combination key + exc_nonneg W (N ⊔ K)) p⟩

end Inside

theorem Incl.inside [Complete Ω] (i : Incl k ε U R) (j : Incl k ε L R) (rich : k.Rich) (t : T.Over k F) (u : U.Over k F) (l : L.Over k F) (r : R.Over k F)
    (size : U.size ≤ 3 * U.rank) (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 4) (m0 : 0 < μ) (q1 : 1 ≤ q) (full : (1 - ε) * μ ≤ T.hull k μ)
    (few : (T * R).hull k (2 * (q * μ)) ≤ (T * L).hull k (q * μ) + ε * (q * μ)) :
    ∃ Q Q', (k Q ∧ Q ≠ ⊥) ∧ (k Q' ∧ Q' ≠ ⊥) ∧ Inside k (20 * q * ε) T (U * sys Q ⊥) (T * L * sys Q' ⊥) := by
  obtain ⟨Q, M, B, W, D, kq, z, eu, rfl, lu, du, su⟩ := i
  obtain ⟨Q', P, E, kq', z', el, ll, dl, sl⟩ := incl_sys_iff.1 j
  obtain ⟨N, A, S, ⟨m, b, w, d, p, e⟩, n, a, rfl⟩ : ∃ (N A : _) (S : Set Site),
      (On Sᶜ M ∧ On Sᶜ B ∧ On Sᶜ W ∧ On Sᶜ D ∧ On Sᶜ P ∧ On Sᶜ E) ∧ On S N ∧ On S A ∧ sys N A = T := by
    obtain ⟨N, A, S, -, o, h⟩ := T.exists_apart ![M, B, W, D, P, E]
    exact ⟨N, A, Sᶜ, by simpa [Fin.forall_fin_succ] using o, h⟩
  have l0 : 0 < q * μ := by positivity
  rw [← hull_mul_const rich (t.mul l).source (over_const kq' z') l0.le, mul_assoc, ← el, sys_mul n a w d, sys_mul n a p e] at few
  have u := over_sys.1 (eu ▸ u.mul (over_const kq z))
  have l := sys_mul n a p e ▸ t.mul (el ▸ l.mul (over_const kq' z'))
  replace size : (sys M B).size ≤ 3 * (sys M B).rank := by simpa [eu, excess_bot₂, mul_assoc] using mul_le_mul_of_nonneg_right size (rk_nonneg Q)
  obtain ⟨kn, -, t0⟩ := over_sys.1 t
  rw [hull_sys, le_div_iff₀ t0] at full
  simp only [rank_sys, size_sys] at du su dl sl size
  have ⟨⟨_, ru⟩, rl, rl'⟩ := And.intro (Inside.ranks lu du su) (Inside.ranks ll dl sl)
  have ⟨u0, r0⟩ := And.intro u.2.2 (exc_nonneg W D)
  have two : exc W D ≤ 2 * exc M B := by linear_combination 2 * ru + 4 * exc W D * e1
  have move {M B} (m : On Sᶜ M) (b : On Sᶜ B) : dist (N ⊓ M ⊓ (A ⊔ B)) (N ⊓ M ⊓ (A ⊔ D)) = dist (M ⊓ B) (M ⊓ D) * exc N A := by
    simpa only [inf_comm M N, sup_comm _ A] using dist_kernel_inf_sup (M := N) (B := A) m b d (by simpa) (by simpa)
  obtain ⟨K, kk, key, small⟩ := Inside.exists_minimiser (sys_mul n a w d ▸ t.mul r) l (inf_le_inf_left N ll) l0 e0
    (by rw [move p e, excess_inf_sup_of_on_compl₂ n a w d]; linear_combination exc N A * dl)
    (by rw [excess_inf_sup_of_on_compl₂ n a p e, excess_inf_sup_of_on_compl₂ n a w d]; linear_combination exc N A * rl') few
  rw [excess_inf_sup_of_on_compl₂ n a w d] at key small
  have kc : k (N ⊓ M ⊓ (N ⊓ P ⊔ K)) := k.inf (k.inf kn u.1) (Class.sup _ (over_sys.1 l).1 kk)
  have pos : 0 ≤ ε * (exc N A * exc M B) := by positivity
  refine ⟨Q, Q', ⟨kq, z⟩, ⟨kq', z'⟩, _, N, A, M, B, N ⊓ P, A ⊔ E, _, K, ⟨n, a, m, b⟩, ⟨rfl, eu, by rw [mul_assoc, ← el, sys_mul n a p e]⟩,
    ⟨kc, kk, inf_le_left, inf_le_right⟩, ?_⟩
  rw [← eu, mul_assoc (sys N A), ← el]
  simp only [rank_sys, rank_mul]
  refine ⟨le_of_mul_le_mul_left ?_ m0, (Inside.dist_le (D := A ⊔ D) inf_le_left inf_le_right).trans ?_, ?_⟩
  · have h := rawHull_le (N := N ⊓ M) (A := A) m0.le kc
    rw [unnormalisedHull_inf_const rich m0.le kn u.1 n a m, excess_self_inf₃] at h
    rw [exc_sup_eq_sub_of_le inf_le_left, excess_inf_eq_mul_rk₂ n a m]
    have := rk_nonneg M
    linear_combination h + rk M * full + excess_mono₃ (inf_le_inf_left N lu) (le_refl (N ⊓ P ⊔ K)) + key +
      ε * μ * exc N A * size + 4 * q * μ * ε * exc N A * two + 12 * μ * (ε * (exc N A * exc M B)) * q1 + 9 * μ * pos
  · rw [move m b, move p e]
    linear_combination exc N A * (du + dl) + 2 * small + 10 * ε * exc N A * two + 20 * (ε * (exc N A * exc M B)) * q1
  · linear_combination exc N A * (rl + ru) + 3 * ε * exc N A * two + 20 * (ε * (exc N A * exc M B)) * q1 + 14 * pos

end Maass.Sys
