import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.GeneratingScalars

namespace FormsAsCovers.Summit.Prime.Ends
open Grand Grand.Limit Filter Model Model.Over Products.Lat

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {U D v δ : P → ℝ} {x : Subring.center Y.Ring} {s : Y.flat.Fn}
  (big : X.IsBig U) (h : Divides Y ![1, x] v δ) (slack : IsConvex δ)
include big h slack

theorem exists_split (c : IsConvex D) (m : s ∈ Y.wideSec (D + δ + v)) : ∃ a ∈ Y.wideSec (D + δ), ∃ b ∈ Y.wideSec (D + δ), s = a + Y.steady x * b := by
  obtain ⟨τ, den, β, fat, eq⟩ := exists_den big m
  obtain ⟨⟨u, inv, one⟩, ε, m⟩ := And.intro (den.exists_inv big) fat.exists
  choose b mem e using fun q => h.out (D := D + ε.1 q • U) (c.add (Divisors.smul_mem (ε.2.1 q).le big.convex)) _ (Y.sec_le (le_of_eq (by abel)) (m q))
  have k (j) : Y.seq (b · j) * u ∈ Y.wideSec (D + δ) := add_zero (D + δ) ▸ Y.wide.mul (NearSection₂.mem big ((eventually_ge_atTop ε).mono fun η l q =>
    Y.sec_le ((add_right_comm ..).trans_le (add_le_add le_rfl (smul_le_smul_of_nonneg_right (l q) big.nonneg))) (mem q j)) (c.add slack)) inv
  refine ⟨_, k 0, _, k 1, ?_⟩
  rw [← mul_one s, ← one, ← mul_assoc, eq, ← mul_assoc, ← add_mul, steady_apply, ← map_mul, ← map_add]
  exact congrArg (Y.seq · * u) (funext fun q => by simpa using (e q).symm)

theorem exists_remainder (cv : IsConvex v) (pos : 0 ≤ v) (c : IsConvex D) (l n k : ℕ) (m : s ∈ Y.wideSec (D + δ + (k + n + 1) • v)) :
    ∃ r ∈ Y.wideSec (D + δ + (n + 1) • v), ∃ t ∈ Y.wideSec (D + δ + k • v), s = r + (Y.steady x ^ (n + 1) - l) * t := by
  have mono {i j : ℕ} (l : i ≤ j) : Y.wideSec (D + δ + i • v) ≤ Y.wideSec (D + δ + j • v) := wideSec_mono (add_le_add le_rfl (nsmul_le_nsmul_left pos l))
  have split {j : ℕ} {s} (m : s ∈ Y.wideSec (D + δ + (j + 1) • v)) : ∃ a ∈ Y.wideSec (D + δ + j • v), ∃ b ∈ Y.wideSec (D + δ + j • v), s = a + Y.steady x * b :=
    add_right_comm D (j • v) δ ▸ exists_split big h slack (c.add (nsmul_mem (S := (convex P).Convex) cv j)) (wideSec_mono (le_of_eq (by module)) m)
  have top (n) {k : ℕ} {s} (m : s ∈ Y.wideSec (D + δ + (k + n + 1) • v)) : ∃ a ∈ Y.wideSec (D + δ + (k + n) • v), ∃ b ∈ Y.wideSec (D + δ + k • v), s = a + Y.steady x ^ (n + 1) * b := by
    induction n generalizing s with
    | zero => rw [zero_add, pow_one]; exact split m
    | succ n ih =>
    obtain ⟨a, p, _, q, rfl⟩ := split m
    obtain ⟨b, i, t, j, rfl⟩ := ih q
    exact ⟨a + Y.steady x * b, add_mem p (wideSec_mono (le_of_eq (by module)) (Y.wide.mul (steady_mem (h.mem 1)) i)), t, j, by rw [pow_succ' _ (n + 1), mul_add, add_assoc, mul_assoc]⟩
  induction k generalizing s with
  | zero => exact ⟨s, mono (by omega) m, 0, zero_mem _, by simp⟩
  | succ k ih =>
  obtain ⟨_, p, b, q, rfl⟩ := top n m
  obtain ⟨r, i, t, j, e⟩ := ih (add_mem (mono (by omega) p) (nsmul_mem (mono (j := k + n + 1) (by omega) q) l))
  exact ⟨r, i, t + b, add_mem (mono k.le_succ j) q, by rw [mul_add, ← add_assoc, ← e, sub_mul, nsmul_eq_mul]; abel⟩

end FormsAsCovers.Summit.Prime.Ends
