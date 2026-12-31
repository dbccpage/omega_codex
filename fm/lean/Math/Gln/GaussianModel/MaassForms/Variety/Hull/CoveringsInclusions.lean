import Gln.GaussianModel.MaassForms.Variety.Hull.Basic

namespace Maass.Sys
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Hulls

variable {Ω : Lin} [Tensor Ω] {k F F' : SubField Ω} {X Y X' Y' Z M : Sys Ω} {N N' A A' Q : Ω.Sub Unit} {Λ ε δ : ℝ}

namespace Covers

theorem refl (k : SubField Ω) (X : Sys Ω) : Covers k 0 X X := by simp [Covers]

variable (h : Covers k ε X Y)
include h

theorem mono (l : ε ≤ δ) : Covers k δ X Y := fun M m Λ p => (h M m Λ p).trans (by gcongr)
theorem trans (h' : Covers k δ Y Z) : Covers k (ε + δ) X Z := fun M m Λ p => by linarith [h M m Λ p, h' M m Λ p]
theorem hull_le (l : 0 ≤ Λ) : Y.hull k Λ ≤ X.hull k Λ + ε * Λ := by simpa using h 1 .one Λ l
theorem mul_right (z : Z.Over k F) : Covers k ε (X * Z) (Y * Z) := fun M m Λ p => by simpa only [mul_assoc] using h _ (z.top.mul m) Λ p
theorem mul_left (z : Z.Over k F) : Covers k ε (Z * X) (Z * Y) := by simpa only [mul_comm Z] using h.mul_right z
theorem mul (h' : Covers k δ X' Y') (x : X'.Over k F) (y : Y.Over k F') : Covers k (ε + δ) (X * X') (Y * Y') := (h.mul_right x).trans (h'.mul_left y)

theorem pow (x : X.Over k F) (y : Y.Over k F') (m : ℕ) : Covers k (m * ε) (X ^ m) (Y ^ m) := by
  induction m with
  | zero => simpa using refl k 1
  | succ m e => simpa [pow_succ, add_mul] using e.mul h x (y.pow m)

end Covers

theorem incl_sys_iff : Incl k ε X (sys N' A') ↔ ∃ Q N A, k Q ∧ Q ≠ ⊥ ∧ sys N A = X * sys Q ⊥ ∧ N ≤ N' ∧
    dist (N ⊓ A) (N ⊓ A') ≤ ε * exc N' A' ∧ exc N' (N ⊔ A') ≤ ε * exc N' A' := by
  refine ⟨fun ⟨Q, N, A, P, B, q, z, e, f, l, d, s⟩ => ?_, fun ⟨Q, N, A, q, z, e, h⟩ => ⟨Q, N, A, N', A', q, z, e, rfl, by simpa using h⟩⟩
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 f
  refine ⟨Q, perm g N, perm g A, q, z, by simpa, by simpa, ?_, ?_⟩
  · rw [← Hom.map_inf, ← Hom.map_inf, Emb.dist_eq]; simpa using d
  · rw [← Hom.map_sup, Emb.excess_hom_eq]; simpa using s

theorem incl_sys (l : N ≤ N') (d : dist (N ⊓ A) (N ⊓ A') ≤ ε * exc N' A') (s : exc N' A' - exc N A' ≤ ε * exc N' A') : Incl k ε (sys N A) (sys N' A') :=
  incl_sys_iff.2 ⟨⊤, N, A, k.top, fun e => by simpa [rk_bot] using congrArg rk e, by rw [← one_def, mul_one], l, d, by rwa [sup_comm, exc_sup_eq_sub_of_le l]⟩

theorem exists_const_mul (q : k Q) (z : Q ≠ ⊥) (q' : k N) (z' : N ≠ ⊥) : ∃ P, k P ∧ P ≠ ⊥ ∧ sys Q ⊥ * sys N ⊥ = sys P ⊥ := by
  obtain ⟨g, S, a, b⟩ := exists_indep Q N
  have o := (over_const (F := k) q z).mul (over_const q' z')
  have e : sys Q ⊥ * sys N ⊥ = sys (Q ⊓ perm g N) ⊥ := by
    rw [← sys_perm g N, sys_mul a (Class.bot _) b (by simp)]; simp
  rw [e, over_sys] at o
  exact ⟨_, o.1, fun e => by simp [e] at o, e⟩

theorem _root_.Maass.Hulls.excess_le_add_inf₂ (N A A' : Ω.Sub Unit) : exc N A ≤ exc N A' + exc (N ⊓ A') A := by
  simpa using excess_triangle₄ N (N ⊓ A') A

namespace Incl

theorem refl (k : SubField Ω) (X : Sys Ω) : Incl k 0 X X := by obtain ⟨N, A, rfl⟩ := X.exists_rep; exact incl_sys le_rfl (by simp) (by simp)

theorem of_mul_const (h : Incl k ε (X * sys Q ⊥) Y) (q : k Q) (z : Q ≠ ⊥) : Incl k ε X Y := by
  obtain ⟨Q', N, A, N', A', q', z', e, h⟩ := h
  obtain ⟨P, p, n, f⟩ := exists_const_mul q z q' z'
  exact ⟨P, N, A, N', A', p, n, by rw [e, mul_assoc, f], h⟩

variable (h : Incl k ε X Y)
include h

theorem mono (l : ε ≤ δ) : Incl k δ X Y :=
  let ⟨Q, N, A, N', A', q, z, e, f, i, d, s⟩ := h
  have := mul_le_mul_of_nonneg_right l Y.rank_nonneg
  ⟨Q, N, A, N', A', q, z, e, f, i, d.trans this, s.trans this⟩

theorem mul_right (M : Sys Ω) : Incl k ε (X * M) (Y * M) := by
  obtain ⟨Q, N, A, N', A', q, z, e, rfl, i, d, s⟩ := h
  obtain ⟨P, B, S, n, a, n', a', p, b, rfl⟩ := M.exists_apart₄ N A N' A'
  refine ⟨Q, N ⊓ P, A ⊔ B, N' ⊓ P, A' ⊔ B, q, z, by rw [← sys_mul n a p b, e, mul_right_comm], (sys_mul n' a' p b).symm, inf_le_inf_right _ i, ?_, ?_⟩
  all_goals rw [rank_mul, rank_sys P, ← mul_assoc]
  · rw [dist_kernel_inf_sup n a a' p b]; exact mul_le_mul_of_nonneg_right d (exc_nonneg ..)
  · rw [sup_comm, exc_sup_eq_sub_of_le (inf_le_inf_right _ i), excess_inf_sup_of_on_compl₂ n' a' p b, excess_inf_sup_of_on_compl₂ n a' p b, ← sub_mul, ← exc_sup_eq_sub_of_le i, sup_comm]
    exact mul_le_mul_of_nonneg_right s (exc_nonneg ..)

theorem mul_left (M : Sys Ω) : Incl k ε (M * X) (M * Y) := by simpa only [mul_comm M] using h.mul_right M

theorem trans (h' : Incl k δ Y Z) (p : 0 ≤ ε) : Incl k (ε * (1 + δ) + 2 * δ) X Z := by
  obtain ⟨Q', N', A', P, B, q', z', e', rfl, i', d', s'⟩ := h'
  obtain ⟨Q, N, A, q, z, e, i, d, s⟩ := incl_sys_iff.1 (e' ▸ h.mul_right (sys Q' ⊥))
  rw [rank_sys] at d' s'
  have r : ε * exc N' A' ≤ ε * ((1 + δ) * exc P B) := mul_le_mul_of_nonneg_left
    (by linarith [excess_le_add_inf₂ N' A' B, excess_mono₃ i' (le_refl B), dist_inf_eq N' A' B, exc_nonneg (N' ⊓ A') B]) p
  have u := excess_mono₃ (inf_le_inf_right B i) (le_refl A')
  have v := excess_mono₃ (inf_le_inf_right A' i) (le_refl B)
  refine of_mul_const (incl_sys_iff.2 ⟨Q, N, A, q, z, e, i.trans i', ?_, ?_⟩) q' z'
  · linarith [dist_triangle (N ⊓ A) (N ⊓ A') (N ⊓ B), dist_inf_eq N A' B, dist_inf_eq N' A' B, dist_nonneg.trans d']
  · rw [sup_comm, exc_sup_eq_sub_of_le i] at s
    rw [sup_comm, exc_sup_eq_sub_of_le i'] at s'
    rw [sup_comm, exc_sup_eq_sub_of_le (i.trans i')]
    linarith [excess_le_add_inf₂ N A' B, excess_le_add_inf₂ N' B A', dist_inf_eq N' A' B]

theorem mul (h' : Incl k δ X' Y') (p : 0 ≤ ε) : Incl k (ε * (1 + δ) + 2 * δ) (X * X') (Y * Y') := (h.mul_right X').trans (h'.mul_left Y) p

theorem covers [Complete Ω] (r : k.Rich) (x : X.Over k F) (y : Y.Over k F') : Covers k (2 * ε) Y X := by
  intro M m Λ l
  obtain ⟨Q, N, A, N', A', q, z, e, f, i, d, s⟩ := h.mul_right M
  have o := (x.top.mul m).mul (over_const q z)
  have o' := y.top.mul m
  rw [← hull_mul_const r (x.top.mul m).source (over_const q z) l]
  rw [← e] at o ⊢
  rw [← f] at o' d s ⊢
  have a := unnormalisedHull_le_add_inf (over_sys.1 o).1 l A A'
  grw [unnormalisedHull_mono l le_rfl i (le_refl A'), ← raw_sys_eq_unnormalisedHull, ← raw_sys_eq_unnormalisedHull, o.raw_eq_rank_mul_hull, o'.raw_eq_rank_mul_hull] at a
  rw [sup_comm, exc_sup_eq_sub_of_le i] at s
  rw [dist_inf_eq] at d
  refine le_of_mul_le_mul_left ?_ o'.pos
  simp only [rank_sys] at a d s ⊢
  have b := mul_le_mul_of_nonneg_right (excess_le_add_inf₂ N A' A) (hull_nonneg (X := sys N A) (k := k) l)
  have c := mul_le_mul_of_nonneg_left (o.hull_le l) (add_nonneg (sub_nonneg.2 (excess_mono₃ i (le_refl A'))) (exc_nonneg (N ⊓ A) A'))
  linarith [mul_le_mul_of_nonneg_left d l, mul_le_mul_of_nonneg_left s l]

end Incl

theorem incl_mul_const (X : Sys Ω) (q : k Q) (z : Q ≠ ⊥) : Incl k 0 X (X * sys Q ⊥) := (Incl.refl ..).of_mul_const q z

variable [Complete Ω]

theorem covers_mul (r : k.Rich) (x : X.Over k F) (y : Y.Over k F') : Covers k 0 (X * Y) X := fun M m Λ l => by
  simpa [mul_right_comm X Y] using hull_le_mul r (x.top.mul m).source y l

theorem incl_mul (r : k.Rich) (s : k.Swaps F) (X : Sys Ω) (y : Y.Over k F) : Incl k 0 X (X * Y) := by
  suffices Incl k 0 1 Y by simpa using this.mul_left X
  obtain ⟨N, A, rfl⟩ := Y.exists_rep
  obtain ⟨n, a, p⟩ := over_sys.1 y
  obtain ⟨C, c, l, z, -, e⟩ := r.exists_compl_in (r.swaps_iff_le_exchangeable.1 s a) n
  rw [inf_comm] at z
  refine .of_mul_const ?_ c fun z => by simp [← e, z, rk_bot] at p
  rw [one_mul]
  exact incl_sys l (by simp [z]) (by simp [excess_eq_rank_sub_rank_inf₂ C, z, e, rk_bot])

end Maass.Sys
