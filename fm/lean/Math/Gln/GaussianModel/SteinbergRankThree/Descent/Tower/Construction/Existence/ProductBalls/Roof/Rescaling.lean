import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.Roof.BallRescaling
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.ProductBalls.ClassLimit

noncomputable section
namespace RankTwoForms.Hybrid.BallRoof
open GaussianFoundations GaussianFoundations.Galois Maass Multi Filter Topology NS
variable {A L : Multi} {n l : ℕ} [NeZero n] {O : Origins₃ A} {u : ℕ → ℕ} {s : Finset (Fin n)} {B : Ball}

omit [NeZero n] in
theorem hamming_pow_le₂ (O : Origins₃ A) (s : Finset (Fin n)) (B m k) : O.ham s B m ^ k ≤ O.ham s B (m * k) := by
  have (M : Multiset (SubsystemClass (MultiSurfaceFunctions n (A.gen n).k))) (r) : among M r ^ k ≤ among (k • M) (r * k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, succ_nsmul]; exact (SubsystemClass.mul_le_mul ih le_rfl).trans (among_mul_le ..)
  rw [Origins₃.ham, Origins₃.ham, mul_nsmul]
  exact (this ..).trans (among_anti _ (Nat.ceil_le.2 (by push_cast; rw [← mul_assoc]; gcongr; exact Nat.le_ceil _)))

variable (pos : ∀ i, 0 < u i)
include pos

variable (O s B) in
theorem up_whole₃ : ∀ᶠ k in 𝒮, up k (O.whole u s B) = O.whole (u * k) s B := by
  have x (j : Fin n) := (O.of j).fixed_prod B.members
  filter_upwards [eventually_all.2 fun j => up_line pos (fixed_value (x j)), slow_pos] with k e p
  rw [Origins₃.whole, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [pullback_cls pos (x j), e, pullback_cls (u := u * k) (fun i => mul_pos (pos i) (p i)) (x j)]

variable (top : Tendsto u (hyperfilter ℕ) atTop)
include top

variable (h : O.Small B) (ne : s.Nonempty)
include h ne

theorem up_ball₃ : ∀ᶠ k in 𝒮, up k (O.ball u s B) = O.ball (u * k) s B := by
  have x := eventually_countable_forall.2 fun m => eventually_imp_distrib_left.2 (up_line (Z := (O.ham s B m).sub) pos)
  filter_upwards [tendsto_rescale (x := fun m : ℕ => (m : ℝ)⁻¹ • (A.gen n).line u (O.ham s B m).sub) (fun _ => .smul (by positivity) (.cls _))
    (by simpa only [map_smul] using h.tendsto_terms ne pos top), slow_pos, slow_unit pos top, x, up_whole₃ O s B pos,
    eventually_up_neronSeveri pos (A.diag (Fun.tuples n)) (O.whole u s B)] with k t p v x w e
  rw [Varieties.scale_scale _ pos p] at t
  have := tendsto_nhds_unique_of_eventuallyEq t (h.tendsto_terms ne v.1 v.2) <| (h.eventually_fixed ne pos top).mono fun m f => by
    simp only [map_smul, ← x m f]
  rwa [map_sub, ← w, ← e, sub_right_inj] at this

theorem divisor_pow₃ (p : 0 < l) : ∀ᶠ k in 𝒮, (IsIdeal ((A.gen n).scaled (u * k) n) fun i => O.ham s B (l * u i) ^ k i) ∧
    (divisor ((A.gen n).scaled (u * k) n) fun i => O.ham s B (l * u i) ^ k i) = divisor _ fun i => O.ham s B (l * (u * k) i) := by
  filter_upwards [rescale_ideal (h.isIdeal_hamming₃ ne pos top p), slow_pos, slow_unit pos top, up_ball₃ pos top h ne] with k e q v b
  rwa [Varieties.scale_scale _ pos q, h.divisor_hamming₂ ne pos top p, map_smul, ← up, b, ← h.divisor_hamming₂ ne v.1 v.2 p] at e

theorem vol_up₃ (ξ : NS (A.scaled u n)) : ∀ᶠ k in 𝒮, ∀ a b c : ℝ,
    ((A.diag _).ns (up k ξ) + a • (A.diag _).ns (O.whole (u * k) s B) - b • O.ball (u * k) s B + c • H _).vol =
      ((A.diag _).ns ξ + a • (A.diag _).ns (O.whole u s B) - b • O.ball u s B + c • H _).vol := by
  classical
  filter_upwards [vol_rescale_add (𝓕 := (A.gen n).scaled u n) {(A.diag (Fun.tuples n)).ns (O.whole u s B), O.ball u s B, H ((A.gen n).scaled u n)} ((A.diag _).ns ξ), slow_pos, up_ball₃ pos top h ne, up_whole₃ O s B pos,
    eventually_up_neronSeveri pos (A.diag (Fun.tuples n)) (O.whole u s B), eventually_up_neronSeveri pos (A.diag (Fun.tuples n)) ξ, up_H (A.gen n) n pos] with k v p e w x y z a b c
  rw [Varieties.scale_scale _ pos p] at v
  rw [← e, ← w, ← x, ← y, ← z]
  simp only [← (up k).map_smul, ← (up k).map_add, ← (up k).map_sub]
  rw [add_sub_assoc, add_assoc]
  refine v _ (add_mem (sub_mem ?_ ?_) ?_) <;> exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

end RankTwoForms.Hybrid.BallRoof
