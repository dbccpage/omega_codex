import Gln.GaussianModel.RankTwo.Planes.Basic
import Gln.GaussianModel.Foundations.LargeExtensions.TransferFromExtension
import Gln.GaussianModel.Foundations.Limit.Main
import Gln.GaussianModel.Foundations.Limit.Swaps
import Gln.GaussianModel.Foundations.Galois.ConstantFieldAxioms

namespace RankTwoForms.Planes
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Filter Topology Lin.Sub
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {ι : Type} [Finite ι]

theorem exists_swap_seq [HasCopies L] (g) (X : ℕ → L.Sub ι) : ∃ Θ, Neutral Θ ∧ ∀ n, turn Θ (X n) = perm g (X n) := by
  have (m : ℕ) : ∃ Θ, Neutral Θ ∧ ∀ n < m, dist (turn Θ (X n)) (perm g (X n)) ≤ 1 / (m + 1) := by
    obtain ⟨θ, Θ, Y, n, -, a, b, d⟩ := HasCopies.swaps g ∅ (by simp) (by simp) (Lin.Sub.pi fun n : Fin m => X n) (1 / (m + 1)) (by positivity)
    have mem (X : L.Sub ι) (x : ι → L.M) : (fun i => θ (x i)) ∈ turn Θ X ↔ x ∈ X :=
      ⟨by rintro ⟨y, h, e⟩; simp [packAlong, a, funext_iff] at h e; convert h.2 () using 2 with i; exact θ.injective ((e i).symm.trans (h.1 i)),
        fun h => ⟨Sum.elim (x ·.1) (θ <| x ·), by simpa [packAlong, a], by simp⟩⟩
    obtain rfl : Y = Lin.Sub.pi fun n : Fin m => turn Θ (X n) := by
      ext x; obtain ⟨x, rfl⟩ := θ.surjective.comp_left x; simp [Function.comp_def, ← b, mem]
    rw [Lax.map_pi, dist_pi] at d
    refine ⟨Θ, n, fun n l => ?_⟩
    have := (Finset.single_le_sum (fun _ _ => dist_nonneg) (Finset.mem_univ (⟨n, l⟩ : Fin m))).trans d.le
    exact this
  choose Θ n d using this
  obtain ⟨L', _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) (fun _ => 1) Nat.hyperfilter_le_atTop (by simp)
  obtain ⟨φ, k, -, c⟩ := Λ.exists_ext
  obtain ⟨T, t⟩ := Λ.exists_lim (X := Θ) (.of_ht_le (C := 0) (.of_forall fun m => ⟨(n m).1, by simp [(n m).2]⟩))
  have e j : turn T (φ (X j)) = φ (perm g (X j)) := by
    have : Λ.To (fun m => turn (Θ m) (X j)) (turn T (φ (X j))) :=
      Λ.to_map _ (Λ.to_inf (.inter fun _ => Λ.to_comap _ t) (Λ.to_comap _ ((c _).left _)))
    refine dist_le_zero.1 (le_of_tendsto_of_tendsto (this.tendsto_dist (c _)) (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Λ.le_atTop) ?_)
    exact Λ.le_atTop ((eventually_gt_atTop j).mono (d · j))
  have := φ.neBot_copies k (Λ.hasSwaps_neutral fun _ => HasCopies.swaps)
  obtain ⟨c, m, h⟩ := ((φ.eventually_dom T).and (eventually_countable_forall.2 fun j =>
    (φ.eventually_dom (φ (X j))).and ((φ.eventually_fix (X j)).and (φ.eventually_fix (perm g (X j)))))).exists
  refine ⟨c T, c.neutral m (t.neutral n), fun j => ?_⟩
  obtain ⟨x, a, b⟩ := h j
  rw [← b, ← e]; unfold turn pack packAlong
  rw [c.emb.map_map, c.emb.map_inf, c.emb.map_comap, c.emb.map_left x, a, c.emb.map_inter]
  · simp only [c.emb.map_comap _ m]
  all_goals intros; in_class

theorem Rules.continuous {i : DefaultSheet} (Y : Rules W) (α) : Continuous fun x : G × Leg × Leg => Y.val ⟨x.1, x.2.1, x.2.2, α⟩ := by
  refine continuous_iff_continuousAt.2 fun x => tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun y => ?_)
    (Continuous.tendsto' (f := fun y : G × Leg × Leg => √(Y.C * (move (x.1 * y.1⁻¹) + dist x.2 y.2))) (by fun_prop) _ _ (by simp)))
  refine Real.le_sqrt_of_sq_le (Y.dist_near ((Near.of_move _).trans ?_))
  rw [Problem.translate_mk, inv_mul_cancel_right]
  exact .of_legs ((dist_eq_norm x.2.1.log y.2.1.log).ge.trans (le_max_left ..)) ((dist_eq_norm x.2.2.log y.2.2.log).ge.trans (le_max_right ..))

theorem Rules.exists_swap [HasCopies L] (Y : Rules W) (g) : ∃ Θ, Neutral Θ ∧ ∀ P : Problem, turn Θ (Y.val P) = perm g (Y.val P) := by
  have : Countable Motives.Qbar := Set.countable_univ_iff.1 ((Algebraic.countable ℚ _).mono fun x _ => (AlgebraicClosure.isAlgebraic ℚ).1 x)
  obtain ⟨u, d⟩ := TopologicalSpace.exists_dense_seq (G × Leg × Leg)
  obtain ⟨f, s⟩ := exists_surjective_nat (ℕ × Motives.Qbar × Cls)
  let X (α : _ × Cls) (x : G × Leg × Leg) := Y.val (.on α.2 x.1 x.2.1 x.2.2 α.1)
  obtain ⟨Θ, n, h⟩ := exists_swap_seq g fun n => X (f n).2 (u (f n).1)
  refine ⟨Θ, n, fun P => ?_⟩
  have c : Continuous (X (P.α, P.sheet)) := Y.continuous _
  have := d.equalizer (g := fun x => turn Θ (X (P.α, P.sheet) x)) (h := fun x => perm g (X (P.α, P.sheet) x)) (by unfold turn pack; fun_prop) (by fun_prop)
    (funext fun n => (s (n, (P.α, P.sheet))).elim fun m e => by simpa [e] using h m)
  exact congrFun this (P.B, P.s, P.w)

end RankTwoForms.Planes
