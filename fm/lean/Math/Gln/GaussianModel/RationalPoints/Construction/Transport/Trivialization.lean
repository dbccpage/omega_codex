import Gln.GaussianModel.RationalPoints.Construction.Transport.Means

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport.Scene
open Filter Finset SlopeInstability Plane Topology
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {e : c.spectrum.N} {D : ℝ} {S : Scene k e D}
  {t : Fin 2 → ℤ}

namespace General
variable (h : S.General)
include h

theorem exists_stage_fibres_few (t) : ∃ δ, S.layout.Small 2 δ ∧ ∀ n (j : S.J n), 0 ≤ δ n j ∧ ∀ twist (d : ℤ), (∀ ω, (onLine ω t twist).deg = d) →
    ((S.seat n j.1).setting.fibres (S.seat n j.1).point j.2 (j.2 + 1) twist).HasSectionUpperBound t (S.layout.size n j) (d + (S.seat n j.1).setting.slope j.2 t) (δ n j) := by
  obtain ⟨θ, loss⟩ := S.exists_loss (singleton t)
  choose δ pos le few using fun n m => (h n m).existsSectionBounds t (θ n)
  have small := small_of_le (δ := δ) pos le (((loss t (by simp)).const 1000).of_eq fun _ _ => (mul_div_assoc ..).symm)
  exact ⟨_, small, fun n j => ⟨pos n j.1 j.2.1, few n j.1 j.2.1 j.2.2⟩⟩

theorem exists_many (short : t 0 ^ 2 + t 1 ^ 2 ≤ 2) (a) : ∃ (δ K : ∀ n, S.J n → ℝ) (u : ℕ → ℝ), (∀ n j, 0 ≤ δ n j) ∧ S.layout.Small 2 δ ∧
    Tendsto u (hyperfilter ℕ) (𝓝 (D * ‖∑ i, (t i : ℝ) • (whole e a i).1‖ ^ 2 / ‖e‖ ^ 2)) ∧ (∀ n, S.layout.sum n (K n) / S.unit n ^ 2 ≤ u n) ∧ ∀ n j,
      let s := S.seat n j.1
      let x := ShiftEquivariantMap.ofMatrix e.ideal s.L (whole e a)
      (S.layout.fibres n j).Many t (S.layout.size n j) (δ n j) (adding s.ω.toSheaf S.base x ((s.setting.chern j.2).1 x)) (K n j) := by
  obtain ⟨θ, loss⟩ := S.exists_loss (singleton t)
  obtain ⟨ε, tiny⟩ := S.exists_tiny
  choose δ K pos le high many using fun n m => (h n m).many t a (θ n) (ε n) short
  have small := small_of_le (δ := δ) pos le ((((loss t (by simp)).const 1000).add tiny).of_eq fun _ _ => by rw [add_div, mul_div_assoc])
  have lim := (((S.tends_views (S.flat.disc_mixed (whole e a) t)).add (((S.tends_views (S.flat.error (.inr t))).add
    (S.tends_views (S.flat.error (.inl (whole e a))))).const 2⁻¹)).add ((((S.tends_views (S.flat.instability (.inr t))).add (S.tends_size.mul (S.tendsto_inv.pow 2))).add
      (S.tends_views (S.flat.instability (.inl (whole e a))))).const 1000)).add tiny
  simp only [zero_pow two_ne_zero, zero_mul, mul_zero, add_zero] at lim
  refine ⟨fun n j => δ n j.1 j.2, fun n j => K n j.1 j.2, _, fun n j => pos n j.1 j.2.1, small, lim, fun n => ?_, fun n j => many n j.1 j.2.1 j.2.2⟩
  refine (sum_pieces_le (δ := K) high n).trans (sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (by positivity))
  have : (S.seat n m).setting.disc _ _ ≤ _ :=
    sub_le_iff_le_add.1 (le_of_abs_le (View.abs_disc_sub_le _ ((S.seat n m).lifts_dir t) ((S.seat n m).lifts_one_inl_ofMatrix (whole e a))))
  grw [this, PackedEnsembleMember.instability_lifts _ (PackedEnsembleMember.lifts_dir ..), PackedEnsembleMember.instability_lifts _ (PackedEnsembleMember.lifts_one_inl_ofMatrix ..), View.disc_comm]
  apply le_of_eq; field_simp; ring

theorem level (short : t 0 ^ 2 + t 1 ^ 2 ≤ 2) (one : ∃ j, t j = 1) : S.layout.Level t where
  one := one
  existsSmallFibreBound := (h.exists_stage_fibres_few t).imp fun δ few => ⟨few.1, fun n j ω ξ F _ z N a i v => ((few.2 n j).2 _ _ (deg_centringLineBundle _ t) a i v).trans <| by
    have := centringDegree_add_le t ((S.seat n j.1).setting.slope_mem j.2)
    exact add_le_add_left (mul_le_mul_of_nonneg_left (max_le_max (add_le_add_right this _) le_rfl) ((S.seat n j.1).chain.rank_nonneg _)) _⟩
  many := let ⟨δ, _, _, pos, small, _, _, many⟩ := h.exists_many short 0
    ⟨δ, small, fun n j => ⟨pos n j, _, _, adding_le .., many n j⟩⟩

theorem trivial : S.layout.Trivial where
  first := h.level (by simp) ⟨0, rfl⟩
  second := h.level (by simp) ⟨1, rfl⟩
  diff := h.level (by simp) ⟨0, rfl⟩
  surface := by
    obtain ⟨θ, loss⟩ := S.exists_loss Setting.cuts
    obtain ⟨ε, tiny⟩ := S.exists_tiny
    choose δ pos le surface using fun n m => (h n m).surface (θ n) (ε n)
    have disc n m : (S.seat n m).setting.disc _ _ ≤ _ :=
      sub_le_iff_le_add.1 (le_of_abs_le (View.abs_disc_sub_le _ ((S.seat n m).lifts_dir ![1, -1]) ((S.seat n m).lifts_dir ![0, 1])))
    refine ⟨_, small_of_le pos (fun n m => (le n m).trans (add_le_add_left (add_le_add_left (div_le_div_of_nonneg_right (disc n m) (by positivity)) _) _)) ?_,
      fun n j => surface n j.1 j.2 j.2.2⟩
    refine ((((S.tends_views (S.flat.disc_vectors ![1, -1] ![0, 1])).add (((S.tends_views (S.flat.error (.inr ![1, -1]))).add
      (S.tends_views (S.flat.error (.inr ![0, 1])))).const 2⁻¹)).add ((Tends.sum Setting.cuts fun t m => (((loss t m).add ((S.tends_views (S.flat.instability (.inr t))).add
        (S.tends_size.mul (S.tendsto_inv.pow 2)))).of_eq (g := fun n m => ((S.seat n m).setting.loss t (θ n * S.unit n ^ 2) +
          ((S.seat n m).setting.instability ((S.seat n m).setting.dir t) + (S.seat n m).setting.size) / S.unit n ^ 2) / S.unit n ^ 2) fun n m => ?_)).const 10000)).add tiny).of_eq
            fun n m => ?_
    · rw [PackedEnsembleMember.instability_lifts _ (PackedEnsembleMember.lifts_dir ..)]; field_simp
    · rw [← Finset.sum_div]; generalize ∑ t ∈ Setting.cuts, (_ : ℝ) = r; field_simp; ring

end General
end GaussianFoundations.Points.Construction.Transport.Scene
