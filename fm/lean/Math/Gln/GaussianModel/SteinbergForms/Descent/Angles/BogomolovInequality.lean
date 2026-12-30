import Gln.GaussianModel.SteinbergForms.Descent.Angles.NarrowObjects

noncomputable section

namespace SteinbergForms.Descent.Angle
open SteinbergRankThree.Picard.Slices Angles Triangles Filter Topology Real Set Metric

variable {C : Type*} [Triangles C] {U : Set ℂ} {f : ℂ → Angles C} {a b : C → ℂ} {z : ℂ} {η ε : ℝ}

structure Family (U : Set ℂ) (f : ℂ → Angles C) (a b : C → ℂ) : Prop where
  isOpen : IsOpen U
  cuts {z : ℂ} : z ∈ U → (f z).HasCuts
  Z_eq {z : ℂ} : z ∈ U → ∀ E, (f z).Z E = a E + z * b E
  bound {z : ℂ} : z ∈ U → ∃ M > 0, ∀ E, ‖b E‖ ≤ M * (f z).mass E
  near {z : ℂ} : z ∈ U → ∀ η > 0, ∀ᶠ y in 𝓝 z, Moves (f z) (f y) (-η) η

theorem eventually_mul_norm_lt (z : ℂ) (M : ℝ) (p : 0 < η) : ∀ᶠ y in 𝓝 z, M * ‖y - z‖ < η :=
  (Continuous.tendsto' (f := fun y => M * ‖y - z‖) (by fun_prop) z 0 (by simp)).eventually_lt_const p

theorem exists_net (p : 0 < ε) : ∃ N : Finset ℂ, (∀ u ∈ N, ‖u‖ = 1) ∧ ∀ w : ℂ, ∃ u ∈ N, (u * w).re ≤ (ε - 1) * ‖w‖ := by
  obtain ⟨N, m, c⟩ := (isCompact_sphere (0 : ℂ) 1).elim_nhds_subcover (ball · ε) fun x _ => ball_mem_nhds x p
  refine ⟨N, by simpa using m, fun w => ?_⟩
  obtain ⟨v, n, e⟩ := Complex.exists_norm_eq_mul_self w
  obtain ⟨u, m, l⟩ := mem_iUnion₂.1 (c (a := -v) (by simpa))
  refine ⟨u, m, ?_⟩
  rw [mem_ball', dist_eq_norm, sub_neg_eq_add] at l
  have := ((u + v) * w).re_le_norm
  grw [norm_mul, l.le, add_mul, ← e, Complex.add_re, Complex.ofReal_re] at this
  linarith

namespace Family

section
variable (H : Family U f a b) (m : z ∈ U)
include H m

theorem add {A E Q} (T : Tri A E Q) : b E = b A + b Q ∧ a E = a A + a Q := by
  obtain ⟨y, n, ne⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := {z}ᶜ) (H.isOpen.eventually_mem m)).and self_mem_nhdsWithin).exists
  have p := (f z).Z_add T
  have q := (f y).Z_add T
  simp only [H.Z_eq m, H.Z_eq n] at p q
  have : b E = b A + b Q := mul_left_cancel₀ (sub_ne_zero.2 ne) (by linear_combination q - p)
  exact ⟨this, by linear_combination p - z * this⟩

theorem lipschitz : ∃ M > 0, ∀ y ∈ U, ∀ E, ‖(f z).Z E - (f y).Z E‖ ≤ M * ‖y - z‖ * (f z).mass E := by
  obtain ⟨M, p, l⟩ := H.bound m
  refine ⟨M, p, fun y n E => ?_⟩
  grw [H.Z_eq m, H.Z_eq n, add_sub_add_left_eq_sub, ← sub_mul, norm_mul, l, norm_sub_rev]; linarith

theorem close (p : 0 < η) : ∀ᶠ y in 𝓝 z, Close (f z) (f y) η ∧ ∀ E, (1 - η) * (f z).mass E ≤ (f y).mass E := by
  obtain ⟨M, _, l⟩ := H.lipschitz m
  filter_upwards [H.near m _ (lt_min p one_half_pos), H.isOpen.mem_nhds m, eventually_mul_norm_lt z M p, eventually_mul_norm_lt z M one_pos] with y v n x o
  have := min_le_right η (1 / 2)
  have := one_le_pi_div_two
  refine ⟨(close_of_moves (H.cuts m) v (by linarith) o (l y n)).mono (min_le_left ..), fun E => ?_⟩
  have := (f z).mass_nonneg E
  grw [← mul_mass_le (H.cuts m) v (by linarith) o.le (l y n), x]

theorem upper (p : 0 < ε) :
    ∀ᶠ y in 𝓝 z, y ≠ z → ∀ᶠ M in atTop, ∀ θ E, (1 - ε * ‖y - z‖) * (f y).mass E ≤ (seen θ * (f y).Z E).re + M * dev (f z) θ E := by
  obtain ⟨M, _, l⟩ := H.lipschitz m
  filter_upwards [H.close m one_pos, H.isOpen.mem_nhds m, eventually_mul_norm_lt z (4 * M) one_pos, eventually_mul_norm_lt z (8 * M ^ 2) p] with y v n o x ne
  have d := norm_sub_pos_iff.2 ne
  have q : 0 < 4 * M * ‖y - z‖ := by positivity
  have := one_le_pi_div_two
  have c := close_of_charge (H.cuts m) (H.cuts n) v.1 ⟨q, by linarith⟩ (by linarith) (by linarith [le_two_mul_sin ⟨q, o.le⟩]) (l y n)
  exact exists_narrow c.1 ⟨q.le, by linarith⟩ (lt_of_lt_of_le (by nlinarith) one_sub_sq_div_two_le_cos)

theorem improve {R c : ℝ} (r : 0 ≤ R) (i : c ∈ Ioo 0 1) (l : ∀ᶠ y in 𝓝 z, ∀ E, (R - c * ‖y - z‖) * ‖b E‖ ≤ (f y).mass E) :
    ∃ R' > R, ∀ E, R' * ‖b E‖ ≤ (f z).mass E := by
  obtain ⟨ε, p, s⟩ := exists_pos_mul_lt (sub_pos.2 i.2) (1 + R)
  obtain ⟨N, one, net⟩ := exists_net p
  obtain ⟨t, pt, st, G⟩ := (((Continuous.tendsto' (f := fun t => ε * t) (by fun_prop) 0 0 (by simp)).eventually_le_const one_pos).and
    (N.eventually_all.2 fun u _ => (Continuous.tendsto' (f := fun t : ℝ => z + t * u) (by fun_prop) 0 z (by simp)).eventually
      (l.and ((H.upper m p).and (H.isOpen.eventually_mem m))))).exists_gt
  obtain ⟨M, hM⟩ := (N.eventually_all.2 fun u n => (G u n).2.1 (by simp [pt.ne', ← norm_eq_zero (a := u), one u n])).exists
  have lt : R < (1 - ε * t) * (R - c * t) + t * (1 - ε) := by
    linear_combination t * s + mul_pos (mul_pos p i.1) (mul_pos pt pt)
  refine ⟨_, lt, fun E => ?_⟩
  have := r.trans lt.le
  refine (le_mass (φ := fun E => ((1 - ε * t) * (R - c * t) + t * (1 - ε)) * ‖b E‖) (H.cuts m) (Close.refl _).1 pi_pos
    (fun T => by grw [(H.add m T).1, norm_add_le, mul_add]) one_pos M 0 (fun θ E => ?_) E).trans_eq (one_mul _)
  obtain ⟨u, n, v⟩ := net (seen θ * b E)
  rw [norm_mul, norm_seen] at v
  have x := hM u n θ E
  have y := (G u n).1 E
  rw [show ‖z + t * u - z‖ = t by simp [one u n, pt.le]] at x y
  rw [show seen θ * (f (z + t * u)).Z E = seen θ * (f z).Z E + t * (u * (seen θ * b E)) by rw [H.Z_eq m, H.Z_eq (G u n).2.2]; ring,
    Complex.add_re, Complex.re_ofReal_mul] at x
  linear_combination x + mul_le_mul_of_nonneg_left y (sub_nonneg.2 st) + t * v

end

variable (H : Family (ball 0 1) f a b)
include H

theorem norm_le (E) : ‖b E‖ ≤ (f 0).mass E := by
  suffices ∀ c ∈ Ioo (0 : ℝ) 1, c * c * ‖b E‖ ≤ (f 0).mass E from
    le_of_tendsto (x := 𝓝[<] 1) ((Continuous.tendsto' (f := fun c => c * c * ‖b E‖) (by fun_prop) 1 _ (by simp)).mono_left nhdsWithin_le_nhds)
      (mem_of_superset (Ioo_mem_nhdsLT one_pos) this)
  intro c i
  have pc := i.1
  let s := {r | ∀ z ∈ closedBall (0 : ℂ) c, ∀ E, c * (r - ‖z‖) * ‖b E‖ ≤ (f z).mass E}
  suffices Icc 0 c ⊆ s by simpa using this ⟨pc.le, le_rfl⟩ 0 (by simp [pc.le]) E
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (.inter ?_ isClosed_Icc) (fun z _ E => le_trans (by simp; positivity) (mass_nonneg ..))
    fun r ⟨P, _, lt⟩ => nhdsWithin_le_nhds ((isCompact_closedBall ..).eventually_forall_of_forall_eventually fun z n => ?_)
  · simp only [s, Set.ofPred_forall]
    exact isClosed_biInter fun _ _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  have m := closedBall_subset_ball i.2 n
  obtain ⟨R, gt, l⟩ : ∃ R > c * (r - ‖z‖), ∀ E, R * ‖b E‖ ≤ (f z).mass E := by
    obtain o | o := lt_or_ge r ‖z‖
    · exact ⟨0, by nlinarith, by simp [mass_nonneg]⟩
    refine H.improve m (by nlinarith) i ?_
    filter_upwards [closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 (o.trans_lt lt))] with y n E
    grw [← P y n E]; gcongr; linear_combination c * norm_sub_norm_le y z
  obtain ⟨η, p, o, gt⟩ := ((eventually_le_nhds one_pos).and
    ((Continuous.tendsto' (f := fun η => (1 - η) * R) (by fun_prop) 0 R (by simp)).eventually_const_lt gt)).exists_gt
  filter_upwards [(Continuous.tendsto (f := fun x : ℝ × ℂ => c * (x.1 - ‖x.2‖)) (by fun_prop) (r, z)).eventually_lt_const gt,
    (continuous_snd.tendsto (r, z)).eventually (H.close m p)] with x u v E
  have := sub_nonneg.2 o
  grw [u, ← v.2, ← l, mul_assoc]

theorem norm_sub_le (m : z ∈ ball 0 1) (E) : ‖(f 0).Z E - (f z).Z E‖ ≤ ‖z‖ * (f 0).mass E := by
  grw [← H.norm_le]; simp [H.Z_eq m, H.Z_eq (mem_ball_self one_pos)]

theorem sharp (i : η ∈ Ioo 0 (π / 2)) (l : ‖z‖ < sin η) : Close (f 0) (f z) η := by
  have sub := ball_subset_ball (x := (0 : ℂ)) (sin_le_one η)
  have key {x y} (m : y ∈ ball 0 (sin η)) (c : Close (f x) (f y) (π / 2 - η)) (h : Close (f 0) (f x) η) : Close (f 0) (f y) η :=
    close_of_charge (H.cuts (by simp)) (H.cuts (sub m)) (h.trans c) i (by linarith [i.2]) (mem_ball_zero_iff.1 m) (H.norm_sub_le (sub m))
  refine (convex_ball 0 (sin η)).isPreconnected.induction₂' (fun x y => Close (f 0) (f x) η → Close (f 0) (f y) η) (fun x m => ?_) (by tauto)
    (mem_ball_self ((norm_nonneg _).trans_lt l)) (mem_ball_zero_iff.2 l) ((Close.refl _).mono i.1.le)
  filter_upwards [nhdsWithin_le_nhds (H.close (sub m) (sub_pos.2 i.2)), self_mem_nhdsWithin] with y c n using ⟨key n c.1, key m c.1.symm⟩

end Family
end SteinbergForms.Descent.Angle
