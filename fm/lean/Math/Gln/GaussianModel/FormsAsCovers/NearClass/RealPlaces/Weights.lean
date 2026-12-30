import Gln.GaussianModel.FormsAsCovers.NearClass.Archimedean.CutoffBound
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.InvariantCutoff
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Basic

namespace FormsAsCovers.Near.Copy
open Grand.Limit Filter Finset
open FormsAsCovers.Graph (IsDivisor)
open Infinity.Norm (Two)

variable {n : ℕ} {P E : Type} [Divisors P] [NormedAddCommGroup E] [NormedSpace ℝ E] {z e u v V : P → ℝ} {M C : ℝ}

theorem eventually_domLE (h : IsDivisor u) : ∀ᶠ M in atTop, DominatedSizeLE u M :=
  let ⟨M, d⟩ := h.choose_spec.exists_dominatedSizeLE; (eventually_ge_atTop M).mono fun _ => d.mono

theorem isDivisor_of_domLE (h : DominatedSizeLE u M) : IsDivisor u := h.2.imp fun _ => And.right

theorem isDivisor_clip (h : IsDivisor u) (k : IsDivisor v) : IsDivisor fun p => clip (u p) (v p) := by unfold clip; fun_prop

theorem domLE_mul_div (n : 0 ≤ z) (one : 1 ≤ M) (dz : DominatedSizeLE z M) (du : DominatedSizeLE u M) (dv : DominatedSizeLE v M) (lu : ∀ p, |u p| ≤ M * z p) (lv : ∀ p, |v p| ≤ M * z p) :
    DominatedSizeLE (u * (v / z)) (48 * M ^ 3) := by
  have ratio {u : P → ℝ} (l : ∀ p, |u p| ≤ M * z p) : z * (u / z) = u ∧ ∀ p, |(u / z) p| ≤ M :=
    ⟨funext fun p => mul_div_cancel_of_imp' fun o => by simpa [o] using l p,
      fun p => by rw [Pi.div_apply, abs_div, abs_of_nonneg (a := z p) (n p)]; exact div_le_of_le_mul₀ (n p) (by positivity) (l p)⟩
  simpa only [(ratio lu).1] using Arch.domLE_mul n one dz (ratio lu).2 (ratio lv).2 (by rwa [(ratio lu).1]) (by rwa [(ratio lv).1])

theorem exists_ratio (du : IsDivisor u) (dv : IsDivisor v) (de : IsDivisor e) (pe : 0 ≤ e) (B : ℝ) :
    ∃ V, IsDivisor V ∧ ∀ p t, |t| ≤ B → e p ≤ u p → v p = u p * t → V p = e p * t := by
  have pos p : 0 ≤ max (u p) (e p) := le_max_of_le_right (pe p)
  obtain ⟨M, ⟨one, big⟩, a, b, c⟩ := (((eventually_ge_atTop 1).and (eventually_ge_atTop |B|)).and ((eventually_domLE (du.max de)).and
    ((eventually_domLE de).and (eventually_domLE (isDivisor_clip ((du.max de).const_mul |B|) dv))))).exists
  refine ⟨_, isDivisor_of_domLE (domLE_mul_div pos one a b c (fun p => (abs_of_nonneg (pe p)).trans_le ((le_max_right ..).trans (le_mul_of_one_le_left (pos p) one)))
    fun p => (abs_clip_le (mul_nonneg (abs_nonneg B) (pos p))).trans (mul_le_mul_of_nonneg_right big (pos p))), fun p t l le eq => ?_⟩
  obtain z | q := (show 0 ≤ e p from pe p).eq_or_lt'
  · simp [z]
  replace l := abs_le.1 (l.trans (le_abs_self B))
  simp only [Pi.mul_apply, Pi.div_apply, max_eq_left le, eq, clip]
  rw [min_eq_left (by nlinarith), max_eq_right (by nlinarith), mul_div_cancel_left₀ _ (by linarith)]

theorem divisor_of_near (dz : IsDivisor z) (de : IsDivisor e) (dv : IsDivisor v) (dV : IsDivisor V) (n : ∀ p, 0 ≤ z p) (le : ∀ p, |u p| ≤ e p)
    (near : ∀ p, 0 < e p → |v p - u p| ≤ C * z p ∨ 2 * e p ≤ C * z p) (eq : ∀ p, 0 < e p → 0 < z p → V p = u p) : IsDivisor u := by
  have d := isDivisor_clip de dv
  refine (isDivisor_clip de (d.add (isDivisor_clip (dz.const_mul C) (dV.sub d)))).congr fun p => ?_
  have a := abs_le.1 (le p); have b := near p
  have c (q : 0 < e p) : C * z p = 0 ∨ V p = u p := (n p).eq_or_lt'.imp (by simp +contextual) (eq p q)
  generalize C * z p = x at b c
  simp only [clip, abs_le] at b ⊢
  clear * - a b c; grind (splits := 40)

structure IsGentle (w : E → ℝ) (M : ℝ) : Prop where
  smooth : ContDiff ℝ 2 w
  two (x) : Two w x M

theorem IsGentle.abs_le {w : E → ℝ} (h : IsGentle w M) (x) : |w x| ≤ M := by simpa using h.two x 0

theorem IsGentle.taylor {w : E → ℝ} (h : IsGentle w 1) (x y) : |w y - w x - fderiv ℝ w x (y - x)| ≤ ‖y - x‖ ^ 2 := by
  have lip t := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ w) (C := 1) (x := x) (y := t)
    (fun t _ => (h.smooth.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero t)
    (fun t _ => by rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact h.two t 2 le_rfl) trivial trivial
  rw [sq]
  exact (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le' (fun t _ => h.smooth.differentiable two_ne_zero t)
    (fun t m => (lip t).trans (by rwa [one_mul, ← mem_closedBall_iff_norm])) (by simp) (mem_closedBall_iff_norm.2 le_rfl)

theorem exists_domLE_comp {g : P → Fin n → Fin n → ℝ} (de : IsDivisor e) (pe : 0 ≤ e) (bound : ∀ p i j, |g p i j| ≤ 2) (d : ∀ i j, IsDivisor fun p => e p * g p i j) :
    ∃ M, ∀ w, IsGentle w 1 → DominatedSizeLE (fun p => e p * w (g p)) M := by
  suffices ∃ M, ∀ w, IsGentle w 1 → DominatedSizeLE (fun p => e p * (w (g p) + ∑ a : _ × _, g p a.1 a.2 ^ 2)) M from
    let ⟨M, h⟩ := this; ⟨_, fun w k => ((h w k).sub (h 0 ⟨contDiff_const, fun _ _ _ => by simp⟩)).congr fun p => by simp; ring⟩
  obtain ⟨M, de, d⟩ := ((eventually_domLE de).and (eventually_all.2 fun a : _ × _ => eventually_domLE (d a.1 a.2))).exists
  refine ⟨_, fun w h => IsOperation.dominatedSizeLE_sum (M := 5 + n * n * 6) (u := fun a : Option (Fin n × Fin n) => a.elim e fun a p => e p * g p a.1 a.2) (N := fun _ => M)
    (fun p => ?_) (by positivity) (Option.forall.2 ⟨de, d⟩)⟩
  obtain ⟨l, one, lin⟩ : ∃ l : Fin n × Fin n → ℝ, (∀ a, |l a| ≤ 1) ∧ ∀ y, fderiv ℝ w (g p) y = ∑ a, y a.1 a.2 * l a := by
    refine ⟨fun a => fderiv ℝ w (g p) (Pi.single a.1 (Pi.single a.2 1)), fun a => ((fderiv ℝ w (g p)).le_opNorm _).trans (by simpa [Pi.norm_single] using h.two (g p) 1), fun y => ?_⟩
    simp only [← smul_eq_mul, ← map_smul, ← map_sum]
    congr 1; ext i j; simp [Fintype.sum_prod_type, Pi.single_apply, ite_apply]
  have tangent q : w (g p) - ∑ a, (l a + g p a.1 a.2) * g p a.1 a.2 + ∑ a, (l a + 2 * g p a.1 a.2) * g q a.1 a.2 =
      w (g p) + (fderiv ℝ w (g p) (g q - g p) - ∑ a : _ × _, (g q - g p) a.1 a.2 ^ 2 + ∑ a : _ × _, g q a.1 a.2 ^ 2) := by
    rw [sub_add_eq_add_sub, add_sub_assoc, lin]; simp only [← sum_sub_distrib, ← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun a _ => by simp only [Pi.sub_apply]; ring)
  refine ⟨(Option.elim · (w (g p) - ∑ a, (l a + g p a.1 a.2) * g p a.1 a.2) fun a => l a + 2 * g p a.1 a.2), Option.forall.2 ⟨?_, fun a => ?_⟩, ?_⟩
  · dsimp only [Option.elim]; grw [abs_sub, h.abs_le, abs_sum_le_sum_abs, sum_le_card_nsmul _ _ 6 fun a _ => by grw [abs_mul, abs_add_le, one, bound, bound]; norm_num]; simp
  · dsimp only [Option.elim]; grw [abs_add_le, abs_mul, one, bound]; norm_num; positivity
  simp only [Fintype.sum_option, Option.elim, mul_left_comm _ (e _), ← mul_sum, mul_comm (w _ - _), ← mul_add, tangent]
  refine ⟨by simp, fun q => mul_le_mul_of_nonneg_left ?_ (pe q)⟩
  have : ‖g q - g p‖ ≤ √(∑ a : _ × _, (g q - g p) a.1 a.2 ^ 2) := by
    simp only [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    exact fun i j => Real.abs_le_sqrt (single_le_sum (f := fun a : _ × _ => (g q - g p) a.1 a.2 ^ 2) (fun _ _ => sq_nonneg _) (mem_univ (i, j)))
  linarith [(Real.le_sqrt (norm_nonneg _) (by positivity)).1 this, (abs_le.1 (h.taylor (g p) (g q))).1]

theorem exists_domLE_comp_mul {g : P → Fin n → Fin n → ℝ} (de : IsDivisor e) (du : IsDivisor u) (pu : 0 ≤ u) (le : u ≤ e) (bound : ∀ p, 0 < e p → ∀ i j, |g p i j| ≤ 2)
    (d : ∀ i j, IsDivisor fun p => e p * g p i j) : ∃ M, ∀ w, IsGentle w 1 → DominatedSizeLE (fun p => w (g p) * u p) M := by
  have pe p : 0 ≤ e p := pu.trans le p
  obtain ⟨M₀, h⟩ := exists_domLE_comp (g := fun p => if e p = 0 then 0 else g p) de pe (fun p => by split_ifs with z; exacts [by simp, bound p ((pe p).lt_of_ne' z)])
    fun i j => (d i j).congr fun p => by split_ifs with z <;> simp [z]
  obtain ⟨M, ⟨one, big⟩, a, b⟩ := (((eventually_ge_atTop 1).and (eventually_ge_atTop M₀)).and ((eventually_domLE de).and (eventually_domLE du))).exists
  refine ⟨_, fun w k => (domLE_mul_div pe one a b ((h w k).mono big) (fun p => (abs_of_nonneg (pu p)).trans_le ((le p).trans (le_mul_of_one_le_left (pe p) one)))
    fun p => by grw [abs_mul, k.abs_le, one, abs_of_nonneg (pe p), mul_comm]).congr fun p => ?_⟩
  by_cases z : e p = 0
  · simp [(pu p).antisymm' ((le p).trans z.le)]
  · simp [z, mul_comm]

end FormsAsCovers.Near.Copy
