import Gln.GaussianModel.Foundations.Lines.Graph.Main
import Gln.GaussianModel.Foundations.Lines.Points.Main

namespace GaussianFoundations.Lines.Frobenius

section
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {i j : Λ} (G : Graded L i) (T : Tripod L j) {X Y Z V : L} {w s δ : ℝ}

abbrev para (w s δ : ℝ) : L := G.deg w ⊓ G.strip T.1 s (s + δ)

def lift (w s δ : ℝ) (Y : L) : L := proj (para G T w s δ) (T.m δ) Y

variable {G T}

theorem lies_lift {S} (hi : i ∈ S) (hj : j ∈ S) (h : Lies S Y) : Lies S (lift G T w s δ Y) := by unfold lift; legs
macro_rules | `(tactic| lies_rule) => `(tactic| apply lies_lift)

theorem lift_le : lift G T w s δ Y ≤ para G T w s δ := proj_le
@[gcongr] theorem lift_mono (h : Y ≤ Z) : lift G T w s δ Y ≤ lift G T w s δ Z := proj_mono h
theorem inf_le_lift₂ : Y ⊓ para G T w s δ ≤ lift G T w s δ Y := inf_le_inf_right _ le_sup_left

theorem disjoint_para_m (h : i ≠ j) : Disjoint (para G T w s δ) (T.m δ) :=
  (T.disjoint_strip_snd G h (by simp)).mono_left inf_le_right

theorem le_lift_sup (h : i ≠ j) (l : w ≤ s) (hY : Y ≤ G.deg w) : Y ≤ lift G T w s δ Y ⊔ T.m δ :=
  le_sup_left.trans (proj_sup_ker' (hY.trans (T.deg_le_parallelogram G h l δ))).ge

theorem lift_le_sup (l : Y ≤ X ⊔ V) (hX : Lies {i, j} X := by legs) (hV : Lies {i, j}ᶜ V := by legs) :
    lift G T w s δ Y ≤ lift G T w s δ X ⊔ V := by
  refine (lift_mono l).trans ?_
  rw [lift, proj, sup_right_comm, inf_comm, Exact.inf_mixed {i, j}]
  exact sup_le_sup (inf_comm ..).le inf_le_right

theorem lift_grading (h : i ≠ j) (I : Set ℝ) (hI : MeasurableSet I := by borel) : lift G T w s δ (G.grading I) ≤ G.grading I := by
  have m := G.plane_fst T.1 h
  rw [m.eq I]
  refine Grading.Splits.proj_le_part ?_ (m.respects_of_lies (T.m δ) (by legs) hI) (disjoint_para_m h) le_rfl
  rw [para, ← G.plane_deg T.1 h, ← G.plane_strip T.1 h]
  exact (Grading.splits_part _ _ _).inf (Grading.splits_part _ _ _)

end

variable {N L : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r : N} {A : Line L r} {k l : Fin 8} {w s δ : ℝ}

theorem lift_step [Infinite A.Point] (h : k ≠ l) (hδ : 0 ≤ δ) (a b : A.Point) (c : ℝ) :
    lift (A.tripod k).1 (A.tripod l) w s δ (a.step k (c + δ)) ≤ total ((a * b).step k) (b.step l) c := by
  have ne : (r, k) ≠ (r, l) := by legs
  obtain rfl | ha := eq_or_ne a 0
  · refine le_trans (le_inf ?_ (by simp [(b.flag l).top])) (le_total_of_eq _ _ (add_zero c))
    refine (lift_mono ((A.tripod k).flag_x.anti (le_add_of_nonneg_right hδ))).trans ?_
    simpa using lift_grading (G := (A.tripod k).1) (T := A.tripod l) ne (Set.Ici c)
  set X := lift (A.tripod k).1 (A.tripod l) w s δ (a.step k (c + δ))
  obtain hc | hc := le_total w c
  · refine le_trans (disjoint_para_m ne lift_le ?_) bot_le
    refine (le_inf (lift_le.trans inf_le_left) proj_le_sup).trans ?_
    rw [Exact.inf_mixed {(r, k)}]
    exact sup_le ((((a.graded k).isCompl w).disjoint.mono_right ((a.flag k).anti (by linarith))).le_bot.trans bot_le) inf_le_right
  obtain ⟨D, box, d⟩ := Line.exists_affine ha 0 h
  have d₀ := d ha.symm zero_ne_one (by simp) (by simp)
  have d₁ := d ha one_ne_zero (by simp) (by simp)
  have l₀ : X ≤ (A.tripod k).strip (A.tripod l).1 s (s + δ) := lift_le.trans inf_le_right
  have : X ≤ D c := (proj_eq_bot (d₀.isCompl c)).1 <| le_bot_iff.1 <| disjoint_para_m (G := (A.tripod k).1) (T := A.tripod l) ne
    (le_inf (proj_le.trans ((A.tripod k).mono hc)) (le_inf (d₀.rem_total_deg c (l₀.trans inf_le_left)) (d₀.rem_total_x c (l₀.trans inf_le_right))))
    ((proj_mono proj_le_sup).trans (d₁.rem_x c δ))
  exact this.trans ((((a * b).graded k).box_iff (b.graded l) ne).1 (add_zero (a * b) ▸ box b) c)

end GaussianFoundations.Lines.Frobenius
