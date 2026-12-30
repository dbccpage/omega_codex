import Gln.GaussianModel.Foundations.Lines.Frobenius.Lift

noncomputable section
namespace GaussianFoundations.Lines.Tangent
open Metric
open Frobenius (lift disjoint_para_m)

section
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {i j : Λ} (A : Graded L i) (B : Graded L j) (T : Tripod L j) (h : i ≠ j)
  {Y U U' V E E' F F' : L} {w s δ : ℝ}

theorem le_of_disjoint (i : Λ) (d : Disjoint E U) (l : Y ≤ E) (m : Y ≤ U ⊔ V) (hE : Lies {i} E := by legs) (hU : Lies {i} U := by legs)
    (hV : Lies {i}ᶜ V := by legs) : Y ≤ V := by
  have := le_inf l m
  rw [Exact.inf_mixed {i}, d.eq_bot, bot_sup_eq] at this
  exact this.trans inf_le_right

theorem grading_ball_compl (t δ : ℝ) : A.grading (ball t δ)ᶜ = A.deg (t - δ) ⊔ A.x (t + δ) := by
  rw [← A.grading_Iic, ← A.grading_Ici, ← Grading.union, Real.ball_eq_Ioo]; congr 1; grind

theorem plane_ball (p : ℝ × ℝ) (δ) : A.plane B h (ball p δ) = A.grading (ball p.1 δ) ⊓ B.grading (ball p.2 δ) := by
  rw [← A.plane_prod B h _ _ measurableSet_ball measurableSet_ball, ball_prod_same]

theorem mem_terms {p} : p ∈ (A.plane B h).terms Y ↔ ∀ δ > 0, ¬Y ≤ A.grading (ball p.1 δ)ᶜ ⊔ B.grading (ball p.2 δ)ᶜ := by
  simp only [A.mem_terms B h, grading_ball_compl]

def parallelogram (w s δ : ℝ) : Set (ℝ × ℝ) := {p | p.1 < w} ∩ {p | s ≤ p.1 + p.2 ∧ p.1 + p.2 < s + δ}

theorem plane_parallelogram : A.plane B h (parallelogram w s δ) = A.deg w ⊓ A.strip B s (s + δ) := by
  rw [parallelogram, Grading.inter _ _ _, A.plane_deg, A.plane_strip]

variable {A T}

theorem lift_le_deg : lift A T w s δ Y ≤ A.deg w := proj_le.trans inf_le_left

theorem lift_le_other (h : i ≠ j) (l : Y ≤ V) (hV : Lies {i, j}ᶜ V := by legs) : lift A T w s δ Y ≤ V :=
  Exact.proj_le {i, j} (disjoint_para_m h) l

theorem lift_le_ball (h : i ≠ j) {a b : ℝ} (e : a + b = s + δ / 2) :
    lift A T w s δ Y ≤ A.grading (ball a (δ / 2))ᶜ ⊔ T.grading (ball b δ) := by
  rw [(A.plane_fst T.1 h).eq _ measurableSet_ball.compl, (A.plane_snd T.1 h).eq _ measurableSet_ball, ← Grading.union]
  refine proj_le.trans ((plane_parallelogram A T.1 h).ge.trans (Grading.mono _ fun p => ?_))
  simp only [parallelogram, Real.ball_eq_Ioo]; grind

theorem inf_le_lift (h : i ≠ j) {a b : ℝ} (e : a + b = s + δ / 2) (l : Y ≤ A.deg w) (m : w ≤ s) :
    Y ⊓ T.grading (ball b (δ / 4)) ≤ lift A T w s δ Y ⊔ A.grading (ball a (δ / 4))ᶜ := by
  have h₁ : A.deg w ⊓ T.grading (ball b (δ / 4)) ≤ A.grading (ball a (δ / 4))ᶜ ⊔ A.plane T.1 h (parallelogram w s δ) := by
    rw [(A.plane_fst T.1 h).eq _ measurableSet_ball.compl, (A.plane_snd T.1 h).eq _ measurableSet_ball, ← Grading.union,
      ← A.plane_deg T.1 h, ← Grading.inter _ _ _]
    refine Grading.mono _ fun p => ?_
    simp only [parallelogram, Real.ball_eq_Ioo]; grind
  have h₂ : T.m δ ⊓ (A.grading (ball a (δ / 4))ᶜ ⊔ A.plane T.1 h (parallelogram w s δ)) ≤ A.grading (ball a (δ / 4))ᶜ := by
    rw [(A.plane_fst T.1 h).eq _ measurableSet_ball.compl, ((A.plane_fst T.1 h).respects_of_lies (T.m δ) (by legs)
      measurableSet_ball.compl).inf_mixed (Grading.splits_part _ _ _), plane_parallelogram]
    exact sup_le inf_le_right ((disjoint_para_m h).symm.le_bot.trans bot_le)
  have h₃ := l.trans (T.deg_le_parallelogram A h m δ)
  rw [plane_parallelogram] at h₁ h₂
  refine le_of_mem fun y hy => ?_
  obtain ⟨x, hx, hm⟩ := mem_sup_iff_sub.1 (mem_of_le h₃ (mem_inf.1 hy).1)
  exact mem_sup_iff_sub.2 ⟨x, mem_proj'.2 ⟨hx, y, (mem_inf.1 hy).1, hm⟩,
    mem_of_le h₂ (mem_inf.2 ⟨hm, sub_mem (mem_of_le ((inf_le_inf_right _ l).trans h₁) hy) (mem_sup_right hx)⟩)⟩

variable {P : Set Λ} in
theorem reverses_ball {g : Corr L j j P} (hg : g.Reverses T T w) (t δ) :
    g (T.deg w ⊓ T.grading (ball (w - t) δ)ᶜ) (T.deg w ⊓ T.grading (ball t δ)ᶜ) := by
  have e (a b) : T.deg w ⊓ (T.deg a ⊔ T.x b) = T.deg w ⊓ T.deg a ⊔ T.deg w ⊓ T.x b := by
    simpa [Grading.union] using (T.grading.splits_part (.Iio a) (.Iio w)).inf_union (.Ici b)
  rw [grading_ball_compl, grading_ball_compl, e, e, sup_comm]
  convert g.sup (hg.x (w - t + δ)) (hg.deg (w - t - δ)) using 4 <;> ring

theorem exists_image (h : i ≠ j) {g : Corr L i i {j}} {f : Corr L j j {i}} (e : g E E') (e' : f F F') (l : Y ≤ E ⊓ F)
    (hE : Lies {i} E := by legs) (hF : Lies {j} F := by legs) : ∃ Z, Lies {i, j} Z ∧ Z ≤ E' ⊓ F' ∧ ∀ {U U' V V'},
      g (E ⊓ U) (E' ⊓ U') → f (F ⊓ V) (F' ⊓ V') → Lies {i} U ∧ Lies {i} U' ∧ Lies {j} V ∧ Lies {j} V' → (Z ≤ U' ⊔ V' ↔ Y ≤ U ⊔ V) := by
  obtain ⟨l, m⟩ := le_inf_iff.1 l
  have hE' := g.lies_one e
  have m' : g.image Y ≤ F := (g.image_le_iff_of_inf e l (g.inf_passive e F)).2 m
  refine ⟨f.image (g.image Y), by legs, le_inf ((f.image_le_iff_of_inf e' m' (f.inf_passive e' E')).2 (g.image_le e l))
    (f.image_le e' m'), fun {U U' V V'} a b ⟨_, _, _, _⟩ => ?_⟩
  rw [sup_comm, f.image_le_iff_of_inf e' m' (f.sup_passive e' b U'), sup_comm, g.image_le_iff_of_inf e l (g.sup_passive e a V)]

end

variable {N L : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r r' : N} (A : Line L r) (B : Line L r') {k l : Fin 8} {Y : L} {w : ℝ}

abbrev plane (k l : Fin 8) (h : k ≠ l := by decide) :=
  (A.tripod k).plane (B.tripod l).1 fun e => h (congrArg Prod.snd e)

variable {A B} [Infinite A.Point] [Infinite B.Point]

theorem lift_inv {a : A.Point} (ha : a ≠ 0) (h : k ≠ l) {s δ ε u : ℝ} (hδ : 0 < δ) (hε : δ ≤ ε) :
    lift (A.tripod k).1 (A.tripod l) w s δ (a⁻¹.step k (u + 2 * ε)) ≤ (A.tripod k).m u ⊔ a.step l ε := by
  refine (Frobenius.lift_mono ((a⁻¹.flag k).anti (by linarith))).trans ((Frobenius.lift_step h hδ.le a⁻¹ a (u + ε)).trans ?_)
  rw [inv_mul_cancel₀ ha]
  exact total_le_sup (A.tripod k).flag_m.anti (a.flag l).anti le_rfl

theorem exists_reverse (b : Y ≤ (A.tripod 0).deg w ⊓ (B.tripod 1).deg w) :
    ∃ Z, Lies {(r, 0), (r', 1)} Z ∧ Z ≤ (A.tripod 0).deg w ⊓ (B.tripod 1).deg w ∧
      (∀ p, p ∈ (plane A B 0 1).terms Z ↔ (w, w) - p ∈ (plane A B 0 1).terms Y) ∧
      ∀ {a : A.Point} {b : B.Point} {u v}, a ≠ 0 → b ≠ 0 → Y ≤ a.step 0 u ⊔ b.step 1 v → Z ≤ a⁻¹.step 0 u ⊔ b⁻¹.step 1 v := by
  obtain ⟨g, hg, ga⟩ := A.exists_reversal w 0 {(r', 1)}
  obtain ⟨f, hf, fb⟩ := B.exists_reversal w 1 {(r, 0)}
  obtain ⟨Z, hZ, l, H⟩ := exists_image (by legs) hg.whole hf.whole b
  refine ⟨Z, hZ, l, fun p => ?_, fun ha hb => (H (ga _ ha _) (fb _ hb _) (by and_intros <;> legs)).2⟩
  rw [mem_terms, mem_terms]
  exact forall₂_congr fun δ _ => (H (reverses_ball hg ..) (reverses_ball hf ..) (by and_intros <;> legs)).not

end GaussianFoundations.Lines.Tangent
