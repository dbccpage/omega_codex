import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Branches.Conjugates

noncomputable section

open Filter hiding map_sup map_inf
open Topology Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy.Branches

open scoped RealInnerProductSpace

open Metric (ball)

variable {Λ : DepthSpace} {G : Ground Λ} {D : Set ℝ → G.Sub} (Ξ : G.Position D) {V : G.Sub} {A B : Set Ξ.X}

def pairAt : Grading G.Sub (Ξ.law.prod Ξ.law) := Ξ.pair.read (onSamples G zero_ne_one).sub

theorem pairAt_prod (hA : MeasurableSet A) (hB : MeasurableSet B) :
    pairAt Ξ (A ×ˢ B) = (atSample G 0).sub (Ξ.ξ A) ⊓ (atSample G 1).sub (Ξ.ξ B) := by
  simp [pairAt, Ξ.pair_prod hA hB, onSamples, atSample]

theorem pairAt_fst (hA : MeasurableSet A) : pairAt Ξ (Prod.fst ⁻¹' A) = (atSample G 0).sub (Ξ.ξ A) := by
  simp [← prod_univ, pairAt_prod Ξ hA .univ]

theorem pairAt_snd (hA : MeasurableSet A) : pairAt Ξ (Prod.snd ⁻¹' A) = (atSample G 1).sub (Ξ.ξ A) := by
  simp [← univ_prod, pairAt_prod Ξ .univ hA]

theorem splits_other {s s' : ℕ} (ne : s' ≠ s) : (Ξ.ξ.read (atSample G s).sub).Splits ((place G s' 0).sub V) :=
  Grading.splits_of_on (fun _ _ => on_atSample (mem_singleton _)) (on_placed (by simpa) (by simp))

theorem splits_of_distance (h : ∀ {C}, MeasurableSet C → (place G 0 0).sub V ≤
    (place G 0 0).sub V ⊓ (onSamples G zero_ne_one).sub (D C) ⊔ (place G 0 0).sub V ⊓ (onSamples G zero_ne_one).sub (D Cᶜ)) :
    (Ξ.ξ.read G.tensor.left).Splits V := by
  have two (y : Ξ.X) (r : ℝ) {ε : ℝ} (pos : 0 < ε) :
      V ≤ V ⊓ G.tensor.left (Ξ.ξ (ball y r)) ⊔ V ⊓ G.tensor.left (Ξ.ξ (ball y (r - ε))ᶜ) := by
    have hO : MeasurableSet (Metric.closedBall y (ε / 2)) := measurableSet_closedBall
    have meas {C : Set ℝ} (hC : MeasurableSet C) : MeasurableSet {x : Ξ.X × Ξ.X | dist x.1 x.2 ∈ C} := measurable_dist hC
    have sp {C} (hC : MeasurableSet C) :
        (Ξ.ξ.read (atSample G 1).sub).Splits ((place G 0 0).sub V ⊓ (onSamples G zero_ne_one).sub (D C)) :=
      (splits_other Ξ zero_ne_one).inf fun A hA => by
        have := (pairAt Ξ).splits_self (meas hC) (measurable_snd hA)
        rwa [← preimage_compl, pairAt_snd Ξ hA, pairAt_snd Ξ hA.compl, pairAt, read_apply, Ξ.pair_dist hC] at this
    have le {C A} (hC : MeasurableSet C) (hA : MeasurableSet A) (sub : ∀ a b, dist a b ∈ C → dist b y ≤ ε / 2 → a ∈ A) :
        (place G 0 0).sub V ⊓ (onSamples G zero_ne_one).sub (D C) ⊓ (atSample G 1).sub (Ξ.ξ (Metric.closedBall y (ε / 2))) ≤
          (place G 0 0).sub (V ⊓ G.tensor.left (Ξ.ξ A)) := by
      have := (pairAt Ξ).mono ((meas hC).inter (measurable_snd hO)) (measurable_fst hA) fun x hx => sub _ _ hx.1 hx.2
      rw [Grading.map_inter _ (meas hC) (measurable_snd hO), pairAt_snd Ξ hO, pairAt_fst Ξ hA, pairAt, read_apply,
        Ξ.pair_dist hC] at this
      rw [map_inf, place_left_eq, inf_assoc]; exact inf_le_inf_left _ this
    have hC : MeasurableSet (Iio (r - ε / 2)) := measurableSet_Iio
    have key := ((inf_le_inf_right _ (h hC)).trans ((sp hC).sup_inf (sp hC.compl) hO).le).trans (sup_le_sup
      (le (A := ball y r) hC measurableSet_ball fun a b h h' => by
        rw [Metric.mem_ball]; linarith [dist_triangle a b y, mem_Iio.1 h])
      (le (A := (ball y (r - ε))ᶜ) hC.compl measurableSet_ball.compl fun a b h h' k => h (by
        rw [mem_Iio]; linarith [dist_triangle_right a b y, Metric.mem_ball.1 k])))
    rw [← map_sup, inf_comm, read_apply] at key
    have := relVal_eq_zero_iff.2 (le_inf inf_le_left key)
    rwa [relVal_inf_inf_of_on (on_atSample (mem_singleton _)) (on_placed (by simp) (by simp)) (on_placed (by simp) (by simp)),
      Embedding.val_sub, Ξ.ξ.val_eq hO, mul_eq_zero, or_iff_right (real_closedBall_pos _ y (half_pos pos)).ne',
      Embedding.relVal_sub, relVal_eq_zero_iff] at this
  have basis : TopologicalSpace.IsTopologicalBasis {A : Set Ξ.X | ∃ y r, A = ball y r} :=
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (by rintro _ ⟨_, _, rfl⟩; exact Metric.isOpen_ball) fun a U ha hU =>
      have ⟨r, pos, sub⟩ := Metric.isOpen_iff.1 hU a ha
      ⟨_, ⟨a, r, rfl⟩, Metric.mem_ball_self pos, sub⟩
  refine Grading.splits_of_generateFrom _ (BorelSpace.measurable_eq.trans basis.borel_eq_generateFrom) ?_
  rintro _ ⟨y, r, rfl⟩
  have eq : (ball y r)ᶜ = ⋂ n : ℕ, (ball y (r - 1 / (n + 1)))ᶜ := by
    refine subset_antisymm (subset_iInter fun n => compl_subset_compl.2 (Metric.ball_subset_ball (sub_le_self _ (by positivity))))
      fun a h lt => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (Metric.mem_ball.1 lt))
    exact mem_iInter.1 h n (Metric.mem_ball.2 (by linarith))
  rw [eq, Grading.map_iInter _ fun _ => measurableSet_ball.compl]
  exact ge_of_tendsto' (tendsto_const_nhds.sup_nhds (tendsto_const_nhds.inf_nhds (tendsto_atTop_iInf fun m n le =>
    Grading.mono _ measurableSet_ball.compl measurableSet_ball.compl (by gcongr)))) fun n => two y r (by positivity)

theorem hasDistances (splits : (Ξ.ξ.read G.tensor.left).Splits V) {z : RealFiltration G.Sub}
    (step : ∀ t, z.step t = (onSamples G zero_ne_one).sub (D (Iic (2 * (val V - t)))))
    (lim : Tendsto (runningMean fun e => .indicator ((place G 0 e).sub V ⊓ (place G 1 e).sub V)) atTop (𝓝 z)) :
    HasDistances Ξ.ξ V := by
  have cont : Continuous fun x : Ξ.X × Ξ.X => val V - dist x.1 x.2 / 2 := by fun_prop
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn cont.continuousOn
  obtain ⟨x, var, hx⟩ := (pairAt Ξ).exists_var cont.measurable fun x => hR x trivial
  obtain rfl : x = z := by
    ext t
    rw [hx, step, ← Ξ.pair_dist measurableSet_Iic, pairAt, read_apply]
    congr 2; ext; simp only [mem_setOf_eq, mem_Iic]; constructor <;> intro <;> linarith
  have test {y c} (h : ∀ e, c ≤ ⟪y, RealFiltration.indicator ((place G 0 e).sub V ⊓ (place G 1 e).sub V)⟫) : c ≤ ⟪y, x⟫ :=
    (Ground.isClosed_le_inner c y).mem_of_tendsto lim ((eventually_gt_atTop 0).mono fun n pos =>
      runningMean_mem (isConvex_le_inner c y) pos fun e _ => h e)
  have same (E e) : val (pairAt Ξ E ⊓ ((place G 0 e).sub V ⊓ (place G 1 e).sub V)) =
      val ((place G 0 0).sub V ⊓ (place G 1 0).sub V ⊓ pairAt Ξ E) := by
    have fix (g) : (move G (.refl ℕ) g).sub (pairAt Ξ E) = pairAt Ξ E := Ground.relabel_copy₂ ..
    rw [inf_comm, ← (move G (.refl ℕ) (Equiv.swap e 0).toEmbedding).val_sub]; simp only [map_inf, fix, move_place]; simp
  have le {E} (hE : MeasurableSet E) :
      val ((place G 0 0).sub V ⊓ (place G 1 0).sub V ⊓ pairAt Ξ E) ≤ ∫ x in E, val V - dist x.1 x.2 / 2 ∂Ξ.law.prod Ξ.law := by
    refine (test (y := .indicator (pairAt Ξ E)) fun e => by rw [RealFiltration.inner_indicator_indicator, same]).trans_eq ?_
    rw [((pairAt Ξ).event hE).indicator.inner_eq var, ← integral_indicator hE]
    congr 1; ext a; by_cases h : a ∈ E <;> simp [h]
  have total := test (y := .const (-1)) (c := -val ((place G 0 0).sub V ⊓ (place G 1 0).sub V)) fun e => by
    rw [RealFiltration.inner_comm, RealFiltration.inner_const_right, RealFiltration.mean_indicator]
    simpa using (same univ e).le
  rw [RealFiltration.inner_comm, RealFiltration.inner_const_right, var.mean_eq] at total
  have each (s s') : (Ξ.ξ.read (atSample G s).sub).Splits ((place G s' 0).sub V) := by
    obtain rfl | ne := eq_or_ne s' s
    · intro A hA
      simpa only [read_apply, map_sup, map_inf, place_left_eq] using (place G s' 0).sub_le_sub.2 (splits hA)
    · exact splits_other Ξ ne
  have both (s) : (pairAt Ξ).Splits ((place G s 0).sub V) := Grading.splits_of_generateFrom _ Grading.prod_eq_generateFrom_sides <| by
    rintro _ (⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩)
    · rw [← preimage_compl, pairAt_fst Ξ hA, pairAt_fst Ξ (.compl hA)]; exact each 0 s hA
    · rw [← preimage_compl, pairAt_snd Ξ hA, pairAt_snd Ξ (.compl hA)]; exact each 1 s hA
  refine ⟨splits, fun {A B} hA hB => ?_⟩
  have hE := hA.prod hB
  simp only [map_inf, place_left_eq]
  rw [inf_inf_inf_comm, ← pairAt_prod Ξ hA hB, inf_comm]
  linarith [le hE, le hE.compl, ((both 0).inf (both 1)).val_add hE,
    integral_add_compl (μ := Ξ.law.prod Ξ.law) hE (integrable_of_continuous cont)]

end FontaineMazurTheory.Monodromy.Branches
