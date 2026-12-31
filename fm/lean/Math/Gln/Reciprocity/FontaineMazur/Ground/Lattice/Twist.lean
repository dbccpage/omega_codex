import Gln.Reciprocity.FontaineMazur.Ground.Bundle
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Depth

noncomputable section

open Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Bundle.Lat

variable {Λ : DepthSpace} {E : Bundle Λ} {Y Z Y' Z' : E.Lat} {δ δ' η : Λ}

@[gcongr] theorem vadd_le_vadd (h : δ ≤ δ') (h' : Y ≤ Z) : δ +ᵥ Y ≤ δ' +ᵥ Z :=
  calc δ +ᵥ Y ≤ δ' +ᵥ Y := inf_eq_left.1 (by rw [← inf_vadd, inf_eq_left.2 h])
    _ ≤ δ' +ᵥ Z := inf_eq_left.1 (by rw [← vadd_inf, inf_eq_left.2 h'])

@[simp] theorem vadd_le_vadd_iff : δ +ᵥ Y ≤ δ +ᵥ Z ↔ Y ≤ Z :=
  ⟨fun h => by simpa using vadd_le_vadd (le_refl (-δ)) h, vadd_le_vadd le_rfl⟩

theorem neg_vadd_le_iff : -δ +ᵥ Y ≤ Z ↔ Y ≤ δ +ᵥ Z := by rw [← vadd_le_vadd_iff (δ := δ), vadd_neg_vadd]

theorem le_neg_vadd_iff : Y ≤ -δ +ᵥ Z ↔ δ +ᵥ Y ≤ Z := by rw [← vadd_le_vadd_iff (δ := δ), vadd_neg_vadd]

theorem le_vadd (h : 0 ≤ δ) (Y : E.Lat) : Y ≤ δ +ᵥ Y := by simpa using vadd_le_vadd h (le_refl Y)

theorem neg_vadd_le (h : 0 ≤ δ) (Y : E.Lat) : -δ +ᵥ Y ≤ Y := neg_vadd_le_iff.2 (le_vadd h Y)

variable (E) in
@[simps! apply] def twistIso (δ : Λ) : E.Lat ≃o E.Lat := ⟨AddAction.toPerm δ, vadd_le_vadd_iff⟩

theorem vadd_sup (δ : Λ) (Y Z : E.Lat) : δ +ᵥ (Y ⊔ Z) = (δ +ᵥ Y) ⊔ (δ +ᵥ Z) := (twistIso E δ).map_sup Y Z

theorem sup_vadd (δ δ' : Λ) (Y : E.Lat) : (δ ⊔ δ') +ᵥ Y = (δ +ᵥ Y) ⊔ (δ' +ᵥ Y) := by
  refine (eq_of_le_of_val_le (sup_le (vadd_le_vadd le_sup_left le_rfl) (vadd_le_vadd le_sup_right le_rfl)) ?_).symm
  have := val_sup_add_val_inf (δ +ᵥ Y) (δ' +ᵥ Y)
  simp only [← inf_vadd, val_vadd] at this ⊢
  linear_combination E.dim * size_sup_add_size_inf δ δ' - this

@[simp] theorem relVal_vadd (δ : Λ) (Y Z : E.Lat) : relVal (δ +ᵥ Y) (δ +ᵥ Z) = relVal Y Z := by simp [relVal, ← vadd_inf]

@[simp] theorem dist_vadd (δ : Λ) (Y Z : E.Lat) : dist (δ +ᵥ Y) (δ +ᵥ Z) = dist Y Z := by simp only [dist_eq_relVal_add_relVal, relVal_vadd]

theorem dist_vadd_left (δ δ' : Λ) (Y : E.Lat) : dist (δ +ᵥ Y) (δ' +ᵥ Y) = ‖δ - δ'‖ * E.dim := by
  rw [MetricLattice.dist_eq, ← sup_vadd, ← inf_vadd, val_vadd, val_vadd, norm_sub_rev, norm_eq_size_abs,
    ← sup_sub_inf_eq_abs_sub, size_sub]
  ring

theorem relVal_le_of_le_vadd (hδ : 0 ≤ δ) (h : Y ≤ δ +ᵥ Z) : relVal Y Z ≤ size δ * E.dim :=
  (relVal_mono h le_rfl).trans (by simp [relVal_of_ge (le_vadd hδ Z)])

theorem continuous_twist : Continuous fun p : Λ × E.Lat => p.1 +ᵥ p.2 :=
  continuous_prod_of_continuous_lipschitzWith _ E.dim.toNNReal
    (fun δ => (Isometry.of_dist_eq (dist_vadd (E := E) δ)).continuous)
    fun Y => .of_dist_le' fun δ δ' => by simp [dist_vadd_left, dist_eq_norm, mul_comm]

instance : ContinuousVAdd Λ E.Lat := ⟨continuous_twist⟩

theorem le_of_disjoint (disj : δ ⊓ η = 0) (h : Y ≤ δ +ᵥ Z) (h' : Y ≤ η +ᵥ Z) : Y ≤ Z := by
  simpa only [← inf_vadd, disj, zero_vadd] using le_inf h h'

theorem BoundedBy.mono (h : Y.BoundedBy δ) (le : δ ≤ δ') : Y.BoundedBy δ' :=
  ⟨h.1.trans le, (vadd_le_vadd (neg_le_neg le) le_rfl).trans h.2, h.3.trans (vadd_le_vadd le le_rfl)⟩

theorem boundedBy_o (h : 0 ≤ δ) : E.o.BoundedBy δ := ⟨h, neg_vadd_le h _, le_vadd h _⟩

theorem BoundedBy.sup (h : Y.BoundedBy δ) (h' : Z.BoundedBy δ) : (Y ⊔ Z).BoundedBy δ :=
  ⟨h.1, h.2.trans le_sup_left, sup_le h.3 h'.3⟩

theorem BoundedBy.inf (h : Y.BoundedBy δ) (h' : Z.BoundedBy δ) : (Y ⊓ Z).BoundedBy δ :=
  ⟨h.1, le_inf h.2 h'.2, inf_le_left.trans h.3⟩

theorem BoundedBy.vadd (h : Y.BoundedBy δ) (η : Λ) : (η +ᵥ Y).BoundedBy (|η| + δ) := by
  refine ⟨add_nonneg (abs_nonneg η) h.1, ?_, ?_⟩
  · rw [neg_add, add_vadd]; exact vadd_le_vadd (neg_le.1 (neg_le_abs η)) h.2
  · rw [add_vadd]; exact vadd_le_vadd (le_abs_self η) h.3

theorem BoundedBy.abs_val_le (h : Y.BoundedBy δ) : |val Y| ≤ size δ * E.dim :=
  abs_le.2 ⟨by simpa using val_mono h.2, by simpa using val_mono h.3⟩

theorem BoundedBy.le_vadd (h : Y.BoundedBy δ) (h' : Z.BoundedBy η) : Y ≤ (δ + η) +ᵥ Z := by
  rw [add_vadd]; exact h.3.trans (vadd_le_vadd le_rfl (neg_vadd_le_iff.1 h'.2))

theorem BoundedBy.eq_o (h : Y.BoundedBy 0) : Y = E.o := le_antisymm (by simpa using h.3) (by simpa using h.2)

theorem eventually_boundedBy (Y : E.Lat) : ∀ᶠ δ in atTop, Y.BoundedBy δ :=
  let ⟨δ, h⟩ := Y.exists_boundedBy
  (eventually_ge_atTop δ).mono fun _ => h.mono

theorem exists_boundedBy₄ (A B C D : E.Lat) :
    ∃ δ, A.BoundedBy δ ∧ B.BoundedBy δ ∧ C.BoundedBy δ ∧ D.BoundedBy δ :=
  (A.eventually_boundedBy.and (B.eventually_boundedBy.and
    (C.eventually_boundedBy.and D.eventually_boundedBy))).exists

theorem exists_le_vadd (Y Z : E.Lat) : ∃ δ : Λ, 0 ≤ δ ∧ Y ≤ δ +ᵥ Z :=
  let ⟨_, h⟩ := Y.exists_boundedBy
  let ⟨_, h'⟩ := Z.exists_boundedBy
  ⟨_, add_nonneg h.1 h'.1, h.le_vadd h'⟩

instance instInhabited : Inhabited E.Lat := ⟨E.o⟩

section

variable {ι : Type*} [Nonempty ι] [Preorder ι] [IsDirectedOrder ι] {u : ι → E.Lat}

private theorem cauchy_of_monotone {L : Type*} [Lattice L] [MetricLattice L] {u : ι → L} {b : L}
    (mono : Monotone u) (le : ∀ i, u i ≤ b) : Cauchy (map u atTop) := by
  have bdd : BddAbove (range fun i => val (u i)) := ⟨val b, forall_mem_range.2 fun i => val_mono (le i)⟩
  refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε pos => ?_⟩
  obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ i, val (u i)) (half_pos pos))
  refine ⟨{x | dist (u i) x < ε / 2}, (eventually_ge_atTop i).mono fun j h => ?_, fun x hx y hy => ?_⟩
  · change dist (u i) (u j) < ε / 2
    rw [dist_of_le (mono h)]
    linarith [le_ciSup bdd j]
  · linarith [dist_triangle_left x y (u i), hx.out, hy.out]

theorem exists_tendsto_of_monotone (mono : Monotone u) (le : ∀ i, u i ≤ Y) :
    ∃ Z, Tendsto u atTop (𝓝 Z) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨Z, -, h⟩ := isComplete_Icc (u i) Y _ (cauchy_of_monotone mono le)
    (tendsto_principal.2 ((eventually_ge_atTop i).mono fun j h => ⟨mono h, le j⟩))
  exact ⟨Z, h⟩

theorem exists_tendsto_of_antitone (anti : Antitone u) (le : ∀ i, Y ≤ u i) :
    ∃ Z, Tendsto u atTop (𝓝 Z) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨Z, -, h⟩ := isComplete_Icc Y (u i) (map u atTop)
    (cauchy_of_monotone (L := E.Latᵒᵈ) (b := OrderDual.toDual Y) anti.dual_right le)
    (tendsto_principal.2 ((eventually_ge_atTop i).mono fun j h => ⟨le j, anti h⟩))
  exact ⟨Z, h⟩

end

private theorem exists_tendsto_atBot {ι : Type*} [Nonempty ι] [Preorder ι] [IsCodirectedOrder ι] {u : ι → E.Lat}
    (mono : Monotone u) (le : ∀ i, Y ≤ u i) : ∃ Z, Tendsto u atBot (𝓝 Z) :=
  exists_tendsto_of_antitone (ι := ιᵒᵈ) (Y := Y) mono.dual_left le

theorem exists_isLUB_mem_closure {s : Set E.Lat} (ne : s.Nonempty) (bdd : BddAbove s)
    (dir : DirectedOn (· ≤ ·) s) : ∃ Y ∈ closure s, IsLUB s Y := by
  have := ne.to_subtype
  have : IsDirectedOrder s := ⟨dir.directed_val⟩
  obtain ⟨Y, hY⟩ := bdd
  have mono : Monotone ((↑) : s → E.Lat) := fun _ _ h => h
  obtain ⟨Z, h⟩ := exists_tendsto_of_monotone mono fun i => hY i.2
  exact ⟨Z, mem_closure_of_tendsto h (.of_forall fun i => i.2), by simpa using isLUB_of_tendsto_atTop mono h⟩

theorem exists_isGLB_mem_closure {s : Set E.Lat} (ne : s.Nonempty) (bdd : BddBelow s)
    (dir : DirectedOn (· ≥ ·) s) : ∃ Y ∈ closure s, IsGLB s Y := by
  have := ne.to_subtype
  have : IsCodirectedOrder s := ⟨dir.directed_val⟩
  obtain ⟨Y, hY⟩ := bdd
  have mono : Monotone ((↑) : s → E.Lat) := fun _ _ h => h
  obtain ⟨Z, h⟩ : ∃ Z, Tendsto ((↑) : s → E.Lat) atBot (𝓝 Z) :=
    exists_tendsto_atBot (Y := Y) mono fun i => hY i.2
  exact ⟨Z, mem_closure_of_tendsto h (.of_forall fun i => i.2), by simpa using isGLB_of_tendsto_atBot mono h⟩

theorem exists_isLUB {s : Set E.Lat} (ne : s.Nonempty) (bdd : BddAbove s) : ∃ Y, IsLUB s Y := by
  obtain ⟨Y, -, h⟩ := exists_isLUB_mem_closure (ne.mono subset_supClosure)
    (by simpa only [BddAbove, upperBounds_supClosure] using bdd) supClosed_supClosure.directedOn
  exact ⟨Y, isLUB_supClosure.1 h⟩

theorem exists_isGLB {s : Set E.Lat} (ne : s.Nonempty) (bdd : BddBelow s) : ∃ Y, IsGLB s Y :=
  (exists_isLUB bdd ne.bddAbove_lowerBounds).imp fun _ => isLUB_lowerBounds.1

instance (priority := 90) : ConditionallyCompleteLattice E.Lat where
  __ := E.latLattice
  sSup s := Classical.epsilon (IsLUB s)
  sInf s := Classical.epsilon (IsGLB s)
  isLUB_csSup _ ne bdd := Classical.epsilon_spec (exists_isLUB ne bdd)
  isGLB_csInf _ ne bdd := Classical.epsilon_spec (exists_isGLB ne bdd)

theorem supConvergenceClass : SupConvergenceClass E.Lat := by
  refine ⟨fun Y s hY => ?_⟩
  rcases eq_or_neBot (atTop : Filter s) with h | h
  · simp [h]
  obtain ⟨_, _⟩ := atTop_neBot_iff.1 h
  have mono : Monotone ((↑) : s → E.Lat) := fun _ _ h => h
  obtain ⟨Z, h⟩ := exists_tendsto_of_monotone mono fun i => hY.1 i.2
  rwa [hY.unique (b := Z) (by simpa using isLUB_of_tendsto_atTop mono h)]

theorem infConvergenceClass : InfConvergenceClass E.Lat := by
  refine ⟨fun Y s hY => ?_⟩
  rcases eq_or_neBot (atBot : Filter s) with h | h
  · simp [h]
  obtain ⟨_, _⟩ := atBot_neBot_iff.1 h
  have mono : Monotone ((↑) : s → E.Lat) := fun _ _ h => h
  obtain ⟨Z, h⟩ : ∃ Z, Tendsto ((↑) : s → E.Lat) atBot (𝓝 Z) :=
    exists_tendsto_atBot (Y := Y) mono fun i => hY.1 i.2
  rwa [hY.unique (b := Z) (by simpa using isGLB_of_tendsto_atBot mono h)]

attribute [instance] supConvergenceClass infConvergenceClass

theorem val_sup_vadd_add_le (Y Z : E.Lat) (δ : Λ) {α β : Λ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    val (Y ⊔ ((δ + α) +ᵥ Z)) + val (Y ⊔ ((δ + β) +ᵥ Z)) ≤
      val (Y ⊔ ((δ + α + β) +ᵥ Z)) + val (Y ⊔ (δ +ᵥ Z)) := by
  have h := val_sup_add_val_inf (Y ⊔ ((δ + α + β) +ᵥ Z)) (α +ᵥ (Y ⊔ (δ +ᵥ Z)))
  have h₁ : α +ᵥ (Y ⊔ ((δ + β) +ᵥ Z)) ≤ Y ⊔ ((δ + α + β) +ᵥ Z) ⊔ (α +ᵥ (Y ⊔ (δ +ᵥ Z))) := by
    rw [vadd_sup, vadd_sup, vadd_vadd, show α + (δ + β) = δ + α + β by abel]
    exact sup_le (le_sup_of_le_right le_sup_left) (le_sup_of_le_left le_sup_right)
  have h₂ : Y ⊔ ((δ + α) +ᵥ Z) ≤ (Y ⊔ ((δ + α + β) +ᵥ Z)) ⊓ (α +ᵥ (Y ⊔ (δ +ᵥ Z))) := by
    rw [vadd_sup, vadd_vadd, add_comm α]
    exact le_inf (sup_le_sup_left (vadd_le_vadd (le_add_of_nonneg_right hβ) le_rfl) _)
      (sup_le_sup_right (le_vadd hα Y) _)
  have h₁ := val_mono h₁
  rw [val_vadd] at h h₁
  linarith [val_mono h₂]

theorem val_sup_vadd_modular (Y Z : E.Lat) (δ η : Λ) :
    val (Y ⊔ ((δ ⊔ η) +ᵥ Z)) + val (Y ⊔ ((δ ⊓ η) +ᵥ Z)) = val (Y ⊔ (δ +ᵥ Z)) + val (Y ⊔ (η +ᵥ Z)) := by
  apply le_antisymm
  · rw [← val_sup_add_val_inf (Y ⊔ (δ +ᵥ Z)), sup_vadd, inf_vadd, ← sup_sup_distrib_left]
    exact add_le_add le_rfl (val_mono sup_inf_le)
  · have := val_sup_vadd_add_le Y Z (δ ⊓ η) (sub_nonneg.2 (inf_le_left : δ ⊓ η ≤ δ))
      (sub_nonneg.2 (inf_le_right : δ ⊓ η ≤ η))
    rwa [add_sub_cancel, add_sub_cancel, ← add_sub_assoc, ← inf_add_sup δ η, add_sub_cancel_left] at this

theorem sup_inf_vadd (Y Z : E.Lat) (δ η : Λ) : Y ⊔ ((δ ⊓ η) +ᵥ Z) = (Y ⊔ (δ +ᵥ Z)) ⊓ (Y ⊔ (η +ᵥ Z)) := by
  refine eq_of_le_of_val_le (by rw [inf_vadd]; exact sup_inf_le) ?_
  have := val_sup_add_val_inf (Y ⊔ (δ +ᵥ Z)) (Y ⊔ (η +ᵥ Z))
  rw [← sup_sup_distrib_left, ← sup_vadd] at this
  linarith [val_sup_vadd_modular Y Z δ η]

theorem inf_sup_vadd (Y Z : E.Lat) (δ η : Λ) : Y ⊓ ((δ ⊔ η) +ᵥ Z) = Y ⊓ (δ +ᵥ Z) ⊔ Y ⊓ (η +ᵥ Z) := by
  refine (eq_of_le_of_val_le (by rw [sup_vadd]; exact le_inf_sup) ?_).symm
  have := val_sup_add_val_inf (Y ⊓ (δ +ᵥ Z)) (Y ⊓ (η +ᵥ Z))
  rw [← inf_inf_distrib_left, ← inf_vadd] at this
  have m := val_sup_add_val_inf (δ +ᵥ Z) (η +ᵥ Z)
  rw [← inf_vadd, ← sup_vadd] at m
  have k (δ : Λ) := val_sup_add_val_inf Y (δ +ᵥ Z)
  linarith [val_sup_vadd_modular Y Z δ η, k δ, k η, k (δ ⊔ η), k (δ ⊓ η)]

theorem _root_.FontaineMazurTheory.Depth.convexOn_of_midpoint {f : Λ → ℝ} (cont : Continuous f)
    (mid : ∀ x v, 2 * f x ≤ f (x + v) + f (x - v)) : ConvexOn ℝ univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  let g (t : ℝ) := f ((1 - t) • x + t • y) - ((1 - t) * f x + t * f y)
  have key (t r : ℝ) : 2 * g t ≤ g r + g (2 * t - r) := by
    have : 2 * f ((1 - t) • x + t • y) ≤
        f ((1 - r) • x + r • y) + f ((1 - (2 * t - r)) • x + (2 * t - r) • y) := by
      convert mid ((1 - t) • x + t • y) ((r - t) • (y - x)) using 3 <;> module
    simp only [g]; linarith
  obtain ⟨t, ⟨t₀, t₁⟩, max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    (show Continuous g by fun_prop).continuousOn
  rw [isMaxOn_iff] at max
  have : g t ≤ 0 := by
    rcases le_total t (1 / 2) with h | h
    · linarith [key t 0, max (2 * t - 0) ⟨by linarith, by linarith⟩, show g 0 = 0 by simp [g]]
    · linarith [key t 1, max (2 * t - 1) ⟨by linarith, by linarith⟩, show g 1 = 0 by simp [g]]
  obtain rfl : a = 1 - b := by linarith
  exact sub_nonpos.1 ((max b ⟨hb, by linarith⟩).trans this)

theorem convexOn_val_sup_vadd (Y Z : E.Lat) : ConvexOn ℝ univ fun δ : Λ => val (Y ⊔ (δ +ᵥ Z)) := by
  refine Depth.convexOn_of_midpoint (continuous_val.comp (continuous_const.sup (by fun_prop))) fun δ α => ?_
  have m := val_sup_vadd_modular Y Z (δ + α) (δ + -α)
  have i := val_sup_vadd_add_le Y Z (δ + -|α|) (abs_nonneg α) (abs_nonneg α)
  rw [← add_sup, ← add_inf, show α ⊓ -α = -|α| by rw [abs, neg_sup, neg_neg, inf_comm],
    show α ⊔ -α = |α| from rfl] at m
  rw [neg_add_cancel_right] at i
  rw [sub_eq_add_neg]
  linarith

theorem concaveOn_val_inf_vadd (Y Z : E.Lat) : ConcaveOn ℝ univ fun δ : Λ => val (Y ⊓ (δ +ᵥ Z)) := by
  refine ⟨convex_univ, fun δ _ η _ a b ha hb hab => ?_⟩
  have c := (convexOn_val_sup_vadd Y Z).2 (mem_univ δ) (mem_univ η) ha hb hab
  have k (δ : Λ) := eq_sub_of_add_eq' (val_sup_add_val_inf Y (δ +ᵥ Z))
  simp only [k, val_vadd, size_add, size_smul, smul_eq_mul] at c ⊢
  linear_combination c + (val Y + val Z) * hab

end FontaineMazurTheory.Bundle.Lat
