import Gln.GaussianModel.Varieties.Tate.Mixture
import Gln.GaussianModel.Varieties.MarkedSpace.Divisor

noncomputable section

namespace GaussianVarieties.Tate
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Problem

variable {S : Blocks} {F R J I α : Type} [OpField F] [OpField R] [Algebra Qbar R] [Algebra Qbar F] [Fintype α] (γ : Germs F R) (m : J → S.Mark) {a : S.ι → ℝ}

omit [OpField F] [Algebra Qbar F] [Fintype α] in
theorem family_union (m' : J → S.Mark) (x y : J → α → F) : family m x ∪ family m' y = family (Sum.elim m m') (Sum.elim x y) := by
  conv_rhs => rw [family, Sum.range_eq]
  rfl

theorem tendsto_inter (W : Problem S F α) : Tendsto (fun s : Finset (S.Mark × (α → F)) => γ.dim (↑s ∩ W) a) atTop (𝓝 (γ.dim W a)) :=
  γ.tendsto_dim_of_subset (fun _ => Set.inter_subset_right) (fun w h => (eventually_ge_atTop {w}).mono (by simp [h])) a

theorem dim_modular {A C : Problem S F α} (h : C ⊆ A) (B) : γ.dim A a - γ.dim (A ∪ B) a ≤ γ.dim C a - γ.dim (C ∪ B) a := by
  refine le_of_tendsto_of_tendsto' ((tendsto_inter γ _).sub (tendsto_inter γ _)) ((tendsto_inter γ _).sub (tendsto_inter γ _)) fun s => ?_
  have T (W) := γ.tendsto_dim_lift (s.finite_toSet.inter_of_left W) a
  refine le_of_tendsto_of_tendsto' ((T _).sub (T _)) ((T _).sub (T _)) fun i => ?_
  simp only [Germs.scaled, ← sub_div, Set.inter_union_distrib_left, Problem.map, Set.image_union]
  refine div_le_div_of_nonneg_right ?_ (γ.vol_pos S i).le
  unfold size
  rw [sol_union, sol_union]
  exact Marked.excess_mono₄ (sol_anti (by gcongr)) le_rfl

theorem continuous_dim [Fintype J] : Continuous fun x : J → α → F => γ.dim (family m x) a := by
  obtain ⟨C, p, h⟩ := γ.exists_finrank_le a
  refine (LipschitzWith.of_le_add_mul' (C * Fintype.card (J × α)) fun x y => ?_).continuous
  have T (x : J → α → F) := γ.tendsto_dim m x _ (fun _ _ => γ.mk_lift _) a
  calc _ ≤ γ.dim (family m y) a + C * ∑ p : J × α, ‖y p.1 p.2 - x p.1 p.2‖ := le_of_tendsto_of_tendsto' (T x) ((T y).add ((tendsto_finsetSum _ fun p _ =>
          tendsto_rank γ (x := γ.lift (y p.1 p.2) - γ.lift (x p.1 p.2)) (by simp)).const_mul C)) fun i => by
        have A := rdim_sol_le_union_add_norm (u := S.units (γ.n i)) (g := fun b => ⌈a b * (S.units (γ.n i) b : ℕ)⌉) m (fun j b => γ.lift (x j b) i) fun j b => γ.lift (y j b) i
        grw [realModuleDim_mono (sol_anti Set.subset_union_right)] at A
        simp only [Germs.scaled, size, Pi.sub_apply]
        grw [← h i, div_mul_eq_mul_div, ← add_div]
        exact div_le_div_of_nonneg_right A (γ.vol_pos S i).le
    _ ≤ _ := by
      grw [Finset.sum_le_card_nsmul _ (fun p : J × α => ‖y p.1 p.2 - x p.1 p.2‖) (dist x y) fun p _ => (dist_eq_norm' ..).ge.trans ((dist_le_pi_dist ..).trans (dist_le_pi_dist x y p.1))]
      simp [mul_assoc]

theorem tendsto_union (m' : J → S.Mark) (x y : J → α → F) :
    Tendsto (fun s : Finset J => γ.dim (family (fun j : s => m j) (x ·) ∪ family (fun j : s => m' j) (y ·)) a) atTop (𝓝 (γ.dim (family m x ∪ family m' y) a)) :=
  γ.tendsto_dim_of_subset (fun _ => by gcongr <;> exact Set.range_subset_iff.2 fun j => ⟨j, rfl⟩) (by
    rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> filter_upwards [eventually_ge_atTop {j}] with s h
    exacts [.inl ⟨⟨j, by simpa using h⟩, rfl⟩, .inr ⟨⟨j, by simpa using h⟩, rfl⟩]) a

theorem dim_multiples {m' : J → S.Mark} (x : J → α → F) {θ : J → F} (h : ∀ j, θ j = 0 ∨ m j = m' j) :
    γ.dim (family m x ∪ family m' fun j b => x j b * θ j) a = γ.dim (family m x) a := by
  refine tendsto_nhds_unique (tendsto_union ..) ((tendsto_finite m γ (tame_size a) x).congr fun s => ?_)
  rw [family_union]
  classical
  let t (j : J) := if θ j = 0 then 0 else γ.lift (θ j)
  have ht (j) : ultraMk Qbar R γ.filter (t j) = γ.emb (θ j) := by by_cases e : θ j = 0 <;> simp [t, e]
  refine tendsto_nhds_unique (γ.tendsto_dim _ _ _ (fun _ _ => γ.mk_lift _) a)
    ((γ.tendsto_dim _ _ (Sum.elim (fun (j : s) b => γ.lift (x j b)) fun (j : s) b => γ.lift (x j b) * t j) (by simp [ht]) a).congr fun i => ?_)
  refine congrArg (fun V : Submodule R _ => rdim R V / _) (Submodule.ext fun v => ?_)
  simp only [mem_sol, Set.forall_mem_range, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  refine and_congr_right' (and_iff_left_of_imp fun k j => (h j).elim (fun z => by simp [t, z]) fun e => ?_)
  simpa [Finset.sum_mul, mul_assoc, e] using Blocks.mul_mem_baseChange (t j i) (k j)

variable {m} in
theorem tendsto_dim_union {x : ℕ → J → α → F} {z} (t : Tendsto x atTop (𝓝 z)) {D : ℝ} (d : ∀ n, γ.dim (family m (x n)) a = D)
    (h : ∀ ε > 0, ∀ᶠ s : Finset J in atTop, ∀ n, γ.dim (family (fun j : s => m j) (x n ·)) a ≤ D + ε) :
    γ.dim (family m z) a = D ∧ Tendsto (fun n => γ.dim (family m (x n) ∪ family m z) a) atTop (𝓝 D) := by
  have sub (s : Finset J) (x : J → α → F) : family (fun j : s => m j) (x ·) ⊆ family m x := Set.range_subset_iff.2 fun j => ⟨j, rfl⟩
  have T (s : Finset J) := ((continuous_dim γ (a := a) fun j : s => m j).tendsto _).comp (tendsto_pi_nhds.2 fun j : s => tendsto_pi_nhds.1 t j)
  have Z := tendsto_finite m γ (tame_size a) z
  have low (s) := ge_of_tendsto' (T s) fun n => (d n).ge.trans (γ.dim_anti (sub s _))
  refine ⟨le_antisymm (le_of_forall_pos_le_add fun ε p => le_of_tendsto Z ((h ε p).mono fun s => le_of_tendsto' (T s))) (ge_of_tendsto' Z low),
    tendsto_order.2 ⟨fun b l => ?_, fun b l => .of_forall fun n => ((γ.dim_anti Set.subset_union_left).trans_eq (d n)).trans_lt l⟩⟩
  obtain ⟨s, h⟩ := (h ((D - b) / 3) (by linarith)).exists
  have : Tendsto (fun n => Sum.elim (fun j : s => x n j) fun j : s => z j) atTop (𝓝 (Sum.elim (fun j : s => z j) fun j : s => z j)) :=
    tendsto_pi_nhds.2 (by rintro (j | j); exacts [tendsto_pi_nhds.1 t j, tendsto_const_nhds])
  replace this := ((continuous_dim γ (a := a) (Sum.elim (fun j : s => m j) fun j : s => m j)).tendsto _).comp this
  simp only [Function.comp_def, ← family_union, Set.union_self] at this
  filter_upwards [this.eventually_const_lt (show D - (D - b) / 3 < _ by linarith [low s])] with n k
  have A := dim_modular γ (a := a) (sub s z) (family (fun j : s => m j) (x n ·))
  rw [Set.union_comm, Set.union_comm (family _ fun j : s => z j)] at A
  linarith [dim_modular γ (a := a) (sub s (x n)) (family m z), h n, d n, le_of_tendsto' (T s) h, show D ≤ γ.dim (family m z) a from ge_of_tendsto' Z low]

variable {W W' : Problem S F α}

def distance (W W' : Problem S F α) (a : S.ι → ℝ) : ℝ := (γ.dim W a - γ.dim (W ∪ W') a) + (γ.dim W' a - γ.dim (W ∪ W') a)

theorem defect_le_distance (h : γ.defect W a = 0) : γ.defect W' a ≤ ∑ T : Finset (Fin (S.width + 1)), distance γ W W' (a · + T.card) := by
  simp only [distance, Finset.sum_add_distrib]
  linarith [(abs_le.1 (γ.abs_defect_sub (a := a) (W.subset_union_left (t := W')))).1, (abs_le.1 (γ.abs_defect_sub (a := a) (Set.subset_union_right (s := W) (t := W')))).2]

variable [DecidableEq α] {θ : F}

theorem dim_ker (u : IsUnit θ) : γ.dim (W ∪ .ker (.diagonal fun _ => θ)) a = 0 := by
  refine le_antisymm ((γ.dim_anti Set.subset_union_right).trans <| (dim_multiples γ (fun _ => .zero) _ (θ := fun _ => ↑u.unit⁻¹) fun _ => .inr rfl).ge.trans <|
    (γ.dim_anti Set.subset_union_right).trans <| le_of_tendsto' (γ.tendsto_dim _ _ (fun j b => if b = j then 1 else 0)
      (fun j b => by by_cases e : b = j <;> simp [e, -map_mul]) a) fun i => ?_) γ.dim_nonneg
  rw [Germs.scaled, size, show sol _ _ _ = ⊥ from (Submodule.eq_bot_iff _).2 fun v h => funext fun j => ?_]
  · simp
  have n (k) : 0 < S.units (γ.n i) k := by have := γ.pos i; unfold Blocks.units; grind
  simpa [Blocks.Mark.map_zero n, ite_apply, TensorProduct.ite_tmul, ← Algebra.TensorProduct.one_def] using (mem_sol.1 h).2 _ ⟨j, rfl⟩

variable {γ} in
theorem test_sub {μ grid C} (t : γ.IsTest (S := S) μ grid C) {b b' : ℝ} (h : Tendsto (fun s => μ (W.part s)) atTop (𝓝 b)) (h' : Tendsto (fun s => μ (W'.part s)) atTop (𝓝 b'))
    (r : ∀ a ∈ grid, γ.defect W a = 0 ∧ γ.defect W' a = 0) (u : IsUnit θ) :
    |b - b'| ≤ C * ∑ a ∈ grid, (γ.dim W a + γ.dim W' a - 2 * γ.dim (W ∪ W'.comap (.diagonal fun _ => θ)) a) := by
  have U (a) := γ.tendsto_dim_of_subset (l := atTop ×ˢ atTop) (W := W ∪ W'.comap (.diagonal fun _ => θ)) (V := fun s => W.part s.1 ∪ (W'.part s.2).comap (.diagonal fun _ => θ))
    (fun _ => Set.union_subset_union (W.part_subset _) (Set.image_mono (W'.part_subset _))) (by
      rintro w (m | ⟨w, m, rfl⟩)
      exacts [((eventually_ge_atTop {⟨w, m⟩}).prod_inl _).mono fun s h => .inl ⟨_, Finset.singleton_subset_iff.1 h, rfl⟩,
        ((eventually_ge_atTop {⟨w, m⟩}).prod_inr _).mono fun s h => .inr ⟨w, ⟨_, Finset.singleton_subset_iff.1 h, rfl⟩, rfl⟩]) a
  refine (le_of_tendsto_of_tendsto' ((h.comp tendsto_fst).sub (h'.comp tendsto_snd)).abs ((tendsto_finsetSum grid fun a _ =>
    (((γ.tendsto_defect_part W a).comp tendsto_fst).add ((γ.tendsto_defect_part W' a).comp tendsto_snd)).add
      ((((γ.tendsto_dim_part W a).comp tendsto_fst).add ((γ.tendsto_dim_part W' a).comp tendsto_snd)).sub ((U a).const_mul 2))).const_mul C) fun s => ?_).trans_eq
    (congrArg _ (Finset.sum_congr rfl fun a m => by simp [r a m]))
  have z : μ (W.part s.1 ∪ .ker (.diagonal fun _ => θ)) = 0 := by
    simpa [dim_ker γ u] using t.bounded (W := W.part s.1 ∪ .ker (.diagonal fun _ => θ)) ((W.part_finite _).union (Set.finite_range _))
  have d (a) : γ.defect (W.part s.1 ∪ .ker (.diagonal fun _ => θ)) a = 0 := (γ.defect_le.trans (by simp [dim_ker γ u])).antisymm γ.defect_nonneg
  simpa [z, d, Germs.gap, dim_ker γ u] using t.additive (.diagonal fun _ => θ) (W.part_finite s.1) (W'.part_finite s.2)

end GaussianVarieties.Tate
