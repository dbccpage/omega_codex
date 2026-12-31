import Gln.GaussianModel.Varieties.Transfer.Symmetry
import Gln.GaussianModel.Varieties.MarkedSpace.Defs

namespace GaussianVarieties.Germs
open Filter Topology GaussianCohomology GaussianFoundations.Laurent

variable {S : Blocks} {F R J α : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] [Fintype J] (γ : Germs F R) {a : S.ι → ℝ} {ε : ℝ}

theorem exists_dim_near (m : J → S.Mark) (pos : ∀ i, 0 < a i) (p : 0 < ε) : ∃ η > 0, ∀ (m' : J → S.Mark) (x : J → α → F) (b : S.ι → ℝ),
    (∀ j, (m j).Near η (m' j)) → (∀ k, if S.moving k then |b k - a k| < η else ⌈b k⌉ = ⌈a k⌉) →
      |γ.dim (.range fun j => (m' j, x j)) b - γ.dim (.range fun j => (m j, x j)) a| ≤ ε := by
  obtain ⟨η, q, h⟩ := Problem.exists_near R α m (fun k _ => pos k) p
  refine ⟨η, q, fun m' x b near close => le_of_tendsto
    ((γ.tendsto_dim m' x _ (fun _ _ => γ.mk_lift _) b).sub (γ.tendsto_dim m x _ (fun _ _ => γ.mk_lift _) a)).abs ?_⟩
  filter_upwards [γ.tendsto.eventually (h.and (eventually_all.2 fun k => eventually_imp_distrib_left.2 fun e : S.moving k =>
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 ((ite_eq_left e).mp (close k)))).eventually_ge_atTop 1))] with i ⟨h, l⟩
  rw [scaled, ← sub_div, abs_div, abs_of_pos (γ.vol_pos S i), div_le_iff₀ (γ.vol_pos S i)]
  refine h m' _ _ near fun k => ?_
  split_ifs with e
  · have := abs_le.1 (le_of_eq (abs_mul (b k - a k) (γ.n i)))
    simp only [Blocks.units, e, ite_true, Nat.abs_cast] at this ⊢
    exact abs_le.2 ⟨by linarith [Int.le_ceil (b k * γ.n i), l k e], by linarith [Int.ceil_lt_add_one (b k * γ.n i), l k e]⟩
  · simpa [Blocks.units, e] using close k

theorem exists_countable (W : Problem S F α) : ∃ V ⊆ W, V.Countable ∧ ∀ a, (∀ k, 0 < a k) → γ.dim V a = γ.dim W a := by
  let A (g : S.ι → ℤ) := {a : S.ι → ℝ // ∀ k, 0 < a k ∧ ⌈a k⌉ = g k}
  have (g : S.ι → ℤ) (s : Finset W) : Continuous fun a : A g => γ.dim (W.part s) a := continuous_iff_continuousAt.2 fun a =>
    Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => by
      obtain ⟨η, q, h⟩ := γ.exists_dim_near (α := α) (fun c : s => c.1.1.1) (a.2 · |>.1) p
      filter_upwards [Metric.ball_mem_nhds a q] with b m
      rw [Problem.part, Set.image_eq_range]
      exact h _ (·.1.1.2) b (fun _ k => List.forall₂_same.2 (by split_ifs <;> simp [q.le])) fun k => by
        split_ifs; exacts [(dist_le_pi_dist b.1 a.1 k).trans_lt m, (b.2 k).2.trans (a.2 k).2.symm]
  choose T c e using fun g (q : ℚ) => TopologicalSpace.isOpen_iUnion_countable _ fun s => isOpen_lt (this g s) (continuous_const (y := (q : ℝ)))
  have sub : ⋃ g, ⋃ q, ⋃ s ∈ T g q, W.part s ⊆ W := by simp only [Set.iUnion_subset_iff, W.part_subset, implies_true]
  refine ⟨_, sub, Set.countable_iUnion fun g => Set.countable_iUnion fun q => (c g q).biUnion fun s _ => (W.part_finite s).countable,
    fun a p => (γ.dim_anti sub).antisymm' (le_of_forall_lt_rat_imp_le fun q l => ?_)⟩
  obtain ⟨s, m, h⟩ := Set.mem_iUnion₂.1 ((Set.ext_iff.1 (e (⌈a ·⌉) q) ⟨a, fun k => ⟨p k, rfl⟩⟩).2 (Set.mem_iUnion.2 ((γ.tendsto_dim_part W a).eventually_lt_const l).exists))
  exact (γ.dim_anti (Set.subset_iUnion₂_of_subset _ q (Set.subset_biUnion_of_mem m))).trans (le_of_lt h)

open Problem in
theorem dim_comap_le {β : Type} [Fintype β] (g : Matrix α β F) {W : Problem S F α} {V : Problem S F β} (f : W.Finite) (f' : V.Finite) (a) :
    γ.dim (W ∪ V.comap g) a ≤ γ.dim V a + γ.dim (W ∪ .ker g) a := by
  have := f.to_subtype; have := f'.to_subtype
  have := γ.tendsto_dim (κ := W ⊕ V) (Sum.elim (·.1.1) (·.1.1)) (Sum.elim (·.1.2) (g.mulVec ·.1.2))
    (Sum.elim (fun c p => γ.lift (c.1.2 p)) fun c p => ∑ b, γ.lift (g p b) * γ.lift (c.1.2 b)) (by simp [Matrix.mulVec, dotProduct]) a
  refine le_of_eq_of_le (congrArg (γ.dim · a) (by simp [Set.ext_iff, Problem.comap])) <| le_of_tendsto_of_tendsto' this
    ((γ.tendsto_dim_lift f' a).add (γ.tendsto_dim_lift (f.union (Set.finite_range _)) a)) fun i => .trans_eq (div_le_div_of_nonneg_right ?_ (γ.vol_pos S i).le) (add_div ..)
  refine ((add_comm ..).trans <| realModuleDim_inf_ker_add_map (LinearMap.pi fun b => ∑ p, LinearMap.mulRight R (γ.lift (g p b) i ⊗ₜ[Qbar] (1 : S.Ring)) ∘ₗ .proj p) _).ge.trans
    (add_le_add (realModuleDim_mono (Submodule.map_le_iff_le_comap.2 fun x h => ?_)) (realModuleDim_mono fun x ⟨h, z⟩ => ?_)) <;> obtain ⟨s, h⟩ := mem_sol.1 h
  · refine mem_sol.2 ⟨fun b => ?_, Set.forall_mem_image.2 fun c m => ?_⟩
    · simpa using Submodule.sum_mem _ fun p _ => Blocks.mul_mem_baseChange _ (s p)
    · have := h _ ⟨.inr ⟨c, m⟩, rfl⟩
      simp [Finset.sum_mul, Finset.mul_sum, TensorProduct.sum_tmul, mul_assoc] at this ⊢
      rwa [Finset.sum_comm]
  · refine mem_sol.2 ⟨s, Set.forall_mem_image.2 ?_⟩
    rintro c (m | ⟨b, rfl⟩)
    exacts [h _ ⟨.inl ⟨c, m⟩, rfl⟩, Set.mem_of_eq_of_mem (by simpa using congrFun z b) (Submodule.zero_mem _)]

theorem isTest_dim (a : S.ι → ℝ) : γ.IsTest (fun _ _ W => γ.dim W a) {a} 1 := ⟨fun _ => by simp [abs_of_nonneg γ.dim_nonneg], fun {_ _} _ _ W V g f f' => by
  rw [Finset.sum_singleton, one_mul, gap]
  exact le_add_of_nonneg_of_le (add_nonneg (add_nonneg γ.defect_nonneg γ.defect_nonneg) γ.defect_nonneg)
    (abs_le.2 ⟨by linarith [γ.dim_anti (a := a) (W.subset_union_left (t := V.comap g))], by linarith [γ.dim_comap_le g f f' a]⟩)⟩

end GaussianVarieties.Germs
