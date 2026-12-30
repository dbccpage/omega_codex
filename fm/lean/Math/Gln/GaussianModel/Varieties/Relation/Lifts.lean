import Gln.GaussianModel.Varieties.Relation.ApproximateEmbedding

noncomputable section
namespace GaussianVarieties
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Marked TensorProduct
variable {S : Blocks} {F R α κ : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α]

namespace Omega
variable {P Q : Problem S R α} {u : S.ι → ℕ} {g h : S.ι → ℤ} {n : ℕ}

theorem mem_solutions {θ v} : v ∈ solutions n θ P ↔ ∀ w ∈ P, ∑ a, v a * θ (w.2 a) ⊗ₜ 1 ∈ (S.marked R (S.units n)).mark w.1 := by
  rw [solutions, mem_conds, Problem.map, Set.forall_mem_image]; simp

theorem rows_inf (θ) : rows S R α g ⊓ solutions n θ P = (P.map θ).sol (S.units n) g := by
  ext; rw [Submodule.mem_inf, mem_solutions, Problem.mem_sol, Problem.map, Set.forall_mem_image]; simp [rows]

theorem exists_matrix (fin : P.Finite) (u g) : ∃ (ν : Type) (_ : Fintype ν) (M : Matrix (α × S.Index g) ν R) (L : _ →ₗ[R] _), Function.Injective L ∧
    ∀ θ : R →ₐ[Qbar] R, (P.map θ).sol u g = (M.map θ).vecMulLinear.ker.map L := by
  have := fin.fintype
  choose E e using fun m : S.Mark => exists_equations (R := R) (S.basis g · |>.1) (((m.ideal u).map S.reduce).restrictScalars Qbar)
  let L := (combo R (S.basis g · |>.1)).compLeft α ∘ₗ (LinearEquiv.curry R R α _).toLinearMap
  refine ⟨P × S.Index g, inferInstance, .of fun a w => E w.1.1.1 a.2 w.2 • w.1.1.2 a.1, L,
    (combo_injective (S.basis g)).comp_left.comp (LinearEquiv.curry R R α _).injective, fun θ => ?_⟩
  refine (Submodule.map_comap_eq_self (f := L) fun v m => ?_).symm.trans (congrArg _ (Submodule.ext fun r => ?_))
  · choose r e using fun a => (range_combo (S.basis g)).ge ((Problem.mem_sol.1 m).1 a); exact ⟨Function.uncurry r, funext e⟩
  · rw [Submodule.mem_comap, Problem.mem_sol, Problem.map, Set.forall_mem_image]
    simp [L, (range_combo (S.basis g)).le ⟨_, rfl⟩, Blocks.combo_mul, ← map_sum, e, funext_iff, Matrix.vecMul, dotProduct, Fintype.sum_prod_type_right, Finset.smul_sum]

theorem size_map (θ : R →ₐ[Qbar] R) (fin : P.Finite) : rdim R ((P.map θ).sol u g) = rdim R (P.sol u g) := by
  obtain ⟨ν, _, M, L, inj, e⟩ := exists_matrix fin u g
  have key (θ : R →ₐ[Qbar] R) : rdim R ((P.map θ).sol u g) + mrank M = rdim R (α × S.Index g → R) := by
    rw [e, realDim_map_eq₂ fun _ _ => (map_eq_zero_iff L inj).1, ← mrank_map M θ]; exact realDim_ker_add_lrank _
  exact (add_right_cancel ((key θ).trans (key (.id ..)).symm)).trans (congrArg (fun P : Problem S R α => rdim R (P.sol u g)) (Set.image_id _))

theorem exists_spanning (fin : P.Finite) (u g) : ∃ v : α × S.Index g → _, P.sol u g = .span R (.range v) := by
  classical
  obtain ⟨ν, _, M, L, -, e⟩ := exists_matrix fin u g
  obtain ⟨X, q⟩ := exists_quasi_matrix M
  refine ⟨L ∘ (1 - M * X).row, (congrArg (Problem.sol · u g) (Set.image_id P).symm).trans ((e (.id ..)).trans ?_)⟩
  rw [Set.range_comp, ← Submodule.map_span, ← range_vecMulLinear]
  exact congrArg _ (le_antisymm (fun r (z : Matrix.vecMul r M = 0) => ⟨r, by simp [Matrix.vecMul_sub, ← Matrix.vecMul_vecMul, z]⟩) (by rintro _ ⟨r, rfl⟩; simp [Matrix.sub_mul, q]))

theorem excess_solutions_eq_excess_sol (θ : R →ₐ[Qbar] R) (p : P.Finite) (q : Q.Finite) : exc (rows S R α g ⊓ solutions n θ P) (solutions n θ Q) = exc (P.sol (S.units n) g) (Q.sol (S.units n) g) := by
  rw [exc, exc, inf_assoc, inf_inf_distrib_left, rows_inf, rows_inf, ← Problem.sol_union, ← Problem.sol_union, size_map θ p, ← size_map θ (p.union q), Problem.map, Problem.map,
    Problem.map, Set.image_union]

theorem mul_mem_sol {v f k} (m : v ∈ P.sol u g) (d : f ∈ S.sections h) (e : ∀ i, g i + h i = k i) : (v · * 1 ⊗ₜ f) ∈ P.sol u k := by
  rw [Problem.mem_sol] at m ⊢
  refine ⟨fun a => Blocks.mul_mem_values _ (m.1 a) d e, fun w c => ?_⟩
  rw [show ∑ a, v a * 1 ⊗ₜ f * w.2 a ⊗ₜ 1 = (∑ a, v a * w.2 a ⊗ₜ 1) * 1 ⊗ₜ f by simp [Finset.sum_mul, mul_assoc]]
  exact mem_baseChange.2 fun l => (slice_mul l _ f).symm ▸ Ideal.mul_mem_right _ _ (mem_baseChange.1 (m.2 w c) l)

theorem excess_sol_le_of_degree_le (l : g ≤ h) : exc (P.sol u g) (Q.sol u g) ≤ (S.width + 1) * exc (P.sol u h) (Q.sol u h) := by
  let y (j) := S.reduce (S.axes Qbar (fun i => (h i - g i).toNat) j)
  let L (j) := (LinearMap.mulRight R ((1 : R) ⊗ₜ[Qbar] y j)).compLeft α
  have maps (j) : (P.sol u g).map (L j) ≤ P.sol u h := Submodule.map_le_iff_le_comap.2 fun v m =>
    mul_mem_sol (f := y j) m ⟨_, S.axes_mem Qbar (fun i => (h i - g i).toNat) j, rfl⟩ fun i => by have := l i; simp only at this ⊢; omega
  refine .trans (b := exc (P.sol u g) (⨅ j ∈ Finset.univ, (Q.sol u h).comap (L j))) (sub_le_sub_left (realModuleDim_mono (le_inf inf_le_left fun v m => ?_)) _)
    ((excess_iInf_le₂ ..).trans ((Finset.sum_le_sum fun j _ => excess_map_eq_excess_comap.ge.trans (excess_mono₄ (maps j) le_rfl)).trans (by simp)))
  refine Problem.mem_sol.2 ⟨(Problem.mem_sol.1 m.1).1, fun w c => mem_baseChange.2 fun l => Blocks.Mark.mem_of_axes (v := fun i => (h i - g i).toNat) fun j => ?_⟩
  rw [← slice_mul]
  exact (mem_baseChange (A := ((w.1.ideal u).map S.reduce).restrictScalars Qbar)).1 (by
    simpa [L, Finset.sum_mul, mul_assoc] using (Problem.mem_sol.1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 m.2 j) (Finset.mem_univ j))).2 w c) l

end Omega

namespace Germs
open Omega
variable (γ : Germs F R) {W : Problem S F α} {P : ℕ → Problem S R α}

theorem exists_slow {p : ℕ → ℕ → Prop} (h : ∀ k, ∀ᶠ i in γ.filter, p k i) : ∃ k : ℕ → ℕ, Tendsto k γ.filter atTop ∧ ∀ᶠ i in γ.filter, p (k i) i := by
  classical
  exact ⟨fun i => (γ.n i).findGreatest (p · i), tendsto_atTop.2 fun k => ((γ.tendsto.eventually_ge_atTop k).and (h k)).mono fun _ h => Nat.le_findGreatest h.1 h.2,
    (h 0).mono fun i => Nat.findGreatest_spec (P := (p · i)) (Nat.zero_le _)⟩

theorem excess_sol_eq_scaled_sub_mul_volume (P Q : Problem S R α) (a i) : exc (P.sol (γ.un S i) (γ.round a i)) (Q.sol (γ.un S i) (γ.round a i)) =
    (γ.scaled (Problem.size a) P i - γ.scaled (Problem.size a) (P ∪ Q) i) * S.volume (γ.n i) := by
  rw [← sub_div, ← S.cast_volume, div_mul_cancel₀ _ (γ.volume_pos S i).ne', exc, ← Problem.sol_union]

variable {γ}

theorem lifts_honest_of_countable (c : W.Countable) : γ.Lifts W (γ.chosenLift W) := by
  classical
  unfold chosenLift; split_ifs with h
  · exact h ▸ ⟨by simp, by simp, fun a => by simpa [Problem.map] using γ.tendsto_dim_lift (W := ∅) (α := α) Set.finite_empty a⟩
  have := c.to_subtype
  obtain ⟨t, -, all⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset W)
  have lim (s) := γ.tendsto_dim_lift (W.part_finite s)
  obtain ⟨k, top, near⟩ := γ.exists_slow fun k => (eventually_all_finset (.range k)).2 fun A _ => Metric.tendsto_nhds.1 (lim (t k) fun _ => A) (1 / (k + 1)) (by positivity)
  have sub (s) := ((all.comp top).eventually_ge_atTop s).mono fun i l => Set.image_mono (f := Prod.map id ((γ.lift · i) ∘ ·)) (W.part_mono l)
  refine Classical.epsilon_spec ⟨fun i => (W.part (t (k i))).map (γ.lift · i), fun _ => (W.part_finite _).image _,
    fun w m => (sub {⟨w, m⟩}).mono fun _ l => l ⟨w, by simp, rfl⟩, fun a => Metric.tendsto_nhds.2 fun ε pos => ?_⟩
  obtain ⟨A, le⟩ := (eventually_all.2 fun j => tendsto_natCast_atTop_atTop.eventually_ge_atTop (a j)).exists
  have big := ((γ.tendsto_dim_part W fun _ => A).comp (all.comp top)).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    ((near.and (top.eventually_gt_atTop A)).mono fun i h => (dist_comm ..).trans_le (h.1 A (Finset.mem_range.2 h.2)).le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp top))
  obtain ⟨s, x, y⟩ := ((Metric.tendsto_nhds.1 (γ.tendsto_dim_part W a) _ (half_pos pos)).and
    ((((γ.tendsto_dim_part W fun _ => A).sub_const (γ.dim W fun _ => A)).const_mul (S.width + 1 : ℝ)).eventually_lt_const (u := ε / 2) (by simpa))).exists
  filter_upwards [((lim s a).dist tendsto_const_nhds).eventually_lt_const x, (((lim s _).sub big).const_mul _).eventually_lt_const y, sub s] with i x y l
  have p := excess_sol_le_of_degree_le (P := (W.part s).map (γ.lift · i)) (Q := (W.part (t (k i))).map (γ.lift · i)) (u := γ.un S i) (g := γ.round a i) (h := γ.round (fun _ => A) i)
    fun j => by unfold round; grw [le j]
  have q := excess_nonneg₅.trans_eq (γ.excess_sol_eq_scaled_sub_mul_volume ((W.part s).map (γ.lift · i)) ((W.part (t (k i))).map (γ.lift · i)) a i)
  rw [excess_sol_eq_scaled_sub_mul_volume, excess_sol_eq_scaled_sub_mul_volume, ← mul_assoc, mul_le_mul_iff_left₀ (γ.volume_pos S i)] at p
  rw [mul_nonneg_iff_of_pos_right (γ.volume_pos S i)] at q
  erw [Set.union_eq_right.2 l] at p q
  simp only [Real.dist_eq, Problem.map, Function.comp_apply] at *; grind

theorem Lifts.near {m : κ → S.Mark} {c : κ → α → F} (h : γ.Lifts (.range fun k => (m k, c k)) P) {x : ℕ → κ → α → R} (e : ∀ k a, γ.HasGerm (x · k a) (c k a)) (a) {ε : ℝ}
    (pos : 0 < ε) : ∀ᶠ s : Finset κ in atTop, ∀ᶠ i in γ.filter, letI A := (P i).sol (γ.un S i) (γ.round a i)
      letI B := Problem.sol (.range fun k : s => (m k, x i k)) (γ.un S i) (γ.round a i); exc A B ≤ ε * S.volume (γ.n i) ∧ exc B A ≤ ε * S.volume (γ.n i) := by
  filter_upwards [(γ.tendsto_dim_of_subset (W := .range fun k => (m k, c k)) (l := atTop) (V := fun s : Finset κ => .range fun k : s => (m k, c k))
    (fun _ => Set.range_subset_iff.2 fun k => ⟨k, rfl⟩) (Set.forall_mem_range.2 fun k => (eventually_ge_atTop {k}).mono fun _ l => ⟨⟨k, by simpa using l⟩, rfl⟩) a).eventually_lt_const
      (lt_add_of_pos_right _ pos)] with s lt
  have l := γ.tendsto_dim (fun k : s => m k) (c ·) (γ.lift <| c · ·) (fun _ _ => γ.mk_lift _) a
  have q := γ.tendsto_dim (fun k : s => m k) (c ·) (fun k a i => x i k a) (e ·) a
  have u := γ.tendsto_dim (fun k : Bool × s => m k.2) (c ·.2) (fun k a => _root_.cond k.1 (x · k.2 a) (γ.lift (c k.2 a))) (fun | (true, _), _ => e .. | (false, _), _ => γ.mk_lift _) a
  have two {X : Type} (f : Bool × s → X) : Set.range f = .range (f <| ⟨false, ·⟩) ∪ .range (f <| ⟨true, ·⟩) := by ext; simp
  simp only [two, Set.union_self, _root_.cond] at u
  filter_upwards [eventually_all.2 fun k : s => h.mem _ ⟨k, rfl⟩, (l.sub u).eventually_le_const (u := ε) (by simpa),
    ((q.sub u).add (l.sub (h.tendsto a))).eventually_le_const (u := ε) (by linarith)] with i sub p q
  replace sub := Set.range_subset_iff.2 sub
  refine ⟨(excess_mono₄ (Problem.sol_anti sub) le_rfl).trans (by grw [excess_sol_eq_scaled_sub_mul_volume, ← p]), ?_⟩
  grw [excess_triangle₅ (Problem.sol (.range fun k : s => (m k, fun a => γ.lift (c k a) i)) (γ.un S i) (γ.round a i)), excess_sol_eq_scaled_sub_mul_volume, excess_sol_eq_scaled_sub_mul_volume, Set.union_eq_right.2 sub,
    Set.union_comm, ← add_mul, q]

end Germs
end GaussianVarieties
