import Gln.GaussianModel.Foundations.CompactLieGroups.Exponential

noncomputable section
namespace GaussianFoundations.Lie
open NormedSpace Filter Topology Set Function Alg
open scoped RealInnerProductSpace
attribute [local instance] ratAlgebra
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G] {X Y : Alg G}

theorem mem_of_eventually {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : Submodule ℝ E) (h : ∀ᶠ x in 𝓝 0, x ∈ V) (x : E) : x ∈ V :=
  V.eq_top_of_nonempty_interior' ⟨0, mem_interior_iff_mem_nhds.2 h⟩ ▸ trivial

section diff
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {π : G →* A} (c : Continuous π)

open Classical in
def diff {A : Type*} [Ring A] [Algebra ℝ A] [TopologicalSpace A] [IsTopologicalRing A] (π : G →* A) : Alg G →L[ℝ] A :=
  if h : ∃ D : Alg G →L[ℝ] A, ∀ X, π (Exp X) = exp (D X) then h.choose else 0

include c

def Alg.graph := tangent (π := (embedded G).ρ.prod π) ((embedded G).cont.prodMk c)

theorem Alg.mem_graph {Z : A} : (mat X, Z) ∈ Alg.graph c ↔ ∀ t : ℝ, π (Exp (t • X)) = exp (t • Z) := forall_congr' fun t => by
  have := rep_Exp (t • X)
  rw [map_smul] at this
  simp [Prod.ext_iff, ← this, (embedded G).inj.eq_iff]

theorem exists_diff : ∃ D : Alg G →L[ℝ] A, ∀ X, π (Exp X) = exp (D X) := by
  have (X : Alg G) : ∃ Z, (mat X, Z) ∈ Alg.graph c := by
    suffices X ∈ ((Alg.graph c).map (LinearMap.fst ℝ _ _)).comap mat by simpa
    refine mem_of_eventually _ ?_ X
    have k : Continuous ((embedded G).ρ.prod π) := (embedded G).cont.prodMk c
    have o := (k.tendsto' 1 1 (map_one _)).comp tendsto_Exp
    filter_upwards [o.eventually (eventually_matrixLog_mem_tangent k), o.eventually eventually_exp_matrixLog₂, (tendsto_matrixLog.comp o).fst_nhds.eventually eventually_matrixLog_exp,
      (isEmbedding_mat.continuous.tendsto' 0 0 (map_zero _)).eventually eventually_matrixLog_exp] with X m e l l'
    refine ⟨_, m ⟨_, rfl⟩, l.symm.trans (.trans (congrArg matrixLog ?_) l')⟩
    simpa [rep_Exp] using congr($e.1)
  choose D h using this
  have u {X Z} (m : (mat X, Z) ∈ Alg.graph c) : D X = Z :=
    eq_of_exp_eq fun t => ((Alg.mem_graph c).1 (h X) t).symm.trans ((Alg.mem_graph c).1 m t)
  exact ⟨LinearMap.toContinuousLinearMap ⟨⟨D, fun X Y => u (by simpa using add_mem (h X) (h Y))⟩,
    fun t X => u (by simpa using Submodule.smul_mem _ t (h X))⟩, fun X => by simpa using (Alg.mem_graph c).1 (h X) 1⟩

theorem map_Exp (X : Alg G) : π (Exp X) = exp (diff π X) := by
  simp only [diff, exists_diff c, ↓reduceDIte]; exact (exists_diff c).choose_spec X

theorem diff_eq_iff {Z : A} : diff π X = Z ↔ ∀ t : ℝ, π (Exp (t • X)) = exp (t • Z) := by
  simp only [map_Exp c, map_smul]; exact ⟨fun h t => by rw [h], eq_of_exp_eq⟩

theorem diff_eq_zero : diff π X = 0 ↔ ∀ t : ℝ, π (Exp (t • X)) = 1 := by simp [diff_eq_iff c]

theorem hasDerivAt_diff (X : Alg G) : HasDerivAt (fun t : ℝ => π (Exp (t • X))) (diff π X) 0 := by
  simpa only [map_Exp c, map_smul] using hasDerivAt_line _

theorem diff_lie (X Y : Alg G) : diff π ⁅X, Y⁆ = diff π X * diff π Y - diff π Y * diff π X :=
  have m (X : Alg G) := (Alg.mem_graph c).2 ((diff_eq_iff (X := X) c).1 rfl)
  (diff_eq_iff c).2 ((Alg.mem_graph c).1 (lie_mem_tangent _ (m X) (m Y)))

theorem diff_Ad (g : G) (X : Alg G) : diff π (Ad g X) = π g * diff π X * π g⁻¹ := (diff_eq_iff c).2 fun t => by
  rw [← map_smul, Exp_Ad, map_mul, map_mul, map_Exp c, ← exp_conj_eq]; simp

theorem diff_mem_tangent (X : Alg G) : diff π X ∈ tangent c := fun t => ⟨_, (diff_eq_iff c).1 rfl t⟩

theorem star_diff [StarRing A] [StarModule ℝ A] [ContinuousStar A] (u : ∀ g, star (π g) = π g⁻¹) (X : Alg G) : star (diff π X) = -diff π X :=
  star_of_mem_tangent c u (diff_mem_tangent c X)

theorem diff_injective (i : Injective π) : Injective (diff π) := fun X Y e => eq_of_Exp_eq fun t => i (by simp [map_Exp c, e])

theorem isBigO_diff : (fun X => π (Exp X) - 1 - diff π X) =O[𝓝 0] fun X => ‖X‖ ^ 2 := by
  have := (((exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := A)).isBigO_sub_partialSum_pow 2).comp_tendsto
    ((diff π).continuous.tendsto' 0 0 (map_zero _))).trans (((diff π).isBigO_id _).norm_norm.pow 2)
  simpa [comp_def, FormalMultilinearSeries.partialSum, Finset.sum_range_succ, expSeries_apply_eq, map_Exp c, sub_sub] using this

end diff

@[simp] theorem diff_Ad_apply (X Y : Alg G) : diff Ad X Y = ⁅X, Y⁆ := mat_injective <|
  ((mat.toContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ (Alg G) Y)).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_diff continuous_Ad X)).unique <| by
    simpa [comp_def, mat_Ad, ← Exp_neg, rep_Exp, mat_lie] using hasDerivAt_conj (mat X) (mat Y)

theorem hasDerivAt_Ad (X Y : Alg G) : HasDerivAt (fun t : ℝ => Ad (Exp (t • X)) Y) ⁅X, Y⁆ 0 := by
  simpa using (hasDerivAt_diff continuous_Ad X).clm_apply (hasDerivAt_const _ Y)

theorem commute_Exp (h : ⁅X, Y⁆ = 0) : Commute (Exp X) (Exp Y) := by
  rw [commute_iff_eq, ← Exp_add h, add_comm, Exp_add (by rw [← lie_skew, h, neg_zero])]

theorem lie_eq_zero_iff : ⁅X, Y⁆ = 0 ↔ ∀ t : ℝ, Ad (Exp (t • X)) Y = Y :=
  ⟨fun h t => Ad_eq_iff.2 fun s => commute_Exp (by simp [h]), fun h => (hasDerivAt_Ad X Y).unique (funext h ▸ hasDerivAt_const _ _)⟩

theorem lie_mem_of_Ad {V : Submodule ℝ (Alg G)} (h : ∀ t : ℝ, Ad (Exp (t • X)) Y ∈ V) : ⁅X, Y⁆ ∈ V :=
  V.closed_of_finiteDimensional.mem_of_tendsto (hasDerivAt_Ad X Y).tendsto_slope_zero (.of_forall fun _ => V.smul_mem _ (sub_mem (h _) (h _)))

theorem isOpen_of_Exp_mem {S : Subgroup G} (h : ∀ X, Exp X ∈ S) : IsOpen (S : Set G) :=
  S.isOpen_of_mem_nhds (g := 1) (map_Exp_nhds (G := G) ▸ mem_map.2 (univ_mem' h))

theorem eq_top_of_Exp_mem [ConnectedSpace G] {S : Subgroup G} (h : ∀ X, Exp X ∈ S) : S = ⊤ :=
  Subgroup.coe_eq_univ.1 (IsClopen.eq_univ ⟨S.isClosed_of_isOpen (isOpen_of_Exp_mem h), isOpen_of_Exp_mem h⟩ ⟨1, S.one_mem⟩)

section map
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [IsLie H] (f : G →* H) (c : Continuous f)
include c

theorem exists_lieHom_Exp_comm : ∃ D : Alg G →ₗ⁅ℝ⁆ Alg H, ∀ X, Exp (D X) = f (Exp X) := by
  have k : Continuous ((embedded H).ρ.comp f) := (embedded H).cont.comp c
  have (X : Alg G) : ∃ Y : Alg H, mat Y = diff ((embedded H).ρ.comp f) X := ⟨⟨_, fun t => ⟨_, (diff_eq_iff k).1 rfl t⟩⟩, rfl⟩
  choose D h using this
  exact ⟨⟨⟨⟨D, fun _ _ => mat_injective (by simp [h])⟩, fun _ _ => mat_injective (by simp [h])⟩, mat_injective (by simp [h, mat_lie, diff_lie k])⟩,
    fun X => (embedded H).inj (((rep_Exp (D X)).trans (congrArg exp (h X))).trans (map_Exp k X).symm)⟩

def dmap : Alg G →ₗ⁅ℝ⁆ Alg H := (exists_lieHom_Exp_comm f c).choose

theorem Exp_differential : ∀ X, Exp (dmap f c X) = f (Exp X) := (exists_lieHom_Exp_comm f c).choose_spec

theorem differential_eq_iff {Z : Alg H} : dmap f c X = Z ↔ ∀ t : ℝ, f (Exp (t • X)) = Exp (t • Z) := by
  simp only [← Exp_differential f c, map_smul]; exact ⟨fun h t => by rw [h], eq_of_Exp_eq⟩

theorem differential_Ad (g : G) (X : Alg G) : dmap f c (Ad g X) = Ad (f g) (dmap f c X) :=
  (differential_eq_iff f c).2 fun t => by simp only [← map_smul, Exp_Ad, Exp_differential, map_mul, map_inv]

theorem differential_injective (i : Injective f) : Injective (dmap f c) := fun X Y e => eq_of_Exp_eq fun t => i (by simp [← Exp_differential f c, e])

theorem diff_comp {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {π : H →* A} (k : Continuous π) (X : Alg G) :
    diff (π.comp f) X = diff π (dmap f c X) := (diff_eq_iff (π := π.comp f) (k.comp c)).2 fun t => by simp [← Exp_differential f c, map_Exp k]

theorem differential_surjective (s : Surjective f) : Surjective (dmap f c) := mem_of_eventually (dmap f c).toLinearMap.range <| by
  have : ∀ᶠ h : H in 𝓝 1, ∃ X, dmap f c X = Log h := by
    rw [← f.map_one, ← (f.isOpenMap_of_sigmaCompact s c).map_nhds_eq c.continuousAt, ← map_Exp_nhds, eventually_map, eventually_map]
    exact (((dmap f c).toLinearMap.continuous_of_finiteDimensional.tendsto' 0 0 (map_zero _)).eventually Log_Exp).mono fun X e =>
      ⟨X, Exp_differential f c X ▸ e.symm⟩
  filter_upwards [tendsto_Exp.eventually this, Log_Exp] with Y h e using e ▸ h

end map

section sub
variable {S T : Subgroup G}

theorem exists_subAlg (k : IsClosed (S : Set G)) : ∃ V : LieSubalgebra ℝ (Alg G), (∀ X, X ∈ V ↔ ∀ t : ℝ, Exp (t • X) ∈ S) ∧
    ∀ᶠ X in 𝓝 0, Exp X ∈ S → X ∈ V := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 k.isCompact
  have c : Continuous ((embedded G).ρ.comp S.subtype) := (embedded G).cont.comp continuous_subtype_val
  refine ⟨⟨(tangent c).comap mat, lie_mem_tangent c⟩, fun X => forall_congr' fun t => ?_, ?_⟩
  · rw [← map_smul, ← rep_Exp]; simp [(embedded G).inj.eq_iff]
  filter_upwards [(((embedded G).cont.tendsto' 1 1 (map_one _)).comp tendsto_Exp).eventually (eventually_matrixLog_mem_tangent c),
    (isEmbedding_mat.continuous.tendsto' 0 0 (map_zero _)).eventually eventually_matrixLog_exp] with X h e m
  have := h ⟨⟨_, m⟩, rfl⟩
  rwa [comp, rep_Exp, e] at this

def subAlg (S : Subgroup G) : LieSubalgebra ℝ (Alg G) := (exists_subAlg S.isClosed_topologicalClosure).choose

theorem mem_subAlg' : X ∈ subAlg S ↔ ∀ t : ℝ, Exp (t • X) ∈ closure (S : Set G) := (exists_subAlg S.isClosed_topologicalClosure).choose_spec.1 X
theorem mem_subAlg (k : IsClosed (S : Set G)) : X ∈ subAlg S ↔ ∀ t : ℝ, Exp (t • X) ∈ S := by rw [mem_subAlg', k.closure_eq]; rfl
theorem Exp_mem (k : IsClosed (S : Set G)) (h : X ∈ subAlg S) : Exp X ∈ S := by simpa using (mem_subAlg k).1 h 1
theorem subAlg_mono (h : S ≤ T) : subAlg S ≤ subAlg T := fun _ x => mem_subAlg'.2 fun t => closure_mono h (mem_subAlg'.1 x t)

theorem Log_mem_subAlg (S : Subgroup G) : ∀ᶠ g in 𝓝 1, g ∈ S → Log g ∈ subAlg S := by
  filter_upwards [tendsto_Log.eventually (exists_subAlg S.isClosed_topologicalClosure).choose_spec.2, Exp_Log] with g h e m
  exact h (e.symm ▸ subset_closure m)

theorem Ad_mem_subAlg (k : IsClosed (S : Set G)) {g : G} (h : ∀ s ∈ S, g * s * g⁻¹ ∈ S) (x : X ∈ subAlg S) : Ad g X ∈ subAlg S :=
  (mem_subAlg k).2 fun t => by rw [← map_smul, Exp_Ad]; exact h _ ((mem_subAlg k).1 x t)

end sub
end GaussianFoundations.Lie
