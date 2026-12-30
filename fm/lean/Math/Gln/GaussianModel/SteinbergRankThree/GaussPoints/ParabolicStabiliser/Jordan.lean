import Mathlib.GroupTheory.CosetCover
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Group

namespace SteinbergRankThree.Gauss.Parabolic
open Filter Topology
open scoped Pointwise

variable {H : Type*} [Group H]

theorem jordan (D : Subgroup H) [D.FiniteIndex] (h : ∀ g : H, ∃ k, k⁻¹ * g * k ∈ D) : D = ⊤ := by
  classical
  let := Fintype.ofFinite (H ⧸ D)
  let C (i : H ⧸ D) := D.comap (MulAut.conj i.out⁻¹).toMonoidHom
  have index (i) : (C i).index = D.index := D.index_comap_of_surjective (MulAut.conj _).surjective
  have fin (i) : (C i).FiniteIndex := ⟨index i ▸ Subgroup.FiniteIndex.index_ne_zero⟩
  have cover : ⋃ i ∈ Finset.univ, (1 : H) • (C i : Set H) = Set.univ := Set.eq_univ_of_forall fun g => by
    obtain ⟨k, m⟩ := h g
    obtain ⟨d, e⟩ := QuotientGroup.mk_out_eq_mul D k
    refine Set.mem_iUnion₂.2 ⟨k, Finset.mem_univ _, ?_⟩
    simpa [C, e, mul_assoc] using mul_mem (mul_mem (inv_mem d.2) m) d.2
  have apart := Subgroup.pairwiseDisjoint_leftCoset_cover_of_sum_inv_index_eq_one cover (by
    simp only [index]; simp [Subgroup.index])
  refine QuotientGroup.subgroup_eq_top_of_subsingleton D ⟨fun i j => by_contra fun n => ?_⟩
  exact Set.not_disjoint_iff.2 ⟨1, by simp, by simp⟩ (apart (by simp [fin]) (by simp [fin]) n)

def divisible : Filter ℕ := ⨅ k : ℕ+, 𝓟 {n | (k : ℕ) ∣ n}

theorem hasBasis_divisible : divisible.HasBasis (fun _ : ℕ+ => True) fun k => {n | (k : ℕ) ∣ n} :=
  hasBasis_iInf_principal fun a b => ⟨a * b, fun _ => (dvd_mul_right _ _).trans, fun _ => (dvd_mul_left _ _).trans⟩

variable [TopologicalSpace H]

def IsProfinite (U : Subgroup H) : Prop := ∀ V ∈ 𝓝 (1 : H), ∃ K : Subgroup H, K.relIndex U ≠ 0 ∧ ↑K ⊆ V

namespace IsProfinite
variable {U U' D : Subgroup H} (h : IsProfinite U) {u : H}
include h

theorem anti (l : U' ≤ U) : IsProfinite U' := fun V v =>
  (h V v).imp fun _ k => ⟨fun z => k.1 (Subgroup.relIndex_eq_zero_of_le_right l z), k.2⟩

theorem exists_normal {V} (v : V ∈ 𝓝 (1 : H)) : ∃ K : Subgroup U, K.Normal ∧ K.FiniteIndex ∧ ∀ k ∈ K, k.1 ∈ V := by
  obtain ⟨K, n, s⟩ := h V v
  have : (K.subgroupOf U).FiniteIndex := ⟨n⟩
  exact ⟨(K.subgroupOf U).normalCore, inferInstance, inferInstance, fun _ m => s ((K.subgroupOf U).normalCore_le m)⟩

theorem tendsto_pow (m : u ∈ U) : Tendsto (u ^ ·) divisible (𝓝 1) := hasBasis_divisible.tendsto_left_iff.2 fun V v => by
  obtain ⟨K, _, f, s⟩ := h.exists_normal v
  refine ⟨⟨K.index, Nat.pos_of_ne_zero f.index_ne_zero⟩, trivial, ?_⟩
  rintro _ ⟨n, rfl⟩
  simpa [pow_mul] using s _ (pow_mem (K.pow_index_mem ⟨u, m⟩) n)

variable [IsTopologicalGroup H]

theorem jordan (c : IsClosed (D : Set H)) (conj : ∀ g ∈ U, ∃ k ∈ U, k⁻¹ * g * k ∈ D) : U ≤ D := fun u m => by
  refine c.closure_subset (mem_closure_iff_nhds.2 fun V v => ?_)
  obtain ⟨K, _, _, s⟩ := h.exists_normal ((continuous_const_mul u).tendsto' 1 u (mul_one u) v)
  have : (D.subgroupOf U ⊔ K).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_right
  have top := Parabolic.jordan (D.subgroupOf U ⊔ K) fun g => let ⟨k, a, b⟩ := conj g g.2; ⟨⟨k, a⟩, Subgroup.mem_sup_left b⟩
  obtain ⟨d, a, k, b, e⟩ := Subgroup.mem_sup_of_normal_right.1 (top ▸ Subgroup.mem_top (⟨u, m⟩ : U))
  obtain rfl : d.1 * k.1 = u := congrArg Subtype.val e
  exact ⟨d, by simpa using s _ (inv_mem b), a⟩

theorem exists_lt {T : Type*} [TopologicalSpace T] [MulAction H T] [ContinuousSMul H T] {𝓕 : Set C(T, ℝ)}
    (sep : ∀ z w : T, (∀ f ∈ 𝓕, f z = f w) → z = w) (move : ∀ f ∈ 𝓕, ∀ g : H, ∃ f' ∈ 𝓕, ∀ z, f' z = f (g • z)) (m : u ∈ U) {z : T}
    (n : u • z ≠ z) : ∃ f ∈ 𝓕, f (u • z) < f z := by
  by_contra! l
  refine n (sep _ _ fun f a => le_antisymm (not_lt.1 fun b => ?_) (l f a))
  have mono : Monotone fun n : ℕ => f (u ^ n • z) := monotone_nat_of_le_succ fun n => by
    obtain ⟨f', c, e⟩ := move f a (u ^ n)
    simpa only [e, pow_succ, mul_smul] using l f' c
  have t := (f.continuous.tendsto _).comp ((h.tendsto_pow m).smul_const z)
  rw [one_smul] at t
  obtain ⟨k, -, e⟩ := hasBasis_divisible.eventually_iff.1 (t.eventually_lt_const b)
  exact (e dvd_rfl).not_ge (by simpa using mono (Nat.succ_le_of_lt k.pos))

end IsProfinite
end SteinbergRankThree.Gauss.Parabolic
