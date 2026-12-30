import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

namespace RankTwoForms.Eigen
open Filter Topology Set
open scoped ENNReal NNReal

variable {J : Type}

def MeanLE (y z x : J → ℝ≥0∞) : Prop := ∃ s t : ℝ≥0∞, s ≠ 0 ∧ t ≠ 0 ∧ s + t = 1 ∧ ∀ j, s * y j + t * z j ≤ x j

theorem MeanLE.symm {x y z : J → ℝ≥0∞} : MeanLE y z x → MeanLE z y x :=
  fun ⟨s, t, a, b, e, h⟩ => ⟨t, s, b, a, by rwa [add_comm], fun j => by rw [add_comm]; exact h j⟩

structure IsFace (K F : Set (J → ℝ≥0∞)) : Prop where
  subset : F ⊆ K
  closed : IsClosed F
  nonempty : F.Nonempty
  mem {x y z} : x ∈ F → y ∈ K → z ∈ K → MeanLE y z x → y ∈ F

theorem IsFace.argmin {K F : Set (J → ℝ≥0∞)} (h : IsFace K F) {I : Type} (e : I → J) (w : I → ℝ≥0) :
    ∃ G ⊆ F, IsFace K G ∧ ∀ x ∈ G, ∀ y ∈ F, ∑' i, w i * x (e i) ≤ ∑' i, w i * y (e i) := by
  let Φ (x : J → ℝ≥0∞) := ∑' i, w i * x (e i)
  have c : LowerSemicontinuous Φ :=
    lowerSemicontinuous_tsum fun i => ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp (continuous_apply _)).lowerSemicontinuous
  obtain ⟨a, m, least⟩ := (c.lowerSemicontinuousOn F).exists_isMinOn h.nonempty h.closed.isCompact
  refine ⟨F ∩ Φ ⁻¹' Iic (Φ a), inter_subset_left, ⟨inter_subset_left.trans h.subset, h.closed.inter (c.isClosed_preimage _), ⟨a, m, le_refl (Φ a)⟩, ?_⟩,
    fun x p y q => le_trans p.2 (least q)⟩
  intro x y z p q r l
  refine ⟨h.mem p.1 q r l, show Φ y ≤ Φ a from not_lt.1 fun lt => ?_⟩
  have k : Φ a ≤ Φ z := least (h.mem p.1 r q l.symm)
  obtain ⟨s, t, s0, -, one, l⟩ := l
  have s1 : s ≠ ∞ := by rintro rfl; simp at one
  have t1 : t ≠ ∞ := by rintro rfl; simp at one
  refine lt_irrefl (Φ a) ?_
  calc Φ a = s * Φ a + t * Φ a := by rw [← add_mul, one, one_mul]
    _ < s * Φ y + t * Φ z := ENNReal.add_lt_add_of_lt_of_le (ENNReal.mul_ne_top t1 lt.ne_top) (ENNReal.mul_lt_mul_right s0 s1 lt) (by gcongr)
    _ ≤ Φ x := by
      simp only [Φ, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
      exact ENNReal.tsum_le_tsum fun i => by rw [mul_left_comm s, mul_left_comm t, ← mul_add]; gcongr; exact l _
    _ ≤ Φ a := p.2

theorem exists_extreme {α : Type*} (f : α → J → ℝ≥0∞) {I : Type} (e : I → J) (w : I → ℝ≥0) (x₀ : α)
    (lim : ∀ {I : Type} (𝒰 : Ultrafilter I) (x : I → α) (v), Tendsto (fun i => f (x i)) 𝒰 (𝓝 v) → ∃ y, f y ≤ v) :
    ∃ x, ∑' i, w i * f x (e i) ≤ ∑' i, w i * f x₀ (e i) ∧ ∀ y z, MeanLE (f y) (f z) (f x) → f y = f x := by
  let K := {v | ∃ x, f x ≤ v}
  have mem x : f x ∈ K := ⟨x, le_rfl⟩
  have c : IsClosed K := isClosed_iff_ultrafilter.2 fun v 𝒰 t m => by
    have : Nonempty α := ⟨x₀⟩
    choose! x l using fun v (h : v ∈ K) => h
    obtain ⟨u, -, k⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map fun v => f (x v)) (by simp)
    exact (lim 𝒰 x u k).imp fun _ h => h.trans (le_of_tendsto_of_tendsto (f := fun v => f (x v)) (g := id) k t (mem_of_superset m l))
  obtain ⟨G, -, face, least⟩ := IsFace.argmin (K := K) ⟨le_rfl, c, ⟨_, mem x₀⟩, fun _ m _ _ => m⟩ e w
  obtain ⟨F, l, h⟩ := zorn_superset_nonempty {F | IsFace K F} (fun C h chain ⟨F, m⟩ => by
    have : Nonempty C := ⟨F, m⟩
    exact ⟨⋂₀ C, ⟨(sInter_subset_of_mem m).trans (h m).subset, isClosed_sInter fun _ m => (h m).closed,
      IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed 
        (fun a p b q => (chain.total p q).elim (fun l => ⟨a, p, le_rfl, l⟩) fun l => ⟨b, q, l, le_rfl⟩) (fun _ m => (h m).nonempty)
        (fun _ m => (h m).closed.isCompact) fun _ m => (h m).closed, fun x y z l F m => (h m).mem (x F m) y z l⟩, fun _ => sInter_subset_of_mem⟩) G face
  have one {u v} (p : u ∈ F) (q : v ∈ F) : u ≤ v := fun j => by
    obtain ⟨G, l, face, least⟩ := h.1.argmin (fun _ : Unit => j) 1
    simpa using least u (h.2 face l p) v q
  obtain ⟨v, m⟩ := h.1.nonempty
  obtain ⟨x, k⟩ := h.1.subset m
  replace m := h.1.mem m (mem x) (mem x) ⟨2⁻¹, 2⁻¹, by simp, by simp, ENNReal.inv_two_add_inv_two, fun j => by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]; exact k j⟩
  exact ⟨x, least _ (l m) _ (mem x₀), fun y z l => have n := h.1.mem m (mem y) (mem z) l; (one n m).antisymm (one m n)⟩

end RankTwoForms.Eigen
