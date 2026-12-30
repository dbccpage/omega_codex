import Gln.GaussianModel.SteinbergRankThree.Picard.Defs

namespace SteinbergRankThree.Picard.Wild

open Hodge Hodge.Variety Descent Finsupp
open scoped RealInnerProductSpace

variable {ι N L : Type} [NormedAddCommGroup N] [InnerProductSpace ℝ N] [NormedAddCommGroup L] [InnerProductSpace ℝ L] {κ d : ℝ}

theorem norm_combination {a : ι → N} {b : ι → L} (h : ∀ i j, ⟪a i, a j⟫ = κ * ⟪b i, b j⟫ + d) (c) :
    ‖linearCombination ℝ a c‖ ^ 2 = κ * ‖linearCombination ℝ b c‖ ^ 2 + d * linearCombination ℝ (1 : ι → ℝ) c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, sq]
  simp only [linearCombination_apply, Finsupp.sum, _root_.sum_inner, _root_.inner_sum, real_inner_smul_left, inner_smul_right, h, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib, Pi.one_apply, smul_eq_mul]
  congr! 2; ring

theorem exists_invariant [CompleteSpace N] [Group ι] {ρ : ι → N →L[ℝ] N} {y} {b : ι → L} (iso : ∀ g x y, ⟪ρ g x, ρ g y⟫ = ⟪x, y⟫) (one : ρ 1 y = y)
    (mul : ∀ g h, ρ (g * h) y = ρ h (ρ g y)) (gram : ∀ i j, ⟪ρ i y, ρ j y⟫ = κ * ⟪b i, b j⟫ + d) (d0 : 0 ≤ d) (k0 : κ ≠ 0) (moves : ∃ g, b g ≠ b 1) :
    ∃ z ∈ closedConvexHull ℝ (.range (ρ · y)), y ≠ z ∧ ∀ c, ‖linearCombination ℝ (ρ · (y - z)) c‖ ≤ √κ * ‖linearCombination ℝ b c‖ := by
  let K := closedConvexHull ℝ (.range (ρ · y))
  have mem (g) : ρ g y ∈ K := subset_closedConvexHull ⟨g, rfl⟩
  have convex : Convex ℝ K := convex_closedConvexHull
  obtain ⟨z, m, min⟩ := exists_norm_eq_iInf_of_complete_convex ⟨_, mem 1⟩ isClosed_closedConvexHull.isComplete convex 0
  have fix (g) : ρ g z = z := by
    have := (norm_eq_iInf_iff_real_inner_le_zero convex m).1 min (ρ g z) (closedConvexHull_min (t := ρ g ⁻¹' K)
      (Set.range_subset_iff.2 fun h => by simpa [mul] using mem (h * g)) (convex.linear_preimage _) (isClosed_closedConvexHull.preimage (ρ g).continuous) m)
    rw [← sub_eq_zero, ← real_inner_self_nonpos]
    simp only [inner_sub_left, inner_sub_right, iso, inner_zero_left, inner_zero_right, real_inner_comm z] at this ⊢; linarith
  obtain ⟨g, n⟩ := moves
  have e : ⟪ρ g y - ρ 1 y, ρ g y - ρ 1 y⟫ = κ * ⟪b g - b 1, b g - b 1⟫ := by simp only [inner_sub_left, inner_sub_right, gram]; ring
  replace n := real_inner_self_pos.2 (sub_ne_zero.2 n)
  have pos : 0 ≤ κ := nonneg_of_mul_nonneg_left (e ▸ real_inner_self_nonneg) n
  have le : d ≤ ‖z‖ ^ 2 := by
    refine closure_minimal (t := {x | d ≤ ‖x‖ ^ 2}) ((convexHull_min (Set.range_subset_iff.2 fun g => ?_) ((convex_hyperplane
      (linearCombination ℝ (1 : ι → ℝ)).isLinear 1).linear_image (linearCombination ℝ (ρ · y)))).trans (Set.image_subset_iff.2 fun c (e : _ = _) => ?_))
        (isClosed_le continuous_const (by fun_prop)) (closedConvexHull_eq_closure_convexHull.le m)
    · exact ⟨single g 1, by simp⟩
    · rw [Set.mem_preimage, Set.mem_ofPred, norm_combination gram, e, one_pow, mul_one]; exact le_add_of_nonneg_left (by positivity)
  have k (g) : ⟪z, ρ g y⟫ = ⟪z, y⟫ := by rw [← iso g z y, fix]
  have self : ⟪z, z⟫ = ⟪z, y⟫ := closedConvexHull_min (t := {x | ⟪z, x⟫ = ⟪z, y⟫}) (Set.range_subset_iff.2 k) (convex_hyperplane (innerSL ℝ z).isLinear _)
    (isClosed_eq (by fun_prop) continuous_const) m
  refine ⟨z, m, fun h => mul_ne_zero k0 n.ne' (e.symm.trans (by simp [h, fix])), fun c => le_of_sq_le_sq ?_ (by positivity)⟩
  rw [norm_combination (b := b) (κ := κ) (d := d - ‖z‖ ^ 2), mul_pow, Real.sq_sqrt pos]
  · exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 le) (sq_nonneg _))
  · intro i j; simp only [map_sub, fix, inner_sub_left, inner_sub_right, gram, real_inner_comm z, k, ← real_inner_self_eq_norm_sq, self]; ring

variable [Datum] {A : Base 𝔾} {v : 𝔾 → L}

theorem exists_ofType {y} (t : A.IsTrue y) (gram : ∀ a b, A.act a y ⬝ A.act b y = -(κ * ⟪v a, v b⟫ + d)) (d0 : 0 ≤ d) (k0 : κ ≠ 0) (moves : ∃ g, v g ≠ v 1) :
    ∃ y ≠ 0, A.IsTrue y ∧ A.OfType v y := by
  obtain ⟨ρ, e⟩ : ∃ ρ : 𝔾 → Prim A.H →L[ℝ] Prim A.H, ∀ g x, Prim.val (ρ g x) = A.act g (Prim.val x) :=
    ⟨fun g => Prim.proj _ ∘L A.act g ∘L Prim.val, fun g x => by simpa [Prim.val_proj] using congr($(A.dot_act g A.H (Prim.val x)) • A.H)⟩
  obtain ⟨y, rfl⟩ : ∃ x : Prim A.H, Prim.val x = y := ⟨⟨y, t.prim⟩, rfl⟩
  obtain ⟨z, m, ne, le⟩ := exists_invariant (ρ := ρ) (y := y) (by simp [Prim.inner_eq, e]) (Prim.val_injective (by simp [e]))
    (fun _ _ => Prim.val_injective (by rw [e, e, e]; exact A.act_mul ..)) (fun _ _ => by rw [Prim.inner_eq, e, e, gram, neg_neg]) d0 k0 moves
  have nef (c s : ℝ) (n : Nef (c • A.H + s • Prim.val y)) : Nef (c • A.H + s • Prim.val z) := by
    refine closedConvexHull_min (t := {x | Nef (c • A.H + s • Prim.val x)}) (Set.range_subset_iff.2 fun g => ?_) (fun x p x' q a b a0 b0 h => ?_)
      (isClosed_nef.preimage (f := fun x => c • A.H + s • Prim.val (h := A.H) x) (by fun_prop)) m
    · simpa [e] using show Nef (A.act g _) from Hom.nef _ n
    · exact (congrArg Nef (by rw [eq_sub_of_add_eq h, map_add, map_smul, map_smul]; module)).mp ((Nef.smul p a0).add (Nef.smul q b0))
  refine ⟨Prim.val y - Prim.val z, sub_ne_zero.2 (Prim.val_injective.ne ne), A.trueClasses.sub_mem t ⟨Prim.dot_val z, t.nef.imp fun c =>
    .imp (by simpa using nef c 1) (by simpa [sub_eq_add_neg] using nef c (-1))⟩, ‖Prim.val (h := A.H)‖ * √κ, fun c => ?_⟩
  simpa only [mul_assoc, linearCombination_apply, map_finsuppSum, map_smul, e, map_sub] using (Prim.val (h := A.H)).le_opNorm_of_le (le c)

end SteinbergRankThree.Picard.Wild
