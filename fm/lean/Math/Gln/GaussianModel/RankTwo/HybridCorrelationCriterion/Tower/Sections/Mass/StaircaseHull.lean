import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.FlagSums
import Gln.GaussianModel.MaassForms.Variety.Hull.Basic

namespace RankTwoForms.Hybrid.Stair
open GaussianFoundations GaussianFoundations.Galois Maass Finset Filter Topology Hulls
variable {ι I : Type*} [DecidableEq ι] {l : Filter I} {s : Finset ι} {r : ℕ} {Λ : ℝ} {Ω : Lin} [Tensor Ω] {k : SubField Ω}

theorem tendsto_low {c : I → ι → ℕ → ℝ} {c' : ι → ℕ → ℝ} (h : ∀ j, ∀ t < r, Tendsto (c · j t) l (𝓝 (c' j t))) :
    Tendsto (fun i => low (c i) s r) l (𝓝 (low c' s r)) := by
  refine tendsto_finsetSum _ fun k m => ?_
  rw [mem_range] at m
  induction s using Finset.induction generalizing k with
  | empty => exact tendsto_const_nhds
  | insert j s n ih =>
    have e (c) : density c (insert j s) = _ * density c s := prod_insert n
    simp only [e, coeff_mul_range _ (density _ _)]
    refine tendsto_finsetSum _ fun t p => .mul ?_ (ih _ (by omega))
    rw [mem_range] at p
    obtain _ | t := t
    · simpa [sub_mul] using h j 0 (by omega)
    · simpa [sub_mul] using (h j (t + 1) (by omega)).sub (h j t (by omega))

theorem rawHull_stair_le {F : ι → ℕ → Ω.Sub Unit} {A R : ι → Ω.Sub Unit} {S : ι → Set Site} (a : ∀ j, Antitone (F j))
    (d : Pairwise fun i j => Disjoint (S i) (S j)) (f : ∀ j t, On (S j) (F j t)) (o : ∀ j, On (S j) (A j)) (o' : ∀ j, On (S j) (R j))
    (c : ∀ j, k (F j 0)) (c' : ∀ j, k (R j)) (le : ∀ j, R j ≤ F j 0) (p : 0 ≤ Λ) :
    rawHull k Λ (stair F s r) (s.sup A) ≤
      exc (stair F s r) (s.sup R) + Λ * (∏ j ∈ s, exc (F j 0) (A j) - ∏ j ∈ s, (exc (F j 0) (A j) - exc (R j) (A j))) := by
  have x := excess_staircase a d f o s 0
  have y := excess_staircase (A := A ⊔ R) a d f (fun j => Class.sup _ (o j) (o' j)) s 0
  simp only [stair_zero, low_zero, sub_zero, Pi.sup_apply, exc_sup_eq_sub_of_le (le _), sup_sup] at x y
  refine (rawHull_le (K := s.inf (F · 0) ⊓ s.sup R) p (k.inf (k.finsetInf fun j _ => c j) (k.finsetSup fun j _ => c' j))).trans ?_
  rw [excess_inf_right_of_le₂ (stair_le a), ← x, ← y]
  gcongr
  rw [le_sub_comm, ← exc_sup_eq_sub_of_le inf_le_left]; gcongr; exact inf_le_right

theorem exists_rawHull_le [Complete Ω] {F : I → ι → ℕ → Ω.Sub Unit} {A : I → ι → Ω.Sub Unit} {S : I → ι → Set Site} {κ : ι → I → ℝ} {p : ι → ℕ → ℝ}
    (a : ∀ i j, Antitone (F i j)) (d : ∀ i, Pairwise fun j j' => Disjoint (S i j) (S i j')) (f : ∀ i j t, On (S i j) (F i j t)) (o : ∀ i j, On (S i j) (A i j))
    (c : ∀ i j t, k (F i j t)) (pos : ∀ i j, 0 < exc (F i j 0) (A i j)) (κ0 : ∀ j i, 0 < κ j i) (l0 : 0 ≤ Λ)
    (h : ∀ᶠ W in atTop, ∀ j, ∀ t ≤ r, Tendsto (fun i => rawHull k (W * κ j i) (F i j t) (A i j) / (κ j i * exc (F i j 0) (A i j))) l (𝓝 (p j t))) :
    ∃ g : I → ℝ, Tendsto g l (𝓝 (∏ j ∈ s, p j 0 - low (fun j t => p j 0 - p j (t + 1)) s r)) ∧
      ∀ i, rawHull k (Λ * ∏ j ∈ s, κ j i) (stair (F i) s r) (s.sup (A i)) ≤ (∏ j ∈ s, κ j i * exc (F i j 0) (A i j)) * g i := by
  obtain ⟨W, w, h₀, h₁⟩ := ((eventually_ge_atTop 0).and (h.and ((tendsto_atTop_add_const_right _ 1 tendsto_id).eventually h))).exists
  have w0 (i j) : 0 ≤ (W + 1) * κ j i := mul_nonneg (by linarith) (κ0 j i).le
  let R i j := minimiser k ((W + 1) * κ j i) (F i j 0) (A i j)
  have m (i j) : IsMinimiser k _ (F i j 0) (A i j) (R i j) := isMinimiser (c i j 0) (w0 i j) _
  have o' (i j) : On (S i j) (R i j) := on_minimiser (w0 i j) (f i j 0) (o i j)
  let σ i j := exc (R i j) (A i j) / exc (F i j 0) (A i j)
  let q i j t := exc (F i j t) (R i j) / (κ j i * exc (F i j 0) (A i j))
  have eσ (i j) : exc (R i j) (A i j) = exc (F i j 0) (A i j) * σ i j := (mul_div_cancel₀ _ (pos i j).ne').symm
  have eq (i j t) : exc (F i j t) (R i j) = κ j i * exc (F i j 0) (A i j) * q i j t := (mul_div_cancel₀ _ (mul_pos (κ0 j i) (pos i j)).ne').symm
  have null (j) : Tendsto (σ · j) l (𝓝 0) := by
    refine squeeze_zero (fun i => div_nonneg (exc_nonneg ..) (pos i j).le) (fun i => ?_) (sub_self (p j 0) ▸ (h₁ j 0 r.zero_le).sub (h₀ j 0 r.zero_le))
    have := (m i j).tangent (mul_nonneg w (κ0 j i).le)
    rw [← sub_div, le_div_iff₀ (mul_pos (κ0 j i) (pos i j)), id]; rw [eσ] at this; linarith
  have dim (j t) (le : t ≤ r) : Tendsto (q · j t) l (𝓝 (p j t)) := by
    have := (h₁ j t le).sub ((null j).const_mul (W + 1))
    rw [mul_zero, sub_zero] at this
    refine this.squeeze (h₁ j t le) (fun i => ?_) fun i => div_le_div_of_nonneg_right ((m i j).excess_le_rawHull (c i j t) (a i j t.zero_le)) (mul_pos (κ0 j i) (pos i j)).le
    have := rawHull_le (N := F i j t) (A := A i j) (w0 i j) (m i j).mem
    rw [sub_le_iff_le_add, div_le_iff₀ (mul_pos (κ0 j i) (pos i j)), id]; rw [eσ, eq] at this; linarith
  refine ⟨fun i => ∏ j ∈ s, q i j 0 - low (fun j t => q i j 0 - q i j (t + 1)) s r + Λ * (1 - ∏ j ∈ s, (1 - σ i j)), ?_, fun i => ?_⟩
  · simpa using ((tendsto_finsetProd s fun j _ => dim j 0 r.zero_le).sub (tendsto_low (s := s) fun j t m => (dim j 0 r.zero_le).sub (dim j (t + 1) m))).add
      (((tendsto_finsetProd s fun j _ => (null j).const_sub 1).const_sub 1).const_mul Λ)
  refine (rawHull_stair_le (a i) (d i) (f i) (o i) (o' i) (c i · 0) (m i · |>.mem) (m i · |>.le) (mul_nonneg l0 (prod_nonneg fun j _ => (κ0 j i).le))).trans_eq ?_
  simp only [excess_staircase (a i) (d i) (f i) (o' i), eq, eσ, ← mul_sub, ← mul_one_sub, low_mul, prod_mul_distrib]
  ring

end RankTwoForms.Hybrid.Stair
