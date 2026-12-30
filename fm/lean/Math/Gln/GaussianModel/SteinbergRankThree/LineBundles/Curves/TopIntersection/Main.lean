import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.IntersectionNumbers.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.TopIntersection.Cocycle
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.TopIntersection.EulerKoszulExactness

noncomputable section
namespace SteinbergRankThree.Bundles.Curves
open CategoryTheory Filter Topology NefGradedModule Function
universe u
variable {M M' : Weights} {R : Type u} [Ring R] [Length R] {e e' : ℕ} {P Q N T : NefGradedModule M R} {C C' : Coefficients} {a b : M.nef} {δ ε : M.Vert}

def NefGradedModule.HasDim (T : NefGradedModule M R) (n : ℕ) : Prop := ∀ {a b : M.nef} {δ}, 0 ≤ δ → b - a = M.wt δ → (T.quot a b).Grows M.nef n

structure NefGradedModule.IsTop (T : NefGradedModule M R) {n : ℕ} (B : M.Vert →+ MultilinearMap ℤ (fun _ : Fin n => M.Λ) ℝ) : Prop where
  eq {a b : M.nef} {δ} : 0 ≤ δ → b - a = M.wt δ → ∀ μ : Fin n → M.nef,
    B δ (μ ·) = ∑ I : Finset (Fin n), (-1) ^ (n - I.card) * ((T.quot a b).length (∑ i ∈ I, μ i)).toReal
  tendsto {a b : M.nef} {δ} : 0 ≤ δ → b - a = M.wt δ → ∀ μ : M.nef,
    Tendsto (fun k : ℕ => n.factorial * ((T.quot a b).length (k • μ)).toReal / k ^ n) atTop (𝓝 (B δ fun _ => μ))
  nonneg {δ μ} : 0 ≤ δ → (∀ i, μ i ∈ M.nef) → 0 ≤ B δ μ
  perm (δ μ) (g : Equiv.Perm (Fin n)) : B δ (μ ∘ g) = B δ μ
  exchange (δ ε μ i) : B δ (update μ i (M.wt ε)) = B ε (update μ i (M.wt δ))
  eq_zero {δ μ} (I : Set (Fin n)) (s : Fin n → M.S) : 0 ≤ δ → M.Generates M.nef (insert (1, M.wt δ) ((fun i => (s i, μ i)) '' I)) → B δ μ = 0

open RegularModule in
theorem NefGradedModule.Flat.exists_top {n} (t : T.Flat) (d : T.HasDim n) : ∃ B : _ →+ MultilinearMap ℤ (fun _ : Fin n => M.Λ) ℝ, T.IsTop B := by
  choose! L h using fun δ (p : 0 ≤ δ) => exists_counts t p (d p)
  have c {δ ε} (p : 0 ≤ δ) (q : 0 ≤ ε) := (h δ p).cocycle t p q (h ε q) (h _ (add_nonneg p q))
  have s (δ : M.Vert) : ∃ x ≥ 0, ∃ y ≥ 0, x - y = δ := ⟨_, posPart_nonneg δ, _, negPart_nonneg δ, posPart_sub_negPart δ⟩
  obtain ⟨B, k⟩ := exists_extend (N := .nonneg M.Vert) (fun δ => let ⟨x, p, y, q, e⟩ := s δ; ⟨y, q, by simpa [← e]⟩)
    (.mk' (fun δ => RegularModule.leading (L δ.1)) fun δ ε => by ext; simp [leading_apply, c δ.2 ε.2, polys_const (L _).2]) fun _ => AddGroup.isAddUnit _
  replace k {δ} (p : 0 ≤ δ) (μ) : B δ μ = (L δ).1 (∏ i, (mono (μ i) - 1)) := congr($(k ⟨δ, p⟩) μ)
  have f {a b : M.nef} {δ} (p : 0 ≤ δ) (e : b - a = M.wt δ) {μ o} (w : Finset (Fin n) → M.nef) (l : ∀ I, (w I).1 = o + ∑ i ∈ I, μ i) :
      B δ μ = ∑ I, (-1) ^ (n - I.card) * ((T.quot a b).length (w I)).toReal := by
    simp only [(h δ p).eq p e, l, ← add_assoc, RegularModule.difference_eq, polys_const (L _).2, k p]
  refine ⟨B, fun p e μ => f p e (o := 0) _ (by simp), fun {a b δ} p e μ => ?_, fun {δ μ} p m => ?_, fun δ μ g => ?_, fun δ ε μ i => ?_, fun {δ μ} I s p g => ?_⟩
  · rw [k p, ← polys_const (L _).2 a.1]
    simpa [(h δ p).eq p e, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow] using
      tendsto_leading (n := n) ((L δ).1 ∘ₗ .mulLeft ℝ (mono a.1)) (x := mono μ.1) fun j l => by
        simpa [pow_sub_mul_pow _ l] using polys_mul (L δ).2 (mono a.1) (fun _ => μ) ((mono μ.1 - 1) ^ (j - (n + 1)))
  · obtain ⟨a, b, e⟩ := exists_sub_eq (M.wt δ)
    exact ((t.good p e).difference_nonneg 0 fun i => ⟨_, m i⟩).trans (f p e (o := 0) _ (by simp)).ge
  · obtain ⟨x, p, y, q, rfl⟩ := s δ
    simp [k p, k q, Equiv.prod_comp g fun i => mono (μ i) - 1]
  · have z {δ ε} (p : 0 ≤ δ) (q : 0 ≤ ε) : B δ (update μ i (M.wt ε)) = B ε (update μ i (M.wt δ)) := by
      simp only [k p, k q, prod_update, sub_mul, one_mul, map_sub]
      rw [sub_eq_sub_iff_add_eq_add, add_comm, ← c q p, add_comm, c p q, add_comm]
    obtain ⟨x, p, y, q, rfl⟩ := s δ
    obtain ⟨x', p', y', q', rfl⟩ := s ε
    simp [z p p', z p q', z q p', z q q']; ring
  · classical
    obtain ⟨a, b, e⟩ := exists_sub_eq (M.wt δ)
    choose x y l using fun i => exists_sub_eq (μ i)
    replace l (J : Finset (Fin n)) : (∑ i ∈ Jᶜ, x i + ∑ i ∈ J, y i).1 = ∑ i, (x i).1 + ∑ i ∈ J, μ i := by simp [← l, ← J.sum_compl_add_sum]
    refine (f p e _ l).trans (euler_of_generates (t.good p e).regular (t.good p e).finite (s := I.indicator s) (fun i => ?_) l g ?_)
    · by_cases m : i ∈ I
      exacts [by simpa [m] using g.1 _ (.inr ⟨i, m, rfl⟩), by simp [m]]
    · rintro _ (rfl | ⟨i, m, rfl⟩)
      · refine .inr fun c d r m => LinearMap.ext <| (Submodule.Quotient.mk_surjective _).forall.2 fun x => ?_
        have o : 1 ∈ M.sec (b - a) := e ▸ M.one_mem_wt p
        rw [Sub.quot_act _ (by simpa using M.mul_mem (M.one_mem_wt p) m), LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero, lower_eq o]
        exact ⟨_, T.act_act (by simpa) (by convert m using 2; push_cast; grind) x⟩
      · exact .inl ⟨i, by simp [m]⟩

end SteinbergRankThree.Bundles.Curves
