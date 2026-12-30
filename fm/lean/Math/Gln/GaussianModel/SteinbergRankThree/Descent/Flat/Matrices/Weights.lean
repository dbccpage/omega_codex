import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.SemistableSubspace
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Limit
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.DirectSumTests
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Slabs.Main

namespace SteinbergRankThree.Descent.Matrices

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {S P : Set Site} {N : ℕ}

theorem Stable.sum_le_pads {L : Lin} [Tensor L] {X : Fin N ⊕ Fin N → L.Sub Unit} (h : Stable P N 0 (pi X)) (n : ℕ) {B} (b : On Pᶜ B) :
    ∑ m, rk (X (.inl m) ⊓ B) - n * rk B ≤ ∑ m : Fin N with n ≤ m.1, (1 - rk (X (.inr m))) := by
  have k := h b
  rw [show pi X ⊓ B.pow _ = pi (X · ⊓ B) by ext; simp [forall_and, Unique.forall_iff], rk_pi, Fintype.sum_sum_type] at k
  have l : ∑ m : Fin N, (rk B - rk (X (.inr m) ⊓ B)) ≤ ∑ m : Fin N, if n ≤ m.1 then 1 - rk (X (.inr m)) else rk B := Finset.sum_le_sum fun m _ => by
    split
    · linarith [rk_sup_add_inf (X (.inr m)) B, rk_le_one (X (.inr m) ⊔ B)]
    · simp
  simp only [Finset.sum_ite, not_le, Finset.sum_const, Fin.card_filter_val_lt, nsmul_eq_mul] at l
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at l
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.2 (min_le_right N n)) (rk_nonneg B)]

variable {I J : Type} {K F : I → Lin} [∀ i, Tensor (K i)] [∀ i, Complete (K i)] [∀ i, IsRich (K i)] [∀ i, Tensor (F i)] [∀ i, Complete (F i)]
  [∀ i, IsRich (F i)] (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (e : ∀ i, SitedFieldEmbedding (K i) (F i)) (A : J → ∀ i, (F i).Sub Unit)
  (s : S.Countable) (inf : S.Infinite) (p : P.Countable) (inf' : P.Infinite) (d : Disjoint S P) {R : J → Set Site} (sub : ∀ j, R j ⊆ P)
  (own : ∀ j i, On (S ∪ R j) (A j i)) (h : ∀ ε > 0, ∀ᶠ i in 𝒰, ∃ d : Spread (e i).range S P ε, ∀ j, d.Dense (e i).range (A j i))
include s inf p inf' d sub own h

theorem exists_weighted {j : Fin N → J} (onto : j.Surjective) : ∃ (c : FlatAmalgam (SitedFieldEmbedding.uprod 𝒰 e)) (X : J → c.N.Sub Unit),
    (∀ x, On (S ∪ R x) (X x)) ∧ (∀ x, rk (X x) = rk (ulim 𝒰 (A x))) ∧ Raised c.right S P (fun x => ulim 𝒰 (A x)) (fun x => c.left (X x)) ∧
      ∀ n ≤ N, ∀ r, (∀ᶠ i in 𝒰, ∀ B, On Pᶜ B → ∑ m, rk (A (j m) i ⊓ B) - n * rk B + 1 ≤ r) → ∀ B, On Pᶜ B → ∑ m, rk (X (j m) ⊓ B) - n * rk B ≤ r := by
  have o (j i) := On.mono (own j i) (Set.union_subset_union_right S (sub j))
  have (i : I) : Nonempty {X : (F i).Sub Unit // On (S ∪ P) X} := ⟨⊤, Class.top _⟩
  obtain ⟨δ, -, small, k⟩ := exists_slow_pos (l := (𝒰 : Filter I)) (p := fun δ i => ∃ G : J ⊕ Fin N → {X : (F i).Sub Unit // On (S ∪ P) X},
      Inside (e i) S P (N + δ) (pi fun b => (G (Sum.map j id b)).1) ∧
      |rk (pi fun b => (G (Sum.map j id b)).1) - N| ≤ δ ∧ (∀ x, |rk (G (.inl x)).1 - rk (A x i)| ≤ δ) ∧
      (∀ ⦃ι : Type⦄ [Finite ι] (k : ι → J) ⦃Y⦄, On Sᶜ Y → rk (pi (fun a => A (k a) i) ⊓ Y) ≤ rk (pi (fun a => (G (.inl (k a))).1) ⊓ Y) + δ * Nat.card ι) ∧
      (∀ n ≤ N, ∃ B, On Pᶜ B ∧ ∑ m : Fin N with n ≤ m.1, (1 - rk (G (.inr m)).1) ≤ ∑ m, rk (A (j m) i ⊓ B) - n * rk B + δ) ∧
      ∀ x, On (S ∪ R x) (G (.inl x)).1) fun δ pos => by
    obtain ⟨ε, pos, k⟩ := exists_slabs onto pos
    filter_upwards [h ε pos] with i ⟨D, dense⟩
    obtain ⟨G, C, g, c, k₁, k₂, k₃, k₄, k₅⟩ := k (e i) D s inf p inf' d sub (own · i) dense
    refine ⟨fun b => ⟨Sum.elim G C b, by cases b; exacts [On.mono (g _) (Set.union_subset_union_right S (sub _)), c _]⟩, ?_⟩
    simp only [Sum.elim_map]; exact ⟨k₁, k₂, k₃, k₄, k₅, g⟩
  obtain ⟨G, k⟩ := Filter.skolem.1 k
  have (x : J) := HasLim.of_on (s.union p) (o x)
  have (x : J ⊕ Fin N) := HasLim.of_on (s.union p) fun i => (G i x).2
  have near {f : I → ℝ} {a} (t : Tendsto f 𝒰 (𝓝 a)) (l : ∀ᶠ i in 𝒰, |f i| ≤ δ i) : a = 0 := abs_nonpos_iff.1 (le_of_tendsto_of_tendsto t.abs small l)
  have total : rk (ulim 𝒰 fun i => pi fun b => (G i (Sum.map j id b)).1) = N :=
    sub_eq_zero.1 (near ((tendsto_rk_ultralimit 𝒰 _).sub_const _) (k.mono fun _ k => k.2.1))
  obtain ⟨c, X, -, r, stable, keeps, tests⟩ := exists_stable_copy 𝒰 e (G := fun i => pi fun b => (G i (Sum.map j id b)).1) s inf p d
    (fun i => Class.pi _ fun _ => (G i _).2) fun ε pos => by
      filter_upwards [k, small.eventually_le_const pos] with i ⟨⟨M, X, m, a, b, stable, t⟩, _⟩ l
      exact ⟨M, X, m, a, b, fun B b => (stable b).trans (by rw [total]; have := rk_nonneg B; gcongr), t⟩
  rw [r, total] at stable
  rw [ultralimit_pi] at r keeps tests
  obtain ⟨X, rfl, x, r, same, rises⟩ := Raised.exists_pi c.left r keeps tests
  choose u hu using onto
  refine ⟨c, fun x => X (.inl (u x)), fun y => x _ _ (s.union (p.mono (sub y))) ?_, fun x => ?_, ?_, fun n l t k' B b => ?_⟩
  · exact on_ultralimit (k.mono fun i k => by simpa only [Sum.map_inl, hu] using k.2.2.2.2.2 y)
  · simp only [r, Sum.map_inl, hu]
    exact sub_eq_zero.1 (near ((tendsto_rk_ultralimit 𝒰 _).sub (tendsto_rk_ultralimit 𝒰 _)) (k.mono fun _ k => k.2.2.1 x))
  · refine .trans ?_ (rises.comp fun x => .inl (u x))
    simp only [Function.comp_def, Sum.map_inl, hu]
    refine .of_single (fun x => on_ultralimit (.of_forall (o x))) (fun x => on_ultralimit (.of_forall fun i => (G i _).2)) fun ι _ f Y y => ?_
    obtain ⟨Y, _, off, rfl⟩ := exists_ultralimit_on y
    simpa [Function.comp_def] using le_of_tendsto_of_tendsto (tendsto_rk_ultralimit 𝒰 _) ((tendsto_rk_ultralimit 𝒰 _).add (small.mul_const _))
      (k.mono fun i k => k.2.2.2.1 f (off i))
  · have q (m) : X (.inl (u (j m))) = X (.inl m) := same _ _ (by simp [hu])
    simp only [q]
    refine (stable.sum_le_pads n b).trans ?_
    simp only [r, Sum.map_inr, id]
    refine le_of_tendsto (tendsto_finsetSum _ fun m _ => (tendsto_rk_ultralimit 𝒰 _).const_sub 1) ?_
    filter_upwards [k, k', small.eventually_le_const one_pos] with i k k' one
    obtain ⟨B, b, k⟩ := k.2.2.2.2.1 n l
    linarith only [k, k' B b, one]

theorem exists_near_copy [Finite J] (j₀ : J) {ε : ℝ} (pos : 0 < ε) : ∃ (c : FlatAmalgam (SitedFieldEmbedding.uprod 𝒰 e)) (X : J → c.N.Sub Unit),
    (∀ x, On (S ∪ R x) (X x)) ∧ (∀ x, rk (X x) = rk (ulim 𝒰 (A x))) ∧ Raised c.right S P (fun x => ulim 𝒰 (A x)) (fun x => c.left (X x)) ∧
      ∀ t, Hall.surplus P t (X j₀) ≤ Hall.surplus P t (ulim 𝒰 (A j₀)) + ε := by
  have := HasLim.of_on (s.union (p.mono (sub j₀))) (own j₀)
  obtain ⟨k, ⟨f⟩⟩ := Finite.exists_equiv_fin J
  obtain ⟨n, large⟩ := exists_lt_nsmul pos (k + 3)
  rw [nsmul_eq_mul] at large
  have n0 : (0 : ℝ) < n := pos_of_mul_pos_left (large.trans' (by positivity)) pos.le
  obtain ⟨c, X, x, r, rises, bound⟩ := exists_weighted 𝒰 e A s inf p inf' d sub own h (j := Fin.append f.symm fun _ : Fin n => j₀)
    fun x => ⟨.castAdd n (f x), by simp⟩
  refine ⟨c, X, x, r, rises, fun t => ?_⟩
  obtain ⟨B, b, eq⟩ : ∃ B, On Pᶜ B ∧ Hall.surplus P t (X j₀) = rk (X j₀ ⊓ B) - t * rk B := ⟨_, Hall.crowd_off, rfl⟩
  rw [eq]
  obtain neg | t0 := le_total t 0
  · have : rk (ulim 𝒰 (A j₀)) - t ≤ Hall.surplus P t (ulim 𝒰 (A j₀)) := by simpa using Hall.le_surplus (S := P) (Class.top _) t (ulim 𝒰 (A j₀))
    nlinarith [rk_le_one B, rk_mono (inf_le_left : X j₀ ⊓ B ≤ _), r j₀]
  obtain big | t1 := le_total 1 t
  · have : 0 ≤ Hall.surplus P t (ulim 𝒰 (A j₀)) := by simpa [rk_bot] using Hall.le_surplus (S := P) (Class.bot _) t (ulim 𝒰 (A j₀))
    nlinarith [rk_nonneg B, rk_mono (inf_le_right : X j₀ ⊓ B ≤ _)]
  have l := bound ⌊t * n⌋₊ (le_add_left (Nat.floor_le_of_le (by nlinarith))) (n * Hall.surplus P t (ulim 𝒰 (A j₀)) + (k + 3)) (by
    filter_upwards [((tendsto_surplus 𝒰 (A j₀) P t).const_mul (n : ℝ)).eventually_le_const (lt_add_one _)] with i l B b
    have u : ∑ m, rk (A (f.symm m) i ⊓ B) ≤ k := (Finset.sum_le_sum fun _ _ => rk_le_one _).trans (by simp)
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (Hall.le_surplus b t (A j₀ i)) n0.le, rk_le_one B,
      mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (t * n)).le (rk_nonneg B)]) B b
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at l
  have u : 0 ≤ ∑ m, rk (X (f.symm m) ⊓ B) := Finset.sum_nonneg (by simp)
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg t0 n0.le)) (rk_nonneg B)]) n0

end SteinbergRankThree.Descent.Matrices
