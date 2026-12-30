import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Slabs.Image
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Slabs.Padding

namespace SteinbergRankThree.Descent.Matrices

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Slabs

theorem exists_slabs {J : Type} {N : ℕ} {j : Fin N → J} (onto : j.Surjective) {δ : ℝ} (pos : 0 < δ) : ∃ ε > 0,
    ∀ {K F : Lin} [Tensor K] [Complete K] [IsRich K] [Tensor F] [Complete F] [IsRich F] (e : SitedFieldEmbedding K F) {S P : Set Site} {R : J → Set Site}
      {A : J → F.Sub Unit} (d : Spread e.range S P ε), S.Countable → S.Infinite → P.Countable → P.Infinite → Disjoint S P → (∀ x, R x ⊆ P) →
      (∀ x, On (S ∪ R x) (A x)) → (∀ x, d.Dense e.range (A x)) →
      ∃ (G : J → F.Sub Unit) (C : Fin N → F.Sub Unit), (∀ x, On (S ∪ R x) (G x)) ∧ (∀ m, On (S ∪ P) (C m)) ∧
        Inside e S P (N + δ) (pi (Sum.elim (G ∘ j) C)) ∧ |rk (pi (Sum.elim (G ∘ j) C)) - N| ≤ δ ∧ (∀ x, |rk (G x) - rk (A x)| ≤ δ) ∧
        (∀ ⦃ι : Type⦄ [Finite ι] (k : ι → J) ⦃Y⦄, On Sᶜ Y → rk (pi (A ∘ k) ⊓ Y) ≤ rk (pi (G ∘ k) ⊓ Y) + δ * Nat.card ι) ∧
        ∀ n ≤ N, ∃ B, On Pᶜ B ∧ ∑ m : Fin N with n ≤ m.1, (1 - rk (C m)) ≤ ∑ m, rk (A (j m) ⊓ B) - n * rk B + δ := by
  have := Finite.of_surjective j onto
  obtain ⟨L, small⟩ := exists_nat_one_div_lt (show 0 < δ / (5 * N + 2) by positivity)
  have l : (1 : ℝ) ≤ (L + 1 : ℕ) := by simp
  obtain ⟨η, def_η, lo, hi⟩ : ∃ η : ℝ, 1 / (L + 1 : ℝ) = η ∧ 0 < η ∧ η ≤ 1 := ⟨_, rfl, by positivity, by bound⟩
  rw [def_η, lt_div_iff₀ (by positivity)] at small
  have := mul_nonneg N.cast_nonneg lo.le
  refine ⟨η / 6, by positivity, fun {K F} _ _ _ _ _ _ e S P R A d s inf p inf' dis r o dense => ?_⟩
  obtain ⟨M, Z, h, z⟩ := exists_near d (by positivity) (by linarith) s p dis r o dense
  rw [mul_div_cancel₀ _ (by simp)] at h
  obtain ⟨γ, C, g, stable, mean, tail⟩ := exists_pads e p inf' l (Z <| j ·) h.off h.nonneg h.sparse
  obtain ⟨G, on, inside, H, off, count, tests⟩ := exists_normal e (Sum.elim (γ.gr <| Z ·) C) s inf p dis
    (fun k => h.pos.ne' (((γ.map e).gr.rk_eq M).symm.trans (rk_eq_zero.2 k))) ((g.map e).gr h.off)
  rw [Spec.rk_eq] at tests
  simp only [div_eq_mul_one_div (rk M), Nat.cast_succ, def_η] at stable tail
  have own (x) : On (S ∪ R x) (G (.inl x)) := on _ _ ((g.mono (by simp)).gr (z x))
  have size (u) : rk M * rk (G u) = rk (e (Sum.elim (γ.gr <| Z ·) C u) ⊓ (γ.map e).gr M) := by
    simpa [rk_pi_inf_pow] using tests (fun _ : Unit => u) (Class.top _)
  obtain ⟨H₁, off₁, count₁, near⟩ := h.existsCountableExceptional
  have rises {ι : Type} [Finite ι] (k : ι → J) {Y} (y : On Sᶜ Y) : rk (pi (A ∘ k) ⊓ Y) ≤ rk (pi (G ∘ .inl ∘ k) ⊓ Y) + η * Nat.card ι := by
    obtain ⟨H₂, off₂, count₂, g⟩ := (g.map e).exists_countable
    obtain ⟨q, T, f, -, -, t, v⟩ := exists_perm_fresh (s.union p) (count.union (count₁.union count₂)) Y
    replace y := On.image y q
    rw [Set.image_compl_eq q.bijective, Site.image_of_fix fun s m => f s (.inl m)] at y
    have move {A : J → F.Sub Unit} (o : ∀ x, On (S ∪ R x) (A x)) : rk (pi (A ∘ k) ⊓ Y) = rk (pi (A ∘ k) ⊓ perm q Y) := by
      rw [← (perm q).rk_eq, Hom.map_inf, On.fixed (X := pi (A ∘ k)) (Class.pi _ fun i => On.mono (o _) (by gcongr; exact r _)) f]
    replace y : On (H ∪ (H₁ ∪ H₂))ᶜ (perm q Y) := On.mono (On.inter y v) (by clear * - off off₁ off₂ t; grind)
    rw [← Function.comp_assoc, move o, move (A := G ∘ .inl) own, Function.comp_assoc, ← sub_le_iff_le_add, ← mul_le_mul_iff_right₀ h.pos]
    grw [near k (On.mono y (by gcongr; grind)), tests _ (On.mono y (by simp)), ← (γ.map e).gr.rk_eq, Lax.inf_le, Lax.inf_le,
      g.gr_off (On.mono y (by gcongr; grind))]
    simp [γ.map_gr]
  have lower (x) : rk (A x) ≤ rk (G (.inl x)) + η := by simpa using rises (fun _ : Unit => x) (Class.top _)
  have upper : ∑ m, rk (G (.inl (j m))) + ∑ m, rk (G (.inr m)) ≤ N + η := le_of_mul_le_mul_left (by
    simpa [rk_pi_inf_pow, mul_add (rk M) (∑ _, _), Finset.mul_sum, size, mul_comm (_ + η), Spec.rk_eq] using stable.map e ((g.map e).gr h.off)) h.pos
  have pad (m) := (size (.inr m)).symm
  simp only [Sum.elim_inr] at pad
  simp only [pad, ← mul_one_sub, ← Finset.mul_sum] at mean tail
  replace mean : ∑ m, (1 - rk (G (.inr m))) ≤ ∑ m, rk (A (j m)) + (2 * N + 1) * η := le_of_mul_le_mul_left (by
    grw [mean, Finset.mul_sum, h.dense]; simp [← Finset.sum_mul, Finset.sum_add_distrib]; linarith) h.pos
  have add {f g : Fin N → ℝ} (h : ∀ m, f m ≤ g m) := Finset.sum_le_sum (s := .univ) fun m _ => h m
  have gain (m) := Finset.single_le_sum (fun m _ => sub_nonneg.2 (lower (j m))) (Finset.mem_univ m)
  refine ⟨G ∘ .inl, G ∘ .inr, own, fun m => on _ _ (by simp), ?_, ?_, onto.forall.2 fun m => ?_,
    fun ι _ k Y y => (rises k y).trans (add_le_add le_rfl (by gcongr; linarith)), fun n le => ?_⟩
  · convert inside (Sum.map j id) (N + δ) (by rw [Sum.elim_comp_map]; exact stable.mono (by linarith) le_rfl)
    exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  · have a := add fun m => lower (j m)
    simp [Finset.sum_add_distrib] at a mean ⊢; exact abs_le.2 ⟨by linarith, by linarith⟩
  · have a := gain m
    simp [Finset.sum_add_distrib] at a mean ⊢; exact abs_le.2 ⟨by linarith [lower (j m)], by linarith⟩
  · obtain ⟨B, b, t⟩ := tail n le
    obtain ⟨B', b', u, v⟩ := h.back b
    have a := add fun m => v (j m)
    have w := add fun m => near (fun _ : Unit => j m) (Class.top _)
    simp [rk_pi_inf_pow, ← Finset.mul_sum, Finset.sum_add_distrib] at a w
    refine ⟨B', b', le_of_mul_le_mul_left ?_ h.pos⟩
    have := h.pos
    dsimp only [Function.comp]
    linear_combination t + a + w + (n : ℝ) * u + rk M * (mean + small.le + η * (Nat.cast_le (α := ℝ)).2 le)

end SteinbergRankThree.Descent.Matrices
