import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.SemistableExtensions

namespace SteinbergRankThree.Descent.Matrices.Slabs

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {K F : Lin} [Tensor K] [Tensor F] {J ι : Type} [Finite ι] {S P : Set Site} {ε : ℝ}

theorem image_right_le {f : F.Map Unit Unit} {Y} (i : Indep Y f.graph) : (f.right ι).image Y ≤ Y := Lin.Map.image_le_iff.2 fun y m => by
  obtain ⟨z, k, e⟩ := mem_map.1 ((tens_map i .fst).le (show (y ·.1) ∈ _ by simpa))
  rw [mem_tens] at k; rw [Lin.Map.mem_preimage]
  convert k.1 (.inr ()) using 2 with p
  rw [← congrFun (Lin.Map.mem_graph.1 (k.2 p)) (), Lin.Map.right_apply]
  exact congr(f $(funext fun u => by simpa using (congrFun e (p, u)).symm) ())

theorem excess_pi_le₂ {X Y : ι → F.Sub Unit} (h : ∀ i, exc (X i) (Y i) ≤ ε) : exc (pi X) (pi Y) ≤ Nat.card ι * ε := by
  have := Fintype.ofFinite ι
  rw [excess_eq_rank_sub_rank_inf₂, show pi X ⊓ pi Y = pi (X ⊓ Y) by ext; simp [forall_and]]
  simpa [excess_eq_rank_sub_rank_inf₂] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i

structure Near (e : SitedFieldEmbedding K F) (P : Set Site) (A : J → F.Sub Unit) (M : F.Sub Unit) (Z : J → K.Sub Unit) (s η : ℝ) : Prop where
  pos : 0 < rk M
  off : On Pᶜ M
  nonneg : 0 ≤ s
  sparse (B) : rk (M ⊓ e B) ≤ s * rk B + η * rk M
  dense (x) : s * rk (Z x) ≤ (rk (A x) + η) * rk M
  existsCountableExceptional : ∃ H ⊆ Pᶜ, H.Countable ∧ ∀ ⦃ι : Type⦄ [Finite ι] (k : ι → J) ⦃Y⦄, On Hᶜ Y →
    rk M * (rk (pi (A ∘ k) ⊓ Y) - η * Nat.card ι) ≤ rk (e (pi (Z ∘ k)) ⊓ Y ⊓ M.pow _)
  back {B} : On Pᶜ B → ∃ C, On Pᶜ C ∧ rk M * (rk C - η) ≤ rk (M ⊓ B) ∧ ∀ x, rk (e (Z x) ⊓ M ⊓ B) ≤ rk M * (rk (A x ⊓ C) + η)

theorem exists_near [Complete K] [Complete F] [IsRich F] {e : SitedFieldEmbedding K F} {R : J → Set Site} {A : J → F.Sub Unit} (d : Spread e.range S P ε)
    (lo : 0 ≤ ε) (hi : ε ≤ 2⁻¹) (s : S.Countable) (p : P.Countable) (j : Disjoint S P) (r : ∀ x, R x ⊆ P) (o : ∀ x, On (S ∪ R x) (A x))
    (h : ∀ x, d.Dense e.range (A x)) : ∃ M Z, Near e P A M Z d.density (6 * ε) ∧ ∀ x, On (P \ R x)ᶜ (Z x) := by
  obtain ⟨Q, φ, t, n, pos, q, f, sparse⟩ := d
  replace sparse (Z) := (sparse (e.range_self Z)).trans_eq (by rw [e.rk_eq] : _ = t * rk Z + ε * rk Q)
  replace h (x) : ∃ Z, On (P \ R x)ᶜ Z ∧ 2 * exc (A x ⊓ Q) (φ.preimage (e Z)) + t * rk Z ≤ (rk (A x) + ε) * rk Q := by
    obtain ⟨_, ⟨Z, -, rfl⟩, k⟩ := h x
    obtain ⟨H, l, c, o⟩ := On.exists_countable (show On (P \ R x)ᶜ (A x ⊓ Q) by sites [o x])
    obtain ⟨H', l', c', f⟩ := On.exists_countable f
    obtain ⟨g, T, fix, -, -, d, z⟩ := exists_perm_fresh (c.union c') p Z
    refine ⟨perm g Z, by sites, ?_⟩
    dsimp only at k
    rw [← (perm g).excess_hom_eq, On.fixed (On.inl o) fix] at k
    simpa [Lin.Map.preimage, On.fixed (On.inr f) fix] using k
  choose Z z dense using h
  have size (x) : rk (A x ⊓ Q) = rk (A x) * rk Q := Indep.rk_inf (by sites [o x, r x])
  have ker : rk (Q ⊓ φ.ker) ≤ ε * rk Q := by simpa [rk_bot] using sparse ⊥
  have q0 : 0 < rk Q := rk_bot (α := F.Sub Unit) ▸ rk_strictMono n.bot_lt
  have le := φ.rk_image_le Q
  have ge := φ.rk_exact Q
  have half : rk Q ≤ 2 * rk (φ.image Q) := by nlinarith
  have small := mul_le_mul_of_nonneg_left half lo
  have := mul_nonneg lo q0.le
  have near (x) : exc (A x ⊓ Q) (φ.preimage (e (Z x))) + exc (Q ⊓ φ.preimage (e (Z x))) (A x) ≤ 2 * ε * rk Q := by
    have := dense x
    simp only [excess_eq_rank_sub_rank_inf₂, inf_comm _ (A x), inf_assoc] at this ⊢; linarith [sparse (Z x), size x]
  refine ⟨φ.image Q, Z, ⟨by linarith, Class.relImage _ f (by sites), pos.le, fun B => ?_, fun x => ?_, ?_, fun {B} b => ?_⟩, z⟩
  · grw [← φ.image_inf_preimage, φ.rk_image_le (Q ⊓ _), sparse]; dsimp only; linarith
  · dsimp only; nlinarith [dense x, exc_nonneg (A x ⊓ Q) (φ.preimage (e (Z x))), rk_le_one (A x)]
  · obtain ⟨H, l, c, f⟩ := On.exists_countable f
    obtain ⟨H', l', c', q⟩ := On.exists_countable q
    refine ⟨H ∪ H', by sites, c.union c', fun ι _ k Y y => ?_⟩
    have a : On (S ∪ P) (pi (A ∘ k)) := Class.pi _ fun i => On.mono (o _) (by gcongr; exact r _)
    have pow (B : F.Sub Unit) : B.pow (ι × Unit) = B.right ι := by ext; simp [Unique.forall_iff]
    have big : rk (pi (A ∘ k) ⊓ Y ⊓ Q.right ι) = _ := pow Q ▸ rk_inf_pow (by sites)
    have u : exc (pi (A ∘ k) ⊓ Y ⊓ Q.right ι) ((φ.right ι).preimage (e (pi (Z ∘ k)))) ≤ Nat.card ι * (2 * ε * rk Q) :=
      le_trans (excess_mono₃ (fun _ => by simp +contextual) fun _ => by simp) (excess_pi_le₂ fun i => (le_add_of_nonneg_right (by simp)).trans (near (k i)))
    have v : rk (pi (A ∘ k) ⊓ Y ⊓ Q.right ι ⊓ (φ.right ι).preimage (e (pi (Z ∘ k))) ⊓ (φ.right ι).ker) ≤ Nat.card ι * (ε * rk Q) := by
      grw [← ker, ← rk_right]; exact rk_mono fun _ => by simp +contextual [funext_iff]
    have w := (φ.right ι).rk_exact (pi (A ∘ k) ⊓ Y ⊓ Q.right ι ⊓ (φ.right ι).preimage (e (pi (Z ∘ k))))
    have m : (φ.right ι).image (pi (A ∘ k) ⊓ Y ⊓ Q.right ι) ⊓ e (pi (Z ∘ k)) ≤ e (pi (Z ∘ k)) ⊓ Y ⊓ (φ.image Q).pow _ := by
      rw [pow, ← φ.image_right, inf_assoc (e _), inf_comm]
      exact inf_le_inf_left _ (le_inf (le_trans (by gcongr; order) (image_right_le (f := φ) (by sites))) (by gcongr; simp))
    rw [Lin.Map.image_inf_preimage] at w; rw [excess_eq_rank_sub_rank_inf₂] at u
    have c := (Nat.card ι).cast_nonneg (α := ℝ)
    linarith [rk_mono m, mul_le_mul_of_nonneg_left small c, mul_le_mul_of_nonneg_left le (rk_nonneg (pi (A ∘ k) ⊓ Y))]
  · obtain ⟨C, size, c, k⟩ := exists_cancelled (B := Q ⊓ φ.preimage B) (s.union p) q inf_le_left
    refine ⟨C, c _ (by simp) (Class.inf _ (by sites) (Class.relPreimage _ f b)), ?_, fun x => ?_⟩
    · have u := φ.rk_exact (Q ⊓ φ.preimage B)
      have v : rk (Q ⊓ φ.preimage B ⊓ φ.ker) ≤ rk (Q ⊓ φ.ker) := by gcongr; simp
      rw [φ.image_inf_preimage] at u
      linarith [mul_le_mul_of_nonneg_left le (rk_nonneg C)]
    · have u := k (On.mono (o x) (by gcongr; exact r x))
      have v : exc (Q ⊓ φ.preimage (e (Z x)) ⊓ φ.preimage B) (A x) ≤ exc (Q ⊓ φ.preimage (e (Z x))) (A x) := excess_mono₃ inf_le_left le_rfl
      have w : Q ⊓ φ.preimage (e (Z x)) ⊓ φ.preimage B ⊓ A x ≤ A x ⊓ (Q ⊓ φ.preimage B) := by order
      simp only [pow_unit] at u; rw [excess_eq_rank_sub_rank_inf₂] at v
      grw [inf_comm (e _), ← φ.image_inf_preimage, ← φ.image_inf_preimage, φ.rk_image_le (_ ⊓ _)]
      nlinarith [rk_mono w, near x, exc_nonneg (A x ⊓ Q) (φ.preimage (e (Z x))), rk_le_one (A x ⊓ C)]

end SteinbergRankThree.Descent.Matrices.Slabs
