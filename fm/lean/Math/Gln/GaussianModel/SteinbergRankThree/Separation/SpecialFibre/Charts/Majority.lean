import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.LargeDeviations
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.TensorToDirectSum

namespace SteinbergRankThree.Separation
open GaussianFoundations GaussianFoundations.Galois Maass Finset Lin.Sub Filter

variable {L : Lin} [Tensor L] {σ : Type*}

theorem disjoint_atLeast {S : σ → Set Site} (d : Pairwise fun a b => Disjoint (S a) (S b)) {A B : σ → L.Sub Unit} (oa : ∀ a, On (S a) (A a))
    (ob : ∀ a, On (S a) (B a)) (h : ∀ a, Disjoint (A a) (B a)) (s : Finset σ) {j k} (l : #s < j + k) : Disjoint (atLeast s A j) (atLeast s B k) := by
  classical
  induction s using Finset.induction generalizing j k with
  | empty => cases j <;> cases k <;> simp_all
  | insert a s n ih =>
    obtain _ | j := j
    · simp [atLeast_eq_bot (zero_add k ▸ l)]
    obtain _ | k := k
    · simp [atLeast_eq_bot l]
    rw [card_insert_of_notMem n] at l
    have i {A B : σ → L.Sub Unit} (oa : ∀ a, On (S a) (A a)) (ob : ∀ a, On (S a) (B a)) : ∀ b ∈ s, Indep (A b) (B a) :=
      fun b m => On.indep (oa b) (ob a) (d (ne_of_mem_of_not_mem m n))
    have e {C : σ → L.Sub Unit} (oc : ∀ a, On (S a) (C a)) (j k) (l : #s < j + k) : (atLeast s A j ⊔ C a) ⊓ (atLeast s B k ⊔ C a) = C a := by
      simpa [(ih l).eq_bot] using (inf_sup_pow (.atLeast (k := j) (i oa oc)) (.atLeast (k := k) (i ob oc))).symm
    have m (A : σ → L.Sub Unit) (j C) : atLeast s A (j + 1) ⊔ atLeast s A j ⊓ A a ≤ atLeast s A j ⊔ C :=
      le_sup_of_le_left (sup_le (atLeast_antitone _ _ j.le_succ) inf_le_left)
    rw [atLeast_insert_indep n (i oa oa), atLeast_insert_indep n (i ob ob), disjoint_iff_inf_le]
    exact h a ((inf_le_inf (sup_le_sup_left inf_le_right _) (m ..)).trans (e oa (j + 1) k (by omega)).le)
      ((inf_le_inf (m ..) (sup_le_sup_left inf_le_right _)).trans (e ob j (k + 1) (by omega)).le)

theorem prod_le_prod_add_card {s : Finset σ} {x y : σ → ℝ} {ρ : ℝ} (h : ∀ j ∈ s, 0 ≤ x j ∧ x j ≤ y j ∧ y j ≤ 1 ∧ y j ≤ x j + ρ) :
    ∏ j ∈ s, y j ≤ ∏ j ∈ s, x j + #s * ρ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n ih =>
    obtain ⟨⟨p, l, o, e⟩, h⟩ := (forall_mem_cons n _).1 h
    have := prod_le_one₀ (fun j m => (h j m).1) fun j m => (h j m).2.1.trans (h j m).2.2.1
    have := prod_le_prod₀ (fun j m => (h j m).1) fun j m => (h j m).2.1
    rw [prod_cons, prod_cons, card_cons]; push_cast; nlinarith [ih h]

def wordsWithFewExceptions {J : Type} {m : ℕ} (F : Finset J) (g : J × Fin m → Equiv.Perm Site) (r : ℕ) (B : J → L.Sub Unit) : L.Sub Unit :=
  F.inf fun j => atLeast univ (fun a => perm (g (j, a)) (B j)) (m - r)

theorem exists_majority {δ : ℝ} (p : 0 < δ) : ∃ ρ > 0, ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ (L : Lin) [Tensor L] [Complete L] [IsRich L] (X Y : L.Sub Unit) (S : Set Site)
    (α : ℝ) (k : ℕ), S.Countable → δ ≤ α → α ≤ rk X → rk X ≤ α + ρ → (1 - ρ) * m ≤ k →
      ∃ (g : Fin m → Equiv.Perm Site) (Z : L.Sub Unit), Pairwise (fun a b => Disjoint (g a '' S) (g b '' S)) ∧
        ∀ X', On S X' → α ≤ rk X' → rk X' ≤ α + ρ → exc X' Y + δ ≤ exc X Y →
          rk (atLeast univ (fun a => perm (g a) X) k ⊓ Z) ≤ ε * α ^ m ∧ exc (atLeast univ (fun a => perm (g a) X') k) Z ≤ ε * α ^ m := by
  obtain ⟨ρ, r, dev⟩ := exists_deviations (div_pos p four_pos) one_pos
  refine ⟨min ρ (δ ^ 2 / 4), by positivity, fun ε e => ?_⟩
  filter_upwards [(Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
    (neg_neg_of_pos (show 0 < (δ / 4) ^ 2 / 4 by positivity)))).eventually_le_const e] with m small L _ _ _ X Y S α k c da lo hi hk
  have r₁ := min_le_left ρ (δ ^ 2 / 4)
  have r₂ := min_le_right ρ (δ ^ 2 / 4)
  have a0 := p.trans_le da
  have a1 := lo.trans (rk_le_one X)
  obtain ⟨C, -, i⟩ := rich_top.exists_isCompl (auxiliaryOperator_top (X := X ⊓ Y))
  have ra : rk (X ⊓ C) = exc X Y := by
    have := rk_sup_add_inf X C
    rw [top_unique (i.sup_eq_top.ge.trans (sup_le_sup_right inf_le_left C))] at this
    rw [excess_eq_rank_sub_rank_inf₂]; linarith [rk_add_of_isCompl i, rk_top (L := L) (ι := Unit)]
  obtain ⟨T, cT, sub, x, y, a⟩ := Site.exists_large ((Site.eventually_subset c).and ((eventually_on X).and ((eventually_on Y).and (eventually_on (X ⊓ C)))))
  obtain ⟨g, ⟨-, -, d⟩, -⟩ := exists_copies (Fin m) Set.countable_empty cT cT (by simp)
  obtain ⟨θ, t⟩ : ∃ θ, (θ + δ / 4) * α = exc X Y := ⟨exc X Y / α - δ / 4, by field_simp; ring⟩
  have key {X A : L.Sub Unit} (x : On T X) (a : On T A) (hi : rk X ≤ α + min ρ (δ ^ 2 / 4)) {θ} (t : 0 ≤ θ) (l : (θ + δ / 4) * α ≤ rk (X ⊓ A)) :
      exc (atLeast univ (fun a => perm (g a) X) k) (atLeast univ (fun a => perm (g a) A) (⌊θ * m⌋₊ + 1)) ≤ ε * α ^ m :=
    ((dev L m k _ α (by linarith) a1 (fun _ => by rw [Emb.rk_eq]; linarith) (le_trans (by gcongr) hk)).2 _ _ θ _ d
      (fun b => ⟨On.image x _, On.image a _, by rwa [← Hom.map_inf, Emb.rk_eq]⟩) (by simpa using Nat.floor_le (by positivity))).trans
        (mul_le_mul_of_nonneg_right small (by positivity))
  refine ⟨g, atLeast univ (fun a => perm (g a) Y) (⌊(1 - θ) * m⌋₊ + 1), fun a b n => (d n).mono (by gcongr) (by gcongr), fun X' x' lo' hi' gap => ⟨?_, ?_⟩⟩
  · have dj := disjoint_atLeast d (fun b => On.image a (g b)) (fun b => On.image y (g b))
      (fun b => by rw [disjoint_iff, ← Hom.map_inf, inf_right_comm, i.inf_eq_bot]; simp) univ (j := ⌊θ * m⌋₊ + 1) (k := ⌊(1 - θ) * m⌋₊ + 1)
      (by rw [card_univ, Fintype.card_fin]; rify; linarith [Nat.lt_floor_add_one (θ * m), Nat.lt_floor_add_one ((1 - θ) * m)])
    refine le_trans ?_ ((excess_mono₃ (inf_le_left (b := atLeast univ (fun a => perm (g a) Y) (⌊(1 - θ) * m⌋₊ + 1))) le_rfl).trans
      (key x a hi (θ := θ) (by nlinarith [exc_nonneg X' Y]) (by simp [ra, t])))
    rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, dj.symm.eq_bot]; simp
  · exact key (On.mono x' sub) y hi' (by nlinarith [excess_le_rk₂ X Y]) (by rw [excess_eq_rank_sub_rank_inf₂ X'] at gap; nlinarith)

theorem exists_wordsWithFewExceptions_test (J : Type) [Fintype J] {δ : ℝ} (p : 0 < δ) : ∃ d > 0, ∃ ρ > 0, ∀ ε > 0, ∀ᶠ m : ℕ in atTop,
    ∀ {L : Lin} [Tensor L] [Complete L] [IsRich L] {N : Type} [Finite N] {B : N → J → L.Sub Unit} {S : Set Site} {α : J → ℝ} {F : Finset J}
      {g : J × Fin m → Equiv.Perm Site} {r : ℕ}, S.Countable → (∀ i j, On S (B i j) ∧ α j ≤ rk (B i j) ∧ rk (B i j) ≤ α j + ρ) → (∀ j, j ∈ F ↔ d ≤ α j) →
      Pairwise (fun a b => Disjoint (g a '' S) (g b '' S)) → r ≤ ρ * m → ∀ i Y, ∃ Z, ∀ i', exc (.pi (B i')) Y + δ ≤ exc (.pi (B i) : L.Sub _) Y →
        rk (wordsWithFewExceptions F g r (B i) ⊓ Z) ≤ ε * ∏ j ∈ F, α j ^ m ∧ exc (wordsWithFewExceptions F g r (B i')) Z ≤ ε * ∏ j ∈ F, α j ^ m := by
  classical
  obtain ⟨d, d0, d1, small⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ (Fintype.card J + 1) * d ≤ δ / 8 :=
    ⟨min 1 (δ / 8 / (Fintype.card J + 1)), by positivity, by simp, (le_div_iff₀' (by positivity)).1 (by simp)⟩
  obtain ⟨q, hq⟩ : ∃ q, d ^ Fintype.card J / (Fintype.card J + 1) = q := ⟨_, rfl⟩
  have q0 : 0 < q := hq ▸ by positivity
  obtain ⟨ρ, r0, maj⟩ := exists_majority (show 0 < min (d ^ Fintype.card J) (q * δ / 4) by positivity)
  obtain ⟨τ, t0, td, tr⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ d ∧ (Fintype.card J + 1) * τ ≤ ρ :=
    ⟨min d (ρ / (Fintype.card J + 1)), by positivity, by simp, (le_div_iff₀' (by positivity)).1 (by simp)⟩
  refine ⟨d, d0, τ, t0, fun ε e => (maj ε e).mono fun m maj L _ _ _ N _ B S α F g r c b f dj hr i Y => ?_⟩
  have card (F : Finset J) : (#F : ℝ) ≤ Fintype.card J + 1 := mod_cast F.card_le_univ.trans (by simp)
  have ft : #F * τ ≤ ρ := by nlinarith [card F]
  have a0 (j) (m : j ∈ F) : 0 ≤ α j := d0.le.trans ((f j).1 m)
  obtain ⟨h, ⟨-, -, dh⟩, -⟩ := exists_copies J Set.countable_empty c c (by simp)
  obtain ⟨Y', y⟩ := exists_product_test (F := F) c (fun i j => (b i j).1) dh d0.le d1 (fun i j m => ((f j).1 m).trans (b i j).2.1) Y
    (show 0 < q * δ / 8 by positivity)
  have ind i : Set.Pairwise F fun j j' => Indep (perm (h j) (B i j)) (perm (h j') (B i j')) :=
    fun j _ j' _ n => On.indep (On.image (b i j).1 _) (On.image (b i j').1 _) (dh n)
  have lo i : ∏ j ∈ F, α j ≤ rk (F.inf fun j => perm (h j) (B i j)) := by
    simpa [rk_finsetInf_indep (ind i)] using prod_le_prod₀ a0 fun j _ => (b i j).2.1
  have hi i : rk (F.inf fun j => perm (h j) (B i j)) ≤ ∏ j ∈ F, α j + ρ := by
    simp only [rk_finsetInf_indep (ind i), Emb.rk_eq]
    linarith [prod_le_prod_add_card fun j m => ⟨a0 j m, (b i j).2.1, rk_le_one _, (b i j).2.2⟩]
  have o i j : On (⋃ j, h j '' S) (perm (h j) (B i j)) := On.mono (On.image (b i j).1 _) (Set.subset_iUnion (h · '' S) j)
  obtain ⟨g', Z, dg, z⟩ := maj L _ Y' (⋃ j, h j '' S) _ (m - #F * r) (Set.countable_iUnion fun _ => c.image _)
    (min_le_of_left_le ((pow_le_pow_of_le_one d0.le d1 F.card_le_univ).trans (by simpa using prod_le_prod₀ (fun _ _ => d0.le) fun j => (f j).1)))
    (lo i) (hi i) (by
      have : (m : ℝ) ≤ (m - #F * r : ℕ) + #F * r := mod_cast le_tsub_add
      nlinarith [mul_le_mul_of_nonneg_left hr (#F).cast_nonneg, mul_le_mul_of_nonneg_right ft m.cast_nonneg])
  obtain ⟨k, -, conj⟩ := Copies.exists_perm (S := ∅) (T := S) (g := fun a : J × Fin m => g' a.2 * h a.1) ⟨by simp, by simp, fun a b n => by
    simp only [Equiv.Perm.coe_mul, Set.image_comp]
    by_cases e : a.2 = b.2
    · exact e ▸ (Set.disjoint_image_iff (g' _).injective).2 (dh fun e' => n (Prod.ext e' e))
    · exact (dg e).mono (Set.image_mono (Set.subset_iUnion (h · '' S) _)) (Set.image_mono (Set.subset_iUnion (h · '' S) _))⟩
    ⟨by simp, by simp, dj⟩ Set.countable_empty c
  have le i : wordsWithFewExceptions F g r (B i) ≤ perm k (atLeast univ (fun a => perm (g' a) (F.inf fun j => perm (h j) (B i j))) (m - #F * r)) := by
    simpa [wordsWithFewExceptions, ← conj _ (On.inr (b i _).1), perm_mul] using (perm k).mono (inf_atLeast_le (s := univ) (r := r) (F := F)
      (X := fun j a => perm (g' a) (perm (h j) (B i j))) (fun a _ a' _ n j _ j' _ => On.indep (On.image (o i j) _) (On.image (o i j') _) (dg n))
      fun a _ j m j' m' n => (ind i m m' n).perm _)
  rw [prod_pow]
  refine ⟨perm k Z, fun i' gap => (z _ (Class.finsetInf _ fun j _ => o i' j) (lo i') (hi i') ?_).imp (le_trans ?_) (le_trans ?_)⟩
  · have s i : ∑ j ∈ Fᶜ, rk (B i j) ≤ δ / 4 := (sum_le_card_nsmul _ _ (2 * d) fun j m => by
      rw [mem_compl, f] at m; linarith [(b i j).2.2]).trans (by rw [nsmul_eq_mul]; nlinarith [card Fᶜ])
    rw [hq] at y
    nlinarith [(abs_le.1 (y i)).1, (abs_le.1 (y i')).2, s i, s i', min_le_right (d ^ Fintype.card J) (q * δ / 4)]
  · grw [le, ← Hom.map_inf, Emb.rk_eq]
  · grw [le, Emb.excess_hom_eq]

end SteinbergRankThree.Separation
