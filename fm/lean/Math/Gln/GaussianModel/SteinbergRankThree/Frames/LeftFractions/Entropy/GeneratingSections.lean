import Gln.GaussianModel.SteinbergRankThree.Frames.LeftFractions.Entropy.DirectEntropy

namespace SteinbergRankThree.Entropy
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {X Z : Sys Ω} {S : Set Site} {L K A B Y N N' K' Y₁ Y₂ : Ω.Sub Unit} {b c ε η : ℝ}

def Traps (k F : SubField Ω) (X Z : Sys Ω) (c : ℝ) : Prop := ∃ (S T : Set Site) (L K A : _),
  (S ∪ T).Countable ∧ Disjoint S T ∧ On S L ∧ On S K ∧ On T A ∧ sys L K = X ∧ sys A ⊥ = Z ∧ ∀ t > 0, ∃ Y C,
    k Y ∧ F C ∧ On (S ∪ T) Y ∧ On T C ∧ Y ≤ L ∧ Y ≤ K ⊔ C ∧ t * exc (L ⊓ A) (K ⊔ Y) ≤ exc L K * c ∧ rk C ≤ t * c

theorem traps_one : Traps k F 1 1 1 := by
  refine ⟨∅, ∅, ⊤, ⊥, ⊤, by simp, by simp, Class.top _, Class.bot _, Class.top _, rfl, rfl, fun t p => ?_⟩
  obtain l | l := le_total t 1
  · exact ⟨⊥, ⊥, Class.bot _, Class.bot _, by simp [l, p.le]⟩
  · exact ⟨⊤, ⊤, Class.top _, Class.top _, by simp [l]⟩

theorem sup_inf_sup_le (a : On S K) (b : On S A) (a' : On Sᶜ K') (b' : On Sᶜ B) : (K ⊔ A) ⊓ (K' ⊔ B) ≤ K ⊔ K' ⊔ A ⊓ B := by
  rw [Indep.sup_inf (by sites) (by sites), Indep.inf_sup (R := A) (by sites) (by sites)]; order

theorem excess_words_le (n : On S N) (a : On S K) (y₁ : On S Y₁) (y₂ : On S Y₂) (n' : On Sᶜ N') (a' : On Sᶜ K') (y : On Sᶜ Y) (l : N' ≤ L) :
    exc (N ⊓ N') (K ⊔ K' ⊔ (Y₁ ⊓ Y ⊔ Y₂ ⊓ L)) ≤ exc N (K ⊔ Y₂) * exc N' (K' ⊔ Y) + exc N (K ⊔ Y₁) * exc N' K' := by
  have u := Class.sup _ a y₁
  have u' := Class.sup _ a y₂
  have w := Class.sup _ a' y
  have x : N ⊓ (K ⊔ Y₂) ⊓ N' ≤ K ⊔ K' ⊔ (Y₁ ⊓ Y ⊔ Y₂ ⊓ L) := by
    grw [inf_le_right (a := N), Indep.sup_inf (by sites) (by sites), l]; order
  grw [excess_le_add_inf₂ _ _ (K ⊔ Y₂ ⊔ (K' ⊔ Y)), excess_inf_sup_of_on_compl₂ n u' n' w, kernel_inf_sup n u' n' w, excess_sup_le₂, excess_eq_zero₂.2 x, zero_add,
    excess_le_add_inf₂ (N ⊓ _) _ (K ⊔ Y₁ ⊔ K'), excess_inf_sup_of_on_compl₂ n u (Class.inf _ n' w) a', kernel_inf_sup n u (Class.inf _ n' w) a',
    (excess_eq_zero₂ (a := _ ⊔ _)).2, add_zero, inf_le_left (a := N')]
  · exact exc_nonneg ..
  refine sup_le ?_ (by order)
  grw [inf_le_right (a := N), inf_le_right (a := N'), sup_inf_sup_le a y₁ a' y]; order

theorem Traps.mul (h : Traps k F X Z c) (o : S.Countable ∧ On S L ∧ On S K ∧ On Sᶜ B) (oA : On Sᶜ A) (p : 0 < η)
    (m : (k L ∧ k Y) ∧ F B ∧ Y ≤ L ∧ Y ≤ K ⊔ B ∧ exc (L ⊓ A) (K ⊔ Y) ≤ exc L K * η ^ 2 ∧ rk A ≤ b ∧ rk B ≤ b) :
    Traps k F (X * sys L K) (Z * sys A ⊥) (c * (b + η)) := by
  obtain ⟨S', T', L', K', A', c', d', oL', oK', oA', rfl, rfl, h⟩ := h
  obtain ⟨cS, oL, oK, oB⟩ := o
  obtain ⟨T, cT, d, oY, oA, oB⟩ : ∃ T, (S ∪ T).Countable ∧ Disjoint S T ∧ On (S ∪ T) Y ∧ On T A ∧ On T B := by
    obtain ⟨U, u, _, _, _⟩ := Site.exists_large ((eventually_on Y).and ((eventually_on A).and (eventually_on B)))
    exact ⟨U \ S, cS.union (u.mono Set.sdiff_subset), Set.disjoint_sdiff_right, by sites, by sites, by sites⟩
  clear * - h c' d' oL' oK' oA' p m oL oK cT d oY oA oB
  wlog off : Disjoint (S' ∪ T') (S ∪ T) generalizing S T L K Y A B
  · obtain ⟨g, off⟩ := Site.exists_disjoint cT c'
    have cT := cT.image g
    have oY := On.image oY g
    rw [Set.image_union] at off cT oY
    rw [← sys_perm g L, ← sys_perm g A, show perm g (⊥ : Ω.Sub Unit) = ⊥ by simp]
    refine this (Y := perm g Y) (B := perm g B) ⟨m.1.imp (k.perm_mem g) (k.perm_mem g), F.perm_mem g m.2.1, ?_⟩ (On.image oL g) (On.image oK g) _ cT
      (Set.disjoint_image_of_injective g.injective d) oY (On.image oA g) (On.image oB g) off
    simp only [← Hom.map_sup, ← Hom.map_inf]
    simpa [-Hom.map_sup, -Hom.map_inf] using m.2.2
  obtain ⟨⟨kL, kY⟩, fB, yl, yb, e, a, b'⟩ := m
  refine ⟨S' ∪ S, T' ∪ T, L' ⊓ L, K' ⊔ K, A' ⊓ A, by rw [Set.union_union_union_comm]; exact c'.union cT, by sites, by sites, by sites, by sites,
    (sys_mul oL' oK' (by sites) (by sites)).symm, by rw [sys_mul oA' (Class.bot _) (by sites) (Class.bot _), sup_idem], fun t q => ?_⟩
  obtain ⟨Y₁, C₁, k₁, f₁, o₁, u₁, l₁, b₁, e₁, r₁⟩ := h t q
  obtain ⟨Y₂, C₂, k₂, f₂, o₂, u₂, l₂, b₂, e₂, r₂⟩ := h _ (mul_pos q p)
  clear h
  refine ⟨Y₁ ⊓ Y ⊔ Y₂ ⊓ L, C₁ ⊓ B ⊔ C₂, Class.sup _ (k.inf k₁ kY) (k.inf k₂ kL), Class.sup _ (F.inf f₁ fB) f₂, by sites, by sites,
    sup_le (inf_le_inf l₁ yl) (inf_le_inf_right _ l₂), sup_le ?_ ?_, ?_, ?_⟩
  · grw [b₁, yb, sup_inf_sup_le (S := S' ∪ T') (by sites) (by sites) (by sites) (by sites), ← le_sup_left (b := C₂)]
  · grw [inf_le_left, b₂]; exact sup_le_sup le_sup_left le_sup_right
  · have := exc_nonneg L K
    have x := exc_nonneg (L' ⊓ A') (K' ⊔ Y₁)
    have y := exc_nonneg (L' ⊓ A') (K' ⊔ Y₂)
    have := (rk_nonneg A).trans a
    grw [excess_inf_sup_of_on_compl₂ oL' oK' (N' := L) (A' := K) (by sites) (by sites), inf_inf_inf_comm,
      excess_words_le (by sites) (by sites) o₁ o₂ (by sites) (by sites) (by sites) inf_le_left, e, excess_inf_eq_mul_rk₂ oL oK (M := A) (by sites), a]
    linear_combination exc L K * (b * e₁ + η * e₂)
  · have := rk_nonneg C₁
    have := (rk_nonneg A).trans a
    grw [rk_sup_le, Indep.rk_inf (by sites), b']
    linear_combination b * r₁ + r₂

theorem Fills.traps (h : Fills k F S L K Y B ε) (o : On Sᶜ A) (d : dist A B ≤ ε) (p : 0 < η) (e : 2 * ε ≤ η ^ 2) (m : ℕ) :
    Traps k F (sys L K ^ m) (sys A ⊥ ^ m) ((rk A + ε + η) ^ m) := by
  induction m with
  | zero => simpa using traps_one
  | succ m ih =>
    simp only [pow_succ]
    refine ih.mul h.on o p ⟨⟨h.mem.1, h.mem.2.2.1⟩, h.mem.2.2.2, h.le_source, h.le, ?_, by linarith [dist_nonneg.trans d],
      by linarith [(abs_le.1 (abs_rk_sub_le A B)).1]⟩
    obtain ⟨-, l, a, b⟩ := h.on
    have i := excess_inf_eq_add₂ L (K ⊔ B) (K ⊔ Y)
    have t := excess_inf_sup_of_on_compl₂ l a (Class.top _) b
    rw [inf_eq_right.2 (sup_le le_sup_left h.le), exc_sup_eq_sub_of_le h.le_source] at i
    rw [inf_top_eq, show exc ⊤ B = 1 - rk B by simp [exc]] at t
    grw [excess_le_add_inf₂ _ _ (K ⊔ B), excess_inf_sup_of_on_compl₂ l a o b, inf_le_left (b := A)]
    have := h.pos
    linear_combination h.full - i - t + exc L K * (e + d + excess_le_dist₂ A B)

end SteinbergRankThree.Entropy
