import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.ClassSpace
noncomputable section
namespace SteinbergRankThree.Uniqueness
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Hodge

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {N A Q : Ω.Sub Unit} {X Y Z Z' : Sys Ω} {ε c Λ : ℝ}

def Into (k : SubField Ω) (ε c : ℝ) (X Z : Sys Ω) : Prop := ∃ (C N A N' A' : _) (f : Ω.Map Unit Unit), sys N A = X ∧ sys N' A' = Z ∧ k C ∧
  k f.graph ∧ f.image C ≤ N' ∧ exc N C ≤ c * X.rank ∧ Z.rank = X.rank ∧ dist (C ⊓ A) (C ⊓ f.preimage A') ≤ ε * X.rank

theorem Into.copy (h : Into k ε c (sys N A) Z) : ∃ (C N' A' : _) (f : Ω.Map Unit Unit), sys N' A' = Z ∧ k C ∧ k f.graph ∧ f.image C ≤ N' ∧
    exc N C ≤ c * exc N A ∧ exc N' A' = exc N A ∧ dist (C ⊓ A) (C ⊓ f.preimage A') ≤ ε * exc N A := by
  obtain ⟨C, N, A, N', A', f, e, rfl, c, m, l, x, r, d⟩ := h
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e
  have a : ((perm g).onMap f).graph = perm g f.graph := (Hom.map_graph ..).symm
  have b : ((perm g).onMap f).image (perm g C) = perm g (f.image C) := (Hom.map_image ..).symm
  have p : perm g C ⊓ ((perm g).onMap f).preimage (perm g A') = perm g (C ⊓ f.preimage A') := by simp
  refine ⟨perm g C, perm g N', perm g A', (perm g).onMap f, by simp, k.perm_mem g c, a ▸ k.perm_mem g m, b ▸ (perm g).mono l, by simpa using x,
    by simpa using r, ?_⟩
  rw [p, ← (perm g).map_inf, (perm g).dist_eq]; simpa using d

theorem Into.mul_const (h : Into k ε c X Z) (q : k Q) : Into k ε c (X * sys Q ⊥) (Z * sys Q ⊥) := by
  obtain ⟨C, N, A, N', A', f, rfl, rfl, kC, m, l, x, r, d⟩ := h
  obtain ⟨R, -, cR, o⟩ := On.exists_countable_family (X := ![C, N, A, N', A']) fun _ => on_univ _
  obtain ⟨R', -, cR', o'⟩ := On.exists_countable (on_univ f.graph)
  obtain ⟨Q', B, U, -, j, u, -, e⟩ := (sys Q ⊥).exists_off (cR.union cR')
  obtain ⟨g, rfl, -⟩ := sys_eq_iff.1 e.symm
  replace u := On.compl u j
  have ⟨oC, oN, oA, oN', oA'⟩ : On (R ∪ R') C ∧ On (R ∪ R') N ∧ On (R ∪ R') A ∧ On (R ∪ R') N' ∧ On (R ∪ R') A' :=
    ⟨On.inl (o 0), On.inl (o 1), On.inl (o 2), On.inl (o 3), On.inl (o 4)⟩
  have of : On (R ∪ R') f.graph := On.inr o'
  rw [show sys Q ⊥ = sys (perm g Q) ⊥ by simpa using (sys_perm g Q ⊥).symm]
  refine ⟨C ⊓ perm g Q, _, _, _, _, f, (sys_mul oN oA u (Class.bot _)).symm, (sys_mul oN' oA' u (Class.bot _)).symm,
    Class.inf _ kC (k.perm_mem g q), m, le_inf (by grw [← l, inf_le_left]) ?_, ?_, by rw [Sys.rank_mul, r, Sys.rank_mul], ?_⟩
  · refine Lin.Map.image_le_iff.2 (inf_le_right.trans fun x h => ?_)
    have e := map_inf_pow (On.indep_compl of u) (f := .fst)
    obtain ⟨y, a, b⟩ := mem_map_fst.1 (e.ge (show x ∈ _ by simpa using h))
    rw [Lin.Map.mem_preimage, Lin.Map.rel_graph.1 a]
    exact mem_pow.1 b (.inr ())
  · grw [inf_comm C, excess_inf_right_of_le₂ inf_le_right, excess_inf_eq_mul_rk₂ oN oC u, x] <;> simp [mul_assoc]
  · have e := dist_kernel_inf_sup oC oA (Class.relPreimage _ of oA') u (Class.bot _)
    simp only [sup_bot_eq] at e ⊢
    exact e.trans_le (by rw [Sys.rank_mul, ← mul_assoc, Sys.rank_sys _ ⊥]; exact mul_le_mul_of_nonneg_right d (exc_nonneg ..))

theorem exists_into (q : k Q) (z : Q ≠ ⊥) (s : Y.IsSub k (X * sys Q ⊥)) (r : Y.rank = (X * sys Q ⊥).rank)
    (l : (X * sys Q ⊥).size - Y.size ≤ c * Y.rank) (h : MapsInto k ε Y Z) :
    ∃ Q Q', k Q ∧ k Q' ∧ Q ≠ ⊥ ∧ Q' ≠ ⊥ ∧ Into k ε c (X * sys Q ⊥) (Z * sys Q' ⊥) := by
  obtain ⟨Q₁, Q', C, A, N', A', f, q₁, q', z₁, z', e, e', m, i, r', d⟩ := h
  obtain ⟨Q₂, q₂, z₂, p⟩ := Sys.exists_const_mul q z q₁ z₁
  obtain ⟨C₀, N, A₀, kC, le, a, b⟩ := s.mul_right (M := sys Q₁ ⊥) (by simpa)
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 (a.trans e.symm)
  have rank : (X * sys Q ⊥ * sys Q₁ ⊥).rank = exc (perm g C₀) (perm g A₀) := by rw [← Sys.rank_sys, e, Sys.rank_mul, ← r, Sys.rank_mul]
  refine ⟨Q₂, Q', q₂, q', z₂, z', ?_⟩
  rw [← p, ← mul_assoc]
  refine ⟨_, perm g N, perm g A₀, N', A', f, by simpa, e', k.perm_mem g kC, m, i, ?_, by rw [rank, r', ← e', Sys.rank_sys], rank ▸ d⟩
  rw [(perm g).excess_hom_eq, excess_of_ge₂ le, ← Sys.size_sys N A₀, ← Sys.size_sys C₀ A₀, a, b, Sys.size_mul, Sys.size_mul Y, Sys.rank_mul, ← r, ← sub_mul]
  grw [l]; exacts [by simp [mul_assoc], by simp]

theorem excess_preimage_eq_excess_image₄ (f : Ω.Map Unit Unit) (N A : Ω.Sub Unit) : exc N (f.preimage A) = exc (f.image N) A := by
  have e : f.image N ⊓ A = f.image (N ⊓ f.preimage A) := by ext; aesop
  have l : f.ker ≤ f.preimage A := fun x h => by simp_all
  rw [excess_eq_rank_sub_rank_inf₂ (f.image N), e, Lin.Map.rk_image, Lin.Map.rk_image]
  linarith [inf_eq_right.2 l ▸ excess_inf_eq_add₂ N (f.preimage A) f.ker]

theorem rawHull_le_image {f : Ω.Map Unit Unit} (m : k f.graph) (l : 0 ≤ Λ) (N A) : rawHull k Λ N (f.preimage A) ≤ rawHull k Λ (f.image N) A :=
  le_rawHull fun K c => (rawHull_le (K := f.preimage K) l (Class.relPreimage _ m c)).trans (by grw [excess_preimage_eq_excess_image₄, Lin.Map.excess_preimage_le₄])

theorem Into.glue (h : Into k ε c X Z) (h' : Into k ε c X Z') (x : k X.source) (l : 0 ≤ Λ) :
    ∃ (N A N' A' : _) (Θ : Ω.Sub (Unit ⊕ Unit)), sys N A = Z ∧ sys N' A' = Z' ∧ exc N A = exc N' A' ∧ k Θ ∧ Θ.relImage ⊤ ≤ N' ∧
      exc (Θ.relImage A) A' ≤ 2 * ε * exc N A ∧ (X.hull k Λ - 2 * c - Λ * ε) * exc N A ≤ rawHull k Λ (Θ.relImage N) A' := by
  obtain ⟨M, B, rfl⟩ := X.exists_rep
  obtain ⟨C, N, A, f, rfl, kC, m, i, a, r, d⟩ := h.copy
  obtain ⟨C', N', A', f', rfl, kC', m', i', a', r', d'⟩ := h'.copy
  let Θ := (f'.graph ⊓ (C ⊓ C').comap .fst).relComp f.graph.relSymm
  have e (Y) : Θ.relImage Y = f'.image (C ⊓ C' ⊓ f.preimage Y) := by ext; simp [Θ]; grind
  rw [dist_inf_eq] at d d'
  refine ⟨N, A, N', A', Θ, rfl, rfl, r.trans r'.symm, Class.relComp _ (by in_class) (Class.relSymm _ m), ?_, ?_, ?_⟩
  · grw [e, ← i', inf_le_left, inf_le_right]
  · have p : exc (C ⊓ C' ⊓ f.preimage A) B ≤ exc (C ⊓ f.preimage A) B := by gcongr; exact inf_le_left
    have q : exc (C ⊓ C' ⊓ f.preimage A ⊓ B) (f'.preimage A') ≤ exc (C' ⊓ B) (f'.preimage A') := by gcongr; exact inf_le_left.trans inf_le_right
    grw [e, ← excess_preimage_eq_excess_image₄, r, ← inf_le_right (a := B) (b := f'.preimage A'), excess_inf_eq_add₂]
    linarith [exc_nonneg (C ⊓ B) (f.preimage A), exc_nonneg (C' ⊓ f'.preimage A') B]
  · have p : exc (C ⊓ C' ⊓ f'.preimage A') B ≤ ε * exc M B := by
      grw [inf_le_right (a := C)]; linarith [exc_nonneg (C' ⊓ B) (f'.preimage A')]
    have q := Sys.rank_mul_hull x l
    rw [Sys.rank_sys, Sys.raw_sys_eq_unnormalisedHull] at q
    grw [e, inf_eq_left.2 (inf_le_left.trans (Lin.Map.image_le_iff.1 i)), ← rawHull_le_image m' l, r]
    linarith [rawHull_le_add_excess (k := k) l M (C ⊓ C') B, excess_inf_le₂ M C C', unnormalisedHull_le_add_inf (k.inf kC kC') l B (f'.preimage A'),
      mul_le_mul_of_nonneg_left p l]

end SteinbergRankThree.Uniqueness
