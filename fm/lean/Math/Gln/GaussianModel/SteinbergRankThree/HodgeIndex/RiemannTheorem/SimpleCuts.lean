import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.ClassSpace

noncomputable section

namespace SteinbergRankThree.Hodge.Riemann
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {W X Y K S S' L L' Q : Sys Ω} {δ δ' Λ : ℝ}

def Splits (k : SubField Ω) (X K L : Sys Ω) : Prop := ∃ N A C, k C ∧ C ≤ N ∧ sys N A = X ∧ sys C A = K ∧ sys N (A ⊔ C) = L

theorem Splits.isSub (h : Splits k X K L) : K.IsSub k X := by
  obtain ⟨N, A, C, c, l, rfl, rfl, -⟩ := h
  exact Sys.isSub_sys c l A

theorem Splits.rank (h : Splits k X K L) : L.rank = X.rank - K.rank := by
  obtain ⟨N, A, C, c, l, rfl, rfl, rfl⟩ := h
  simpa using Hulls.exc_sup_eq_sub_of_le l A

def IsQuot (Q X : Sys Ω) : Prop := ∃ N A A', A ≤ A' ∧ sys N A = X ∧ sys N A' = Q

def plain (W : Sys Ω) : Sys Ω := sys W.source ⊥

@[simp] theorem plain_sys (N A : Ω.Sub Unit) : plain (sys N A) = sys N ⊥ := by
  obtain ⟨g, e, -⟩ := Sys.exists_perm N A
  simpa [plain, e] using sys_perm g N ⊥

@[simp] theorem rank_plain (W : Sys Ω) : (plain W).rank = W.size := by simp [plain, Sys.size]
@[simp] theorem size_plain (W : Sys Ω) : (plain W).size = W.size := by rw [plain, Sys.size_sys, Sys.size]

theorem over_plain (w : W.Over k F) (F' : SubField Ω) : (plain W).Over k F' :=
  Sys.over_sys.2 ⟨w.source, Class.bot _, by simpa [Sys.size] using w.pos.trans_le W.rank_le_size⟩

def Cut (k : SubField Ω) (δ : ℝ) (W X S L : Sys Ω) : Prop := ∃ (T : Set Site) (N A M B C : _), (On T N ∧ On T A ∧ On Tᶜ M ∧ On Tᶜ B) ∧
  k C ∧ C ≤ N ⊓ M ∧ exc C (A ⊔ B) ≤ δ * (X.rank * W.rank) ∧ sys N A = X ∧ sys M B = W ∧ sys C A = S ∧ sys (N ⊓ M) (A ⊔ C) = L

theorem exists_cut (h : K.IsSub k (X * W)) (r : K.rank ≤ δ * (X.rank * W.rank)) : ∃ S L, Cut k δ W X S L ∧ S.size = K.size := by
  obtain ⟨N, A, M, B, T, -, n, a, m, b, rfl, rfl⟩ := X.exists_pair W
  obtain ⟨C, c, l, rfl⟩ := Sys.isSub_sys_iff.1 (sys_mul n a m b ▸ h)
  exact ⟨_, _, ⟨T, N, A, M, B, C, ⟨n, a, m, b⟩, c, l, by simpa using r, rfl, rfl, rfl, rfl⟩, by simp⟩

theorem _root_.SteinbergRankThree.Hodge.IsCut.exists_cut (h : IsCut k δ 1 W X S) : ∃ L, Cut k δ W X S L := by
  obtain ⟨T, N, A, C, d, o, x, w, c, s, e⟩ := h
  have := d (i := none) (j := some 0) nofun
  obtain ⟨n, a, l⟩ := o none
  obtain ⟨m, b, l'⟩ := o (some 0)
  exact ⟨_, T none, N none, A none, N (some 0), A (some 0), C, ⟨n, a, by sites, by sites⟩, c, le_inf l l', by simpa using e 0, x, w 0, s, rfl⟩

namespace Cut
variable (h : Cut k δ W X S L)
include h

theorem splits : Splits k (X * plain W) S L := by
  obtain ⟨T, N, A, M, B, C, ⟨n, a, m, b⟩, c, l, -, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨_, A, C, c, l, by rw [plain_sys, sys_mul n a m (Class.bot _), sup_bot_eq], rfl, rfl⟩

theorem le_rank : (1 - δ) * (X.rank * W.rank) ≤ L.rank := by
  obtain ⟨T, N, A, M, B, C, ⟨n, a, m, b⟩, c, l, e, rfl, rfl, rfl, rfl⟩ := h
  have := excess_mono₃ (le_refl (N ⊓ M)) (sup_le_sup_right (le_sup_left (a := A) (b := B)) C)
  rw [Hulls.exc_sup_eq_sub_of_le l, excess_inf_sup_of_on_compl₂ n a m b] at this
  simp only [Sys.rank_sys] at e ⊢
  linarith

theorem rawHull_le_of_simple_cut (x : k X.source) (w : k W.source) (y : k Y.source) (p : 0 ≤ Λ) :
    (X * W * Y).raw k Λ ≤ (L * Y).raw k Λ + Λ * (δ * (X.rank * W.rank) * Y.rank) := by
  obtain ⟨T, N, A, M, B, C, ⟨n, a, m, b⟩, c, l, e, rfl, rfl, rfl, rfl⟩ := h
  rw [sys_mul n a m b]
  exact (Sys.mul_le_quot_add p (k.inf (Sys.source_mem_sys.1 x) (Sys.source_mem_sys.1 w)) y _ C).trans
    (add_le_add (Sys.unnormalizedHull_mul_mono p le_rfl (sup_le_sup_right le_sup_left C) Y) (by have := Y.rank_nonneg; gcongr))

theorem mul (x : k X.source) (w : k W.source) (y : k Y.source) : ∃ L', Cut k δ W (X * Y) (S * Y) L' ∧ Sys.Covers k 0 (L * Y) L' := by
  obtain ⟨T, N, A, M, B, C, ⟨n, a, m, b⟩, c, l, e, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨P, D, U, -, o, p, d, rfl⟩ := Y.exists_apart ![N, A, M, B, C]
  obtain ⟨n', a', m', b', c'⟩ : On U N ∧ On U A ∧ On U M ∧ On U B ∧ On U C := ⟨o 0, o 1, o 2, o 3, o 4⟩
  rw [Sys.source_mem_sys] at x w y
  refine ⟨_, ⟨T ∪ Uᶜ, N ⊓ P, A ⊔ D, M, B, C ⊓ P, ⟨Class.inf _ (On.inl n) (On.inr p), Class.sup _ (On.inl a) (On.inr d), by simpa using On.inter m m',
    by simpa using On.inter b b'⟩, k.inf c y, inf_right_comm N M P ▸ inf_le_inf_right P l, ?_, (sys_mul n' a' p d).symm, rfl, (sys_mul c' a' p d).symm, rfl⟩, ?_⟩
  · rw [sup_right_comm, excess_inf_sup_of_on_compl₂ c' (Class.sup _ a' b') p d, Sys.rank_mul, Sys.rank_sys P]
    nlinarith [exc_nonneg P D]
  have nm := Class.inf _ n' m'
  have same : exc (N ⊓ M ⊓ P) (A ⊔ D ⊔ C ⊓ P) = exc (N ⊓ M ⊓ P) (A ⊔ C ⊔ D) := by
    rw [Hulls.exc_sup_eq_sub_of_le (inf_le_inf_right P l), excess_inf_sup_of_on_compl₂ nm a' p d, excess_inf_sup_of_on_compl₂ c' a' p d, excess_inf_sup_of_on_compl₂ nm (Class.sup _ a' c') p d, Hulls.exc_sup_eq_sub_of_le l, sub_mul]
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂] at same
  intro Z z Λ pos
  rw [sys_mul nm (Class.sup _ a' c') p d, inf_right_comm N P, zero_mul, add_zero]
  exact (Sys.hull_mul_congr (k.inf (k.inf x w) y) z.source pos
    (eq_of_le_of_not_lt (inf_le_inf_left _ (sup_right_comm A D C ▸ sup_le_sup_left inf_le_left _)) fun h => by linarith [rk_strictMono h])).le

theorem sub (s : K.IsSub k S) : ∃ L', Cut k δ W X K L' := by
  obtain ⟨T, N, A, M, B, C, o, c, l, e, x, w, rfl, -⟩ := h
  obtain ⟨D, d, l', rfl⟩ := Sys.isSub_sys_iff.1 s
  exact ⟨_, T, N, A, M, B, D, o, d, l'.trans l, (excess_mono₃ l' le_rfl).trans e, x, w, rfl, rfl⟩

theorem sup (h' : Cut k δ' W X S' L') : ∃ R E Q, Cut k (δ + δ') W X R E ∧ S.IsSub k R ∧ S'.IsSub k R ∧ Splits k L Q E ∧ IsQuot Q S' := by
  obtain ⟨T, N, A, M, B, C, ⟨n, a, m, b⟩, c, l, e, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨D, d, l', e', rfl⟩ : ∃ D, k D ∧ D ≤ N ⊓ M ∧ exc D (A ⊔ B) ≤ δ' * ((sys N A).rank * (sys M B).rank) ∧ sys D A = S' := by
    obtain ⟨T', N', A', M', B', C', ⟨n', a', m', b'⟩, c', l', e', x, w, rfl, -⟩ := h'
    obtain ⟨U, u, n₁, a₁⟩ := Sys.exists_sites N' A'
    obtain ⟨U', u', m₁, b₁⟩ := Sys.exists_sites M' B'
    obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 x
    obtain ⟨g', rfl, rfl⟩ := sys_eq_iff.1 w
    rw [on_perm] at n a m b
    obtain ⟨v, p, q⟩ := Site.exists_glue₂ (S := U ∩ T' ∩ g ⁻¹' T) (T := U' ∩ T'ᶜ ∩ g' ⁻¹' Tᶜ) (u.mono fun _ h => h.1.1) (u'.mono fun _ h => h.1.1) g g'
      (Set.disjoint_left.2 fun _ h h' => h'.1.2 h.1.2)
      ((disjoint_compl_right (a := T)).mono (Set.image_subset_iff.2 Set.inter_subset_right) (Set.image_subset_iff.2 Set.inter_subset_right))
    refine ⟨perm v C', k.perm_mem v c', ?_, le_trans ?_ e', ?_⟩
    · rw [← On.congr (On.inter (On.inter n₁ n') n) p, ← On.congr (On.inter (On.inter m₁ m') m) q, ← Hom.map_inf]
      exact (perm v).le_iff.2 l'
    · rw [← On.congr (On.inter (On.inter a₁ a') a) p, ← On.congr (On.inter (On.inter b₁ b') b) q, ← Hom.map_sup, Emb.excess_hom_eq]
    · rw [← On.congr (On.inter (On.inter a₁ a') a) p, sys_perm]
  exact ⟨_, _, _, ⟨T, N, A, M, B, C ⊔ D, ⟨n, a, m, b⟩, k.sup c d, sup_le l l', by linarith [excess_sup_le₂ C D (A ⊔ B)], rfl, rfl, rfl, rfl⟩,
    Sys.isSub_sys c le_sup_left A, Sys.isSub_sys d le_sup_right A, ⟨_, _, D, d, l', rfl, rfl, by rw [sup_assoc]⟩, D, A, _, le_sup_left, rfl, rfl⟩

end Cut
end SteinbergRankThree.Hodge.Riemann
