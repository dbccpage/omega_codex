import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.LongCutBounds

noncomputable section

namespace SteinbergRankThree.Hodge.Pads
open GaussianFoundations GaussianFoundations.Galois Maass Hulls
open Riemann (plain plain_sys rank_plain)

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {W E X Y S T : Sys Ω} {N A M B C : Ω.Sub Unit} {U : Set Site} {e e' Λ : ℝ} {j : ℕ}

theorem exists_meet (X Y : Sys Ω) : ∃ Z : Sys Ω, ∀ U N A M B, On U N → On U A → On Uᶜ M → On Uᶜ B → sys N A = X → sys M B = Y →
    Z = sys (N ⊓ M) (N ⊓ A ⊓ (M ⊓ B)) := by
  obtain ⟨M, B, rfl⟩ := X.exists_rep
  obtain ⟨T, t, m, b⟩ := Sys.exists_sites M B
  obtain ⟨M', B', T', t', d, m', b', rfl⟩ := Y.exists_off t
  refine ⟨sys (M ⊓ M') (M ⊓ B ⊓ (M' ⊓ B')), fun S N A N' A' n a n' a' e e' => ?_⟩
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e.symm
  obtain ⟨h, rfl, rfl⟩ := sys_eq_iff.1 e'.symm
  rw [on_perm] at n a n' a'
  obtain ⟨u, p, q⟩ := Site.exists_glue₂ (S := T ∩ g ⁻¹' S) (T := T' ∩ h ⁻¹' Sᶜ) (t.mono Set.inter_subset_left) (t'.mono Set.inter_subset_left) g h
    (d.mono Set.inter_subset_left Set.inter_subset_left)
    ((disjoint_compl_right (a := S)).mono (Set.image_subset_iff.2 Set.inter_subset_right) (Set.image_subset_iff.2 Set.inter_subset_right))
  refine sys_eq_iff.2 ⟨u, ?_⟩
  simp only [Hom.map_inf, On.congr (On.inter m n) p, On.congr (On.inter m' n') q, On.congr (On.inter b a) p, On.congr (On.inter b' a') q, and_self]

@[irreducible] def meet (X Y : Sys Ω) : Sys Ω := (exists_meet X Y).choose

theorem meet_sys (n : On U N) (a : On U A) (m : On Uᶜ M) (b : On Uᶜ B) : meet (sys N A) (sys M B) = sys (N ⊓ M) (N ⊓ A ⊓ (M ⊓ B)) := by
  rw [meet]; exact (exists_meet ..).choose_spec U _ _ _ _ n a m b rfl rfl

def meets (W : Sys Ω) : ℕ → Sys Ω
  | 0 => W
  | j + 1 => meet W (meets W j)

@[simp] theorem size_meet (X Y : Sys Ω) : (meet X Y).size = X.size * Y.size := by
  obtain ⟨N, A, M, B, U, -, n, a, m, b, rfl, rfl⟩ := X.exists_pair Y
  simp [meet_sys n a m b, (On.indep_compl n m).rk_inf]

@[simp] theorem rank_meet (X Y : Sys Ω) : (meet X Y).rank = X.size * Y.size - (X.size - X.rank) * (Y.size - Y.rank) := by
  obtain ⟨N, A, M, B, U, -, n, a, m, b, rfl, rfl⟩ := X.exists_pair Y
  simp only [meet_sys n a m b, Sys.rank_sys, Sys.size_sys, excess_eq_rank_sub_rank_inf₂, sub_sub_cancel]
  rw [inf_of_le_right (a := N ⊓ M) (by order), (On.indep_compl n m).rk_inf, (On.indep_compl (Class.inf _ n a) (Class.inf _ m b)).rk_inf]

@[simp] theorem size_meets (W : Sys Ω) (j) : (meets W j).size = W.size ^ (j + 1) := by induction j <;> simp [*, meets, pow_succ']

theorem rank_meets (W : Sys Ω) (j) : (meets W j).rank = W.size ^ (j + 1) - (W.size - W.rank) ^ (j + 1) := by induction j <;> simp [*, meets, pow_succ']

theorem sup_inf_indep (i : Indep A M) (j : Indep A B) : A ⊔ M ⊓ B = (A ⊔ M) ⊓ (A ⊔ B) := by
  refine eq_of_le_of_rk_le (by order) ?_
  have e := rk_sup_add_inf (A ⊔ M) (A ⊔ B)
  rw [← sup_sup_distrib_left, (i.sup_right j).rk_sup, i.rk_sup, j.rk_sup] at e
  linear_combination (i.inf_right j).rk_sup.symm + e - (1 - rk A) * rk_sup_add_inf M B

theorem inf_sup_trim (a : On U A) (m : On Uᶜ M) (b : On Uᶜ B) (l : C ≤ M) : C ⊓ (A ⊔ M ⊓ B) = C ⊓ (A ⊔ B) := by
  rw [sup_inf_indep (On.indep_compl a m) (On.indep_compl a b), ← inf_assoc, inf_of_le_left (le_sup_of_le_right l)]

theorem rawHull_meet_le [Complete Ω] (r : k.Rich) (w : k W.source) (q : k E.source) (y : k Y.source) (z : 0 ≤ Λ) :
    (W * E * Y).raw k Λ + (meet W E * Y).raw k Λ ≤ (W * Y).raw k Λ * E.size + (E * Y).raw k Λ * W.size := by
  have eq {W E : Sys Ω} (w : k W.source) (q : k E.source) : (W * Y).raw k Λ * E.size = (W * plain E * Y).raw k Λ := by
    rw [mul_right_comm, Sys.unnormalizedHull_mul_const r (Sys.source_mem_mul w y) (source_plain q) (Sys.kernel_mem_sys.2 (Class.bot _)) z, rank_plain]
  rw [eq w q, eq q w, mul_comm E]
  obtain ⟨N, A, M, B, U, -, n, a, m, b, rfl, rfl⟩ := W.exists_pair E
  rw [Sys.source_mem_sys] at w q
  rw [meet_sys n a m b, Sys.unnormalizedHull_mul_congr (A' := A ⊓ B) (k.inf w q) y z (by order), plain_sys, plain_sys, sys_mul n a m b, sys_mul n a m (Class.bot _),
    sys_mul n (Class.bot _) m b, sup_bot_eq, bot_sup_eq]
  obtain ⟨P, I, R, n, a, m, b, p, i, rfl⟩ := Y.exists_apart₄ N A M B
  have mul {A} (a : On R A) := sys_mul (Class.inf _ n m) a p i
  simpa [mul a, mul b, mul (Class.sup _ a b), mul (Class.inf _ a b), sup_comm _ I, ← sup_sup_distrib_left,
    sup_inf_indep (On.indep_compl a i).symm (On.indep_compl b i).symm] using unnormalisedHull_submodular (k := k) z (N ⊓ M ⊓ P) (I ⊔ A) (N ⊓ M ⊓ P) (I ⊔ B)

namespace Step
variable (h : Step k W e X T)
include h

theorem right (s : S.IsSub k T) : Step k W e X S := by
  obtain ⟨U, N, A, M, B, C, o, -, l, e, x, w, rfl⟩ := h
  obtain ⟨D, d, i, rfl⟩ := Sys.isSub_sys_iff.1 s
  exact ⟨U, N, A, M, B, D, o, d, i.trans l, (excess_mono₃ i le_rfl).trans e, x, w, rfl⟩

theorem trans (h' : Step k E e' T S) : Step k (meet W E) (e * E.size + e') X S := by
  obtain ⟨U, N, A, M, B, C, ⟨n, a, m, b⟩, -, l, s, rfl, rfl, rfl⟩ := h
  obtain ⟨P, I, R, -, o, p, i, rfl⟩ := E.exists_apart ![N, A, M, B, C]
  obtain ⟨n', a', m', b', c'⟩ : On R N ∧ On R A ∧ On R M ∧ On R B ∧ On R C := ⟨o 0, o 1, o 2, o 3, o 4⟩
  obtain ⟨D, d, l', s', rfl⟩ := h'.realise c' a' p i rfl rfl
  have off {X Y : Ω.Sub Unit} (x : On Uᶜ X) (y : On Rᶜ Y) : On (U ∩ R)ᶜ (X ⊓ Y) := Set.compl_inter .. ▸ Class.inf _ (On.inl x) (On.inr y)
  refine ⟨_, N, A, _, _, D, ⟨On.inter n n', On.inter a a', off m p, off (Class.inf _ m b) (Class.inf _ p i)⟩, d, by grw [l', l, inf_assoc], ?_, rfl,
    (meet_sys m' b' p i).symm, rfl⟩
  rw [← excess_self_inf₃, ← inf_sup_trim a m b (l.trans inf_le_right), excess_self_inf₃] at s
  rw [← excess_self_inf₃, ← inf_sup_trim a' p i (l'.trans inf_le_right), excess_self_inf₃] at s'
  grw [sup_inf_indep (On.indep_compl a (Class.inf _ m b)) (On.indep_compl a' (Class.inf _ p i)), excess_inf_le₂, s', l',
    excess_inf_eq_mul_rk₂ c' (Class.sup _ a' (Class.inf _ m' b')) p, Sys.size_sys]
  gcongr; exact rk_nonneg P

theorem raw_mul_size_le_raw_meet [Complete Ω] (r : k.Rich) (x : k X.source) (w : k W.source) (q : k E.source) (y : k Y.source) (z : 0 ≤ Λ) :
    (T * E * Y).raw k Λ + (X * W * Y).raw k Λ * E.size ≤ (X * meet W E * Y).raw k Λ + Λ * (e * E.size * Y.rank) := by
  have eq := Sys.unnormalizedHull_mul_const r (Sys.source_mem_mul (Sys.source_mem_mul x w) y) (source_plain q) (Sys.kernel_mem_sys.2 (Class.bot _)) z
  rw [mul_right_comm, rank_plain] at eq
  obtain ⟨U, N, A, M, B, C, ⟨n, a, m, b⟩, c, l, s, rfl, rfl, rfl⟩ := h
  obtain ⟨P, I, R, -, o, p, i, rfl⟩ := E.exists_apart ![N, A, M, B, C]
  obtain ⟨n', a', m', b', c'⟩ : On R N ∧ On R A ∧ On R M ∧ On R B ∧ On R C := ⟨o 0, o 1, o 2, o 3, o 4⟩
  have off {X Y : Ω.Sub Unit} (x : On Uᶜ X) (y : On Rᶜ Y) : On (U ∩ R)ᶜ (X ⊓ Y) := Set.compl_inter .. ▸ Class.inf _ (On.inl x) (On.inr y)
  rw [Sys.source_mem_sys] at x w q
  have f := Sys.mul_le_quot_add z (k.inf (k.inf x w) q) y (A ⊔ B) (C ⊓ P)
  have := rk_nonneg P; have := Y.rank_nonneg
  grw [excess_inf_eq_mul_rk₂ c' (Class.sup _ a' b') p, s] at f
  grw [← eq, sys_mul n a m b, plain_sys, sys_mul (Class.inf _ n' m') (Class.sup _ a' b') p (Class.bot _), sup_bot_eq, f, sys_mul c' a' p i, meet_sys m' b' p i,
    sys_mul (On.inter n n') (On.inter a a') (off m p) (off (Class.inf _ m b) (Class.inf _ p i)), ← inf_assoc N,
    ← Sys.mul_add_quot (k.inf c q) z (inf_le_inf_right P l) (A ⊔ _ ⊓ _) Y, Sys.size_sys, ← add_assoc]
  gcongr ?_ + ?_ + _ <;> refine Sys.unnormalizedHull_mul_mono z le_rfl ?_ Y <;> clear * - <;> order

end Step

theorem Long.step (h : Long k W (j + 1) e X S) (z : 0 ≤ e) : Step k (meets W j) ((j + 1) * e * W.size ^ (j + 1)) X S := by
  have r := W.rank_nonneg; have := r.trans W.rank_le_size
  induction j generalizing e X with obtain ⟨T, s, l⟩ := h
  | zero => exact (s.right l).mono (by grw [W.rank_le_size]; simp [mul_comm])
  | succ j ih => exact (s.trans (ih l (by positivity))).mono (by grw [size_meets, W.rank_le_size]; push_cast; ring_nf; rfl)

end SteinbergRankThree.Hodge.Pads
