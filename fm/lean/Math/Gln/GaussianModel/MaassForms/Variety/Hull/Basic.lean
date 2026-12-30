import Gln.GaussianModel.MaassForms.Variety.Hull.Product

namespace Maass.Sys
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Hulls Finset
noncomputable section

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {X Y K K' M : Sys Ω} {N N' A A' C Q : Ω.Sub Unit} {Λ Λ' t : ℝ} {α : Type*}

def raw (X : Sys Ω) (k : SubField Ω) (Λ : ℝ) : ℝ := rawHull k Λ X.source X.kernel

@[simp] theorem raw_sys_eq_unnormalisedHull (N A : Ω.Sub Unit) (k : SubField Ω) (Λ : ℝ) : (sys N A).raw k Λ = rawHull k Λ N A := by
  obtain ⟨g, n, a⟩ := exists_perm N A; simp [raw, n, a]

@[simp] theorem source_mem_sys : k (sys N A).source ↔ k N := by obtain ⟨g, n, -⟩ := exists_perm N A; simp [n]
@[simp] theorem kernel_mem_sys : F (sys N A).kernel ↔ F A := by obtain ⟨g, -, a⟩ := exists_perm N A; simp [a]

theorem source_mem_mul (x : k X.source) (y : k Y.source) : k (X * Y).source := by
  obtain ⟨N, A, N', A', S, -, n, a, n', a', rfl, rfl⟩ := exists_pair X Y
  simp only [sys_mul n a n' a', source_mem_sys] at *; exact k.inf x y

theorem exists_apart [Countable α] (M : Sys Ω) (Z : α → Ω.Sub Unit) :
    ∃ (P B : _) (S : Set Site), S.Countable ∧ (∀ a, On S (Z a)) ∧ On Sᶜ P ∧ On Sᶜ B ∧ sys P B = M := by
  obtain ⟨S, c, o⟩ := exists_on_family Z
  obtain ⟨P, B, T, -, d, p, b, e⟩ := M.exists_off c
  exact ⟨P, B, S, c, o, On.compl p d, On.compl b d, e⟩

theorem exists_apart₄ (M : Sys Ω) (N A N' A' : Ω.Sub Unit) :
    ∃ (P B : _) (S : Set Site), On S N ∧ On S A ∧ On S N' ∧ On S A' ∧ On Sᶜ P ∧ On Sᶜ B ∧ sys P B = M :=
  let ⟨P, B, S, _, o, h⟩ := M.exists_apart ![N, A, N', A']
  ⟨P, B, S, o 0, o 1, o 2, o 3, h⟩

theorem over_const (q : k Q) (z : Q ≠ ⊥) : (sys Q ⊥).Over k F := over_sys.2 ⟨q, Class.bot _, by simpa [rk_bot] using rk_strictMono z.bot_lt⟩

theorem hull_eq_div (X : Sys Ω) (k : SubField Ω) (Λ : ℝ) : X.hull k Λ = X.raw k Λ / X.rank := rfl

theorem unnormalised_nonneg (l : 0 ≤ Λ) : 0 ≤ X.raw k Λ := unnormalisedHull_nonneg l
theorem unnormalizedHull_le_size (l : 0 ≤ Λ) : X.raw k Λ ≤ X.size := unnormalisedHull_le_rk l
theorem raw_le_mul_rank (x : k X.source) (l : 0 ≤ Λ) : X.raw k Λ ≤ Λ * X.rank := unnormalisedHull_le_mul x l
@[gcongr] theorem unnormalizedHull_mono (l : 0 ≤ Λ) (p : Λ ≤ Λ') : X.raw k Λ ≤ X.raw k Λ' := unnormalisedHull_mono l p le_rfl le_rfl

theorem rank_mul_hull (x : k X.source) (l : 0 ≤ Λ) : X.rank * X.hull k Λ = X.raw k Λ :=
  mul_div_cancel_of_imp' fun z => ((raw_le_mul_rank x l).trans (by simp [z])).antisymm (unnormalised_nonneg l)

theorem Over.raw_eq_rank_mul_hull (x : X.Over k F) (Λ : ℝ) : X.raw k Λ = X.rank * X.hull k Λ := (mul_div_cancel₀ _ x.pos.ne').symm

theorem hull_nonneg (l : 0 ≤ Λ) : 0 ≤ X.hull k Λ := div_nonneg (unnormalised_nonneg l) X.rank_nonneg
theorem hull_le (x : k X.source) (l : 0 ≤ Λ) : X.hull k Λ ≤ Λ := div_le_of_le_mul₀ X.rank_nonneg l (raw_le_mul_rank x l)
theorem Over.hull_le (x : X.Over k F) (l : 0 ≤ Λ) : X.hull k Λ ≤ Λ := Sys.hull_le x.source l
theorem hull_le_size (l : 0 ≤ Λ) : X.hull k Λ ≤ X.size / X.rank := div_le_div_of_nonneg_right (unnormalizedHull_le_size l) X.rank_nonneg
@[gcongr] theorem hull_mono (l : 0 ≤ Λ) (p : Λ ≤ Λ') : X.hull k Λ ≤ X.hull k Λ' := div_le_div_of_nonneg_right (unnormalizedHull_mono l p) X.rank_nonneg
theorem Over.min_le_hull (x : X.Over k F) (l : 0 ≤ Λ) : min 1 Λ ≤ X.hull k Λ := (le_div_iff₀ x.pos).2 (min_mul_le_unnormalisedHull l)
theorem Over.hull_of_le_one (x : X.Over k F) (l : 0 ≤ Λ) (o : Λ ≤ 1) : X.hull k Λ = Λ := (x.hull_le l).antisymm ((min_eq_right o).ge.trans (x.min_le_hull l))

@[simp] theorem auxiliaryMap_zero (X : Sys Ω) (k : SubField Ω) : X.raw k 0 = 0 :=
  ((rawHull_le le_rfl k.top).trans (by simp [excess_eq_zero₂.2 le_top])).antisymm (unnormalised_nonneg le_rfl)

@[simp] theorem hull_zero (X : Sys Ω) (k : SubField Ω) : X.hull k 0 = 0 := by simp [hull_eq_div]

theorem Over.hull_const (x : X.Over k k) (l : 0 ≤ Λ) : X.hull k Λ = min 1 Λ := (div_eq_iff x.pos.ne').2 (unnormalisedHull_const x.source x.kernel l)
theorem hull_one (l : 0 ≤ Λ) : (1 : Sys Ω).hull k Λ = min 1 Λ := Over.one.hull_const l

theorem sum_mul_hull_le {s : Finset α} {p L : α → ℝ} (p0 : ∀ a ∈ s, 0 ≤ p a) (l : ∀ a ∈ s, 0 ≤ L a) (p1 : ∑ a ∈ s, p a ≤ 1)
    (h : ∑ a ∈ s, p a * L a ≤ Λ) : ∑ a ∈ s, p a * X.hull k (L a) ≤ X.hull k Λ := by
  simp only [hull, ← mul_div_assoc, ← sum_div]
  exact div_le_div_of_nonneg_right (sum_mul_unnormalisedHull_le p0 l p1 h) X.rank_nonneg

theorem concaveOn_hull (X : Sys Ω) (k : SubField Ω) : ConcaveOn ℝ (Set.Ici 0) (X.hull k) :=
  ((concaveOn_unnormalisedHull k X.source X.kernel).smul (inv_nonneg.2 X.rank_nonneg)).congr fun _ _ => inv_mul_eq_div ..

theorem mul_hull_le (l : 0 ≤ Λ) (t0 : 0 ≤ t) (t1 : t ≤ 1) : t * X.hull k Λ ≤ X.hull k (t * Λ) :=
  (mul_div_assoc ..).ge.trans (div_le_div_of_nonneg_right (mul_unnormalisedHull_le l t0 t1) X.rank_nonneg)

theorem hull_mul_le (l : 0 ≤ Λ) (t1 : 1 ≤ t) : X.hull k (t * Λ) ≤ t * X.hull k Λ :=
  (div_le_div_of_nonneg_right (unnormalisedHull_mul_le l t1) X.rank_nonneg).trans_eq (mul_div_assoc ..)

theorem Over.hull_le_add (x : X.Over k F) (l : 0 ≤ Λ) (p : Λ ≤ Λ') : X.hull k Λ' ≤ X.hull k Λ + (Λ' - Λ) := by
  rw [hull, hull, div_add' _ _ _ x.pos.ne']
  exact div_le_div_of_nonneg_right (price_rawHull_le_add_sub_mul_excess x.source l p) X.rank_nonneg

theorem unnormalizedHull_mul_mono (l : 0 ≤ Λ) (n : N ≤ N') (a : A' ≤ A) (M : Sys Ω) : (sys N A * M).raw k Λ ≤ (sys N' A' * M).raw k Λ := by
  obtain ⟨P, B, S, o, u, o', u', p, b, rfl⟩ := M.exists_apart₄ N A N' A'
  rw [sys_mul o u p b, sys_mul o' u' p b, raw_sys_eq_unnormalisedHull, raw_sys_eq_unnormalisedHull]
  exact unnormalisedHull_mono l le_rfl (inf_le_inf_right _ n) (sup_le_sup_right a _)

theorem raw_mul_le_add_excess (l : 0 ≤ Λ) (N C A : Ω.Sub Unit) (M : Sys Ω) : (sys N A * M).raw k Λ ≤ (sys C A * M).raw k Λ + exc N C * M.size := by
  obtain ⟨P, B, S, n, a, c, -, p, b, rfl⟩ := M.exists_apart₄ N A C A
  rw [sys_mul n a p b, sys_mul c a p b, raw_sys_eq_unnormalisedHull, raw_sys_eq_unnormalisedHull, size_sys, ← excess_inf_eq_mul_rk₂ n c p, ← excess_inf_right_of_le₂ inf_le_right C, inf_comm P]
  exact rawHull_le_add_excess l ..

theorem mul_le_add_inf (kn : k N) (m : k M.source) (l : 0 ≤ Λ) (A A' : Ω.Sub Unit) :
    (sys N A * M).raw k Λ ≤ (sys N A' * M).raw k Λ + Λ * (exc (N ⊓ A') A * M.rank) := by
  obtain ⟨P, B, S, n, a, -, a', p, b, rfl⟩ := M.exists_apart₄ N A N A'
  rw [sys_mul n a p b, sys_mul n a' p b, raw_sys_eq_unnormalisedHull, raw_sys_eq_unnormalisedHull, rank_sys, ← excess_kernel_inf_sup n a' a p b]
  exact unnormalisedHull_le_add_inf (k.inf kn (source_mem_sys.1 m)) l ..

theorem unnormalizedHull_mul_congr (n : k N) (m : k M.source) (l : 0 ≤ Λ) (e : N ⊓ A = N ⊓ A') : (sys N A * M).raw k Λ = (sys N A' * M).raw k Λ :=
  ((mul_le_add_inf n m l A A').trans (by simp [← e, excess_eq_zero₂.2 (inf_le_right : N ⊓ A ≤ A)])).antisymm
    ((mul_le_add_inf n m l A' A).trans (by simp [e, excess_eq_zero₂.2 (inf_le_right : N ⊓ A' ≤ A')]))

theorem hull_mul_congr (n : k N) (m : k M.source) (l : 0 ≤ Λ) (e : N ⊓ A = N ⊓ A') : (sys N A * M).hull k Λ = (sys N A' * M).hull k Λ := by
  simp only [hull_eq_div, unnormalizedHull_mul_congr n m l e, rank_mul, rank_sys, excess_eq_rank_sub_rank_inf₂, e]

theorem mul_le_quot_add (l : 0 ≤ Λ) (n : k N) (m : k M.source) (A C : Ω.Sub Unit) :
    (sys N A * M).raw k Λ ≤ (sys N (A ⊔ C) * M).raw k Λ + Λ * (exc C A * M.rank) := by
  have := M.rank_nonneg
  grw [mul_le_add_inf n m l A (A ⊔ C), excess_mono₃ (inf_le_right : N ⊓ (A ⊔ C) ≤ _) (le_refl A), excess_sup_le₂, excess_self₃, zero_add]

theorem mul_add_quot (kc : k C) (l : 0 ≤ Λ) (h : C ≤ N) (A : Ω.Sub Unit) (M : Sys Ω) :
    (sys C A * M).raw k Λ + (sys N (A ⊔ C) * M).raw k Λ ≤ (sys N A * M).raw k Λ := by
  obtain ⟨P, B, S, n, a, c, -, p, b, rfl⟩ := M.exists_apart₄ N A C A
  rw [sys_mul n a p b, sys_mul c a p b, sys_mul n (Class.sup _ a c) p b]
  simpa only [raw_sys_eq_unnormalisedHull, inf_right_comm N P, inf_eq_right.2 h, sup_right_comm A B] using unnormalisedHull_inf_add_quot kc l (N ⊓ P) (A ⊔ B)

theorem sum_raw_sys_mul_le_sub {C : ℕ → Ω.Sub Unit} {j : ℕ} (c : ∀ i < j, k (C (i + 1))) (l : 0 ≤ Λ) (h : ∀ i < j, C (i + 1) ≤ C i) (A : Ω.Sub Unit) (M : Sys Ω) :
    ∑ i ∈ range j, (sys (C i) (A ⊔ C (i + 1)) * M).raw k Λ ≤ (sys (C 0) A * M).raw k Λ - (sys (C j) A * M).raw k Λ := by
  rw [← sum_range_sub' fun i => (sys (C i) A * M).raw k Λ]
  exact sum_le_sum fun i p => le_sub_iff_add_le'.2 (mul_add_quot (c i (mem_range.1 p)) l (h i (mem_range.1 p)) A M)

theorem rank_mul_hull_mul (x : k X.source) (m : M.Over k F) (l : 0 ≤ Λ) : X.rank * (X * M).hull k Λ = (X * M).raw k Λ / M.rank := by
  rw [← rank_mul_hull (source_mem_mul x m.source) l, rank_mul, mul_right_comm, mul_div_cancel_right₀ _ m.pos.ne']

theorem excess_mul_hull_mul (n : k N) (m : M.Over k F) (l : 0 ≤ Λ) (A : Ω.Sub Unit) : exc N A * (sys N A * M).hull k Λ = (sys N A * M).raw k Λ / M.rank :=
  rank_sys N A ▸ rank_mul_hull_mul (source_mem_sys.2 n) m l

theorem hull_mul_add_quot (c : k C) (n : k N) (m : M.Over k F) (l : 0 ≤ Λ) (h : C ≤ N) (A : Ω.Sub Unit) :
    exc C A * (sys C A * M).hull k Λ + exc N (A ⊔ C) * (sys N (A ⊔ C) * M).hull k Λ ≤ exc N A * (sys N A * M).hull k Λ := by
  simp only [excess_mul_hull_mul c m l, excess_mul_hull_mul n m l, ← add_div]
  exact div_le_div_of_nonneg_right (mul_add_quot c l h A M) M.rank_nonneg

theorem deficit_mul_quot (n : k N) (m : M.Over k F) (l : 0 ≤ Λ) (h : A ≤ A') :
    exc N A' * (Λ - (sys N A' * M).hull k Λ) ≤ exc N A * (Λ - (sys N A * M).hull k Λ) := by
  have e := excess_inf_eq_add₂ N A' A
  rw [inf_eq_right.2 h] at e
  have := div_le_div_of_nonneg_right (mul_le_add_inf n m.source l A A') M.rank_nonneg
  rw [add_div, ← mul_assoc, mul_div_cancel_right₀ _ m.pos.ne'] at this
  simp only [mul_sub, excess_mul_hull_mul n m l]
  rw [e]; linarith

theorem isSub_sys (c : k C) (l : C ≤ N) (A : Ω.Sub Unit) : (sys C A).IsSub k (sys N A) := ⟨C, N, A, c, l, rfl, rfl⟩

theorem isSub_sys_iff : K.IsSub k (sys N A) ↔ ∃ C, k C ∧ C ≤ N ∧ sys C A = K := by
  refine ⟨fun ⟨C, N', A', c, l, e, e'⟩ => ?_, fun ⟨C, c, l, e⟩ => e ▸ isSub_sys c l A⟩
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e'
  exact ⟨perm g C, by simpa, by simpa, by simpa⟩

namespace IsSub

theorem refl (x : k X.source) : X.IsSub k X := ⟨_, _, X.kernel, x, le_rfl, X.sys_source, X.sys_source⟩

variable (h : K.IsSub k X)
include h

theorem trans (h' : X.IsSub k Y) : K.IsSub k Y := by
  obtain ⟨N, N', A, -, l, rfl, rfl⟩ := h'
  obtain ⟨C, c, i, rfl⟩ := isSub_sys_iff.1 h
  exact isSub_sys c (i.trans l) A

theorem source : k K.source := by obtain ⟨C, N, A, c, l, rfl, rfl⟩ := h; simpa
theorem rank_le : K.rank ≤ X.rank := by obtain ⟨C, N, A, c, l, rfl, rfl⟩ := h; simpa using excess_mono₃ l le_rfl
theorem size_le : K.size ≤ X.size := by obtain ⟨C, N, A, c, l, rfl, rfl⟩ := h; simpa using rk_mono l

theorem rank_sub_le : X.rank - K.rank ≤ X.size - K.size := by
  obtain ⟨C, N, A, c, l, rfl, rfl⟩ := h
  simpa [excess_of_ge₂ l] using excess_triangle₄ N C A

theorem «over» (x : X.Over k F) (p : 0 < K.rank) : K.Over k F := by
  obtain ⟨C, N, A, c, l, rfl, rfl⟩ := h
  exact over_sys.2 ⟨c, (over_sys.1 x).2.1, by simpa using p⟩

theorem mul_right (m : k M.source) : (K * M).IsSub k (X * M) := by
  obtain ⟨C, N, A, kc, l, rfl, rfl⟩ := h
  obtain ⟨P, B, S, n, a, c, -, p, b, rfl⟩ := M.exists_apart₄ N A C A
  rw [sys_mul n a p b, sys_mul c a p b]
  exact isSub_sys (k.inf kc (source_mem_sys.1 m)) (inf_le_inf_right _ l) _

theorem mul_left (m : k M.source) : (M * K).IsSub k (M * X) := by simpa only [mul_comm M] using h.mul_right m
theorem mul (h' : K'.IsSub k Y) (x : k X.source) : (K * K').IsSub k (X * Y) := (h.mul_right h'.source).trans (h'.mul_left x)

theorem pow (x : k X.source) (m : ℕ) : (K ^ m).IsSub k (X ^ m) := by
  induction m with
  | zero => simpa using refl (Over.one (F := k)).source
  | succ m e => simpa only [pow_succ'] using h.mul e x

theorem raw_le_raw (l : 0 ≤ Λ) : K.raw k Λ ≤ X.raw k Λ := by
  obtain ⟨C, N, A, c, i, rfl, rfl⟩ := h; simpa using unnormalisedHull_mono l le_rfl i le_rfl

theorem unnormalizedHull_le_add (l : 0 ≤ Λ) : X.raw k Λ ≤ K.raw k Λ + (X.size - K.size) := by
  obtain ⟨C, N, A, c, i, rfl, rfl⟩ := h; simpa [excess_of_ge₂ i] using rawHull_le_add_excess (k := k) l N C A

theorem cost_raw_le_size_sub_add_mul_rank (l : 0 ≤ Λ) : X.raw k Λ ≤ X.size - K.size + Λ * K.rank := by linarith [h.unnormalizedHull_le_add l, Sys.raw_le_mul_rank h.source l]

theorem unnormalisedHull_sub_le [Complete Ω] (x : k X.source) (l : 0 ≤ Λ) (p : Λ ≤ Λ') : K.raw k Λ' - K.raw k Λ ≤ X.raw k Λ' - X.raw k Λ := by
  obtain ⟨C, N, A, c, i, rfl, rfl⟩ := h; simpa only [raw_sys_eq_unnormalisedHull] using unnormalisedHull_sub_le_of_le c (source_mem_sys.1 x) l p i A

end IsSub

variable [Complete Ω]

theorem exists_minimiser (x : k X.source) (l : 0 ≤ Λ) : ∃ K : Sys Ω, K.IsSub k X ∧ X.raw k Λ = X.size - K.size + Λ * K.rank ∧
    (∀ t, 0 ≤ t → t ≤ Λ → K.raw k t = t * K.rank) ∧ ∀ t, 0 ≤ t → X.raw k t ≤ X.raw k Λ + (t - Λ) * K.rank := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  have i := isMinimiser (source_mem_sys.1 x) l A
  exact ⟨_, isSub_sys i.mem i.le A, by simp [i.eq, excess_of_ge₂ i.le], fun t p q => by simpa using i.unnormalisedHull_self p q le_rfl, fun t p => by simpa using i.tangent p⟩

theorem unnormalizedHull_le_mul (h : k.Rich) (x : k X.source) (y : k Y.source) (l : 0 ≤ Λ) : X.raw k Λ * Y.rank ≤ (X * Y).raw k Λ := by
  obtain ⟨N, A, N', A', S, -, n, a, n', a', rfl, rfl⟩ := exists_pair X Y
  simpa [sys_mul n a n' a'] using le_unnormalisedHull_inf_sup h l (source_mem_sys.1 x) (source_mem_sys.1 y) n a n' a'

theorem hull_le_mul (h : k.Rich) (x : k X.source) (y : Y.Over k F) (l : 0 ≤ Λ) : X.hull k Λ ≤ (X * Y).hull k Λ := by
  rw [hull_eq_div, ← mul_div_mul_right _ _ y.pos.ne', ← rank_mul]
  exact div_le_div_of_nonneg_right (unnormalizedHull_le_mul h x y.source l) (rank_nonneg _)

theorem unnormalizedHull_mul_const (h : k.Rich) (x : k X.source) (y : k Y.source) (y' : k Y.kernel) (l : 0 ≤ Λ) : (X * Y).raw k Λ = X.raw k Λ * Y.rank := by
  obtain ⟨N, A, N', A', S, -, n, a, n', a', rfl, rfl⟩ := exists_pair X Y
  simpa [sys_mul n a n' a'] using unnormalisedHull_inf_sup_const h l (source_mem_sys.1 x) (source_mem_sys.1 y) (kernel_mem_sys.1 y') n a n' a'

theorem hull_mul_const (h : k.Rich) (x : k X.source) (y : Y.Over k k) (l : 0 ≤ Λ) : (X * Y).hull k Λ = X.hull k Λ := by
  rw [hull_eq_div, unnormalizedHull_mul_const h x y.source y.kernel l, rank_mul, mul_div_mul_right _ _ y.pos.ne', hull_eq_div]

end
end Maass.Sys
