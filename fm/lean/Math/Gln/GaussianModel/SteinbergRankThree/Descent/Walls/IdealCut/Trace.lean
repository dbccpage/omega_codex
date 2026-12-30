import Gln.GaussianModel.RankTwo.Descent.Classes.Roofs
import Gln.GaussianModel.RankTwo.TameSystems.GeneralSubspaces.Submodularity

namespace SteinbergRankThree.Descent.Walls.Cut
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hulls

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {V Y L R D M : Sys Ω} {N A N' A' B B' E E' K : Ω.Sub Unit} {j : ℕ} {η ε δ u s c Λ : ℝ}

def Traces (k : SubField Ω) (V : Sys Ω) (j : ℕ) (η u s : ℝ) (Y L : Sys Ω) : Prop := ∃ Q P E C, (k Q ∧ Q ≠ ⊥) ∧ (k P ∧ P ≠ ⊥) ∧
  (E.IsSub k (L * sys P ⊥) ∧ (L * sys P ⊥).size - Sys.size E ≤ u * (L * sys P ⊥).rank) ∧ Sys.IsCut k V j η C (Y * sys Q ⊥) ∧
    ((L * sys P ⊥).rank ≤ 2 * E.rank → s * (Y * sys Q ⊥).rank ≤ C.rank ∧ Sys.Covers k η C E)

theorem excess_near (l : N' ≤ N) (d : dist (N' ⊓ A') (N' ⊓ A) ≤ c) (g : exc N (N' ⊔ A) ≤ c) :
    exc (N' ⊓ A') A ≤ c ∧ exc (N' ⊓ A) A' ≤ c ∧ exc N A - 2 * c ≤ exc N' A' ∧ exc N' A' ≤ exc N A + c := by
  have a : exc (N' ⊓ A') A ≤ c := ((excess_mono₃ le_rfl inf_le_right).trans (excess_le_dist₂ ..)).trans d
  have b : exc (N' ⊓ A) A' ≤ c := ((excess_mono₃ le_rfl inf_le_right).trans (excess_le_dist₂ ..)).trans ((dist_comm ..).trans_le d)
  rw [sup_comm, exc_sup_eq_sub_of_le l] at g
  exact ⟨a, b, by linarith [excess_le_add_inf₂ N' A A'], by linarith [excess_le_add_inf₂ N' A' A, excess_mono₃ l (le_refl A)]⟩

theorem meet_le (N N' K : Ω.Sub Unit) : N ⊓ (N' ⊔ K) ≤ N' ⊓ (N ⊔ K) ⊔ K := by
  rw [inf_comm N', inf_sup_assoc_of_le _ le_sup_right]
  exact inf_le_inf_right _ le_sup_left

theorem excess_meet_le₂ (a : exc (N ⊓ A) B ≤ δ) (b : exc (N' ⊓ B') A ≤ δ) (rel : exc K A ≤ δ) : exc (N ⊓ (N' ⊔ K)) B ≤ exc (N' ⊓ (N ⊔ K)) B' + 3 * δ := by
  have h (N Z A B : Ω.Sub Unit) : exc (N ⊓ Z) B ≤ exc (N ⊓ Z) A + exc (N ⊓ A) B := (excess_le_add_inf₂ _ B A).trans (by gcongr; exact inf_le_left)
  linarith [h N (N' ⊔ K) A B, h N' (N ⊔ K) B' A, (excess_mono₃ (meet_le N N' K) (le_refl A)).trans (excess_sup_le₂ ..)]

theorem rawHull_meet_le (n : k N) (n' : k N') (c : k K) (m : k M.source) (l : 0 ≤ Λ) (a : exc (N ⊓ A) B ≤ δ) (b : exc (N' ⊓ B') A ≤ δ) (rel : exc K A ≤ δ) :
    (sys (N ⊓ (N' ⊔ K)) B * M).raw k Λ ≤ (sys (N' ⊓ (N ⊔ K)) B' * M).raw k Λ + 3 * δ * Λ * M.rank := by
  have z := M.rank_nonneg
  have h {N Z A B : Ω.Sub Unit} (n : k N) (c : k Z) (a : exc (N ⊓ A) B ≤ δ) : (sys (N ⊓ Z) B * M).raw k Λ ≤ (sys (N ⊓ Z) A * M).raw k Λ + Λ * (δ * M.rank) :=
    (Sys.mul_le_add_inf (k.inf n c) m l B A).trans (by grw [← a, (inf_le_left : N ⊓ Z ≤ N)])
  have few := Sys.raw_le_mul_rank (Sys.source_mem_mul (X := sys K A) (Sys.source_mem_sys.2 c) m) l
  grw [Sys.rank_mul, Sys.rank_sys, rel] at few
  linarith [h n (Class.sup _ n' c) a, h n' (Class.sup _ n c) b, Sys.unnormalizedHull_mul_mono (k := k) l (meet_le N N' K) (le_refl A) M,
    Sys.preHull_mul_submodular (k := k) (K := N' ⊓ (N ⊔ K)) (R := K) l bot_le A M, (sys ⊥ A * M).unnormalised_nonneg (k := k) l]

theorem covers_meet (n : k N) (n' : k N') (c : k K) (a : exc (N ⊓ A) B ≤ δ) (a' : exc (N' ⊓ A) B' ≤ δ) (b : exc (N ⊓ B) A ≤ δ) (b' : exc (N' ⊓ B') A ≤ δ)
    (rel : exc K A ≤ δ) (p : 0 < exc (N ⊓ (N' ⊔ K)) B) (small : 6 * δ ≤ η * exc (N ⊓ (N' ⊔ K)) B) :
    Sys.Covers k η (sys (N' ⊓ (N ⊔ K)) B') (sys (N ⊓ (N' ⊔ K)) B) := fun M m Λ l => by
  have d := k.inf n' (Class.sup _ n c)
  have h := div_le_div_of_nonneg_right (rawHull_meet_le n n' c m.source l a b' rel) m.pos.le
  rw [add_div, mul_div_cancel_right₀ _ m.pos.ne', ← Sys.excess_mul_hull_mul (k.inf n (Class.sup _ n' c)) m l, ← Sys.excess_mul_hull_mul d m l] at h
  have top := Sys.hull_le (Sys.source_mem_mul (X := sys _ B') (Sys.source_mem_sys.2 d) m.source) l
  refine le_of_mul_le_mul_left ?_ p
  linarith [mul_le_mul_of_nonneg_right (excess_meet_le₂ a' b rel) ((sys (N' ⊓ (N ⊔ K)) B' * M).hull_nonneg (k := k) l), mul_le_mul_of_nonneg_right small l,
    mul_le_mul_of_nonneg_left top ((exc_nonneg ..).trans rel)]

variable [Complete Ω]

theorem isCut_meet (r : k.Rich) (v : k V.source) (cut : Sys.IsCut k V j η D (sys N A)) (c : k K) (le : K ≤ N) (n : k N') (move : exc (N' ⊓ A) A' ≤ δ)
    (rel : exc K A ≤ δ) (small : η * exc N A + 2 * (j * V.rank) * δ ≤ ε * exc N' A') :
    ∃ C ≤ N, sys C A = D ∧ ∀ E, k E → E ≤ C → Sys.IsCut k V j ε (sys (N' ⊓ (E ⊔ K)) A') (sys N' A') := by
  obtain ⟨J, b, off⟩ := exists_knife (Fin j) r v ![N', A', N, A, K]
  obtain ⟨C, cut, eq⟩ := cut.exists_on b (off 2) (off 3)
  have more : Maass.IsCut k J (j * (exc K A * V.rank)) K N A := ⟨c, le, off 2, off 3, fun _ => K, fun _ => c, fun _ => le_rfl,
    fun _ m _ => off 4 m, by simp [fun l => b.excess_sup_eq_mul_rank (N := K) (A := A) l (off 4 l) (off 3 l)]⟩
  refine ⟨C, cut.le, eq, fun E e l => ?_⟩
  refine (((((cut.sup more).sub (k.inf n (Class.sup _ e c)) (inf_le_right.trans (sup_le_sup_right l _))).of_le inf_le_left (off 0)).move (B := A') b n
    (off 1)).mono ?_).sys b (by simp)
  have := V.rank_nonneg
  grw [move, rel, ← small, Fintype.card_fin]
  linarith

theorem traces_of_incl (r : k.Rich) (cut : Sys.IsCut k V j ε D R) (i : Sys.Incl k ε Y R) (i' : Sys.Incl k ε L D) (y : k Y.source) (x : k L.source)
    (o : R.Over k F) (v : k V.source) (c0 : 0 ≤ c) (l : 0 < Λ) (e0 : 0 < ε) (u0 : 0 ≤ u) (few : R.hull k Λ ≤ ε * Λ) (big : s * R.rank ≤ D.rank)
    (e1 : 24 * ε ≤ s) (e2 : 24 * ε ≤ η * s) (e3 : 2 * ε * (1 + 2 * (j * V.rank)) ≤ η) (h : R.hull k Λ - Y.hull k c + 4 * c * ε ≤ u * s / 2) :
    Traces k V j η u (s / 16) Y L := by
  obtain ⟨Q, N₁, A₁, N, A, q, q0, eq₁, rfl, l₁, d₁, g₁⟩ := i
  rw [Sys.rank_sys] at d₁ g₁ big
  obtain ⟨n, -, pos⟩ := Sys.over_sys.1 o
  have n₁ : k N₁ := Sys.source_mem_sys.1 (eq₁ ▸ Sys.source_mem_mul y (Sys.source_mem_sys.2 q))
  obtain ⟨out₁, in₁, lo₁, hi₁⟩ := excess_near l₁ d₁ g₁
  obtain ⟨K, min⟩ : ∃ K, IsMinimiser k Λ N A K := ⟨_, isMinimiser n l.le A⟩
  have rel : exc K A ≤ ε * exc N A := le_of_mul_le_mul_left (by rw [Sys.hull_sys, div_le_iff₀ pos] at few; linarith [min.mul_share_le]) l
  have top : D.rank ≤ exc N A := by simpa using cut.isSub.rank_le
  have z := V.rank_nonneg
  have η0 : 0 ≤ η := le_trans (by positivity) e3
  have tiny := mul_le_mul_of_nonneg_right e1 pos.le
  have some := mul_pos e0 pos
  obtain ⟨C, le, rfl, new⟩ := isCut_meet (ε := η) r v cut min.mem min.le n₁ in₁ rel (by
    grw [← show exc N A / 2 ≤ exc N₁ A₁ by linarith, ← e3]; linarith)
  rw [Sys.rank_sys] at top big
  obtain ⟨P, N₂, A₂, p, p0, eq₂, l₂, d₂, g₂⟩ := Sys.incl_sys_iff.1 i'
  grw [top] at d₂ g₂
  have n₂ : k N₂ := Sys.source_mem_sys.1 (eq₂ ▸ Sys.source_mem_mul x (Sys.source_mem_sys.2 p))
  obtain ⟨out₂, in₂, lo₂, -⟩ := excess_near l₂ d₂ g₂
  refine ⟨Q, P, sys (N₂ ⊓ (N₁ ⊔ K)) A₂, sys (N₁ ⊓ (N₂ ⊔ K)) A₁, ⟨q, q0⟩, ⟨p, p0⟩, ?_⟩
  simp only [← eq₁, ← eq₂, Sys.size_sys, Sys.rank_sys]
  refine ⟨⟨Sys.isSub_sys (k.inf n₂ (Class.sup _ n₁ min.mem)) inf_le_left _, ?_⟩, new _ n₂ l₂, fun half => ?_⟩
  · have cap := mul_le_mul_of_nonneg_right (Sys.hull_le y c0) some.le
    have y0 := Y.hull_nonneg (k := k) c0
    have many := (Maass.Cut.excess_mul_hull_eq_rawHull (A := A₁) n₁ c0).le
    grw [eq₁, Sys.hull_mul_const r y (Sys.over_const q q0) c0, ← lo₁, unnormalisedHull_le_add_inf n₁ c0 A₁ A, rawHull_le c0 min.mem, in₁, rel] at many
    have all := (Maass.Cut.excess_mul_hull_eq_rawHull (A := A) n l.le).trans min.eq
    grw [← excess_eq_rank_sub_rank_inf₂ N₂ (N₁ ⊔ K), ← show s * exc N A / 2 ≤ exc N₂ A₂ by linarith, l₂, le, sup_comm, exc_sup_eq_sub_of_le l₁]
    linarith [mul_le_mul_of_nonneg_right h pos.le, mul_nonneg l.le (exc_nonneg K A)]
  · have share : s * exc N A / 4 ≤ exc (N₂ ⊓ (N₁ ⊔ K)) A₂ := by linarith
    refine ⟨?_, covers_meet n₂ n₁ min.mem in₂ in₁ out₂ out₁ rel (by linarith) (by grw [← share]; linarith [mul_le_mul_of_nonneg_right e2 pos.le])⟩
    have : 0 < s := by linarith
    grw [show exc N₁ A₁ ≤ 2 * exc N A by linarith]
    linarith [excess_meet_le₂ in₂ out₁ rel]

end SteinbergRankThree.Descent.Walls.Cut
