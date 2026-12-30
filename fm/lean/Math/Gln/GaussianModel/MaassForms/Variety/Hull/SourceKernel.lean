import Gln.GaussianModel.MaassForms.Variety.Systems

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Finset

namespace Hulls
variable {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] {a b c : α}

theorem excess_submodular₄ (a b c d : α) : exc (a ⊔ c) (b ⊔ d) + exc (a ⊓ c) (b ⊓ d) ≤ exc a b + exc c d := by
  have : rk (a ⊓ c ⊔ b ⊓ d) ≤ rk ((a ⊔ b) ⊓ (c ⊔ d)) := rk_mono (sup_le (inf_le_inf le_sup_left le_sup_left) (inf_le_inf le_sup_right le_sup_right))
  simp only [exc, sup_sup_sup_comm a c b d]
  linarith [rk_sup_add_inf (a ⊔ b) (c ⊔ d), rk_sup_add_inf b d]

theorem excess_sup_eq_add₅ (a b c : α) : exc (a ⊔ c) b = exc c b + exc a (b ⊔ c) := by
  simp only [exc, sup_assoc, sup_comm c b]; ring

theorem exc_sup_eq_sub_of_le (l : c ≤ a) (b : α) : exc a (b ⊔ c) = exc a b - exc c b := by
  have := excess_sup_eq_add₅ a b c; rw [sup_eq_left.2 l] at this; linarith

theorem excess_inf_eq_add₂ (a b c : α) : exc a (b ⊓ c) = exc a b + exc (a ⊓ b) c := by simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc]; ring

@[simp] theorem excess_self_inf₃ (a b : α) : exc a (a ⊓ b) = exc a b := by simp [excess_eq_rank_sub_rank_inf₂]
@[simp] theorem excess_inf_self₂ (a b : α) : exc a (b ⊓ a) = exc a b := by simp [inf_comm b]

theorem excess_inf_right_of_le₂ (l : a ≤ c) (b : α) : exc a (c ⊓ b) = exc a b := by rw [excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_eq_left.2 l, excess_eq_rank_sub_rank_inf₂]

end Hulls
open Hulls

variable {Ω : Lin} [Sited Ω] {ι : Type} [Finite ι] {k k' : SubField Ω} {N A N' A' K X : Ω.Sub ι} {Λ Λ' c t : ℝ}

theorem rawHull_le (l : 0 ≤ Λ) (h : k K) : rawHull k Λ N A ≤ exc N K + Λ * exc K A :=
  ciInf_le (f := fun K : {K : Ω.Sub ι // k K} => exc N K.1 + Λ * exc K.1 A)
    ⟨0, Set.forall_mem_range.2 fun _ => add_nonneg (exc_nonneg ..) (mul_nonneg l (exc_nonneg ..))⟩ ⟨K, h⟩

theorem le_rawHull (h : ∀ K, k K → c ≤ exc N K + Λ * exc K A) : c ≤ rawHull k Λ N A :=
  have : Nonempty {K : Ω.Sub ι // k K} := ⟨⊥, k.bot⟩
  le_ciInf fun K => h K.1 K.2

theorem le_unnormalisedHull_of_le (n : k N) (l : 0 ≤ Λ) (h : ∀ K, k K → K ≤ N → c ≤ exc N K + Λ * exc K A) : c ≤ rawHull k Λ N A :=
  le_rawHull fun K m => (h (N ⊓ K) (k.inf n m) inf_le_left).trans (by rw [excess_self_inf₃]; gcongr; exact inf_le_right)

theorem unnormalisedHull_nonneg (l : 0 ≤ Λ) : 0 ≤ rawHull k Λ N A := le_rawHull fun _ _ => add_nonneg (exc_nonneg ..) (mul_nonneg l (exc_nonneg ..))

theorem unnormalisedHull_le_rk (l : 0 ≤ Λ) : rawHull k Λ N A ≤ rk N := (rawHull_le l k.bot).trans (by simp [exc])

theorem unnormalisedHull_le_mul (n : k N) (l : 0 ≤ Λ) : rawHull k Λ N A ≤ Λ * exc N A := (rawHull_le l n).trans (by simp)

theorem min_mul_le_unnormalisedHull (l : 0 ≤ Λ) : min 1 Λ * exc N A ≤ rawHull k Λ N A := le_rawHull fun K _ => by
  grw [excess_triangle₄ N K A, mul_add]
  exact add_le_add (mul_le_of_le_one_left (exc_nonneg ..) (min_le_left ..)) (mul_le_mul_of_nonneg_right (min_le_right ..) (exc_nonneg ..))

theorem unnormalisedHull_of_le_one (n : k N) (l : 0 ≤ Λ) (o : Λ ≤ 1) : rawHull k Λ N A = Λ * exc N A :=
  (unnormalisedHull_le_mul n l).antisymm (by simpa [o] using min_mul_le_unnormalisedHull (k := k) (N := N) (A := A) l)

theorem unnormalisedHull_zero (n : k N) : rawHull k 0 N A = 0 := by simp [unnormalisedHull_of_le_one n]

theorem unnormalisedHull_eq_zero (n : k N) (l : 0 ≤ Λ) (h : N ≤ A) : rawHull k Λ N A = 0 :=
  ((unnormalisedHull_le_mul n l).trans (by simp [excess_eq_zero₂.2 h])).antisymm (unnormalisedHull_nonneg l)

theorem unnormalisedHull_const (n : k N) (a : k A) (l : 0 ≤ Λ) : rawHull k Λ N A = min 1 Λ * exc N A := by
  obtain o | o := le_total Λ 1
  · simp [unnormalisedHull_of_le_one n l o, o]
  · exact ((rawHull_le l a).trans (by simp [o])).antisymm (min_mul_le_unnormalisedHull l)

@[gcongr] theorem unnormalisedHull_mono (l : 0 ≤ Λ) (p : Λ ≤ Λ') (n : N ≤ N') (a : A' ≤ A) : rawHull k Λ N A ≤ rawHull k Λ' N' A' :=
  le_rawHull fun _ h => (rawHull_le l h).trans (add_le_add (excess_mono₃ n le_rfl) (mul_le_mul p (excess_mono₃ le_rfl a) (exc_nonneg ..) (l.trans p)))

theorem unnormalisedHull_anti_const (l : 0 ≤ Λ) (h : k ≤ k') : rawHull k' Λ N A ≤ rawHull k Λ N A := le_rawHull fun _ m => rawHull_le l (h m)

theorem sum_mul_unnormalisedHull_le {α : Type*} {s : Finset α} {p L : α → ℝ} (p0 : ∀ a ∈ s, 0 ≤ p a) (l : ∀ a ∈ s, 0 ≤ L a) (p1 : ∑ a ∈ s, p a ≤ 1)
    (h : ∑ a ∈ s, p a * L a ≤ Λ) : ∑ a ∈ s, p a * rawHull k (L a) N A ≤ rawHull k Λ N A := le_rawHull fun K m => by
  refine (sum_le_sum fun a i => mul_le_mul_of_nonneg_left (rawHull_le (l a i) m) (p0 a i)).trans ?_
  simp only [mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul]
  exact add_le_add (mul_le_of_le_one_left (exc_nonneg ..) p1) (mul_le_mul_of_nonneg_right h (exc_nonneg ..))

theorem concaveOn_unnormalisedHull (k : SubField Ω) (N A : Ω.Sub ι) : ConcaveOn ℝ (Set.Ici 0) (rawHull k · N A) :=
  ⟨convex_Ici 0, fun x p y q a b r s e => by
    simpa using sum_mul_unnormalisedHull_le (k := k) (N := N) (A := A) (s := univ) (p := ![a, b]) (L := ![x, y]) (by simp [r, s]) (by simpa using ⟨p, q⟩) (by simp [e]) le_rfl⟩

theorem mul_unnormalisedHull_le (l : 0 ≤ Λ) (t0 : 0 ≤ t) (t1 : t ≤ 1) : t * rawHull k Λ N A ≤ rawHull k (t * Λ) N A := by
  simpa using sum_mul_unnormalisedHull_le (k := k) (N := N) (A := A) (s := {()}) (fun _ _ => t0) (fun _ _ => l) (by simpa) le_rfl

theorem unnormalisedHull_mul_le (l : 0 ≤ Λ) (t1 : 1 ≤ t) : rawHull k (t * Λ) N A ≤ t * rawHull k Λ N A := by
  have p : 0 < t := by linarith
  rw [← inv_mul_le_iff₀ p]
  exact (mul_unnormalisedHull_le (by positivity) (by positivity) (inv_le_one_of_one_le₀ t1)).trans (by rw [inv_mul_cancel_left₀ p.ne'])

theorem price_rawHull_le_add_sub_mul_excess (n : k N) (l : 0 ≤ Λ) (h : Λ ≤ Λ') : rawHull k Λ' N A ≤ rawHull k Λ N A + (Λ' - Λ) * exc N A :=
  sub_le_iff_le_add.1 <| le_unnormalisedHull_of_le n l fun K m i => by
    nlinarith [rawHull_le (N := N) (A := A) (l.trans h) m, excess_mono₃ i (le_refl A)]

theorem rawHull_le_add_excess (l : 0 ≤ Λ) (N X A : Ω.Sub ι) : rawHull k Λ N A ≤ rawHull k Λ X A + exc N X :=
  sub_le_iff_le_add.1 <| le_rawHull fun K m => by linarith [rawHull_le (N := N) (A := A) l m, excess_triangle₄ N X K]

theorem unnormalisedHull_le_add_kernel (l : 0 ≤ Λ) (N A A' : Ω.Sub ι) : rawHull k Λ N A ≤ rawHull k Λ N A' + Λ * exc A' A :=
  sub_le_iff_le_add.1 <| le_rawHull fun K m => by nlinarith [rawHull_le (N := N) (A := A) l m, excess_triangle₄ K A' A]

theorem unnormalisedHull_inf_kernel (n : k N) (l : 0 ≤ Λ) : rawHull k Λ N (N ⊓ A) = rawHull k Λ N A :=
  (le_unnormalisedHull_of_le n l fun K m i => (rawHull_le l m).trans (by rw [excess_inf_right_of_le₂ i])).antisymm (unnormalisedHull_mono l le_rfl le_rfl inf_le_right)

theorem unnormalisedHull_congr (n : k N) (l : 0 ≤ Λ) (e : N ⊓ A = N ⊓ A') : rawHull k Λ N A = rawHull k Λ N A' := by
  rw [← unnormalisedHull_inf_kernel n l, e, unnormalisedHull_inf_kernel n l]

theorem unnormalisedHull_le_add_inf (n : k N) (l : 0 ≤ Λ) (A A' : Ω.Sub ι) : rawHull k Λ N A ≤ rawHull k Λ N A' + Λ * exc (N ⊓ A') A :=
  unnormalisedHull_inf_kernel (A := A') n l ▸ unnormalisedHull_le_add_kernel l ..

theorem abs_unnormalisedHull_sub_le (l : 0 ≤ Λ) (N A A' : Ω.Sub ι) : |rawHull k Λ N A - rawHull k Λ N A'| ≤ Λ * dist A A' := by
  rw [abs_sub_le_iff, dist_eq_excess_add_excess]
  constructor <;> nlinarith [unnormalisedHull_le_add_kernel (k := k) l N A A', unnormalisedHull_le_add_kernel (k := k) l N A' A, exc_nonneg A A', exc_nonneg A' A]

theorem abs_unnormalisedHull_sub_le_inf (n : k N) (l : 0 ≤ Λ) (A A' : Ω.Sub ι) : |rawHull k Λ N A - rawHull k Λ N A'| ≤ Λ * dist (N ⊓ A) (N ⊓ A') := by
  simpa only [unnormalisedHull_inf_kernel n l] using abs_unnormalisedHull_sub_le (k := k) l N (N ⊓ A) (N ⊓ A')

theorem unnormalisedHull_le_quot_add (l : 0 ≤ Λ) (N A X : Ω.Sub ι) : rawHull k Λ N A ≤ rawHull k Λ N (A ⊔ X) + Λ * exc X A :=
  (unnormalisedHull_le_add_kernel l N A (A ⊔ X)).trans (by simp [exc, sup_comm])

theorem mul_exc_sub_unnormalisedHull_anti (n : k N) (l : 0 ≤ Λ) (h : A ≤ A') : Λ * exc N A' - rawHull k Λ N A' ≤ Λ * exc N A - rawHull k Λ N A := by
  have := excess_inf_eq_add₂ N A' A
  rw [inf_eq_right.2 h] at this
  rw [this]; linarith [unnormalisedHull_le_add_inf n l A A']

theorem unnormalisedHull_submodular (l : 0 ≤ Λ) (N A N' A' : Ω.Sub ι) :
    rawHull k Λ (N ⊔ N') (A ⊔ A') + rawHull k Λ (N ⊓ N') (A ⊓ A') ≤ rawHull k Λ N A + rawHull k Λ N' A' :=
  sub_le_iff_le_add.1 <| le_rawHull fun K m => sub_le_comm.1 <| le_rawHull fun K' m' => by
    grw [rawHull_le l (k.sup m m'), rawHull_le (N := N ⊓ N') l (k.inf m m')]
    nlinarith [excess_submodular₄ N K N' K', excess_submodular₄ K A K' A']

theorem unnormalisedHull_sup_le (l : 0 ≤ Λ) (N N' A : Ω.Sub ι) : rawHull k Λ (N ⊔ N') A ≤ rawHull k Λ N A + rawHull k Λ N' A := by
  simpa using (le_add_of_nonneg_right (unnormalisedHull_nonneg l)).trans (unnormalisedHull_submodular (k := k) l N A N' A)

theorem unnormalisedHull_inf_add_quot (x : k X) (l : 0 ≤ Λ) (N A : Ω.Sub ι) : rawHull k Λ (N ⊓ X) A + rawHull k Λ N (A ⊔ X) ≤ rawHull k Λ N A := by
  have := unnormalisedHull_submodular (k := k) l N A X X
  rw [unnormalisedHull_eq_zero x l le_rfl, add_zero, add_comm] at this
  exact le_trans (add_le_add (unnormalisedHull_mono l le_rfl le_rfl inf_le_left) (unnormalisedHull_mono l le_rfl le_sup_left le_rfl)) this

theorem unnormalisedHull_add_quot (x : k X) (l : 0 ≤ Λ) (h : X ≤ N) (A : Ω.Sub ι) : rawHull k Λ X A + rawHull k Λ N (A ⊔ X) ≤ rawHull k Λ N A := by
  simpa only [inf_eq_right.2 h] using unnormalisedHull_inf_add_quot x l N A

theorem unnormalisedHull_sup_of_le (x : k X) (l : 0 ≤ Λ) (h : X ≤ A) : rawHull k Λ (N ⊔ X) A = rawHull k Λ N A :=
  ((unnormalisedHull_sup_le l ..).trans (by simp [unnormalisedHull_eq_zero x l h])).antisymm (unnormalisedHull_mono l le_rfl le_sup_left le_rfl)

theorem sum_excess_chain_eq_sub {K : ℕ → Ω.Sub ι} {m : ℕ} (h : ∀ i < m, K (i + 1) ≤ K i) (A : Ω.Sub ι) :
    ∑ i ∈ range m, exc (K i) (A ⊔ K (i + 1)) = exc (K 0) A - exc (K m) A := by
  rw [← sum_range_sub' fun i => exc (K i) A]
  exact sum_congr rfl fun i p => exc_sup_eq_sub_of_le (h i (mem_range.1 p)) A

theorem sum_unnormalisedHull_pieces {K : ℕ → Ω.Sub ι} {m : ℕ} (c : ∀ i < m, k (K (i + 1))) (l : 0 ≤ Λ) (h : ∀ i < m, K (i + 1) ≤ K i) (A : Ω.Sub ι) :
    ∑ i ∈ range m, rawHull k Λ (K i) (A ⊔ K (i + 1)) ≤ rawHull k Λ (K 0) A - rawHull k Λ (K m) A := by
  rw [← sum_range_sub' fun i => rawHull k Λ (K i) A]
  exact sum_le_sum fun i p => le_sub_iff_add_le'.2 (unnormalisedHull_add_quot (c i (mem_range.1 p)) l (h i (mem_range.1 p)) A)

end Maass
