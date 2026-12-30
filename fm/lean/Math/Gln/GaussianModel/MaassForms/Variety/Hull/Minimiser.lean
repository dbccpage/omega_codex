import Gln.GaussianModel.MaassForms.Variety.Hull.SourceKernel
import Gln.GaussianModel.MaassForms.RichFields.SupermodularMaximisers

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Hulls
noncomputable section

variable {Ω : Lin} [Sited Ω] {ι : Type} [Finite ι] {k : SubField Ω} {N A N' A' K K' X : Ω.Sub ι} {Λ Λ' t : ℝ} {S : Set Site}

structure IsMinimiser (k : SubField Ω) (Λ : ℝ) (N A K : Ω.Sub ι) : Prop where
  nonneg : 0 ≤ Λ
  source : k N
  mem : k K
  le : K ≤ N
  eq : rawHull k Λ N A = exc N K + Λ * exc K A

theorem isMinimiser_of_le (n : k N) (l : 0 ≤ Λ) (m : k K) (i : K ≤ N) (h : exc N K + Λ * exc K A ≤ rawHull k Λ N A) : IsMinimiser k Λ N A K :=
  ⟨l, n, m, i, (rawHull_le l m).antisymm h⟩

theorem isMinimiser_self (n : k N) (l : 0 ≤ Λ) (h : Λ * exc N A ≤ rawHull k Λ N A) : IsMinimiser k Λ N A N :=
  isMinimiser_of_le n l n le_rfl (by simpa)

namespace IsMinimiser
variable (h : IsMinimiser k Λ N A K)
include h

theorem cost_minimiser_excess_add_le (x : k X) : exc N K + Λ * exc K A ≤ exc N X + Λ * exc X A := h.eq ▸ rawHull_le h.nonneg x

protected theorem perm (g) : IsMinimiser k Λ (perm g N) (perm g A) (perm g K) :=
  ⟨h.nonneg, by simp [h.source], by simp [h.mem], by simp [h.le], by simp [h.eq]⟩

theorem tangent (l : 0 ≤ Λ') : rawHull k Λ' N A ≤ rawHull k Λ N A + (Λ' - Λ) * exc K A := (rawHull_le l h.mem).trans (by rw [h.eq]; linarith)

theorem corank_le_unnormalisedHull : exc N K ≤ rawHull k Λ N A := h.eq ▸ le_add_of_nonneg_right (mul_nonneg h.nonneg (exc_nonneg ..))

theorem mul_share_le : Λ * exc K A ≤ rawHull k Λ N A := by simp [h.eq]

theorem exc_le_mul_exc_sup (x : k X) (l : X ≤ N) : exc X K ≤ Λ * exc X (A ⊔ K) := by
  have := h.cost_minimiser_excess_add_le (k.sup x h.mem)
  rw [excess_sup_eq_add₅ X A K, sup_comm X K, exc_sup_eq_sub_of_le l] at this
  linarith

theorem mul_exc_sup_le_exc (x : k X) : Λ * exc K (A ⊔ X) ≤ exc K X := by
  have := h.cost_minimiser_excess_add_le (k.inf h.mem x)
  rw [excess_inf_eq_add₂, inf_eq_right.2 h.le] at this
  have e : exc K (A ⊔ X) ≤ exc K (A ⊔ K ⊓ X) := excess_mono₃ le_rfl (sup_le_sup_left inf_le_right _)
  rw [exc_sup_eq_sub_of_le (inf_le_left : K ⊓ X ≤ K)] at e
  nlinarith [h.nonneg]

theorem corank_le : exc N K ≤ Λ * (exc N A - exc K A) := exc_sup_eq_sub_of_le h.le A ▸ h.exc_le_mul_exc_sup h.source le_rfl

theorem unnormalisedHull_quot (x : k X) (l : X ≤ N) (p : Λ ≤ Λ') : rawHull k Λ' X (A ⊔ K) = exc X K := by
  have z := h.nonneg.trans p
  refine ((rawHull_le z h.mem).trans (by simp [excess_eq_zero₂.2 (le_sup_right : K ≤ A ⊔ K)])).antisymm (le_unnormalisedHull_of_le x z fun Y y i => ?_)
  nlinarith [h.exc_le_mul_exc_sup y (i.trans l), excess_triangle₄ X Y K, exc_nonneg Y (A ⊔ K)]

theorem excess_le_rawHull (x : k X) (l : X ≤ N) : exc X K ≤ rawHull k Λ X A :=
  h.unnormalisedHull_quot x l le_rfl ▸ unnormalisedHull_mono h.nonneg le_rfl le_rfl le_sup_left

theorem unnormalisedHull_self (z : 0 ≤ Λ') (p : Λ' ≤ Λ) (a : A ≤ A') : rawHull k Λ' K A' = Λ' * exc K A' := by
  have : Λ * exc K A ≤ rawHull k Λ K A := by linarith [rawHull_le_add_excess (k := k) h.nonneg N K A, h.eq]
  exact (unnormalisedHull_le_mul h.mem z).antisymm (by linarith [price_rawHull_le_add_sub_mul_excess (A := A) h.mem z p, mul_exc_sub_unnormalisedHull_anti h.mem z a])

theorem restrict (x : k X) (lo : K ≤ X) (hi : X ≤ N) : IsMinimiser k Λ X A K := isMinimiser_of_le x h.nonneg h.mem lo <| by
  linarith [rawHull_le_add_excess (k := k) h.nonneg N X A, h.eq, excess_of_ge₂ lo, excess_of_ge₂ hi, excess_of_ge₂ h.le]

theorem split (z : 0 ≤ Λ') : rawHull k Λ' N A = rawHull k Λ' K A + rawHull k Λ' N (A ⊔ K) := by
  refine le_antisymm ?_ (unnormalisedHull_add_quot h.mem z h.le A)
  obtain p | p := le_total Λ Λ'
  · rw [h.unnormalisedHull_quot h.source le_rfl p]; exact rawHull_le_add_excess z ..
  · rw [h.unnormalisedHull_self z p le_rfl, add_comm]; exact unnormalisedHull_le_quot_add z ..

theorem le_of_lt (h' : IsMinimiser k Λ' X A' K') (p : Λ < Λ') (l : X ≤ N) (a : A' ≤ A) : K' ≤ K := by
  have u := h.exc_le_mul_exc_sup h'.mem (h'.le.trans l)
  have v := (mul_le_mul_of_nonneg_left (excess_mono₃ (le_refl K') (sup_le_sup_right a K)) h'.nonneg).trans (h'.mul_exc_sup_le_exc h.mem)
  have : exc K' (A ⊔ K) = 0 := le_antisymm (by nlinarith) (exc_nonneg ..)
  exact excess_eq_zero₂.1 (le_antisymm (by simpa [this] using u) (exc_nonneg ..))

theorem sup (h' : IsMinimiser k Λ' X A' K') (p : Λ ≤ Λ') (l : X ≤ N) (a : A' ≤ A) : IsMinimiser k Λ N A (K' ⊔ K) := by
  refine isMinimiser_of_le h.source h.nonneg (k.sup h'.mem h.mem) (sup_le (h'.le.trans l) h.le) ?_
  rw [h.eq, excess_sup_eq_add₅ K' A K, sup_comm K' K, exc_sup_eq_sub_of_le (h'.le.trans l)]
  linarith [(mul_le_mul p (excess_mono₃ (le_refl K') (sup_le_sup_right a K)) (exc_nonneg ..) h'.nonneg).trans (h'.mul_exc_sup_le_exc h.mem)]

theorem layer (h' : IsMinimiser k Λ' N A K') (z : 0 ≤ t) :
    rawHull k t K (A ⊔ K') ∈ Set.Icc (min Λ t * exc K (A ⊔ K')) (min Λ' t * exc K (A ⊔ K')) := by
  constructor
  · rw [← h.unnormalisedHull_self (le_min h.nonneg z) (min_le_left ..) le_sup_left]
    exact unnormalisedHull_mono (le_min h.nonneg z) (min_le_right ..) le_rfl le_rfl
  obtain p | p := le_total Λ' t
  · rw [h'.unnormalisedHull_quot h.mem h.le p, min_eq_left p]; exact h'.exc_le_mul_exc_sup h.mem h.le
  · rw [min_eq_right p]; exact unnormalisedHull_le_mul h.mem z

end IsMinimiser

theorem Hulls.supermodular {f : Ω.Sub ι → ℝ} (c : Continuous f) (s : ∀ X Y, f (X ⊔ Y) + f (X ⊓ Y) ≤ f X + f Y) (z : ∀ X, 0 ≤ f X) :
    Supermodular (fun K => k K ∧ K ≤ N) fun K => -f K where
  nonempty := ⟨⊥, k.bot, bot_le⟩
  sup x y := ⟨k.sup x.1 y.1, sup_le x.2 y.2⟩
  inf x y := ⟨k.inf x.1 y.1, inf_le_left.trans x.2⟩
  add_le {X Y} _ _ := by linarith [s X Y]
  closed _ := ((k.closed ι).inter (isClosed_le continuous_id continuous_const)).inter (isClosed_le continuous_const c.neg)
  bounded := ⟨0, fun X _ => by simp [z X]⟩

theorem Hulls.cost_supermodular_neg_exc_add_mul_exc (l : 0 ≤ Λ) : Supermodular (fun K => k K ∧ K ≤ N) fun K => -(exc N K + Λ * exc K A) := by
  refine supermodular (by fun_prop) (fun X Y => ?_) fun _ => add_nonneg (exc_nonneg ..) (mul_nonneg l (exc_nonneg ..))
  have a := excess_submodular₄ N X N Y
  have b := excess_submodular₄ X A Y A
  simp only [sup_idem, inf_idem] at a b
  nlinarith

variable [Complete Ω]

@[irreducible] def minimiser (k : SubField Ω) (Λ : ℝ) (N A : Ω.Sub ι) : Ω.Sub ι := greatestMax (fun K => k K ∧ K ≤ N) fun K => -(exc N K + Λ * exc K A)

theorem isMinimiser (n : k N) (l : 0 ≤ Λ) (A : Ω.Sub ι) : IsMinimiser k Λ N A (minimiser k Λ N A) := by
  have g := (cost_supermodular_neg_exc_add_mul_exc (k := k) (N := N) (A := A) l).greatest
  unfold minimiser
  exact isMinimiser_of_le n l g.mem.1 g.mem.2 (le_unnormalisedHull_of_le n l fun K m i => neg_le_neg_iff.1 (g.le ⟨m, i⟩))

theorem IsMinimiser.le_minimiser (h : IsMinimiser k Λ N A K) : K ≤ minimiser k Λ N A := by
  unfold minimiser
  exact IsMaximiser.le_greatestMax ⟨⟨h.mem, h.le⟩, fun Y y => neg_le_neg (h.cost_minimiser_excess_add_le y.1)⟩

theorem minimiser_mono (x : k X) (n : k N) (z : 0 ≤ Λ) (p : Λ ≤ Λ') (l : X ≤ N) (a : A' ≤ A) : minimiser k Λ' X A' ≤ minimiser k Λ N A :=
  le_sup_left.trans ((isMinimiser n z A).sup (isMinimiser x (z.trans p) A') p l a).le_minimiser

theorem minimiser_eq_self (n : k N) (l : 0 ≤ Λ) (h : Λ * exc N A ≤ rawHull k Λ N A) : minimiser k Λ N A = N :=
  (isMinimiser n l A).le.antisymm (isMinimiser_self n l h).le_minimiser

theorem minimiser_of_le_one (n : k N) (l : 0 ≤ Λ) (o : Λ ≤ 1) : minimiser k Λ N A = N := minimiser_eq_self n l (unnormalisedHull_of_le_one n l o).ge

theorem le_minimiser_of_le (x : k X) (n : k N) (z : 0 ≤ Λ) (l : X ≤ N) (a : X ≤ A) : X ≤ minimiser k Λ N A :=
  (minimiser_eq_self x z (by simp [excess_eq_zero₂.2 a, unnormalisedHull_nonneg z])).ge.trans (minimiser_mono x n z le_rfl l (le_refl A))

theorem on_minimiser (l : 0 ≤ Λ) (n : On S N) (a : On S A) : On S (minimiser k Λ N A) := by
  obtain ⟨T, s, c, o⟩ := On.exists_countable_family (S := S) (X := ![N, A]) (by simp [n, a])
  unfold minimiser
  refine On.mono ((cost_supermodular_neg_exc_add_mul_exc l).on_greatestMax c fun g f X x => ?_) s
  have p : perm g N = N := On.fixed (o 0) f
  have q : perm g A = A := On.fixed (o 1) f
  refine ⟨⟨k.perm_mem g x.1, by rw [← p]; simp [x.2]⟩, ?_⟩
  conv_rhs => rw [← p, ← q]
  simp

theorem indep_minimiser {κ : Type} [Finite κ] {Y : Ω.Sub κ} (l : 0 ≤ Λ) (n : Indep N Y) (a : Indep A Y) : Indep (minimiser k Λ N A) Y := by
  obtain ⟨S, n, y⟩ := n
  obtain ⟨T, a, y'⟩ := a
  exact ⟨S ∪ T, on_minimiser l (On.inl n) (On.inr a), Set.compl_union .. ▸ On.inter y y'⟩

theorem unnormalisedHull_sub_le_of_le (x : k X) (n : k N) (z : 0 ≤ Λ) (p : Λ ≤ Λ') (l : X ≤ N) (A : Ω.Sub ι) :
    rawHull k Λ' X A - rawHull k Λ X A ≤ rawHull k Λ' N A - rawHull k Λ N A := by
  obtain ⟨K, h⟩ : ∃ K, IsMinimiser k Λ X A K := ⟨_, isMinimiser x z A⟩
  obtain ⟨K', h'⟩ : ∃ K, IsMinimiser k Λ' N A K := ⟨_, isMinimiser n (z.trans p) A⟩
  have a := excess_submodular₄ X K N K'
  have b := excess_submodular₄ K A K' A
  simp only [sup_idem, inf_idem, sup_eq_right.2 l, inf_eq_left.2 l] at a b
  rw [h.eq, h'.eq]
  nlinarith [rawHull_le (N := N) (A := A) z (k.sup h.mem h'.mem), rawHull_le (N := X) (A := A) (z.trans p) (k.inf h.mem h'.mem),
    excess_mono₃ (inf_le_right : K ⊓ K' ≤ K') (le_refl A)]

theorem unnormalisedHull_le_layers {K : ℕ → Ω.Sub ι} {δ : ℝ} (h : ∀ i : ℕ, IsMinimiser k (i * δ) N A (K i)) (m : ℕ) : rawHull k (m * δ) N A ≤
    ∑ i ∈ Finset.range m, i * δ * (exc (K i) A - exc (K (i + 1)) A) + m * δ * exc (K m) A + δ * (exc (K 0) A - exc (K m) A) := by
  induction m with
  | zero => simp [unnormalisedHull_zero (h 0).source]
  | succ m e =>
    have := (h m).tangent (h (m + 1)).nonneg
    rw [Finset.sum_range_succ]; push_cast at this ⊢; linarith

end
end Maass
