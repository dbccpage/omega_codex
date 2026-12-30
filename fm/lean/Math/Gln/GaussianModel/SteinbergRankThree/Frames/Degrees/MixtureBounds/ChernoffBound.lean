import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.MixtureBounds.TwistedQuotients

noncomputable section

namespace SteinbergRankThree.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Hodge Hodge.Variety Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} (ξ : V.Cl) (θ x : ℝ) (R : Set Site) (N : Ω.Sub Unit) (F : ℝ → Ω.Sub Unit) (Z : Sys Ω)

structure Step (T : Set Site) (W K C X : Ω.Sub Unit) : Prop extends Twist V T W K C where
  eq : sys W K = Z
  countable : T.Countable
  disjoint : Disjoint R T
  good : Good V (N ⊓ W) K (N ⊓ C) X
  on : On (R ∪ T) X
  degree : surplus ξ θ (N ⊓ W) K X ≤ 0
  rank : x * rk C ≤ rk X
  share (p) {Y} : V.field Y → On Tᶜ Y → exc (Y ⊓ X) (F p) ≤ p * rk C * exc Y (F p)

structure Chain (j : ℕ) (T : Set Site) (W K C : Ω.Sub Unit) (U : ℕ → Ω.Sub Unit) : Prop extends Twist V T W K C where
  eq : sys W K = Z ^ j
  countable : T.Countable
  disjoint : Disjoint R T
  good (r) : Good V (N ⊓ W) K (N ⊓ C) (U r)
  on (r) : On (R ∪ T) (U r)
  antitone : Antitone U
  top : U 0 = N ⊓ C
  bot : U (j + 1) = ⊥
  degree : ∑ r ∈ range j, surplus ξ θ (N ⊓ W) K (U (r + 1)) ≤ 0
  rank : j * x * rk C ≤ ∑ r ∈ range j, rk (U (r + 1))
  tail {p t : ℝ} (s n : ℕ) : 0 ≤ p → p ≤ 1 → 0 ≤ t → t * (1 + t) ^ s * ∑ r ∈ range n, exc (U (s + r + 1)) (F p) ≤ (1 + t * p) ^ j * rk C

variable {ξ θ x R N F Z} {T T' : Set Site} {W K C X W' K' C' : Ω.Sub Unit} {U : ℕ → Ω.Sub Unit} {j : ℕ}

theorem Step.copy (s : Step ξ θ x R N F Z T W K C X) (n : On R N) (f : ∀ p, On R (F p)) {g : Equiv.Perm Site} (e : ∀ s ∈ R, g s = s) :
    Step ξ θ x R N F Z (g '' T) (perm g W) (perm g K) (perm g C) (perm g X) where
  toTwist := s.toTwist.copy g
  eq := (sys_perm ..).trans s.eq
  countable := s.countable.image g
  disjoint := Site.image_of_fix e ▸ (Set.disjoint_image_iff g.injective).2 s.disjoint
  good := by simpa [On.fixed n e] using s.good.copy g
  on := On.copy s.on e
  degree := by simpa [On.fixed n e] using (surplus_perm g).trans_le s.degree
  rank := by simpa using s.rank
  share p Y y o := by
    have := s.share p (V.field.perm_mem g⁻¹ y) (by rwa [← on_image_perm (g := g), perm_perm_inv, Set.image_compl_eq g.bijective])
    rw [← (perm g).excess_hom_eq, ← (perm g).excess_hom_eq _ (F p), Hom.map_inf, perm_perm_inv, On.fixed (f p) e] at this
    simpa using this

theorem telescope {a b : ℕ → ℝ} (y : ℕ → ℝ) (c : ℝ) (h : ∀ r, a r + y (r + 1) ≤ b r * c + y r) (n) :
    ∑ r ∈ range n, a r + y n ≤ (∑ r ∈ range n, b r) * c + y 0 := by
  induction n with
  | zero => simp
  | succ n i => rw [sum_range_succ, sum_range_succ]; linarith [h n]

theorem Twist.source (n : Twist V R N ⊥ N) (t : Twist V T W K C) (d : Disjoint R T) : Twist V (R ∪ T) (N ⊓ W) K (N ⊓ C) := by
  simpa using n.mul t d

theorem Chain.succ (c : Chain ξ θ x R N F Z j T W K C U) (s : Step ξ θ x R N F Z T' W' K' C' X) (d : Disjoint T T') (nef : Nef ξ)
    (n : Twist V R N ⊥ N) (f : ∀ p, On R (F p)) :
    Chain ξ θ x R N F Z (j + 1) (T ∪ T') (W ⊓ W') (K ⊔ K') (C ⊓ C') fun r => U r ⊓ C' ⊔ U (r - 1) ⊓ X := by
  have d₁ := Set.disjoint_union_left.2 ⟨s.disjoint, d⟩
  have d₂ := Set.disjoint_union_left.2 ⟨c.disjoint, d.symm⟩
  have d₃ := Set.disjoint_union_right.2 ⟨c.disjoint, s.disjoint⟩
  have m := n.source (c.mul s.toTwist d) d₃
  have a (r) := (n.source c.toTwist c.disjoint).good_mul s.toTwist d₁ nef θ (c.good r) (c.on r)
  have b := (n.source s.toTwist s.disjoint).good_mul c.toTwist d₂ nef θ s.good s.on
  simp only [inf_assoc] at a b
  rw [inf_comm W', inf_comm C', sup_comm K'] at b
  have l := s.good.le
  have top : U 0 ⊓ X = X ⊓ C := by rw [c.top]; order
  have meet (r) : U (r + 1) ⊓ C' ⊓ (U r ⊓ X) = U (r + 1) ⊓ X := by have := c.antitone (Nat.le_add_right r 1); order
  have y (r) : Good V (N ⊓ (W ⊓ W')) (K ⊔ K') (N ⊓ (C ⊓ C')) (U r ⊓ X) := by
    convert (m.sup_inf nef θ (a r).1 b.1).2.1 using 1
    have := (c.good r).le; order
  refine ⟨c.mul s.toTwist d, by rw [← c.sys_mul s.toTwist d, c.eq, s.eq, pow_succ], c.countable.union s.countable, d₃,
    fun r => (m.sup_inf nef θ (a r).1 (y _)).1, fun r => ?_, fun r r' l => by gcongr <;> exact c.antitone (by omega),
    by simp only [Nat.zero_sub, c.top]; order, by simp [c.bot, le_bot_iff.1 ((c.antitone (Nat.le_add_right _ 1)).trans_eq c.bot)], ?_, ?_,
    fun {p t} i k p0 p1 t0 => ?_⟩
  · have u (r) : On (R ∪ (T ∪ T')) (U r) := On.mono (c.on r) (by gcongr; simp)
    exact Class.sup _ (Class.inf _ (u _) (On.inr (On.inr s.on_C))) (Class.inf _ (u _) (On.mono s.on (by gcongr; simp)))
  · have := telescope (fun r => surplus ξ θ (N ⊓ (W ⊓ W')) (K ⊔ K') (U r ⊓ X)) (rk C') (fun r =>
      (meet r ▸ (m.sup_inf nef θ (a (r + 1)).1 (y r)).2.2).trans (add_le_add (a (r + 1)).2 le_rfl)) j
    simp only [sum_range_succ, Nat.add_sub_cancel, c.bot, bot_inf_eq, bot_sup_eq]
    rw [top] at this
    linarith [b.2, mul_nonpos_of_nonpos_of_nonneg c.degree (rk_nonneg C'), mul_nonpos_of_nonpos_of_nonneg s.degree (rk_nonneg C)]
  · have := telescope (a := fun r => -rk (U (r + 1) ⊓ C' ⊔ U r ⊓ X)) (b := fun r => rk (U (r + 1))) (fun r => -rk (U r ⊓ X)) (-rk C')
      (fun r => by linarith [meet r ▸ rk_sup_add_inf (U (r + 1) ⊓ C') (U r ⊓ X), s.rk_inf d₁ (c.on (r + 1))]) (j + 1)
    rw [top, c.rk_inf d₂ s.on, sum_neg_distrib, sum_range_succ (fun r => rk (U (r + 1))), c.bot, bot_inf_eq, rk_bot] at this
    simp only [Nat.add_sub_cancel, Nat.cast_succ, s.rk_inf d c.on_C]
    linarith [mul_le_mul_of_nonneg_right c.rank (rk_nonneg C'), mul_le_mul_of_nonneg_right s.rank (rk_nonneg C)]
  have h := telescope (a := fun r => exc (U (i + r + 1) ⊓ C' ⊔ U (i + r) ⊓ X) (F p)) (b := fun r => exc (U (i + r + 1)) (F p))
    (fun r => exc (U (i + r) ⊓ X) (F p)) (rk C') (fun r => by
      simpa only [meet, sup_idem, inf_idem, excess_inf_eq_mul_rk₂ (c.on _) (On.inl (f p)) (On.compl s.on_C d₁), ← add_assoc] using
        excess_submodular₄ (U (i + r + 1) ⊓ C') (F p) (U (i + r) ⊓ X) (F p)) k
  replace h := ((le_add_of_nonneg_right (exc_nonneg ..)).trans h).trans (add_le_add le_rfl (s.share p (c.good _).field (On.compl (c.on _) d₁.symm)))
  simp only [Nat.add_sub_cancel]
  grw [h, s.rk_inf d c.on_C, add_zero]
  suffices t * (1 + t) ^ i * (∑ r ∈ range k, exc (U (i + r + 1)) (F p) + p * exc (U i) (F p)) ≤ (1 + t * p) ^ (j + 1) * rk C by
    linarith [mul_le_mul_of_nonneg_right this (rk_nonneg C')]
  have h := c.tail i k p0 p1 t0
  have tp := mul_nonneg t0 p0
  obtain _ | i := i
  · have : exc (U 0) (F p) ≤ (1 + t * p) ^ j * rk C := (excess_le_rk₂ ..).trans <| (rk_mono (c.top.trans_le inf_le_right)).trans <|
      le_mul_of_one_le_left (rk_nonneg C) (one_le_pow₀ (by linarith))
    linear_combination h + mul_le_mul_of_nonneg_left this tp
  have h' := c.tail i (k + 1) p0 p1 t0
  rw [sum_range_succ', add_zero, sum_congr rfl fun r _ => by rw [show i + (r + 1) = i + 1 + r by omega]] at h'
  linear_combination mul_le_mul_of_nonneg_left h (sub_nonneg.2 p1) + p * (1 + t) * h'

theorem Step.exists_chain (s : Step ξ θ x R N F Z T W K C X) (nef : Nef ξ) (r : R.Countable) (n : Twist V R N ⊥ N) (f : ∀ p, On R (F p)) (j) :
    ∃ T W K C U, Chain ξ θ x R N F Z j T W K C U := by
  induction j with
  | zero =>
    refine ⟨∅, ⊤, ⊥, ⊤, fun r => if r = 0 then N else ⊥, twist_const (Class.top _) (fun h => by simpa using congrArg rk h) (Class.top _), rfl,
      Set.countable_empty, by simp, fun r => ?_, fun r => ?_, antitone_nat_of_succ_le (by simp), by simp, by simp, by simp, by simp, fun _ _ _ _ _ => ?_⟩
    · rw [inf_top_eq]; split; exacts [n.good_top, n.good_bot]
    · split; exacts [On.inl n.on_W, Class.bot _]
    · simp [exc]
  | succ j i =>
    obtain ⟨T', _, _, _, _, c⟩ := i
    obtain ⟨g, e, d⟩ := exists_copy r s.countable c.countable s.disjoint
    exact ⟨_, _, _, _, _, c.succ (s.copy n.on_W f e) d nef n f⟩

end SteinbergRankThree.Twisted
