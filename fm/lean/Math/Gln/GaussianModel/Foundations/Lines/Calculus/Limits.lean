import Gln.GaussianModel.Foundations.Lines.Calculus.FiniteRank

namespace GaussianFoundations.Lines
open Filter Topology ENNReal NNReal
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {ι : Sort*} {α : Type*} {R S T U : Set Λ} {i j : Λ}
  {X Y Z X' Y' V W C K C' K' : L}
include Λ

theorem inf_iSup_directed (X : L) {Y : ι → L} (d : Directed (· ≤ ·) Y) : X ⊓ ⨆ n, Y n = ⨆ n, X ⊓ Y n :=
  (Legs.inf_sSup X d.directedOn_range).trans iSup_range
theorem le_of_inf_le {B : ι → L} (d : Directed (· ≤ ·) B) (e : X ≤ ⨆ n, B n) (h : ∀ n, X ⊓ B n ≤ Y) : X ≤ Y :=
  (le_inf le_rfl e).trans ((inf_iSup_directed X d).trans_le (iSup_le h))

theorem inf_iSup_finset (X : L) (Y : α → L) : X ⊓ ⨆ n, Y n = ⨆ s : Finset α, X ⊓ s.sup Y := by
  rw [← inf_iSup_directed X (Monotone.directed_le fun _ _ => Finset.sup_mono), iSup_eq_iSup_finset]
  simp only [Finset.sup_eq_iSup]

theorem inf_indep₂ (d : Disjoint C K) (a : X ≤ C) (b : Y ≤ C) (a' : X' ≤ K) (b' : Y' ≤ K) :
    (X ⊔ X') ⊓ (Y ⊔ Y') = X ⊓ Y ⊔ X' ⊓ Y' := by
  refine le_antisymm (le_of_mem fun z m => ?_) (by order)
  simp only [mem_inf, mem_sup_iff_sub] at m ⊢
  obtain ⟨⟨x, p, q⟩, y, r, s⟩ := m
  obtain rfl := sub_eq_zero.1 (eq_zero_of_mem d (sub_mem (mem_of_le a p) (mem_of_le b r))
    (by simpa using sub_mem (mem_of_le b' s) (mem_of_le a' q)))
  exact ⟨x, ⟨p, r⟩, q, s⟩

theorem inf_indep {B X Y : α → L} (h : iSupIndep B) (l : ∀ n, X n ≤ B n) (m : ∀ n, Y n ≤ B n) :
    (⨆ n, X n) ⊓ ⨆ n, Y n = ⨆ n, X n ⊓ Y n := by
  classical
  have k (s : Finset α) : s.sup X ⊓ s.sup Y ≤ ⨆ n, X n ⊓ Y n := by
    induction s using Finset.induction with
    | empty => simp
    | insert a s n ih =>
      rw [Finset.sup_insert, Finset.sup_insert, inf_indep₂ (s.sup_eq_iSup B ▸ h.disjoint_biSup (y := s) n) (l a) (m a)
        (Finset.sup_mono_fun fun n _ => l n) (Finset.sup_mono_fun fun n _ => m n)]
      exact sup_le (le_iSup_of_le a le_rfl) ih
  refine le_antisymm ?_ (iSup_le fun n => inf_le_inf (le_iSup X n) (le_iSup Y n))
  rw [inf_iSup_finset]; refine iSup_le fun s => ?_
  rw [inf_comm, inf_iSup_finset]
  exact iSup_le fun t => le_trans (by simp only [Finset.sup_union]; order) (k (s ∪ t))

theorem staircase {X V : ℕ → L} (hX : Monotone X) (hV : Antitone V) (n : ℕ) :
    ⨆ k ≤ n, X k ⊓ V k = X n ⊓ V 0 ⊓ ⨅ k < n, X k ⊔ V (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.iSup_le_succ, ih, Nat.iInf_lt_succ, inf_assoc]
    have a : V (n + 1) ≤ V 0 ⊓ ⨅ k < n, X k ⊔ V (k + 1) :=
      le_inf (hV (by omega)) (le_iInf₂ fun k _ => le_sup_of_le_right (hV (by omega)))
    rw [inf_comm (X n), inf_sup_assoc_of_le _ (inf_le_right.trans a), inf_comm (X (n + 1)) (V (n + 1)),
      ← sup_inf_assoc_of_le _ (hX n.le_succ)]
    simp only [Nat.succ_eq_add_one]; ac_rfl

variable (S)

theorem directedOn_finRank (X : L) : DirectedOn (· ≤ ·) {F | FinRank S F ∧ F ≤ X} :=
  fun F a G b => ⟨F ⊔ G, ⟨a.1.sup b.1, sup_le a.2 b.2⟩, le_sup_left, le_sup_right⟩

private theorem le_of_top (e : ⊤ ≤ sSup {F : L | FinRank S F ∧ F ≤ ⊤}) (h : ∀ F, FinRank S F → X ⊓ F ≤ Y) : X ≤ Y :=
  (le_inf le_rfl (le_top.trans e)).trans
    ((Legs.inf_sSup X (directedOn_finRank S ⊤)).trans_le (iSup₂_le fun F m => h F m.1))

theorem le_of_inf_finRank (h : ∀ F, FinRank S F → X ⊓ F ≤ Y) : X ≤ Y := by
  have := Legs.finite (L := L)
  induction S, S.toFinite using Set.Finite.induction_on generalizing X with
  | empty => simpa using h ⊤ ⟨lies_top, by simp [rank, Legs.excess_empty]⟩
  | @insert i S n _ ih =>
    refine le_of_top {i} ((Legs.union i).ge.trans (sSup_le_sSup fun F m => ⟨⟨m.1, m.2⟩, le_top⟩)) fun F a => ih fun G b => ?_
    rw [inf_assoc]; exact h _ (a.mul b)

theorem le_of_finRank (h : ∀ F ≤ X, FinRank S F → F ≤ Y) (hX : Lies S X := by legs) : X ≤ Y :=
  le_of_inf_finRank S fun _ f => h _ inf_le_left (f.inf_right hX)
theorem sSup_finRank (X : L) (hX : Lies S X := by legs) : sSup {F | FinRank S F ∧ F ≤ X} = X :=
  (sSup_le fun _ m => m.2).antisymm (le_of_finRank S fun _ l f => le_sSup ⟨f, l⟩)

theorem le_of_excess_le_fun (f : ℝ → ℝ) (h : ∀ᶠ δ in 𝓝[>] 0, excess S X Y ≤ .ofReal (f δ)) (z : f 0 = 0 := by simp)
    (c : ContinuousAt f 0 := by fun_prop) (hX : Lies S X := by legs) (hY : Lies S Y := by legs) : X ≤ Y := by
  refine (excess_eq_zero S).1 ?_
  simpa [z] using ge_of_tendsto (ENNReal.tendsto_ofReal (c.tendsto.mono_left nhdsWithin_le_nhds)) h
theorem le_of_excess_le (h : ∀ ε : ℝ, 0 < ε → excess S X Y ≤ .ofReal ε) (hX : Lies S X := by legs) (hY : Lies S Y := by legs) :
    X ≤ Y := le_of_excess_le_fun S id (eventually_nhdsWithin_of_forall h)

theorem excess_iSup_left {X : ι → L} (d : Directed (· ≤ ·) X) (hX : ∀ n, Lies S (X n) := by legs) (hY : Lies S Y := by legs) :
    excess S (⨆ n, X n) Y = ⨆ n, excess S (X n) Y :=
  (Legs.excess_sSup (Set.forall_mem_range.2 hX) hY d.directedOn_range).trans iSup_range
theorem excess_iInf_right {Y : ι → L} (d : Directed (· ≥ ·) Y) (hX : Lies S X := by legs) (hY : ∀ n, Lies S (Y n) := by legs) :
    excess S X (⨅ n, Y n) = ⨆ n, excess S X (Y n) :=
  (Legs.excess_sInf hX (Set.forall_mem_range.2 hY) d.directedOn_range).trans iSup_range

omit Λ in
private theorem iInf_le_of_add {a b : ι → ℝ≥0∞} {x c : ℝ≥0∞} (m : ι) (f : c ≠ ∞) (h : ∀ n, (⨅ n, a n) + b n ≤ c)
    (k : x + ⨆ n, b n = c) : ⨅ n, a n ≤ x := by
  have : Nonempty ι := ⟨m⟩
  refine ENNReal.le_of_add_le_add_right (a := ⨆ n, b n) (ne_top_of_le_ne_top f (k ▸ le_add_self)) ?_
  rw [k, ENNReal.add_iSup]; exact iSup_le h

theorem excess_iSup_right {Y : ι → L} (d : Directed (· ≤ ·) Y) (m : ι) (f : excess S X (Y m) ≠ ∞ := by exact excess_ne_top _ _ _)
    (hX : Lies S X := by legs) (hY : ∀ n, Lies S (Y n) := by legs) : excess S X (⨆ n, Y n) = ⨅ n, excess S X (Y n) := by
  refine le_antisymm (le_iInf fun n => excess_mono S le_rfl (le_iSup Y n))
    (iInf_le_of_add (b := fun n => excess S (X ⊓ Y n) (Y m)) m f (fun n => ?_) ?_)
  · obtain ⟨k, a, b⟩ := d m n
    rw [excess_split S X a]
    exact add_le_add (iInf_le _ k) (excess_mono S (inf_le_inf_left X b) le_rfl)
  · rw [excess_split S X (le_iSup Y m), inf_iSup_directed X d,
      excess_iSup_left S (X := fun n => X ⊓ Y n) (d.mono_comp _ fun _ _ => inf_le_inf_left X)]

theorem excess_iInf_left {X : ι → L} (d : Directed (· ≥ ·) X) (m : ι) (f : FinRank S (X m) := by legs)
    (hX : ∀ n, Lies S (X n) := by legs) (hY : Lies S Y := by legs) : excess S (⨅ n, X n) Y = ⨅ n, excess S (X n) Y := by
  refine le_antisymm (le_iInf fun n => excess_mono S (iInf_le X n) le_rfl) ?_
  have z : ⨅ n, excess S (X n) (⨅ n, X n) ≤ 0 := by
    refine iInf_le_of_add (b := fun n => excess S (X m) (X n)) m (excess_ne_top S (X m) (⨅ n, X n)) (fun n => ?_) ?_
    · obtain ⟨k, a, b⟩ := d m n
      rw [excess_add S a (iInf_le X k), add_comm]
      exact add_le_add (excess_mono S le_rfl b) (iInf_le _ k)
    · rw [zero_add, excess_iInf_right S d]
  refine le_trans ?_ (add_le_of_nonpos_left z)
  rw [ENNReal.iInf_add]; exact iInf_mono fun n => excess_triangle S _ _ _

theorem iInf_sup_directed {X : ι → L} (d : Directed (· ≥ ·) X) (m : ι) (f : FinRank S (X m) := by legs)
    (hX : ∀ n, Lies S (X n) := by legs) (hY : Lies S Y := by legs) : (⨅ n, X n) ⊔ Y = ⨅ n, X n ⊔ Y := by
  refine le_antisymm (le_iInf fun n => sup_le_sup_right (iInf_le X n) Y) ((excess_eq_zero S).1 (nonpos_iff_eq_zero.1 ?_))
  rw [← excess_of_le S (le_sup_left : ⨅ n, X n ≤ _ ⊔ Y), excess_iInf_left S d m]
  exact le_iInf fun n => (excess_mono S (iInf_le_of_le n (sup_le_sup_left le_sup_right _)) le_rfl).trans (excess_sup_self S).le

theorem exists_excess_lt [Nonempty ι] {Y : ι → L} (d : Directed (· ≤ ·) Y) (l : X ≤ ⨆ n, Y n) {ε : ℝ≥0∞} (p : 0 < ε)
    (hX : FinRank S X := by legs) (hY : ∀ n, Lies S (Y n) := by legs) : ∃ n, excess S X (Y n) < ε := by
  rwa [← iInf_lt_iff, ← excess_iSup_right S d (Classical.arbitrary ι), excess_of_le S l]

theorem excess_iSup_le (X : α → L) (Y : L) (hX : ∀ n, Lies S (X n) := by legs) (hY : Lies S Y := by legs) :
    excess S (⨆ n, X n) Y ≤ ∑' n, excess S (X n) Y := by
  rw [iSup_eq_iSup_finset, excess_iSup_left S (Monotone.directed_le fun _ _ l => biSup_mono l)]
  exact iSup_le fun s => (excess_biSup_le S s X Y).trans (ENNReal.sum_le_tsum s)

theorem excess_iInf_le (X : L) (Y : α → L) (hX : Lies S X := by legs) (hY : ∀ n, Lies S (Y n) := by legs) :
    excess S X (⨅ n, Y n) ≤ ∑' n, excess S X (Y n) := by
  rw [iInf_eq_iInf_finset, excess_iInf_right S (Antitone.directed_ge fun _ _ l => biInf_mono l)]
  exact iSup_le fun s => (excess_biInf_le S s X Y).trans (ENNReal.sum_le_tsum s)

theorem excess_indep₂ (d : Disjoint C K) (a : X ≤ C) (b : Y ≤ C) (a' : X' ≤ K) (b' : Y' ≤ K) (hX : Lies S X := by legs)
    (hY : Lies S Y := by legs) (hX' : Lies S X' := by legs) (hY' : Lies S Y' := by legs) :
    excess S (X ⊔ X') (Y ⊔ Y') = excess S X Y + excess S X' Y' := by
  have p := inf_indep₂ d a b bot_le b'
  have q := inf_indep₂ d.symm a' b' bot_le (sup_le b a)
  simp only [sup_bot_eq, bot_inf_eq] at p q
  rw [excess_split' S _ le_sup_left, add_comm, ← excess_self_inf S, p, excess_self_inf S, ← excess_self_inf S hX' hY', ← q,
    excess_self_inf S, ← excess_sup_self S hX', ← excess_sup_self S (hX.sup hX')]
  congr 2 <;> order

theorem excess_indep {s : Finset α} {B X Y : α → L} (h : s.SupIndep B) (l : ∀ n ∈ s, X n ≤ B n) (m : ∀ n ∈ s, Y n ≤ B n)
    (hX : ∀ n ∈ s, Lies S (X n) := by legs) (hY : ∀ n ∈ s, Lies S (Y n) := by legs) :
    excess S (⨆ n ∈ s, X n) (⨆ n ∈ s, Y n) = ∑ n ∈ s, excess S (X n) (Y n) := by
  classical
  simp only [← Finset.sup_eq_iSup]
  induction s using Finset.induction with
  | empty => simp
  | insert a s n ih =>
    rw [Finset.forall_mem_insert] at l m hX hY
    obtain ⟨_, hX⟩ := hX; obtain ⟨_, hY⟩ := hY
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert n, ← ih (h.subset (s.subset_insert a)) l.2 m.2 hX hY]
    exact excess_indep₂ S (h (s.subset_insert a) (by simp) n) l.1 m.1 (Finset.sup_mono_fun l.2) (Finset.sup_mono_fun m.2)

end GaussianFoundations.Lines
