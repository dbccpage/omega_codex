import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.LowSubspaces

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Order.Ideal Products.Lat Products.Lat.Stage

variable {P ι : Type} [Divisors P] {d k : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} (Δ : Deform F) (𝒟 : Family W)
  {g e : Point} {I J N T : W.Part} {u ω τ γ : ℝ} {V : ℕ → W.Part}

def slack (g : Point) (ω : ℝ) (k : ℕ) (T : W.Part) (V : ℕ → W.Part) : ℝ := penalisedRank Δ 𝒟 g (steep d)⁻¹ 𝒟.bot - penalisedRank Δ 𝒟 g (steep d)⁻¹ T + ω * ∑ j ∈ range k, exc g T (V j)

structure IsLowChain (g : Point) (ω : ℝ) (k : ℕ) (T : W.Part) (V : ℕ → W.Part) (τ : ℝ) : Prop where
  top : IsLowSubspace Δ 𝒟 g (steep d) T 0
  zero : Sits g (V 0) 𝒟.bot
  mono ⦃i j : ℕ⦄ : i ≤ j → j < k → Sits g (V i) (V j)
  sits : ∀ j < k, Sits g (V j) T
  lows : ∀ j < k, IsLowSubspace Δ 𝒟 g ((steep d)⁻¹ + j * ω) (V j) τ

theorem step_pos (h : k * ω = steep d - (steep d)⁻¹) : 0 < ω ∧ 0 < k :=
  have : 0 < k * ω := by linarith [two_le_steep d, inv_le_one_of_one_le₀ (one_le_two.trans (two_le_steep d))]
  ⟨pos_of_mul_pos_right this k.cast_nonneg, Nat.pos_of_ne_zero fun z => by simp [z] at this⟩

theorem slope_mem (h : k * ω = steep d - (steep d)⁻¹) {j : ℕ} (l : j ≤ k) : (steep d)⁻¹ + j * ω ∈ Set.Icc 0 (steep d) := by
  have := (step_pos h).1
  exact ⟨by positivity [steep_pos d], by grw [l, h]; norm_num⟩

variable {Δ 𝒟} [fits : Δ.Fits 𝒟]

namespace Best

theorem lows (h : Best Δ 𝒟 g u T I γ) : IsLowSubspace Δ 𝒟 g u I γ := .of_sub h.1 fun _ n l => h.3 n (h.2.mono l le_rfl)

theorem near (h : Best Δ 𝒟 g u T I γ) (j : 𝒟.Def g J) (s : Sits g J T) (m : u ∈ Set.Icc 0 (steep d)) : Best Δ 𝒟 g u T J (γ + steep d * price 𝒟 g I J) :=
  ⟨j, s, fun N a b => by linarith [h.3 a b, value_le_add_discrepancy Δ h.1 j m]⟩

theorem bot (p : 𝒟.Has g) (l : 𝒟.bot ≤ T) : Best Δ 𝒟 g (steep d)⁻¹ T 𝒟.bot 0 := ⟨.bot p, .of_le l, fun N n _ => by
  have a := (φ_sub Δ (.bot p) n (n.bot_le fits.fine)).1
  have b : _ ≤ (d + 1) * exc (g + Dir.one.by 1) (𝒟.span (Dir.one.by 1) N) 𝒟.bot := (fits.reg.slopes n).1
  rw [𝒟.span_bot] at a; rw [penalisedRank, penalisedRank, excess_self₂]
  linarith [(inv_mul_le_iff₀ (steep_pos d)).2 (b.trans (le_trans (by unfold steep; linarith) (mul_le_mul_of_nonneg_left a (steep_pos d).le)))]⟩

theorem kernel (h : Best Δ 𝒟 g u T I γ) (t : 𝒟.Def g T) (l : I ≤ T) (m : (steep d)⁻¹ ≤ u) : 𝒟.kernel g (Dir.one.by 1) I T ≤ steep d * γ := by
  refine le_of_forall_pos_le_add fun η p => ?_
  obtain ⟨N, n, a, b, c, e⟩ := h.1.exists_kernel fits.fine t l (e := Dir.one.by 1) rfl (η := (steep d)⁻¹ * η / 2) (by positivity [steep_pos d])
  have x := h.3 n (.of_le b)
  have y := congrArg (u * ·) (excess_bot_sub_excess_bot fits.fine h.1 n)
  rw [excess_eq_zero_of_le a] at y; unfold penalisedRank at x
  refine (sub_nonneg.1 c.1).trans (le_of_mul_le_mul_left ?_ (inv_pos.2 (steep_pos d)))
  rw [mul_add, inv_mul_cancel_left₀ (steep_pos d).ne']
  linarith [φ_le Δ h.1 n, mul_le_mul_of_nonneg_right m (excess_nonneg₃ g N I)]

theorem embed {κ : Type} {T'} (h : Best Δ 𝒟 (g + e) u T' J γ) (low : IsLowSubspace Δ 𝒟 g u I τ) (t : 𝒟.Def g T) (t' : 𝒟.Def (g + e) T') (l : Sits g I T) (z : e .slow = 0)
    (m : u ∈ Set.Icc 0 (steep d)) {f : κ → W.Endo e} (op : ∀ i, 𝒟.Op (f i)) (top : ∀ i, Sits g T ((f i).comap T')) (keeps : ∀ i, Sits g I ((f i).comap J)) (s : Finset κ) :
    Best Δ 𝒟 g u T I (#s * γ + steep d * exc g (T ⊓ s.inf fun i => (f i).comap J) I + τ) := by
  suffices ∀ N, 𝒟.Def g N → Sits g I N → Sits g N T → penalisedRank Δ 𝒟 g u I ≤ penalisedRank Δ 𝒟 g u N + #s * γ + steep d * exc g (N ⊓ s.inf fun i => (f i).comap J) I from
    ⟨low.1, l, fun N n a => by
      linarith [this _ (low.1.sup n) (.of_le le_sup_left) (l.sup_le a), low.2 n,
        mul_le_mul_of_nonneg_left (((l.sup_le a).inf (.of_le (le_refl (s.inf fun i => (f i).comap J)))).excess_le_excess₂ (.of_le (le_refl I))) (steep_pos d).le]⟩
  induction s using Finset.cons_induction with
  | empty =>
    intro N n a _
    rw [inf_empty, inf_top_eq, card_empty, Nat.cast_zero, zero_mul, add_zero]
    exact (value_le_add_discrepancy Δ n low.1 m).trans_eq (by rw [price, (sits_span a _).eq, add_zero])
  | cons i s _ ih =>
    intro N n a b
    have x := (Δ.map (op i) t.has z rfl).le (weight u) ⟨N, n⟩ ⟨J, h.1⟩
    simp only [val_weight] at x
    have y := h.3 ((n.map z (op i)).sup h.1) (.sup_le (.sup_le ((n.excess_map_eq_comap_of_def fits.fine t' _).trans_le (b.trans (top i))) (.of_le (t'.bot_le fits.fine))) h.2)
    rw [inf_cons, ← inf_assoc, card_cons, Nat.cast_succ]
    linarith [ih _ (n.inf (.comap z (op i) t.has h.1)) ((a.inf (keeps i)).mono (inf_idem I).ge le_rfl) (b.mono inf_le_left le_rfl),
      show penalisedRank Δ 𝒟 (g + e) u ((f i).map N ⊔ 𝒟.bot ⊔ J) + penalisedRank Δ 𝒟 g u (N ⊓ (f i).comap J) ≤ _ from x]

end Best

namespace IsLowChain

variable (h : IsLowChain Δ 𝒟 g ω k T V τ) (total : k * ω = steep d - (steep d)⁻¹)
include h total

theorem best {j} (l : j < k) : Best Δ 𝒟 g ((steep d)⁻¹ + j * ω) T (V j) (slack Δ 𝒟 g ω k T V + (k + 1) * τ) := by
  have has := h.top.1.has
  let U (j : ℕ) := if j < k then V j else T
  have low j (l : j ≤ k) : IsLowSubspace Δ 𝒟 g ((steep d)⁻¹ + j * ω) (U j) τ := by
    obtain a | rfl := l.lt_or_eq
    · simpa only [U, a, ite_true] using h.lows j a
    · simp only [U, lt_irrefl, ite_false, total, add_sub_cancel]; exact h.top.mono (h.lows _ ‹_›).nonneg
  have isDef j : 𝒟.Def g (U j) := by unfold U; split; exacts [(h.lows j ‹_›).1, h.top.1]
  let Y (j : ℕ) : Δ.At 𝒟 g := j.rec ⟨_, .bot has⟩ fun j Y => Y ⊔ ⟨_, isDef (j + 1)⟩
  have same j (le : j ≤ k) : Sits g (Y j).1 (U j) ∧ Sits g (U j) (Y j).1 := by
    induction j with
    | zero => exact ⟨.of_le ((isDef 0).bot_le fits.fine), h.zero.mono (ite_eq_left l.pos).le le_rfl⟩
    | succ j ih =>
      refine ⟨.sup_le ((ih (by omega)).1.trans ?_) (.of_le le_rfl), .of_le (le_sup_right (a := (Y j).1))⟩
      unfold U; rw [ite_eq_left (Nat.lt_of_succ_le le)]; split; exacts [h.mono j.le_succ ‹_›, h.sits j le]
  have eq j le := value_congr₂ Δ (Y j).2 (isDef j) (same j le).1 (same j le).2
  have last : U k = T := ite_eq_right (lt_irrefl k)
  have min := least_of_low (w := weight (steep d)⁻¹) (ω := ω) (τ := τ) (X := Y) ((step_pos total).1).le
    (monotone_nat_of_le_succ fun _ => le_sup_left) (fun j le => (lows_iff_low_weight (Y j)).1 (((low j le).near (Y j).2 (slope_mem total le)).mono
      (by rw [price_discrepancy_eq_zero (same j le).2 (same j le).1, mul_zero, add_zero]))) l.le
  have deficit : deficit (weight (steep d)⁻¹) ω k Y = slack Δ 𝒟 g ω k T V := by
    rw [deficit, val_weight, val_weight, eq k le_rfl, last]
    refine congrArg (_ + ω * ·) (sum_congr rfl fun j m => (excess_bot_sub_excess_bot fits.fine (Y j).2 (Y k).2).trans ?_)
    have a := gap_eq_zero.2 (same j (mem_range.1 m).le)
    have b := gap_eq_zero.2 (same k le_rfl)
    rw [excess_congr_of_gap_eq_zero a b, excess_congr_of_gap_eq_zero b a, last, show U j = V j from ite_eq_left (mem_range.1 m), (h.sits j (mem_range.1 m)).eq, sub_zero]
  refine ⟨(h.lows j l).1, h.sits j l, fun N n s => ?_⟩
  have := min.le (Y := ⟨_, n.inf (Y k).2⟩) ((n.inf (Y k).2).bot_le fits.fine) (inf_le_right (a := N))
  rwa [deficit, show (weight (steep d)⁻¹).add (j * ω) = weight ((steep d)⁻¹ + j * ω) from rfl, val_weight, val_weight, eq j l.le, show U j = V j from ite_eq_left l,
    value_congr₂ Δ (n.inf (Y k).2) n (.of_le inf_le_left) (((Sits.of_le le_rfl).inf (s.trans (last ▸ (same k le_rfl).2))).mono (inf_idem N).ge le_rfl)] at this

theorem nonneg : 0 ≤ slack Δ 𝒟 g ω k T V + (k + 1) * τ :=
  have b := h.best total (step_pos total).2
  nonneg_of_le_add_right (b.3 b.1 b.2)

end IsLowChain

theorem exists_lowChain (t : ∀ e, IsLowSubspace Δ 𝒟 (g + e) (steep d) T 0) (total : k * ω = steep d - (steep d)⁻¹) (s : Finset Point) (z : ∀ e ∈ s, e .slow = 0) (pos : 0 < τ) :
    ∃ V : ℕ → W.Part, Monotone V ∧ V 0 = 𝒟.bot ∧ (∀ j, V j ≤ T) ∧ (∀ j < k, Best Δ 𝒟 g ((steep d)⁻¹ + j * ω) T (V j) τ) ∧
      ∀ e ∈ s, ∀ j < k, IsLowSubspace Δ 𝒟 (g + e) ((steep d)⁻¹ + j * ω) (𝒟.span e (V j)) τ := by
  have top : 𝒟.Def g T := add_zero g ▸ (t 0).1
  have p : 0 < ω := (step_pos total).1
  obtain ⟨V, mono, mem, -, min⟩ := exists_chain (ι := s) (fun e => Δ.isSpan (𝒟 := 𝒟) (g := g) (z e.1 e.2) rfl) (weight (steep d)⁻¹) (u := fun j => j * ω)
    (Nat.mono_cast.mul_const p.le) k (A := ⟨_, .bot top.has⟩) (B := ⟨T, top⟩) (top.bot_le fits.fine) pos
  simp only [show ∀ u, (weight (steep d)⁻¹).add u = weight ((steep d)⁻¹ + u) from fun _ => rfl] at min
  refine ⟨(Nat.casesOn · 𝒟.bot fun j => (V (j + 1)).1), monotone_nat_of_le_succ (Nat.casesOn · ((V 1).2.bot_le fits.fine) fun j => mono (Nat.le_succ _)), rfl,
    (Nat.casesOn · (top.bot_le fits.fine) fun j => (mem _).2), ?_, fun e m => ?_⟩ <;> rintro (_ | j) l
  · rw [Nat.cast_zero, zero_mul, add_zero]; exact (Best.bot top.has (top.bot_le fits.fine)).mono pos.le
  · refine ⟨(V _).2, .of_le (mem _).2, fun N n s => ?_⟩
    have := (min _ l).1.le (Y := ⟨_, n.inf top⟩) ((n.inf top).bot_le fits.fine) (inf_le_right (a := N))
    rwa [val_weight, val_weight, value_congr₂ Δ (n.inf top) n (.of_le inf_le_left) (((Sits.of_le le_rfl).inf s).mono (inf_idem N).ge le_rfl)] at this
  · exact (𝒟.span_bot e).symm ▸ (IsLowSubspace.bot (top.has.add e)).mono pos.le
  · exact (lows_iff_low_weight (Δ.span e (z e m) rfl (V _))).2 (((min _ l).2 ⟨e, m⟩).mono (𝒟.span_bot e).le le_rfl)

omit fits in
theorem slack_le (fine : 𝒟.IsFine) (t : 𝒟.Def g T) (zero : V 0 = 𝒟.bot) (p : 0 < k) (h : ∀ j < k, Best Δ 𝒟 g ((steep d)⁻¹ + j * ω) T (V j) τ) :
    slack Δ 𝒟 g ω k T V ≤ ω * exc g T 𝒟.bot + k * τ := by
  have len {N} (n : 𝒟.Def g N) (s : Sits g N T) : exc g N 𝒟.bot = exc g T 𝒟.bot - exc g T N := by linarith [excess_bot_sub_excess_bot fine n t, s.eq]
  suffices ∀ j < k, ∀ N, 𝒟.Def g N → Sits g N T → penalisedRank Δ 𝒟 g (steep d)⁻¹ 𝒟.bot - penalisedRank Δ 𝒟 g (steep d)⁻¹ N + ω * (∑ i ∈ range (j + 1), exc g T (V i) - j * exc g T N) ≤
      ω * exc g T 𝒟.bot + (j + 1 : ℕ) * τ by
    simpa only [Nat.sub_add_cancel p, excess_self₂, mul_zero, sub_zero, slack] using this (k - 1) (by omega) T t (.of_le le_rfl)
  intro j l
  induction j with
  | zero => intro N n s; have := (h 0 l).3 n s; rw [sum_range_one]; rw [zero] at *; norm_num only [zero_mul, add_zero] at *; linarith
  | succ j ih =>
    intro N n s
    obtain ⟨a, b, c⟩ := h _ l
    have x := ih (by omega) _ a b
    have y := c n s
    rw [sum_range_succ]; simp only [penalisedRank, len n s, len a b] at x y ⊢; push_cast at x y ⊢; linarith

end FormsAsCovers.Summit.Products.First
