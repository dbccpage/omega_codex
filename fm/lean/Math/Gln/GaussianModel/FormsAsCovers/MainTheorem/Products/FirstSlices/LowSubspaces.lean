import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.RankFunction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.SubspaceTransfer
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.LowChainMinimisers

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Order.Ideal Products.Lat Products.Lat.Stage

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} (Δ : Deform F) (𝒟 : Family W)
  {g e : Point} {I J N T : W.Part} {u v τ γ : ℝ}

def steep (d : ℕ) : ℝ := 2 * (d + 1)

theorem two_le_steep (d) : 2 ≤ steep d := le_mul_of_one_le_right zero_le_two (by simp)

theorem steep_pos (d) : 0 < steep d := two_pos.trans_le (two_le_steep d)

def weight (u : ℝ) : Weight := ⟨1, 0, u, zero_le_one, le_rfl⟩

def penalisedRank (g : Point) (u : ℝ) (I : W.Part) : ℝ := Δ.φ 𝒟 g I - u * exc g I 𝒟.bot

def price (g : Point) (I J : W.Part) : ℝ := exc g I J + exc (g + Dir.one.by 1) (𝒟.span (Dir.one.by 1) J) (𝒟.span (Dir.one.by 1) I)

structure IsLowSubspace (g : Point) (u : ℝ) (I : W.Part) (τ : ℝ) : Prop where
  isDef : 𝒟.Def g I
  le ⦃N : W.Part⦄ : 𝒟.Def g N → penalisedRank Δ 𝒟 g u (I ⊔ N) - penalisedRank Δ 𝒟 g u N ≤ τ

structure Best (g : Point) (u : ℝ) (T I : W.Part) (γ : ℝ) : Prop where
  isDef : 𝒟.Def g I
  sits : Sits g I T
  le ⦃N : W.Part⦄ : 𝒟.Def g N → Sits g N T → penalisedRank Δ 𝒟 g u I ≤ penalisedRank Δ 𝒟 g u N + γ

variable {Δ 𝒟}

theorem sits_span (h : Sits g I J) (e) : Sits (g + e) (𝒟.span e I) (𝒟.span e J) := (h.span e).sup (.of_le le_rfl)

theorem price_discrepancy_eq_zero (h : Sits g I J) (k : Sits g J I) : price 𝒟 g I J = 0 := by rw [price, h.eq, (sits_span k _).eq, add_zero]

theorem IsLowSubspace.mono (h : IsLowSubspace Δ 𝒟 g u I τ) (l : τ ≤ γ) : IsLowSubspace Δ 𝒟 g u I γ := ⟨h.1, fun _ k => (h.2 k).trans l⟩

theorem Best.mono (h : Best Δ 𝒟 g u T I τ) (l : τ ≤ γ) : Best Δ 𝒟 g u T I γ := ⟨h.1, h.2, fun _ a b => by linarith [h.3 a b]⟩

theorem IsLowSubspace.sup (h : IsLowSubspace Δ 𝒟 g u I τ) (k : IsLowSubspace Δ 𝒟 g u J γ) : IsLowSubspace Δ 𝒟 g u (I ⊔ J) (τ + γ) :=
  ⟨h.1.sup k.1, fun N n => by rw [sup_assoc]; linarith [h.2 (k.1.sup n), k.2 n]⟩

theorem IsLowSubspace.nonneg (h : IsLowSubspace Δ 𝒟 g u I τ) : 0 ≤ τ := by simpa only [sup_idem, sub_self] using h.2 h.1

theorem excess_bot_sub_excess_bot (fine : 𝒟.IsFine) (h : 𝒟.Def g I) (k : 𝒟.Def g J) : exc g J 𝒟.bot - exc g I 𝒟.bot = exc g J I - exc g I J := by
  rw [excess_eq_size_sub_size_of_le (h.bot_le fine), excess_eq_size_sub_size_of_le (k.bot_le fine), ← size_sub]; ring

variable [fits : Δ.Fits 𝒟]

theorem val_weight (I : Δ.At 𝒟 g) : (weight u).val I = penalisedRank Δ 𝒟 g u I.1 := by simp only [Weight.val, weight, one_mul, zero_mul, add_zero]; rfl

variable (Δ) in
theorem φ_sub (h : 𝒟.Def g I) (k : 𝒟.Def g J) (l : I ≤ J) : letI x := exc (g + Dir.one.by 1) (𝒟.span (Dir.one.by 1) J) (𝒟.span (Dir.one.by 1) I)
    Δ.φ 𝒟 g J - Δ.φ 𝒟 g I ∈ Set.Icc (x / 2) (2 * x) := by
  have e := excess_bot_sub_excess_bot fits.fine (h.span fits.fine (e := Dir.one.by 1) rfl) (k.span fits.fine rfl)
  rw [excess_eq_zero_of_le (𝒟.span_mono _ l), sub_zero] at e
  have z := (excess_nonneg₃ ..).trans e.ge
  obtain ⟨a, b⟩ := Δ.rank_sub h k l
  rw [← e]; simp only [Deform.φ, Family.grow] at b ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_right Δ.small z, mul_nonneg Δ.pos a, mul_le_mul_of_nonneg_left b Δ.pos]

variable (Δ) in
theorem φ_le (h : 𝒟.Def g I) (k : 𝒟.Def g J) : Δ.φ 𝒟 g J ≤ Δ.φ 𝒟 g I + 2 * exc (g + Dir.one.by 1) (𝒟.span (Dir.one.by 1) J) (𝒟.span (Dir.one.by 1) I) := by
  have := (φ_sub Δ h (k.sup h) le_sup_right).2
  rw [𝒟.span_sup, excess_sup_self₂] at this
  exact (Row.φ_mono (L := Δ.At 𝒟 g) (a := ⟨J, k⟩) (b := ⟨_, k.sup h⟩) (le_sup_left (a := J) (b := I))).trans (sub_le_iff_le_add'.1 this)

variable (Δ) in
theorem value_le_add_discrepancy (h : 𝒟.Def g I) (k : 𝒟.Def g J) (m : u ∈ Set.Icc 0 (steep d)) : penalisedRank Δ 𝒟 g u J ≤ penalisedRank Δ 𝒟 g u I + steep d * price 𝒟 g I J := by
  unfold penalisedRank price
  linarith [φ_le Δ h k, congrArg (u * ·) (excess_bot_sub_excess_bot fits.fine h k), mul_nonneg m.1 (excess_nonneg₃ g J I), mul_le_mul_of_nonneg_right m.2 (excess_nonneg₃ g I J),
    mul_le_mul_of_nonneg_right (two_le_steep d) (excess_nonneg₃ (g + Dir.one.by 1) (𝒟.span (Dir.one.by 1) J) (𝒟.span (Dir.one.by 1) I))]

variable (Δ) in
theorem value_congr₂ (h : 𝒟.Def g I) (k : 𝒟.Def g J) (a : Sits g I J) (b : Sits g J I) (u) : penalisedRank Δ 𝒟 g u I = penalisedRank Δ 𝒟 g u J := by
  rw [penalisedRank, penalisedRank, le_antisymm (a.excess_le_excess₂ (.of_le le_rfl)) (b.excess_le_excess₂ (.of_le le_rfl))]
  linarith [φ_le Δ h k, φ_le Δ k h, (sits_span (𝒟 := 𝒟) a (Dir.one.by 1)).eq, (sits_span (𝒟 := 𝒟) b (Dir.one.by 1)).eq]

theorem φ_bot (p : 𝒟.Has g) : Δ.φ 𝒟 g 𝒟.bot = 0 := by simpa [Family.grow, 𝒟.span_bot] using Δ.abs_phi_sub_le_of_firm (.bot p) fits.reg.slopes.noLowSlopeAbove_bot

theorem lows_iff_low_weight (I : Δ.At 𝒟 g) : IsLowSubspace Δ 𝒟 g u I.1 τ ↔ Low (weight u) ⟨_, .bot I.2.has⟩ I τ := by
  simp only [Low, val_weight]
  exact ⟨fun h N _ => h.2 N.2, fun h => ⟨I.2, fun N k => @h ⟨N, k⟩ (k.bot_le fits.fine)⟩⟩

theorem value_submodular (h : 𝒟.Def g I) (k : 𝒟.Def g J) (u) : penalisedRank Δ 𝒟 g u (I ⊔ J) + penalisedRank Δ 𝒟 g u (I ⊓ J) ≤ penalisedRank Δ 𝒟 g u I + penalisedRank Δ 𝒟 g u J := by
  have := (weight u).mod (L := Δ.At 𝒟 g) ⟨I, h⟩ ⟨J, k⟩
  simp only [val_weight] at this; exact this

namespace IsLowSubspace

theorem of_sub (h : 𝒟.Def g I) (k : ∀ N, 𝒟.Def g N → N ≤ I → penalisedRank Δ 𝒟 g u I ≤ penalisedRank Δ 𝒟 g u N + τ) : IsLowSubspace Δ 𝒟 g u I τ :=
  ⟨h, fun N n => by linarith [value_submodular (Δ := Δ) h n u, k _ (h.inf n) inf_le_left]⟩

theorem bot (p : 𝒟.Has g) : IsLowSubspace Δ 𝒟 g u 𝒟.bot 0 := ⟨.bot p, fun N n => by rw [sup_of_le_right (n.bot_le fits.fine), sub_self]⟩

theorem top (p : 𝒟.Has g) : IsLowSubspace Δ 𝒟 g (steep d) ⊤ 0 := of_sub (.top p) fun N n _ => by
  have : exc (g + Dir.one.by 1) (𝒟.span (Dir.one.by 1) ⊤) (𝒟.span (Dir.one.by 1) N) ≤ _ := (excess_mono₂ le_top le_rfl _).trans (fits.reg.slopes n).2
  unfold penalisedRank steep; linarith [φ_le Δ n (.top p), congrArg (2 * (d + 1 : ℝ) * ·) (excess_bot_sub_excess_bot fits.fine n (.top p)), congrArg (2 * (d + 1 : ℝ) * ·) (excess_eq_zero_of_le (le_top (a := N)) g)]

theorem map (h : IsLowSubspace Δ 𝒟 g u I τ) {f : W.Endo e} (op : 𝒟.Op f) (z : e .slow = 0) : IsLowSubspace Δ 𝒟 (g + e) u (f.map I ⊔ 𝒟.bot) τ :=
  (lows_iff_low_weight ((Δ.map op h.1.has z rfl).map ⟨I, h.1⟩)).2 (((lows_iff_low_weight ⟨I, h.1⟩).1 h).map _ (sup_le (c := 𝒟.bot) (fits.fine.map_bot op) le_rfl))

theorem finsetSup {κ : Type} {I : κ → W.Part} (p : 𝒟.Has g) (h : ∀ k, IsLowSubspace Δ 𝒟 g u (I k ⊔ 𝒟.bot) τ) (s : Finset κ) : IsLowSubspace Δ 𝒟 g u (s.sup I ⊔ 𝒟.bot) (#s * τ) := by
  induction s using Finset.cons_induction with
  | empty => rw [sup_empty, bot_sup_eq, card_empty, Nat.cast_zero, zero_mul]; exact bot p
  | cons k s _ ih => rw [sup_cons, sup_sup_distrib_right, card_cons, Nat.cast_succ, add_one_mul, add_comm]; exact (h k).sup ih

theorem near (h : IsLowSubspace Δ 𝒟 g u I τ) (k : 𝒟.Def g J) (m : u ∈ Set.Icc 0 (steep d)) : IsLowSubspace Δ 𝒟 g u J (τ + steep d * price 𝒟 g I J) := ⟨k, fun N n => by
  have sup g (I J N : W.Part) : exc g (I ⊔ N) (J ⊔ N) ≤ exc g I J := (excess_sup_sup_le₂ ..).trans_eq (by rw [excess_self₂, add_zero])
  have : price 𝒟 g (I ⊔ N) (J ⊔ N) ≤ price 𝒟 g I J := by rw [price, 𝒟.span_sup, 𝒟.span_sup]; exact add_le_add (sup ..) (sup ..)
  linarith [value_le_add_discrepancy Δ (h.1.sup n) (k.sup n) m, h.2 n, mul_le_mul_of_nonneg_left this (steep_pos d).le]⟩

theorem sub (h : IsLowSubspace Δ 𝒟 g u I τ) (n : 𝒟.Def g N) (s : Sits g N I) : penalisedRank Δ 𝒟 g u I ≤ penalisedRank Δ 𝒟 g u N + τ := by
  linarith [h.2 n, value_congr₂ Δ h.1 (h.1.sup n) (.of_le le_sup_left) (.sup_le (.of_le le_rfl) s) u]

theorem grow (h : IsLowSubspace Δ 𝒟 g u I τ) (n : 𝒟.Def g N) (l : N ≤ I) (m : u ≤ steep d) :
    exc (g + Dir.one.by 1) (𝒟.span (Dir.one.by 1) I) (𝒟.span (Dir.one.by 1) N) ≤ 2 * steep d * exc g I N + 2 * τ := by
  have a := h.sub n (.of_le l)
  have b := congrArg (u * ·) (excess_bot_sub_excess_bot fits.fine n h.1)
  rw [excess_eq_zero_of_le l] at b; unfold penalisedRank at a
  linarith [(φ_sub Δ n h.1 l).1, mul_le_mul_of_nonneg_right m (excess_nonneg₃ g I N)]

theorem back (h : IsLowSubspace Δ 𝒟 (g + e) u I τ) {f : W.Endo e} (op : 𝒟.Op f) (z : e .slow = 0) (t : 𝒟.Def g T) (s : Sits (g + e) I (f.map T ⊔ 𝒟.bot))
    (eq : ∀ u, penalisedRank Δ 𝒟 g u T - penalisedRank Δ 𝒟 g u 𝒟.bot = penalisedRank Δ 𝒟 (g + e) u (f.map T ⊔ 𝒟.bot) - penalisedRank Δ 𝒟 (g + e) u 𝒟.bot) : IsLowSubspace Δ 𝒟 g u (T ⊓ f.comap I) τ := by
  have j := t.inf (.comap z op t.has h.1)
  have key {N} (n : 𝒟.Def g N) (l : N ≤ T) : Δ.φ 𝒟 (g + e) (f.map N ⊔ 𝒟.bot) - Δ.φ 𝒟 (g + e) 𝒟.bot = Δ.φ 𝒟 g N - Δ.φ 𝒟 g 𝒟.bot ∧
      exc (g + e) (f.map N ⊔ 𝒟.bot) 𝒟.bot - exc (g + e) 𝒟.bot 𝒟.bot = exc g N 𝒟.bot - exc g 𝒟.bot 𝒟.bot := by
    unfold penalisedRank at eq
    have a {g} (I : Δ.At 𝒟 g) : Row.φ I = Δ.φ 𝒟 g I.1 := rfl
    have b {g} (I : Δ.At 𝒟 g) : Row.len I = exc g I.1 𝒟.bot := rfl
    have c I : ((Δ.map op t.has z rfl).map I ⊔ ⟨_, .bot h.1.has⟩).1 = f.map I.1 ⊔ 𝒟.bot := sup_right_idem (f.map I.1) 𝒟.bot
    have := val_map (Δ.map op t.has z rfl) (A := ⟨_, .bot t.has⟩) (A' := ⟨_, .bot h.1.has⟩) (B := ⟨T, t⟩) (Y := ⟨N, n⟩) (sup_le (c := 𝒟.bot) (fits.fine.map_bot op) le_rfl)
    simp only [a, b, c] at this
    exact this (by linarith [eq 0]) (by linarith [eq 0, eq 1]) (n.bot_le fits.fine) l
  have into {N} (l : N ≤ T ⊓ f.comap I) : f.map N ⊔ 𝒟.bot ≤ I := sup_le (f.gc.l_le (l.trans inf_le_right)) (h.1.bot_le fits.fine)
  have onto : Sits (g + e) I (f.map (T ⊓ f.comap I) ⊔ 𝒟.bot) := show _ ≤ (0 : ℝ) by
    linarith [(key t le_rfl).2, (key j inf_le_left).2, excess_bot_sub_excess_bot fits.fine h.1 (t.map z op), excess_bot_sub_excess_bot fits.fine h.1 (j.map z op), excess_bot_sub_excess_bot fits.fine j t, s.eq,
      excess_eq_zero_of_le (into le_rfl) (g + e), excess_eq_zero_of_le (inf_le_left (a := T) (b := f.comap I)) g, t.excess_map_eq_comap_of_def fits.fine h.1 f,
      excess_mono₂ (le_sup_left (a := f.map T) (b := 𝒟.bot)) (le_refl I) (g + e), excess_inf_right_le₂ g T T (f.comap I), excess_self₂ g T]
  refine of_sub j fun N n l => ?_
  have a := h.sub (n.map z op) (.of_le (into l))
  rw [value_congr₂ Δ h.1 (j.map z op) onto (.of_le (into le_rfl))] at a
  obtain ⟨p, q⟩ := key n (l.trans inf_le_left)
  obtain ⟨x, y⟩ := key j inf_le_left
  unfold penalisedRank at a ⊢; linarith [congrArg (u * ·) q, congrArg (u * ·) y]

end IsLowSubspace

end FormsAsCovers.Summit.Products.First
