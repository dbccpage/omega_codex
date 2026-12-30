import Gln.GaussianModel.Foundations.LargeExtensions.Splitting.Defs

noncomputable section
namespace GaussianFoundations.Splitting
open Lin.Sub MeasureTheory Topology HarderNarasimhanLattice
open Filter hiding map comap

section
variable {α β γ : Type*} [Lattice α] [OrderBot α] [RankLattice α] [Lattice β] [OrderBot β] [RankLattice β] [Lattice γ] [OrderBot γ] [RankLattice γ]
  {P : α → Prop} {P' : β → Prop} {P'' : γ → Prop} {d : α → ℝ} {d' : β → ℝ} {d'' : γ → ℝ} {S : HarderNarasimhanLattice P rk d} {T : HarderNarasimhanLattice P' rk d'} {U : HarderNarasimhanLattice P'' rk d''}
  {a b y' y : α} {a' b' z' z : β} {a'' b'' u' u : γ}

structure IsWeightedTilt (P : α → Prop) (d : α → ℝ) (e : ℕ → α → ℝ) (a y' y b : α) : Prop where
  low : Pair P a y'
  mid : Pair P y' y
  high : Pair P y b
  eq (n x) : a ≤ x → x ≤ b → e n x - e n a = d x - d a + n * (rk (x ⊓ y') + rk (x ⊓ y) - 2 * rk a)

variable (S) in
theorem IsWeightedTilt.bounds {e} (h : IsWeightedTilt P d e a y' y b) {n} (S' : HarderNarasimhanLattice P rk (e n)) (w : ℝ) :
    S'.h0 a b (w - n) - n * (rk y' - rk a) - (S.h0 y' y w + (d y' - d a) + w * (rk y' - rk a)) ∈
      Set.Icc 0 (S.h1 a y' (w + n) + S.h0 y b (w - n)) := by
  obtain ⟨p, q, r, h⟩ := h
  rw [Set.mem_Icc, sub_sub, sub_le_iff_le_add, sub_nonneg, add_comm, add_assoc, add_assoc, ← le_sub_iff_add_le]
  refine ⟨S.h0_le q fun x m l l' => ?_, S'.h0_le (p.trans (q.trans r)) fun x m l l' => ?_⟩
  · have := h n x (p.le.trans l) (l'.trans r.le)
    rw [inf_eq_right.2 l, inf_eq_left.2 l'] at this
    linarith [S'.le_h0 (p.trans (q.trans r)) m (p.le.trans l) (l'.trans r.le) (w - n)]
  have i := S.inf m q.right
  have s := S.supermodular i q.left; have k := rk_sup_add_inf (x ⊓ y) y'
  rw [inf_assoc, inf_eq_right.2 q.le] at s k
  linear_combination h n x l l' + s + S.supermodular m q.right - w * k - (w - n) * rk_sup_add_inf x y +
    S.le_h1 p (S.inf m q.left) (le_inf l p.le) inf_le_right (w + n) + S.le_h0 q (S.sup i q.left) le_sup_right (sup_le inf_le_right q.le) w +
    S.le_h0 r (S.sup m q.right) le_sup_right (sup_le l' r.le) (w - n)

variable [S.IsComplete] [T.IsComplete] [U.IsComplete]

variable (S) in
theorem IsWeightedTilt.tendsto {e} (h : IsWeightedTilt P d e a y' y b) (S' : ∀ n, HarderNarasimhanLattice P rk (e n)) (w : ℝ) :
    Tendsto (fun n => (S' n).h0 a b (w - n) - n * (rk y' - rk a) - (S.h0 y' y w + (d y' - d a) + w * (rk y' - rk a))) atTop (𝓝 0) := by
  have t := tendsto_natCast_atTop_atTop (R := ℝ)
  refine squeeze_zero (fun n => (h.bounds S _ w).1) (fun n => (h.bounds S _ w).2) ?_
  simpa [sub_eq_add_neg] using ((S.tendsto_h1 h.low).comp (tendsto_atTop_add_const_left _ w t)).add
    ((S.tendsto_h0 h.high (S.saturated _ _)).comp (tendsto_atBot_add_const_left _ w (tendsto_neg_atTop_atBot.comp t)))

theorem adds_of_law (p : Pair P a b) (q : Pair P' a' b') (r : Pair P'' a'' b'') (e : U.law a'' b'' = S.law a b ∗ T.law a' b') :
    HarderNarasimhanLattice.Adds S T U a b a' b' a'' b'' := by
  have i := S.integrable_law p (S.saturated _ _); have j := T.integrable_law q (T.saturated _ _)
  refine ⟨p, q, r, ?_, ?_, e⟩
  · simpa [← e, law_univ, p, q, r] using integral_conv (μ := S.law a b) (ν := T.law a' b') (integrable_const (1 : ℝ))
  rw [← U.integral_law r (U.saturated _ _), e, integral_conv (integrable_conv i j)]
  simp [integral_add (integrable_const _) j, integral_add (i.const_mul _) (integrable_const _), integral_const_mul _ fun x : ℝ => x,
    law_univ, integral_law, saturated, p, q]

theorem adds_of_h0 (p : Pair P a b) (q : Pair P' a' b') (r : Pair P'' a'' b'') (c : ℝ)
    (e : ∀ w, U.h0 a'' b'' w = ∫ x, T.h0 a' b' (x + w) ∂S.law a b + c) : HarderNarasimhanLattice.Adds S T U a b a' b' a'' b'' := by
  have i := integrable_conv (S.integrable_law p (S.saturated _ _)) (T.integrable_law q (T.saturated _ _))
  simp only [integral_h0 p q] at e
  have := tendsto_nhds_unique ((U.tendsto_h0 r (U.saturated _ _)).congr e) ((tendsto_integral_posPart_add i).add_const c)
  exact adds_of_law p q r (U.law_eq r (U.saturated _ _) i fun w => by linarith [e w])

theorem IsWeightedTilt.adds {e f} {T' : ∀ n, HarderNarasimhanLattice P' rk (e n)} {U' : ∀ n, HarderNarasimhanLattice P'' rk (f n)} [∀ n, (T' n).IsComplete] [∀ n, (U' n).IsComplete]
    (H : ∀ n, HarderNarasimhanLattice.Adds S (T' n) (U' n) a b a' b' a'' b'') (h : IsWeightedTilt P' d' e a' z' z b') (k : IsWeightedTilt P'' d'' f a'' u' u b'')
    (r : rk u' - rk a'' = (rk b - rk a) * (rk z' - rk a')) : HarderNarasimhanLattice.Adds S T U a b z' z u' u := by
  have p := (H 0).left
  have i := S.integrable_law p (S.saturated _ _)
  refine adds_of_h0 p h.mid k.mid ((rk b - rk a) * (d' z' - d' a') + (d b - d a) * (rk z' - rk a') - (d'' u' - d'' a'')) fun w => ?_
  have j {x y} (q : Pair P' x y) := integrable_h0 (S := S) (T := T) p q w
  have j' (n : ℕ) := integrable_h0 (S := S) (T := T' n) p (H n).right (w - n)
  simp only [← add_sub_assoc] at j'
  have c := integrable_const (μ := S.law a b) (β := ℝ)
  have l := (i.fun_add (c w)).mul_const (rk z' - rk a')
  have m := (j h.mid).fun_add (c (d' z' - d' a'))
  have t := tendsto_integral_of_dominated_convergence (μ := S.law a b) (fun x => T.h1 a' z' (x + w) + T.h0 z b' (x + w))
    (fun n => (((j' n).sub' (c (n * (rk z' - rk a')))).sub' (m.fun_add l)).1) (((j h.low).sub ((c _).add l)).add (j h.high))
    (fun n => .of_forall fun x => (Real.norm_of_nonneg (h.bounds T (T' n) (x + w)).1).trans_le <|
      (h.bounds T _ _).2.trans (add_le_add (T.h1_anti h.low (by simp)) (T.h0_mono h.high (by simp))))
    (.of_forall fun x => h.tendsto T T' (x + w))
  refine sub_eq_zero.1 ((tendsto_nhds_unique (tendsto_const_nhds.congr fun n => ?_) (t.sub (k.tendsto U U' w))).trans (by simp))
  rw [integral_sub ((j' n).sub' (c _)) (m.fun_add l), integral_sub (j' n) (c _), integral_add m l, integral_add (j h.mid) (c _),
    integral_mul_const _ (· + w), integral_add i (c _)]
  simp only [integral_const, smul_eq_mul, (H n).h0_eq, S.law_univ p, S.integral_law p (S.saturated _ _), r, ← add_sub_assoc]; ring

end

variable {L : Lin} [Tensor L] [Degrees L] [Complete L] {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {t : Tilt (L.Sub ι)} {t' : Tilt (L.Sub κ)}
  {D : ι → L.Div} {E : κ → L.Div} {X' X : L.Sub ι} {Y' Y : L.Sub κ}

theorem whole {L : Lin} [Ranked L] [Degrees L] : IsSubbundlePair (⊥ : L.Sub ι) ⊤ := isSubbundlePair_bot Bdl.top

theorem Tilt.hasSlopes_iff {μ} : t.HasSlopes D μ ↔ t.law D = μ :=
  ⟨fun ⟨_, i, e⟩ => law_eq _ whole (saturated _ _ _) i e,
    fun e => e ▸ ⟨inferInstance, integrable_law _ whole (saturated _ _ _), HarderNarasimhanLattice.h0_eq_integral _ whole (saturated _ _ _)⟩⟩

theorem freeC4_iff : FreeC4 L ↔ ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (D E) ⦃S : Set Site⦄ ⦃t : Tilt (L.Sub ι)⦄ ⦃t' : Tilt (L.Sub κ)⦄,
    t.All (On S).Mem → t'.All (On Sᶜ).Mem → t.Adds t' D E := by
  simp only [FreeC4, Tilt.hasSlopes_iff, exists_and_left, exists_eq_left']
  exact ⟨fun h _ _ _ _ D E _ _ _ o o' => adds_of_law whole whole whole (h D E o o'), fun h _ _ _ _ D E _ _ _ o o' => (h D E o o').law_eq⟩

theorem C4.free (h : C4 L) : FreeC4 L := freeC4_iff.2 fun _ _ _ _ D E _ _ _ o o' => by
  simpa using h D E o o' (On _).bot (On _).top (On _).bot (On _).top whole whole

namespace FreeC4
variable (h : FreeC4 L) (D E) (o : t.All (On S).Mem) (o' : t'.All (On Sᶜ).Mem)
include h

section
include o o'

theorem adds : t.Adds t' D E := freeC4_iff.1 h D E o o'

theorem adds_right (y' : On Sᶜ Y') (y : On Sᶜ Y) (q : IsSubbundlePair Y' Y) :
    HarderNarasimhanLattice.Adds (t.hn D) (t'.hn E) ((t.tens t').hn fun p => D p.1 + E p.2) ⊥ ⊤ Y' Y (Y'.right ι) (Y.right ι) :=
  IsWeightedTilt.adds (fun n : ℕ => h.adds D E o (t' := .cons n Y' (.cons n Y t')) ⟨y', y, o'⟩)
    ⟨isSubbundlePair_bot q.1, q, isSubbundlePair_top q.2, fun n x _ _ => by simp [Tilt.deg]; ring⟩
    ⟨isSubbundlePair_bot (Bdl.right q.1), .pi fun _ => q, isSubbundlePair_top (Bdl.right q.2), fun n x _ _ => by simp [Tilt.deg, Tilt.tens]; ring⟩ (by simp)

theorem adds_layer (x' : On S X') (x : On S X) (y' : On Sᶜ Y') (y : On Sᶜ Y) (p : IsSubbundlePair X' X) (q : IsSubbundlePair Y' Y) :
    HarderNarasimhanLattice.Adds (t.hn D) (t'.hn E) ((t.tens t').hn fun p => D p.1 + E p.2) X' X Y' Y (Y'.right ι ⊔ X'.tens Y) (Y'.right ι ⊔ X.tens Y) := by
  have ⟨_, _, l⟩ := p; have ⟨_, _, l'⟩ := q
  refine (IsWeightedTilt.adds (u := Y'.right ι ⊔ X.tens Y) (fun n : ℕ => (h.adds_right D E (t := .cons n X' (.cons n X t)) ⟨x', x, o⟩ o' y' y q).symm)
    ⟨isSubbundlePair_bot p.1, p, isSubbundlePair_top p.2, fun n x _ _ => by simp [Tilt.deg]; ring⟩
    ⟨⟨by in_class, by in_class, le_sup_left⟩, ⟨by in_class, by in_class, by gcongr⟩,
      ⟨by in_class, by in_class, sup_le (right_mono l') inf_le_right⟩, fun n Z lo hi => ?_⟩
    (by simp [rk_layer_tens ⟨S, x', y⟩ ⟨S, x', y'⟩ l', mul_comm])).symm
  have k (X : L.Sub ι) : rk (Z ⊓ (Y'.right ι ⊔ X.tens Y)) + rk (Y'.right ι ⊓ X.left κ) = rk (Y'.right ι) + rk (Z ⊓ X.left κ) := by
    rw [← rk_sup_add_inf (Y'.right ι), inf_comm Z, sup_inf_assoc_of_le _ lo, tens]; congr 2 <;> order
  simp only [Tilt.deg, Tilt.tens, Tilt.map, Tilt.append, Tilt.sum, NNReal.coe_natCast]
  linear_combination -n * (k X + k X')

end

theorem c4 : C4 L := fun ι κ _ _ D E S t t' o o' X' X Y' Y x' x y' y p q => by
  have ⟨_, _, l⟩ := p; have ⟨_, _, l'⟩ := q
  have k := h.adds_layer D E o o' x' x y' y p q
  have r : IsSubbundlePair (X'.tens Y ⊔ X.tens Y') (X.tens Y) := ⟨by in_class, by in_class, sup_le (by gcongr) (by gcongr)⟩
  have e : Y'.right ι ⊓ X.tens Y = X.tens Y' := by have := right_mono (κ := ι) l'; unfold tens; order
  have lo : X.tens Y' ≤ Y'.right ι := inf_le_right
  have hi : X'.tens Y ≤ X.tens Y := by gcongr
  refine k.alike (inv_one (G := ℝ) ▸ ((mor_id _).alike r k.pair (by clear e; order) ?_ ?_).symm one_ne_zero)
  · rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ hi, e]
  have s := ((t.tens t').hn fun p => D p.1 + E p.2).supermodular (Bdl.right (κ := ι) q.1) r.1
  rw [show Y'.right ι ⊔ (X'.tens Y ⊔ X.tens Y') = Y'.right ι ⊔ X'.tens Y by clear e; order,
    ((inf_le_inf_left _ r.le).trans e.le).antisymm (le_inf lo le_sup_right)] at s
  have f {Y' Y} y' y (q : IsSubbundlePair Y' Y) := (h.adds_layer D E o o' (On _).bot x y' y (isSubbundlePair_bot p.2) q).degree_eq
  have a := f y' y q; have b := f (On _).bot y (isSubbundlePair_bot q.2); have c := f (On _).bot y' (isSubbundlePair_bot q.1)
  simp at a b c; linarith

end FreeC4

abbrev C4.world [Invariant L] (h : C4 L) (p : ∀ (ι : Type) [Finite ι] [Nonempty ι], ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ Neutral Φ) : World L :=
  have k {ι κ : Type} [Finite ι] [Finite κ] (D : ι → L.Div) (E : κ → L.Div) {S} := h D E (S := S) (t := .nil) (t' := .nil) ⟨⟩ ⟨⟩
  have e {ι κ : Type} [Finite ι] [Finite κ] (D : ι → L.Div) (E : κ → L.Div) {S X Y} (x : On S X) (y : On Sᶜ Y) (a : Bdl X) (b : Bdl Y) :
      deg (fun p => D p.1 + E p.2) (X.tens Y) = rk Y * deg D X + rk X * deg E Y := by
    simpa [Tilt.deg, Tilt.tens] using (k D E (On _).bot x (On _).bot y (isSubbundlePair_bot a) (isSubbundlePair_bot b)).degree_eq
  { exists_packing := p
    deg_tens := e
    slopes_tens D E _ _ _ _ _ x' x y' y a' a b' b l l' := by
      have k := k D E x' x y' y ⟨a', a, l⟩ ⟨b', b, l'⟩
      refine ⟨?_, fun s t => by simpa [Le, SlopesLe, Tilt.deg, Tilt.tens] using k.le (s := s) (t := t)⟩
      have := k.degree_eq; simp [Tilt.deg, Tilt.tens] at this
      linarith [e D E x y a b, e D E x' y a' b, e D E x y' a b', e D E x' y' a' b'] }

end GaussianFoundations.Splitting
