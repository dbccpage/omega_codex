import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Pieces.Subquotients

namespace SteinbergRankThree.Descent.Matrices.Pieces

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv

variable {K F : Lin} [Tensor K] [Tensor F] {α κ : Type} [Finite α] [Finite κ] {S H T P : Set Site} {a t : ℝ}
  {e : SitedFieldEmbedding K F} {M : F.Sub Unit} {V V' : K.Sub Unit} {X : K.Sub κ}

theorem off_copies {g : α → Perm Site} (f : ∀ a, ∀ s ∈ H, g a s = s) (o : On Hᶜ X) : On Hᶜ (copies g X) :=
  (On _).pi fun a => by simpa only [Set.image_compl_eq (g a).bijective, Site.image_of_fix (f a)] using On.image o (g a)

section
variable (p : Peak e M t V') (c : Cancel S V' V) (d : Cancel S (M ⊓ e V') (M ⊓ e V)) {l : ℝ}
  (eq : (rk (M ⊓ e V) - rk (M ⊓ e V')) * l = t * (rk V - rk V'))
include p eq

theorem Peak.compare {W : F.Sub κ} (w : On d.newᶜ W) (x : On c.newᶜ X) (h : W ≤ e X) : rk (d.down W) ≤ l * rk (c.down X) := by
  have k := p.exc_le_mul_of_peak (W := W ⊓ (M ⊓ e V).pow κ) (R := X ⊓ V.pow κ) (by rw [pow_inf]; order) (by
    rw [pow_inf, Hom.map_sup, Hom.map_inf, Lax.map_pow]; order)
  rwa [d.rk_down w, c.rk_down x, div_le_iff₀' d.pos, ← mul_assoc, eq, mul_assoc, mul_div_cancel₀ _ c.pos.ne']

theorem Peak.alike (s : S ⊆ H) (cn : c.new ⊆ H) (dn : d.new ⊆ H) (xc : On c.newᶜ X) (xd : On d.newᶜ X) :
    Alike e H (2 * Nat.card κ * (l - 1) + rk (c.down X) - rk (d.down (e X))) (c.down X) (d.down (e X)) := fun α _ g Y f y => by
  have one : 1 ≤ l := by simpa using p.compare c d eq (κ := Unit) (W := ⊤) (X := ⊤) (On _).top (On _).top (by simp)
  have zc := off_copies (fun a s m => f a s (cn m)) xc
  have zd := off_copies (fun a s m => f a s (dn m)) (e.on xd)
  have yc := On.mono y (Set.compl_subset_compl.2 (Set.union_subset s cn))
  have yd := On.mono (e.on y) (Set.compl_subset_compl.2 (Set.union_subset s dn))
  have yc' : On c.newᶜ Y := On.mono yc (by simp)
  have yd' : On d.newᶜ (e Y) := On.mono yd (by simp)
  have := c.off_new c.on_bot; have := c.off_new c.on_top; have := d.off_new d.on_bot; have := d.off_new d.on_top
  have map : e (copies g X) = copies g (e X) := by simp [copies]
  have inf := p.compare c d eq (W := (copies g (e X) ⊔ (M ⊓ e V').pow _) ⊓ e Y) (X := (copies g X ⊔ V'.pow _) ⊓ Y) (by in_class) (by in_class)
    (by rw [Hom.map_inf, Hom.map_sup, Lax.map_pow, map]; gcongr; simp)
  have sup := p.compare c d eq (W := copies g (e X) ⊓ (M ⊓ e V).pow _ ⊔ e Y) (X := copies g X ⊓ V.pow _ ⊔ Y) (by in_class) (by in_class)
    (by rw [Hom.map_sup, Hom.map_inf, Lax.map_pow, map]; gcongr; simp)
  rw [c.down_inf_off yc le_sup_right, d.down_inf_off yd le_sup_right, c.down_sup_kernel, d.down_sup_kernel] at inf
  rw [c.down_sup_off (by in_class) yc inf_le_right, d.down_sup_off (by in_class) yd inf_le_right, c.down_inf_source, d.down_inf_source] at sup
  rw [← copies_down c fun a x m => f a x (Set.union_subset s cn m), ← copies_down d fun a x m => f a x (Set.union_subset s dn m)] at inf sup
  have rank {L : Lin} [Tensor L] (Z : L.Sub κ) : rk (copies g Z) = Nat.card α * rk Z := by have := Fintype.ofFinite α; simp [copies]
  have u := rk_sup_add_inf (copies g (c.down X)) Y; have v := rk_sup_add_inf (copies g (d.down (e X))) (e Y)
  have bound (Z : K.Sub (α × κ)) := mul_le_mul_of_nonneg_left (rk_le_card Z) (sub_nonneg.2 one)
  have single := p.compare c d eq (e.on xd) xc le_rfl
  have b := bound (copies g (c.down X))
  simp only [rank, Nat.card_prod, Nat.cast_mul] at u v b bound
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [e.rk_eq Y, bound (copies g (c.down X) ⊔ Y), bound ⊥, congr((l - 1) * $(rk_bot (α := K.Sub (α × κ))))]
  · linarith [bound (copies g (c.down X) ⊓ Y), mul_le_mul_of_nonneg_left single (Nat.cast_nonneg (Nat.card α))]

end

variable [Complete K] [IsRich K] [Complete F] [IsRich F]

theorem Peak.exists_piece (p : Peak e M t V') (z : 0 ≤ t) (l : V' ≤ V) (s : S.Countable) (sub : S ⊆ H) (i : (H \ S).Infinite) (apart : Disjoint H T)
    (sub' : P ⊆ T) (m : On S M) (v : On S V) (v' : On S V') (x : On (S ∪ T) X) (h : Stable P a 0 X) :
    ∃ (Z : K.Sub κ) (B : F.Sub κ) (δ : ℝ), On (H ∪ T) Z ∧ On (H ∪ T) B ∧ Alike e H δ Z B ∧ Stable P a δ Z ∧
      (rk (M ⊓ e V) - rk (M ⊓ e V')) * (δ + 2 * Nat.card κ) + (rk (e X ⊓ (M ⊓ e V).pow κ) - rk (e X ⊓ (M ⊓ e V').pow κ)) ≤
        (2 * Nat.card κ + a) * (t * (rk V - rk V')) + 2 * (t * (a * rk V' - rk (X ⊓ V'.pow κ))) ∧
      ∀ ⦃α : Type⦄ [Finite α] ⦃g : α → Perm Site⦄ ⦃Y⦄, (∀ a, ∀ s ∈ H, g a s = s) → On Hᶜ Y →
        rk (copies g (e X) ⊓ Y ⊓ (M ⊓ e V).pow _) - rk (copies g (e X) ⊓ Y ⊓ (M ⊓ e V').pow _) ≤ (rk (M ⊓ e V) - rk (M ⊓ e V')) * rk (copies g B ⊓ Y) := by
  have a0 := slope_nonneg h
  have off : Disjoint P H := apart.symm.mono_left sub'
  have defect {V : K.Sub Unit} (v : On S V) : 0 ≤ a * rk V - rk (X ⊓ V.pow κ) := by linarith [h (On.compl v (off.mono_right sub))]
  have f := defect v'
  obtain eq | lt := (inf_le_inf_left M (e.mono l)).eq_or_lt
  · have := sub_nonneg.2 (rk_mono l)
    refine ⟨⊥, ⊥, 0, by simp, by simp, fun α _ g Y _ _ => ?_, fun B _ => by simpa [rk_bot] using mul_nonneg a0 (rk_nonneg B),
      by simp [eq]; positivity, by simp [eq]⟩
    simp [copies, rk_bot]
  obtain ⟨c, cn⟩ := exists_cancel_in (l.lt_of_ne fun k => lt.ne (by rw [k])) s v' v i
  obtain ⟨d, dn⟩ := exists_cancel_in lt s ((On _).inf m (e.on v')) ((On _).inf m (e.on v)) i
  have cH := cn.trans Set.sdiff_subset; have dH := dn.trans Set.sdiff_subset
  have xc := On.compl x (c.disjoint.symm.union_right (apart.mono_left cH))
  have xd := On.compl x (d.disjoint.symm.union_right (apart.mono_left dH))
  obtain ⟨r, eq⟩ : ∃ r, (rk (M ⊓ e V) - rk (M ⊓ e V')) * r = t * (rk V - rk V') := ⟨_, mul_div_cancel₀ _ d.pos.ne'⟩
  have one : 1 ≤ r := by simpa using p.compare c d eq (κ := Unit) (W := ⊤) (X := ⊤) (On _).top (On _).top (by simp)
  have stable := stable_down h c (off.mono_right (Set.union_subset sub cH)) xc
  have θ0 := div_nonneg f c.pos.le
  have θe := mul_div_cancel₀ (a * rk V' - rk (X ⊓ V'.pow κ)) c.pos.ne'
  generalize (a * rk V' - rk (X ⊓ V'.pow κ)) / _ = θ at *
  refine ⟨c.down X, d.down (e X), 2 * Nat.card κ * (r - 1) + rk (c.down X) - rk (d.down (e X)) + θ,
    c.on_down_of_subset (On.mono x (by gcongr)) (sub.trans (by simp)) (cH.trans (by simp)),
    d.on_down_of_subset (On.mono (e.on x) (by gcongr)) (sub.trans (by simp)) (dH.trans (by simp)),
    fun α _ g Y f y => (p.alike c d eq sub cH dH xc xd f y).trans (by gcongr ?_ * _; simpa), fun B b => ?_, ?_, fun α _ g Y f y => ?_⟩
  · have k := sub_nonneg.2 one
    linarith [stable b, p.compare c d eq (e.on xd) xc le_rfl, mul_le_mul_of_nonneg_left (rk_le_card (c.down X)) k,
      mul_nonneg k (Nat.cast_nonneg (Nat.card κ))]
  · have u := c.rk_down xc; have w := d.rk_down (e.on xd)
    rw [eq_div_iff c.pos.ne', excess_inf_pow_pow _ l] at u; rw [eq_div_iff d.pos.ne', excess_inf_pow_pow _ d.le] at w
    linarith [congr($eq * (2 * Nat.card κ + rk (c.down X) + θ)), congr(t * $u), congr(t * $θe), mul_nonneg z (defect v),
      mul_nonneg (mul_nonneg d.pos.le (sub_nonneg.2 one)) (add_nonneg (rk_nonneg (c.down X)) θ0)]
  · have yd := On.mono y (Set.compl_subset_compl.2 (Set.union_subset sub dH))
    rw [← excess_inf_pow_pow _ d.le, ← div_le_iff₀' d.pos, copies_down d fun a x m => f a x (Set.union_subset sub dH m),
      ← d.rk_down ((On _).inf (off_copies (fun a s m => f a s (dH m)) (e.on xd)) (On.mono yd (by simp)))]
    exact rk_mono (le_inf (d.down_mono inf_le_left) ((d.down_mono inf_le_right).trans (d.down_off yd).le))

end SteinbergRankThree.Descent.Matrices.Pieces
