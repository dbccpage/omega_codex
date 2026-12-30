import Gln.GaussianModel.Varieties.Rounding.Sections
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.RankInHeart
import Gln.GaussianModel.Ramanujan.Module.RoughAngles

noncomputable section
namespace GaussianVarieties.Round
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Lines RamanujanBound.Slicing Finset Real FormsAsCovers.Hall.Angles
variable {r : ℕ} {R : Type} [Ring R] [BigLength R] (s : Scale r) {X Y : (lines r).Mod R} {a : Fin r → ℤ} {j k : ℤ}

abbrev Ψ (α : ℝ) : (lines r).Mod R ⥤ Centred (s.lines R) α := cohomology (s.lines R) α

theorem exact_Ψ (α) : Exact (Ψ (R := R) s α) := fun _ _ _ _ _ t => (((s.lines R).rankFn α).exact t).trans (by simp [len_cohomology])

instance instLinearRatCentredModForallFinIntMvPolynomialProdOfNatNatSubmoduleLinesLinesOfAlgebra [Algebra ℚ R] (α) : Linear ℚ (Centred (s.lines R) α) := inferInstanceAs (Linear ℚ ((s.lines R).Heart _))

def level (a : Fin r → ℤ) : ℤ := ∑ i, if a i ≤ 0 then 1 else 0

theorem level_nonneg (a : Fin r → ℤ) : 0 ≤ level a := sum_nonneg (by grind)
theorem level_le (a : Fin r → ℤ) : level a ≤ r := (sum_le_card_nsmul _ _ 1 (by grind)).trans (by simp)

theorem level_anti (k : ℤ) (a b : Fin r → ℤ) (m n : ℤ) (h : a ≤ b) (_ : n ≤ m) : level a ≤ k → level b ≤ k := (sum_le_sum fun i _ => by grind [h i]).trans

theorem level_add (a : Fin r → ℤ) (i n) : level (a + Pi.single i n) = level a + (if a i + n ≤ 0 then 1 else 0) - if a i ≤ 0 then 1 else 0 := by
  rw [add_sub_assoc, ← sub_eq_iff_eq_add', level, level, ← sum_sub_distrib, Fintype.sum_eq_single i] <;> simp +contextual

theorem box_induction {P : (Fin r → ℤ) → Prop} {d : ℤ} (hd : d = 1 ∨ d = -1) (base : ∀ a ∈ box r 0, P a)
    (step : ∀ a i, 0 < d * (2 * a i - 1) → P a → P (a + Pi.single i (-d)) → P (a + Pi.single i d)) (a) (h : ∀ i, -1 ≤ d * (2 * a i - 1)) : P a := by
  induction a using (InvImage.wf (fun (a : Fin r → ℤ) i => (d * (2 * a i - 1) + 1).toNat) wellFounded_lt).induction with | _ a ih
  by_cases! m : ∀ i, a i = 0 ∨ a i = 0 + 1; · exact base a (mem_box.2 m)
  obtain ⟨i, m⟩ := m
  have := h i
  convert step (a - Pi.single i d) i ?_ (ih _ (Pi.lt_def.2 ⟨fun j => ?_, i, ?_⟩) fun j => ?_) (ih _ (Pi.lt_def.2 ⟨fun j => ?_, i, ?_⟩) fun j => ?_)
  · simp
  all_goals rcases hd with rfl | rfl <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply] <;> grind

theorem below_of_levels (b : s.b₀ = 1) (j : ℤ) (h : ∀ a ∈ box r 0, ∀ n, level a + j < n → X.obj.hl a n = 0) : (s.lines R).below (j * π + 1) X := by
  refine s.below_of_box (j := j) (fun a m n l => ?_) (by linarith [s.le])
  rw [mem_box, b] at m
  refine box_induction (.inl rfl) h (fun a i p x y n l => nonpos_iff_eq_zero.1 ((Box.cohomologyLength_add_single_le ..).trans ?_)) a (by grind) n (by rwa [show level a = 0 from sum_eq_zero (by grind), zero_add])
  rw [level_add] at l y; rw [sub_eq_add_neg, ← Pi.single_neg, x _ (by grind), y _ (by grind)]; simp

theorem above_of_levels [NeZero r] (j : ℤ) (h : ∀ a ∈ box r 0, ∀ n, n < level a + j → X.obj.hl a n = 0) : (s.lines R).above (j * π) X := by
  refine BoxCohomologyVanishesBelow.above (c := -1) (j := r + j) (fun a m n l => ?_) ?_
  · rw [mem_box] at m
    refine box_induction (.inr rfl) h (fun a i p x y n l => ?_) a (by grind) n (by rwa [level, sum_ite_of_true (by grind), ← cast_card, card_fin])
    rw [level_add] at l y; rw [neg_neg] at y; rw [Pi.single_neg, ← sub_eq_add_neg, ← nonpos_iff_eq_zero]
    grw [Box.cohomologyLength_sub_single_le, x _ (by grind), y _ (by grind)]; simp
  · have := mul_lt_mul_of_pos_left (Complex.neg_pi_lt_arg (1 + (-1 : ℤ) - s.point)) (Nat.cast_pos.2 (NeZero.pos r))
    push_cast at *; linarith

def OnLevel (k : ℤ) (X : (lines r).Mod R) : Prop := ∀ a ∈ box r 0, level a ≠ k → ∀ n, X.obj.hl a n = 0

theorem exists_truncation (c j : ℤ) (X : (lines r).Mod R) : ∃ A V, IsExt A X V ∧
    ∀ a ∈ box r c, ∀ n, A.obj.hl a n = (if n ≤ j then X.obj.hl a n else 0) ∧ V.obj.hl a n = if n ≤ j then 0 else X.obj.hl a n := by
  obtain ⟨A, V, _, _, t, a, b⟩ := exists_trunc c j X.obj
  have f : isFin _ A := Box.isFin_of_le X.2 fun _ m n => by rw [cohomologyLength_trunc_left t.isExt a b m]; split_ifs <;> simp
  exact ⟨⟨A, f⟩, ⟨V, t.isExt.fin₃ f X.2⟩, FinPart.isExt_iff.2 t.isExt, fun _ m n => ⟨cohomologyLength_trunc_left t.isExt a b m n, cohomologyLength_trunc_right t.isExt a b m n⟩⟩

def share (a : Fin r → ℤ) : ℝ := (weight (fun _ => s.point) a).re

variable [NeZero r]

theorem OnLevel.rk (b : s.b₀ = 1) (h : OnLevel k X) : (s.lines R).rk 0 X = ∑ a ∈ box r 0, (-1) ^ k * share s a * (X.obj.hl a k).toReal := by
  obtain ⟨A, V, t, e⟩ := exists_truncation 0 k X
  obtain ⟨A', V', t', e'⟩ := exists_truncation 0 (k - 1) A
  unfold OnLevel at h
  have := two_le_pi
  have lo := below_of_levels (X := A') s b (-1) (by grind); have hi := above_of_levels (X := V) s 1 (by grind)
  have mid := Between.mk (above_of_levels (X := V') s 0 (by grind)) (below_of_levels s b 0 (by grind))
  rw [(s.lines R).rk_cuts (a := 1) ⟨t, t'.below₂ lo.mono mid.2.mono, hi.mono⟩, (s.lines R).rk_cuts (a := 0) ⟨t', lo.mono, mid.1.mono⟩,
    Stability.rk_of_below _ lo, Stability.rk_of_above _ hi, Stability.rk_eq_proj _ mid.mono]
  simp only [Stability.proj, cos_zero, sin_zero, one_mul, zero_mul, zero_add, add_zero, Scale.lines, stab_Z, hilb, Complex.re_sum, Complex.re_mul_ofReal]
  refine sum_congr rfl fun a m => ?_
  rw [Large.chi, finsum_eq_single _ k fun n l => by simp [show V'.obj.hl a n = 0 by grind], show V'.obj.hl a k = X.obj.hl a k by grind, share]; ring

theorem OnLevel.rank (b : s.b₀ = 1) (h : OnLevel k X) (h' : OnLevel k Y) (f : X ⟶ Y) :
    rank ((Ψ s 0).map f) = ∑ a ∈ box r 0, (-1) ^ k * share s a * rank ((Γ _ R a k).map f) := by
  let δ {X Y : (lines r).Mod R} (f : X ⟶ Y) := RamanujanBound.rank ((Ψ s 0).map f) - ∑ a ∈ box r 0, (-1) ^ k * share s a * RamanujanBound.rank ((Γ _ R a k).map f)
  have step {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z} (t : IsTri f g) (h : OnLevel k Y) : δ f + δ g = 0 := by
    have := h.rk s b
    simp only [← len_cohomology, ← len_Γ, ← exact_Ψ s 0 t, ← exact_Γ _ _ t, mul_add, sum_add_distrib] at this
    simp only [δ]; linarith
  refine sub_eq_zero.1 (show δ f = 0 from ?_)
  obtain ⟨n, l⟩ : ∃ n : ℕ, BoxCohomologyVanishesAbove 0 (k - 1 + n) X.obj := let ⟨_, n, _, h⟩ := Box.exists_bounds X.2 0; ⟨(n + 1 - k).toNat, fun a m j l => h a m j (by omega)⟩
  induction n generalizing X Y with
  | zero =>
    have z {C} [Category C] [Abelian C] [SemiLength C] {X Y : C} (f : X ⟶ Y) (h : len X = 0) := ((rank_le_src f).trans h.le).antisymm (rank_nonneg f)
    have := two_le_pi; have lo := below_of_levels (X := X) s b (-1) (by unfold OnLevel BoxCohomologyVanishesAbove at *; grind)
    exact sub_eq_zero.2 ((z _ ((len_cohomology ..).trans (Stability.rk_of_below _ lo))).trans
      (sum_eq_zero fun a m => mul_eq_zero_of_right _ (z _ (by simp [len_Γ, l a m k]))).symm)
  | succ n ih =>
    obtain ⟨Z, _, t⟩ := IsTri.cone f
    obtain ⟨_, t'⟩ := t.rot; obtain ⟨g, t''⟩ := t'.rot
    have sh {X : (lines r).Mod R} (h : OnLevel k X) : OnLevel k (X⟦(1 : ℤ)⟧) := fun a m e n => (cohomologyLength_shift₃ ..).trans (h a m e _)
    linarith [step t h', step t' fun a m e n => Box.zero₃ (FinPart.isExt_iff.1 t.isExt) (h' a m e _) (h a m e _), step t'' (sh h),
      ih (sh h) (sh h') g fun a m j e => (cohomologyLength_shift₃ ..).trans (l a m _ (by omega))]

theorem rk_le_hsum (X : (lines r).Mod R) (l : ℕ) {α c : ℝ} (lo : (r - l) * π ≤ α) (hi : α + π / 2 ≤ -s.ε)
    (h : ∀ A : (lines r).Mod R, BoxCohomologyVanishesBelow s.far (-l) A.obj → BoxCohomologyVanishesAbove s.far (-1) A.obj →
      (∀ a ∈ box r s.far, ∀ n, A.obj.hl a n = (Set.Icc (-l : ℤ) (-1)).indicator (X.obj.hl a) n) → (s.lines R).mass A ≤ c) : (s.lines R).rk α X ≤ c := by
  obtain ⟨A, V, t, e⟩ := exists_truncation s.far (-1) X
  obtain ⟨A', V', t', e'⟩ := exists_truncation s.far (-l - 1) A
  have := s.pos
  have a : (s.lines R).above (-s.ε) V := upper_obj.1 (s.upper_of_box (j := 0) (by unfold BoxCohomologyVanishesBelow; grind))
  have b : (s.lines R).below (α - π / 2) A' := BoxCohomologyVanishesAbove.below (c := s.far) (j := -l - 1) (by unfold BoxCohomologyVanishesAbove; grind) (by grw [Complex.arg_le_pi]; angles)
  grw [Stability.rk_le₂ _ t, Stability.rk_le₂ _ t', Stability.rk_of_above _ a, Stability.rk_of_below _ b, zero_add, add_zero, Stability.rk_le_mass]
  exact h _ (by unfold BoxCohomologyVanishesBelow; grind) (by unfold BoxCohomologyVanishesAbove; grind) (by unfold Set.indicator; grind)

end GaussianVarieties.Round
