import Gln.GaussianModel.Ramanujan.Module.ProductOfLines.Beilinson.Truncation

noncomputable section
namespace RamanujanBound.Lines
open CategoryTheory Limits Axes Axes.Large Real Box
open scoped ENNReal

variable {r : ℕ} {R : Type} [Ring R] [BigLength R] {A X V Y : (lines r).Large R}

theorem Box.hrank_le_comp {f : A ⟶ X} {g : X ⟶ V} (t : IsTri f g) {a n} (h : A.hl a n = 0) (e : Y ⟶ X) : hrank e a n ≤ hrank (e ≫ g) a n := by
  grw [hrank_le_comp_add t e, hrank_le_src f, h, add_zero]

theorem exists_esize_cone_le (r : ℕ) (c : ℤ) : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] {A X V A' X' V' K P Q : (lines r).Large R}
    {f : A ⟶ X} {g : X ⟶ V} {f' : A' ⟶ X'} {g' : X' ⟶ V'} {u : X ⟶ X'} {v : A ⟶ A'} {k : A' ⟶ K} {p : P ⟶ X} {q : X' ⟶ Q},
    IsTri f g → IsTri f' g' → BoxCohomologyVanishesAbove c 0 A → BoxCohomologyVanishesAbove c 0 A' → BoxCohomologyVanishesBelow c 1 V → BoxCohomologyVanishesBelow c 1 V' → BoxCohomologyVanishesBelow c 0 X → BoxCohomologyVanishesBelow c 0 X' →
    v ≫ f' = f ≫ u → IsTri v k → IsTri p u → IsTri u q → esize K ≤ C * ∑ a ∈ box r c, (hrank p a 0 + hrank q a 0) := by
  obtain ⟨C, l⟩ := exists_esize_le r c
  use C
  intro R _ _ A X V A' X' V' K P Q f g f' g' u v k p q t t' hA hA' hV hV' hX hX' sq tk tp tq
  have gA : BoxCohomologyVanishesBelow c 0 A := fun a m n l => zero₁ t.isExt (hV a m _ (by omega)) (hX a m n l)
  have gA' : BoxCohomologyVanishesBelow c 0 A' := fun a m n l => zero₁ t'.isExt (hV' a m _ (by omega)) (hX' a m n l)
  have gK : BoxCohomologyVanishesBelow c (-1) K := fun a m n l => zero₃ tk.isExt (gA' a m _ (by omega)) (gA a m _ (by omega))
  have hK : BoxCohomologyVanishesAbove c 0 K := fun a m n l => zero₃ tk.isExt (hA' a m n l) (hA a m _ (by omega))
  refine (l R K _ _ gK hK).trans (mul_le_mul_right (Finset.sum_le_sum fun a m => ?_) _)
  rw [tsum_eq_sum (s := {-1, 0}) fun n h => (show n < -1 ∨ 0 < n by grind).elim (gK a m n) (hK a m n), Finset.sum_pair (by decide)]
  gcongr
  · obtain ⟨e, te⟩ := tk.inv
    obtain ⟨d, td⟩ := te.inv
    obtain ⟨w, h⟩ := tp.lift (e ≫ f) (by rw [Category.assoc, ← sq, te.zero_assoc, zero_comp])
    grw [← zero_add (-1 : ℤ), ← cohomologyLength_shift₂, cohomologyLength_eq_hrank_add td, hrank_le_src d, cohomologyLength_shift₂, gA' a m _ (by decide), zero_add,
      hrank_le_comp t.inv.choose_spec (by simpa using hV a m (-1)) e, ← h, hrank_comp_le_right]
  · obtain ⟨e, te⟩ := tk.rot
    obtain ⟨S, s, ts⟩ := IsTri.cone (v ≫ f')
    obtain ⟨w, _, o, h, -⟩ := tk.exists_octahedron t' ts
    obtain ⟨_, w', o', -, h'⟩ := t.exists_octahedron tq (sq ▸ ts)
    grw [cohomologyLength_eq_hrank_add te, hrank_le_tgt e, cohomologyLength_shift₂, hA a m _ (by decide), add_zero,
      hrank_le_comp o.inv.choose_spec (by simpa using hV' a m (-1)) k, h, hrank_comp_le_right, hrank_le_comp o' (hV a m 0 one_pos) s, h']

variable (r R) in
def standard : Slicing ((lines r).Mod R) :=
  have cut (j : ℤ) (E : (lines r).Mod R) : ∃ A B : (lines r).Mod R, IsExt A E B ∧ BoxCohomologyVanishesAbove 0 j A.obj ∧ BoxCohomologyVanishesBelow 0 (j + 1) B.obj := by
    obtain ⟨A, V, _, _, t, h, k⟩ := exists_trunc 0 j E.obj
    have f : isFin _ A := isFin_of_le (c := 0) E.property fun a m n => by rw [cohomologyLength_trunc_left t.isExt h k m]; split_ifs <;> simp
    exact ⟨⟨A, f⟩, ⟨V, t.isExt.fin₃ f E.property⟩, FinPart.isExt_iff.2 t.isExt, h, k⟩
  have perp {j : ℤ} {A B : (lines r).Mod R} (h : BoxCohomologyVanishesAbove 0 j A.obj) (k : BoxCohomologyVanishesBelow 0 (j + 1) B.obj) : Perp A B :=
    FinPart.perp_iff.2 (h.perp k (lt_add_one j))
  have retract {A B : (lines r).Mod R} {f : A ⟶ B} {g} (h : f ≫ g = 𝟙 A) {a n} (k : B.obj.hl a n = 0) : A.obj.hl a n = 0 := by
    have : f.hom ≫ g.hom = 𝟙 _ := congr($(h).hom)
    grw [← nonpos_iff_eq_zero, hl, ← this, hrank_comp_le_right, hrank_le_src, k]
  { below θ E := BoxCohomologyVanishesAbove 0 ⌊θ / π⌋ E.obj
    above θ E := BoxCohomologyVanishesBelow 0 (⌊θ / π⌋ + 1) E.obj
    below_iff := @fun θ E => ⟨fun h _ => perp h, fun p a m n l =>
      have ⟨_, B, ⟨_, _, t⟩, h, k⟩ := cut ⌊θ / π⌋ E
      retract (t.lift (𝟙 E) (p B k _)).choose_spec (h a m n l)⟩
    above_iff := @fun θ E => ⟨fun k _ h => perp h k, fun p a m n l =>
      have ⟨A, _, ⟨_, _, t⟩, h, k⟩ := cut ⌊θ / π⌋ E
      retract (t.desc (𝟙 E) (p A h _)).choose_spec (k a m n l)⟩
    below_mono h _ a m n l := h a m n (lt_of_le_of_lt (by gcongr) l)
    below_shift_one := @fun θ E => by
      have e (a n) : (E⟦(1 : ℤ)⟧).obj.hl a n = E.obj.hl a (n + 1) := by rw [cohomologyLength_congr₂ (FinPart.shiftIso E 1), cohomologyLength_shift₂]
      simp only [BoxCohomologyVanishesAbove, e, add_div, div_self pi_ne_zero, Int.floor_add_one]
      exact forall₂_congr fun a _ => (Equiv.addRight 1).forall_congr (by simp)
    exists_cut _ := cut _
    exists_below E := have ⟨_, k, _, h⟩ := exists_bounds E.property 0; ⟨k * π, by simpa⟩
    exists_above E := have ⟨j, _, h, _⟩ := exists_bounds E.property 0; ⟨(j - 1) * π, by simpa⟩ }

theorem standard_below {θ : ℝ} {E : (lines r).Mod R} :
    (standard r R).below θ E ↔ ∀ a ∈ box r 0, ∀ n : ℤ, θ < n * π → E.obj.hl a n = 0 := by
  simp only [standard, BoxCohomologyVanishesAbove, Int.floor_lt, div_lt_iff₀ pi_pos]

theorem standard_above {θ : ℝ} {E : (lines r).Mod R} :
    (standard r R).above θ E ↔ ∀ a ∈ box r 0, ∀ n : ℤ, n * π ≤ θ → E.obj.hl a n = 0 := by
  simp only [standard, BoxCohomologyVanishesBelow, Int.lt_add_one_iff, Int.le_floor, le_div_iff₀ pi_pos]

end RamanujanBound.Lines
