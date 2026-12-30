import Gln.GaussianModel.FormsAsCovers.ShearedStability.Deformation

noncomputable section
namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] {σ : Stability D} {δ δ' : D → ℝ} {A B C E X Y Z A' B' E' : D} {a b c c' β s : ℝ}

structure Splits (σ : Stability D) (A E B : D) : Prop where
  isExt : IsExt A E B
  below : σ.below (π / 2) A
  above : σ.above (-(π / 2)) B

def Floor (σ : Stability D) (δ : D → ℝ) (b : ℝ) (E : D) : Prop := ∀ ⦃A B⦄, Splits σ A E B → -b ≤ δ A

def Ceil (σ : Stability D) (δ : D → ℝ) (c : ℝ) (E : D) : Prop := ∀ ⦃A B⦄, Splits σ A E B → δ B ≤ c

namespace Splits

theorem left (t : Splits σ A E B) (h : σ.above (-(π / 2)) E) : InHeart σ A := ⟨t.1.above₁ h t.3, t.2⟩
theorem right (t : Splits σ A E B) (h : σ.below (π / 2) E) : InHeart σ B := ⟨t.3, t.1.below₃ t.2 h⟩
theorem top (h : σ.below (π / 2) E) : Splits σ E E 0 := ⟨.id_zero _ (isZero_zero _), h, .zero (isZero_zero _)⟩
theorem bot (h : σ.above (-(π / 2)) E) : Splits σ 0 E E := ⟨.zero_id (isZero_zero _) _, .zero (isZero_zero _), h⟩

theorem cut (σ : Stability D) (θ : ℝ) (E : D) (l : -(π / 2) ≤ θ := by angles) (l' : θ ≤ π / 2 := by angles) :
    Splits σ (σ.lo θ E) E (σ.hi θ E) := ⟨σ.isExt θ E, (σ.below_lo θ E).mono l', (σ.above_hi θ E).mono l⟩

end Splits

theorem heart_rank_nonneg [IsTriangulated D] (h : InHeart σ E) : 0 ≤ rank σ E := rank_eq_proj σ ▸ σ.proj_nonneg (Between.mono h)

theorem Floor.mono (h : Floor σ δ b E) (l : b ≤ c := by linarith) : Floor σ δ c E := fun _ _ t => by linarith [h t]
theorem Ceil.mono (h : Ceil σ δ b E) (l : b ≤ c := by linarith) : Ceil σ δ c E := fun _ _ t => (h t).trans l
theorem Floor.of_iso (h : Floor σ δ b E) (e : E ≅ X) : Floor σ δ b X := fun _ _ t => h ⟨t.1.iso₂ e.symm, t.2, t.3⟩
theorem Ceil.of_iso (h : Ceil σ δ b E) (e : E ≅ X) : Ceil σ δ b X := fun _ _ t => h ⟨t.1.iso₂ e.symm, t.2, t.3⟩
theorem Floor.ceil (h : Floor σ δ b E) (add : TriAdditive δ) : Ceil σ δ (b + δ E) E := fun _ _ t => by linarith [h t, add t.1]
theorem Ceil.floor (h : Ceil σ δ c E) (add : TriAdditive δ) : Floor σ δ (c - δ E) E := fun _ _ t => by linarith [h t, add t.1]

theorem Ceil.of_below (add : TriAdditive δ) (h : σ.below (-(π / 2)) E) : Ceil σ δ 0 E :=
  fun _ _ t => (add.zero ((t.1.below₃ t.2 h).isZero t.3)).le

theorem Floor.of_above (add : TriAdditive δ) (h : σ.above (π / 2) E) : Floor σ δ 0 E :=
  fun _ _ t => by rw [add.zero (t.2.isZero (t.1.above₁ h t.3)), neg_zero]

variable [IsTriangulated D]

theorem _root_.RamanujanBound.IsExt.sum (t : IsExt A E B) (t' : IsExt A' E' B') : ∃ Y, IsExt (A ⊞ A') (E ⊞ E') Y ∧ IsExt B Y B' := by
  obtain ⟨f, _, t⟩ := t
  obtain ⟨f', _, t'⟩ := t'
  obtain ⟨u, e, x⟩ := nine (.biprod _ _) (.biprod _ _) (biprod.inl_map f f')
  obtain rfl : u = f' := by simpa using biprod.inr ≫= e
  exact ⟨_, ext_cone (biprod.map f u), x.of_iso t.coneIso (.refl _) t'.coneIso⟩

theorem Splits.sum (t : Splits σ A E B) (t' : Splits σ A' E' B') : ∃ Y, Splits σ (A ⊞ A') (E ⊞ E') Y ∧ IsExt B Y B' :=
  have ⟨Y, u, v⟩ := t.1.sum t'.1; ⟨Y, ⟨u, t.2.biprod t'.2, v.above₂ t.3 t'.3⟩, v⟩

theorem Splits.exists_parts (s : Splits σ A Y B) (t : IsExt X Y Z) :
    ∃ A₁ B₁ A₂ B₂, Splits σ A₁ X B₁ ∧ Splits σ A₂ Z B₂ ∧ IsExt B₁ B B₂ := by
  obtain ⟨⟨f, g, u⟩, a, b⟩ := s
  obtain ⟨f', g', t⟩ := t
  have c := σ.cuts (-(π / 2)) (cone (f ≫ g'))
  obtain ⟨A₂, p, q⟩ := (ext_cone (f ≫ g')).assoc' c.1
  obtain ⟨B₁, p', q'⟩ := ((ext_cone (f' ≫ g)).iso₃ (cross u t).some).assoc' c.1
  exact ⟨_, B₁, A₂, _, ⟨p'.inv, c.2.shift _, q'.above₁ b c.3⟩, ⟨q, p.below₂ a c.2.mono, c.3⟩, q'⟩

theorem Ceil.ext (add : TriAdditive δ) (t : IsExt X Y Z) (h : Ceil σ δ c X) (k : Ceil σ δ c' Z) : Ceil σ δ (c + c') Y := fun _ _ s =>
  have ⟨_, _, _, _, p, q, e⟩ := s.exists_parts t; add e ▸ add_le_add (h p) (k q)

theorem Floor.ext (add : TriAdditive δ) (t : IsExt X Y Z) (h : Floor σ δ c X) (k : Floor σ δ c' Z) : Floor σ δ (c + c') Y :=
  ((Ceil.ext add t (h.ceil add) (k.ceil add)).floor add).mono (by linarith [add t])

theorem Floor.sub (h : Floor σ δ b Y) (t : IsExt X Y Z) (z : σ.above (-(π / 2)) Z) : Floor σ δ b X := fun _ _ s =>
  have ⟨_, u, v⟩ := s.1.assoc t; h ⟨u, s.2, v.above₂ s.3 z⟩

theorem Ceil.quot (h : Ceil σ δ b Y) (t : IsExt X Y Z) (x : σ.below (π / 2) X) : Ceil σ δ b Z := fun _ _ s =>
  have ⟨_, u, v⟩ := t.assoc' s.1; h ⟨v, u.below₂ x s.2, s.3⟩

theorem floor_lo (add : TriAdditive δ) : Floor σ δ b (σ.lo (π / 2) E) ↔ Floor σ δ b E :=
  ⟨fun h => (h.ext add (σ.isExt _ E) (.of_above add (σ.above_hi ..))).mono, fun h => h.sub (σ.isExt _ E) (σ.above_hi ..).mono⟩

theorem Ceil.of_biprod (add : TriAdditive δ) (h : Ceil σ δ c (X ⊞ Y)) : ∃ b, Ceil σ δ b X ∧ Ceil σ δ (c - b) Y := by
  have k {A B A' B'} (s : Splits σ A X B) (t : Splits σ A' Y B') : δ B ≤ c - δ B' := by
    obtain ⟨_, u, v⟩ := s.sum t; linarith [h u, add v]
  let S := {x | ∃ A B, Splits σ A X B ∧ δ B = x}
  refine ⟨sSup S, fun A B s => le_csSup ⟨_, fun _ ⟨_, _, s, e⟩ => e ▸ k s (.cut σ 0 Y)⟩ ⟨A, B, s, rfl⟩, fun _ _ t => ?_⟩
  exact le_sub_comm.1 (csSup_le ⟨_, _, _, .cut σ 0 X, rfl⟩ fun _ ⟨_, _, s, e⟩ => e ▸ k s t)

theorem Ceil.exists_best (add : TriAdditive δ) (h : Ceil σ δ c E) (p : 0 < s) : ∃ A B, Splits σ A E B ∧ Ceil σ δ s A ∧ Floor σ δ s B := by
  let S := {x | ∃ A B, Splits σ A E B ∧ δ B = x}
  obtain ⟨_, ⟨A, B, t, rfl⟩, l⟩ := exists_lt_of_lt_csSup (s := S) ⟨_, _, _, .cut σ 0 E, rfl⟩ (sub_lt_self (sSup S) p)
  have k : Ceil σ δ (sSup S) E := fun A B t => le_csSup ⟨c, fun _ ⟨_, _, t, e⟩ => e ▸ h t⟩ ⟨A, B, t, rfl⟩
  have := add t.1
  exact ⟨A, B, t, (((k.floor add).sub t.1 t.3).ceil add).mono, ((k.quot t.1 t.2).floor add).mono⟩

theorem Steep.bottom (h : Steep σ δ β) (e : σ.Between (-(π / 2) - β) (-(π / 2) + β) E) (add : TriAdditive δ) : β * σ.mass E ≤ -δ E := by
  simpa [add.shift_neg_one] using h (e.shift (-1))

theorem Steep.ceil (h : Steep σ δ β) (add : TriAdditive δ) (p : 0 ≤ β) (e : σ.below (-(π / 2) + β) E) : Ceil σ δ 0 E := fun _ B t => by
  linarith [h.bottom ⟨t.3.mono, t.1.below₃ t.2 e⟩ add, mul_nonneg p (σ.mass_nonneg B)]

theorem mul_mass_le_rank (l : β ∈ Icc 0 1) (h : σ.Between (-(π / 2) + β) (π / 2 - β) E) : β * σ.mass E ≤ 2 * rank σ E := by
  have := l.1
  have k := σ.mass_mul_cos_le (θ := 0) (w := π / 2 - β) h.mono (by angles)
  have s : β ≤ 2 * sin β := by nlinarith [sin_ge_sub_cube l.1, l.2, mul_nonneg l.1 l.1, mul_nonneg l.1 (sub_nonneg.2 l.2)]
  rw [cos_pi_div_two_sub, ← rank_eq_proj] at k
  nlinarith [σ.mass_nonneg E]

theorem Steep.mass_le (h : Steep σ δ β) (add : TriAdditive δ) (l : β ∈ Icc 0 1) (e : InHeart σ E) (f : Floor σ δ b E) (g : Ceil σ δ c E) :
    β * σ.mass E ≤ b + c + 2 * rank σ E := by
  have := l.1; have := l.2; have := pi_gt_three
  have t := Splits.cut σ (π / 2 - β) E
  have u := Splits.cut σ (-(π / 2) + β) (σ.lo (π / 2 - β) E)
  have v := t.left e.1
  rw [← σ.mass_lo_add_hi (π / 2 - β) E, ← σ.mass_lo_add_hi (-(π / 2) + β) (σ.lo (π / 2 - β) E)]
  linarith [g t, f.sub t.1 t.3 u, h (e.2.between_hi (π / 2 - β)).mono, h.bottom (v.1.between_lo (-(π / 2) + β)).mono add,
    mul_mass_le_rank l (σ.between_slice _ _ E), rank_additive σ t.1, rank_additive σ u.1, heart_rank_nonneg (t.right e.2),
    heart_rank_nonneg (u.left v.1)]

theorem Steep.ceil_mass (h : Steep σ δ β) (t : IsTest σ δ a) (p : 0 ≤ a) (l : β ∈ Ioc 0 1) (E : D) : Ceil σ δ (2 * a / β * σ.mass E) E := by
  have := l.1; have := l.2; have := pi_gt_three
  rw [← σ.mass_lo_add_hi (π / 2 - β) E, mul_add]
  refine Ceil.ext t.1 (σ.isExt (π / 2 - β) E) ?_ fun A B s => ?_
  · refine (Ceil.ext (c' := 2 * a / β * σ.mass (σ.lo (π / 2 - β) E)) t.1 (σ.isExt (-(π / 2)) _) (.of_below t.1 (σ.below_lo ..)) fun A B s => ?_).mono
    have e := σ.between_slice (-(π / 2)) (π / 2 - β) E
    have u := Splits.cut σ (-(π / 2) + β) B
    have m : β * σ.mass (σ.hi (-(π / 2) + β) B) ≤ 2 * σ.mass (σ.lo (π / 2 - β) E) := by
      linarith [mul_mass_le_rank (Ioc_subset_Icc_self l) ((s.1.below₃ s.2 e.2).between_hi _), rank_additive σ s.1, rank_additive σ u.1,
        heart_rank_nonneg (s.left e.1), heart_rank_nonneg (u.left s.3), (isTest_rank σ).le (σ.slice (-(π / 2)) (π / 2 - β) E),
        σ.mass_hi_le (-(π / 2)) (σ.lo (π / 2 - β) E)]
    have k : δ B ≤ a * σ.mass (σ.hi (-(π / 2) + β) B) := by
      linarith [t.1 u.1, t.le (σ.hi (-(π / 2) + β) B), h.ceil t.1 l.1.le (σ.below_lo _ B) (.bot (s.3.lo _))]
    rw [div_mul_eq_mul_div, le_div_iff₀ l.1]
    linear_combination β * k + a * m
  · have k : δ B ≤ a * σ.mass (σ.hi (π / 2 - β) E) := by
      linarith [t.1 s.1, t.le (σ.hi (π / 2 - β) E), h ⟨s.1.above₁ (σ.above_hi ..) s.3, s.2.mono⟩, mul_nonneg l.1.le (σ.mass_nonneg A)]
    exact k.trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ l.1).2 (by nlinarith)) (by simp))

theorem Steep.floor_mass (h : Steep σ δ β) (t : IsTest σ δ a) (p : 0 ≤ a) (l : β ∈ Ioc 0 1) (E : D) :
    Floor σ δ ((2 * a / β + a) * σ.mass E) E := ((h.ceil_mass t p l E).floor t.1).mono (by linarith [t.ge E])

theorem Steep.tilt (h : Steep σ δ β) (l : |s| ≤ β / 2) : Steep σ (fun E => δ E - s * rank σ E) (β / 2) := fun E e => by
  have := abs_nonneg s
  linarith [h e.mono, ((isTest_rank σ).const_mul s).le E, mul_le_mul_of_nonneg_right l (σ.mass_nonneg E)]

end FormsAsCovers.Shear
