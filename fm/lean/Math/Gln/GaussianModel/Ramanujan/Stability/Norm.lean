import Gln.GaussianModel.Ramanujan.Stability.Defs

namespace RamanujanBound
open CategoryTheory Limits ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {D' : Type*} [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  {A B C : D}

namespace TriAdditive
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] {Z Z' : D → M}

theorem zero (h : TriAdditive Z) (k : IsZero A) : Z A = 0 := by simpa using h (.id_zero A k)

theorem iso (h : TriAdditive Z) (e : A ≅ B) : Z A = Z B := by
  rw [h ((IsExt.id_zero A (isZero_zero D)).iso₂ e), h.zero (isZero_zero D), add_zero]

theorem shift_one (h : TriAdditive Z) (A : D) : Z (A⟦(1 : ℤ)⟧) = -Z A :=
  eq_neg_of_add_eq_zero_right ((h (IsExt.id_zero A (isZero_zero D)).rot).symm.trans (h.zero (isZero_zero D)))

theorem shift (h : TriAdditive Z) (A : D) (n : ℤ) : Z (A⟦n⟧) = n.negOnePow • Z A := by
  have s (n m : ℤ) (e : n + 1 = m) : Z (A⟦m⟧) = -Z (A⟦n⟧) := (h.iso ((shiftFunctorAdd' D n 1 m e).app A)).trans (h.shift_one _)
  refine Int.induction_on n (by simpa using h.iso ((shiftFunctorZero D ℤ).app A)) (fun n i => ?_) fun n i => ?_
  · simp [s n _ rfl, i, Int.negOnePow_succ]
  · rw [← neg_inj, ← s _ (-n) (by ring), Int.negOnePow_sub]; simpa using i

theorem shift_neg_one (h : TriAdditive Z) (A : D) : Z (A⟦(-1 : ℤ)⟧) = -Z A := by simp [h.shift]

theorem biprod (h : TriAdditive Z) (A B : D) : Z (A ⊞ B) = Z A + Z B := h (.biprod A B)

theorem add (h : TriAdditive Z) (h' : TriAdditive Z') : TriAdditive fun E => Z E + Z' E := fun _ _ _ t => by simp only [h t, h' t]; abel

theorem sub (h : TriAdditive Z) (h' : TriAdditive Z') : TriAdditive fun E => Z E - Z' E := fun _ _ _ t => by simp only [h t, h' t]; abel

theorem map (h : TriAdditive Z) (f : M →+ N) : TriAdditive fun E => f (Z E) := fun _ _ _ t => by simp [h t]

theorem const_mul {R : Type*} [Ring R] {Z : D → R} (h : TriAdditive Z) (c : R) : TriAdditive fun E => c * Z E := h.map (.mulLeft c)

theorem sum {ι : Type*} {Z : ι → D → M} (h : ∀ i, TriAdditive (Z i)) (s : Finset ι) : TriAdditive fun E => ∑ i ∈ s, Z i E :=
  fun _ _ _ t => by simp only [h _ t, Finset.sum_add_distrib]

theorem comp (h : TriAdditive Z) (F : D' ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] : TriAdditive fun E => Z (F.obj E) := fun _ _ _ t => h (t.map F)

end TriAdditive

variable {μ : D → ℝ} {f : A ⟶ B} {g : B ⟶ C} {δ ε : ℝ}

namespace IsNorm

theorem zero (h : IsNorm μ) (k : IsZero A) : μ A = 0 := h.eq_zero.2 k

theorem iso (h : IsNorm μ) (e : A ≅ B) : μ A = μ B := by
  have k {A B : D} (e : A ≅ B) : μ B ≤ μ A := by simpa [h.zero (isZero_zero D)] using h.le_add ((IsExt.id_zero A (isZero_zero D)).iso₂ e)
  exact (k e.symm).antisymm (k e)

theorem shift (h : IsNorm μ) (A : D) (n : ℤ) : μ (A⟦n⟧) = μ A := by
  have s (n m : ℤ) (e : n + 1 = m) : μ (A⟦m⟧) = μ (A⟦n⟧) := (h.iso ((shiftFunctorAdd' D n 1 m e).app A)).trans (h.shift_one _)
  exact Int.induction_on n (h.iso ((shiftFunctorZero D ℤ).app A)) (fun n => (s n _ rfl).trans) fun n => (s _ (-n) (by ring)).symm.trans

theorem le₁ (h : IsNorm μ) (t : IsExt A B C) : μ A ≤ μ B + μ C := by simpa [h.shift, add_comm] using h.le_add t.inv

theorem le₃ (h : IsNorm μ) (t : IsExt A B C) : μ C ≤ μ A + μ B := by simpa [h.shift, add_comm] using h.le_add t.rot

theorem nonneg (h : IsNorm μ) (A : D) : 0 ≤ μ A := by linarith [h.le₃ (.id_zero A (isZero_zero D)), h.zero (isZero_zero D)]

theorem pos (h : IsNorm μ) (k : ¬ IsZero A) : 0 < μ A := (h.nonneg A).lt_of_ne' (mt h.eq_zero.1 k)

theorem isZero (h : IsNorm μ) (k : μ A ≤ 0) : IsZero A := h.eq_zero.1 (k.antisymm (h.nonneg A))

theorem coneLE_iff (h : IsNorm μ) (t : IsTri f g) : ConeLE μ f δ ↔ μ C ≤ δ :=
  ⟨fun ⟨_, _, k, l⟩ => (h.iso (t.cone_unique k).choose).trans_le l, fun l => ⟨C, g, t, l⟩⟩

theorem coneLE_iff' (h : IsNorm μ) (t : IsTri f g) : ConeLE μ g δ ↔ μ A ≤ δ := by rw [h.coneLE_iff t.rot.choose_spec, h.shift]

theorem coneLE_of_isIso (h : IsNorm μ) (f : A ⟶ B) [i : IsIso f] : ConeLE μ f 0 :=
  have ⟨C, g, t⟩ := IsTri.cone f; ⟨C, g, t, (h.zero (t.isIso_left.1 i)).le⟩

theorem isIso_of_coneLE (h : IsNorm μ) (k : ∀ ε > 0, ConeLE μ f ε) : IsIso f :=
  have ⟨_, _, t⟩ := IsTri.cone f; t.isIso_left.2 (h.isZero (le_of_forall_gt_imp_ge_of_dense fun ε l => (h.coneLE_iff t).1 (k ε l)))

theorem abs_sub_le (h : IsNorm μ) : ConeLE μ f δ → |μ A - μ B| ≤ δ :=
  fun ⟨_, _, t, _⟩ => abs_le.2 ⟨by linarith [h.le_add t.isExt], by linarith [h.le₁ t.isExt]⟩

variable [IsTriangulated D]

theorem exists_cones (h : IsNorm μ) (f : A ⟶ B) (g : B ⟶ C) : ∃ P S Q, IsExt P S Q ∧
    (∀ {δ}, ConeLE μ f δ ↔ μ P ≤ δ) ∧ (∀ {δ}, ConeLE μ (f ≫ g) δ ↔ μ S ≤ δ) ∧ ∀ {δ}, ConeLE μ g δ ↔ μ Q ≤ δ :=
  have ⟨P, _, p⟩ := IsTri.cone f
  have ⟨Q, _, q⟩ := IsTri.cone g
  have ⟨S, _, s⟩ := IsTri.cone (f ≫ g)
  have ⟨_, _, t, _⟩ := p.exists_octahedron q s
  ⟨P, S, Q, t.isExt, h.coneLE_iff p, h.coneLE_iff s, h.coneLE_iff q⟩

theorem coneLE_comp (h : IsNorm μ) (a : ConeLE μ f δ) (b : ConeLE μ g ε) : ConeLE μ (f ≫ g) (δ + ε) :=
  have ⟨_, _, _, t, p, s, q⟩ := h.exists_cones f g; s.2 ((h.le_add t).trans (add_le_add (p.1 a) (q.1 b)))

theorem coneLE_left (h : IsNorm μ) (a : ConeLE μ (f ≫ g) δ) (b : ConeLE μ g ε) : ConeLE μ f (δ + ε) :=
  have ⟨_, _, _, t, p, s, q⟩ := h.exists_cones f g; p.2 ((h.le₁ t).trans (add_le_add (s.1 a) (q.1 b)))

theorem coneLE_right (h : IsNorm μ) (a : ConeLE μ f δ) (b : ConeLE μ (f ≫ g) ε) : ConeLE μ g (δ + ε) :=
  have ⟨_, _, _, t, p, s, q⟩ := h.exists_cones f g; q.2 ((h.le₃ t).trans (add_le_add (p.1 a) (s.1 b)))

end IsNorm

theorem ConeLE.mono : ConeLE μ f δ → δ ≤ ε → ConeLE μ f ε := fun ⟨C, g, t, k⟩ l => ⟨C, g, t, k.trans l⟩

theorem ConeLE.map {ν : D' → ℝ} {c : ℝ} (h : ConeLE μ f δ) (F : D ⥤ D') [F.CommShift ℤ] [F.IsTriangulated] (p : 0 ≤ c)
    (l : ∀ E, ν (F.obj E) ≤ c * μ E) : ConeLE ν (F.map f) (c * δ) :=
  have ⟨C, _, t, k⟩ := h; ⟨_, _, t.map F, (l C).trans (mul_le_mul_of_nonneg_left k p)⟩

theorem ConeLE.of_le {ν : D → ℝ} {c : ℝ} (h : ConeLE μ f δ) (p : 0 ≤ c) (l : ∀ E, ν E ≤ c * μ E) : ConeLE ν f (c * δ) := h.map (𝟭 D) p l

end RamanujanBound
