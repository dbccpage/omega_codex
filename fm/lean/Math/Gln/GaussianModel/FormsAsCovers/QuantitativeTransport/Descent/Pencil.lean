import Gln.GaussianModel.FormsAsCovers.ShearedStability.Descent
import Gln.GaussianModel.FormsAsCovers.ShearedStability.Deformation

noncomputable section
namespace FormsAsCovers.Rate.Fast
open CategoryTheory Limits Real Set Filter RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {A B C E : D} {μ ν : D → ℝ} {θ γ c : ℝ} {a b : ℤ}

structure IsSemi (μ : D → ℝ) : Prop where
  le_add {A B C : D} : IsExt A B C → μ B ≤ μ A + μ C
  le₁ {A B C : D} : IsExt A B C → μ A ≤ μ B + μ C
  le₃ {A B C : D} : IsExt A B C → μ C ≤ μ A + μ B
  zero : μ 0 = 0

namespace IsSemi

theorem of_norm (h : IsNorm μ) : IsSemi μ := ⟨h.le_add, h.le₁, h.le₃, h.zero (isZero_zero _)⟩

variable (h : IsSemi μ)
include h

theorem iso (e : A ≅ B) : μ A = μ B := by
  have t := (IsExt.id_zero A (isZero_zero D)).iso₂ e
  linarith [h.le_add t, h.le₁ t, h.zero]

theorem nonneg (A : D) : 0 ≤ μ A := by linarith [h.le₃ (.id_zero A (isZero_zero D)), h.zero]

theorem shift_one (A : D) : μ (A⟦(1 : ℤ)⟧) = μ A := by
  have t := (IsExt.id_zero A (isZero_zero D)).rot
  linarith [h.le₃ t, h.le₁ t, h.zero]

theorem shift (A : D) (n : ℤ) : μ (A⟦n⟧) = μ A := by
  have s (n : ℤ) : μ (A⟦n + 1⟧) = μ (A⟦n⟧) := (h.iso ((shiftFunctorAdd D n 1).app A)).trans (h.shift_one _)
  induction n with
  | zero => exact h.iso ((shiftFunctorZero D ℤ).app A)
  | succ n ih => rw [s, ih]
  | pred n ih => rw [← s, sub_add_cancel, ih]

theorem add (k : IsSemi ν) : IsSemi fun E => μ E + ν E :=
  ⟨fun t => by linarith [h.le_add t, k.le_add t], fun t => by linarith [h.le₁ t, k.le₁ t], fun t => by linarith [h.le₃ t, k.le₃ t], by simp [h.zero, k.zero]⟩

theorem const_mul (p : 0 ≤ c) : IsSemi fun E => c * μ E :=
  ⟨fun t => by grw [h.le_add t, mul_add], fun t => by grw [h.le₁ t, mul_add], fun t => by grw [h.le₃ t, mul_add], by simp [h.zero]⟩

end IsSemi

variable (D) in
structure Pencil where
  T : ℤ → D ⥤ D
  [commShift : ∀ a, (T a).CommShift ℤ]
  [triangulated : ∀ a, (T a).IsTriangulated]
  [equivalence : ∀ a, (T a).IsEquivalence]
  zero (E : D) : (T 0).obj E ≅ E
  add {a b c : ℤ} (h : a + b = c) (E : D) : (T b).obj ((T a).obj E) ≅ (T c).obj E
  x (j : ℕ) (E : D) : E ⟶ (T 1).obj E
  natural (j) : Shear.Natural (T 1) (x j)
  koszul (j) (E : D) : cone (x j ((T 1).obj E)) ≅ cone (x j E)
  perp {i j} : i ≠ j → ∀ A B, Perp (cone (x i A)) ((cone (x j B))⟦(1 : ℤ)⟧)
  far {i j} : i ≠ j → ∀ E, IsIso (x i (cone (x j E)))
  pow (j n : ℕ) : ∃ y, Shear.Natural (T n) y ∧ ∀ μ : D → ℝ, IsNorm μ → ∀ E, μ (cone (y E)) ≤ n * μ (cone (x j E))

attribute [instance] Pencil.commShift Pencil.triangulated Pencil.equivalence

namespace Pencil
variable (P : Pencil D)

abbrev fib (j : ℕ) (E : D) : D := cone (P.x j E)
abbrev tw (a : ℤ) (E : D) : D := (P.T a).obj E

def fibIso (j) (e : A ≅ B) : P.fib j B ≅ P.fib j A := coneCongr e ((P.T 1).mapIso e) (P.natural j _).symm

theorem fib_tw (j a) (E : D) : Nonempty (P.fib j (P.tw a E) ≅ P.fib j E) := by
  have s (a b) (h : a + 1 = b) : P.fib j (P.tw b E) ≅ P.fib j (P.tw a E) := P.fibIso j (P.add h E) ≪≫ P.koszul j _
  induction a with
  | zero => exact ⟨P.fibIso j (P.zero E).symm⟩
  | succ n ih => exact ⟨s _ _ rfl ≪≫ ih.some⟩
  | pred n ih => exact ⟨(s _ _ (by ring)).symm ≪≫ ih.some⟩

theorem ext (j) (h : a + 1 = b) (E : D) : IsExt (P.tw a E) (P.tw b E) (P.fib j E) :=
  (ext_cone (P.x j (P.tw a E))).of_iso (.refl _) (P.add h E) (P.fib_tw j a E).some

def fibs (E : D) : List ℕ → D
  | [] => 0
  | j :: l => fibs E l ⊞ P.fib j E

theorem fibre_sum_induction {Q : D → Prop} {l : List ℕ} (z : Q 0) (s : ∀ A B, Q A → Q B → Q (A ⊞ B)) (h : ∀ j ∈ l, Q (P.fib j E)) : Q (P.fibs E l) := by
  induction l with
  | nil => exact z
  | cons j l ih => exact s _ _ (ih fun i m => h i (.tail _ m)) (h j (.head _))

theorem fibre_sum_le_length_mul {l : List ℕ} (μ : D → ℝ) (z : μ 0 = 0) (s : ∀ A B, μ (A ⊞ B) ≤ μ A + μ B) (h : ∀ j ∈ l, μ (P.fib j E) ≤ c) :
    μ (P.fibs E l) ≤ l.length * c := by
  induction l with
  | nil => simp [fibs, z]
  | cons j l ih => grw [fibs, s, ih fun i m => h i (.tail _ m), h j (.head _)]; simp [add_mul]

def slope (ζ : D → ℝ) (E : D) : ℝ := ζ (P.tw 1 E) - ζ E

theorem additive_fib {ζ : D → ℝ} (h : TriAdditive ζ) (j E) : ζ (P.fib j E) = P.slope ζ E := by
  rw [slope, h (ext_cone (P.x j E))]; ring

theorem additive_tw {ζ : D → ℝ} (h : TriAdditive ζ) (n : ℕ) (E) : ζ (P.tw n E) = ζ E + n * P.slope ζ E := by
  induction n with
  | zero => simpa using h.iso (P.zero E)
  | succ n ih => push_cast; rw [h (P.ext 0 rfl E), ih, P.additive_fib h]; ring

theorem semi_tw (h : IsSemi μ) (j n : ℕ) (E) : μ (P.tw n E) ≤ μ E + n * μ (P.fib j E) := by
  induction n with
  | zero => simpa using (h.iso (P.zero E)).le
  | succ n ih => push_cast; linarith [h.le_add (P.ext j (a := n) rfl E)]

variable [IsTriangulated D] (σ : Stability D)

theorem exists_fibre_sum_isExt {Q : ℕ → Prop} (h : ∃ᶠ j in atTop, Q j) (n : ℕ) (e : a + n = b) (E : D) :
    ∃ l : List ℕ, l.length = n ∧ (∀ j ∈ l, Q j) ∧ IsExt (P.tw a E) (P.tw b E) (P.fibs E l) := by
  subst e
  induction n with
  | zero => exact ⟨[], rfl, by simp, by simpa using! .id_zero _ (isZero_zero D)⟩
  | succ n ih =>
    obtain ⟨l, rfl, q, t⟩ := ih
    obtain ⟨j, k, m⟩ := (h.and_eventually (Nat.cofinite_eq_atTop ▸ l.finite_toSet.eventually_cofinite_notMem)).exists
    obtain ⟨Y, u, _, _, w, v⟩ := t.assoc (P.ext j (b := a + (l.length + 1 : ℕ)) (by push_cast; ring) E)
    have p : Perp (P.fib j E) ((P.fibs E l)⟦(1 : ℤ)⟧) := P.fibre_sum_induction (Q := fun Y => Perp _ (Y⟦(1 : ℤ)⟧))
      (.zero_right (Functor.map_isZero _ (isZero_zero D))) (fun A B => ((IsExt.biprod A B).shift 1).perp_right)
      fun i n => P.perp (ne_of_mem_of_not_mem n m).symm _ _
    obtain ⟨e, -⟩ := Pretriangulated.exists_iso_binaryBiproduct_of_distTriang _ v (p w)
    exact ⟨j :: l, rfl, by simpa [k], u.iso₃ e⟩

def vert (E : D) : ℝ := ⨅ j, σ.mass (P.fib j E)

omit [IsTriangulated D] in
theorem vert_le (j E) : P.vert σ E ≤ σ.mass (P.fib j E) := ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩ j

variable {P σ}

theorem eventually_of_tw {M : ℝ} (h : ∀ n : ℕ, σ.mass (P.tw n E) ≤ M + n * c) (l : c < γ) : ∀ᶠ j in atTop, σ.mass (P.fib j E) ≤ γ := by
  by_contra! k
  obtain ⟨n, big⟩ := exists_nat_gt ((σ.mass (P.tw 0 E) + M) / (γ - c))
  obtain ⟨s, e, q, t⟩ := P.exists_fibre_sum_isExt k n (zero_add _) E
  have := P.fibre_sum_le_length_mul (E := E) (l := s) (-σ.mass ·) (c := -γ) (by simp [σ.mass_zero (isZero_zero D)]) (fun _ _ => by simp) fun j m => neg_le_neg (q j m).le
  rw [div_lt_iff₀ (sub_pos.2 l)] at big; rw [e] at this
  linarith [σ.isNorm.le₃ t, h n]

theorem eventually_le (h : P.vert σ E < γ) : ∀ᶠ j in atTop, σ.mass (P.fib j E) ≤ γ :=
  let ⟨j, l⟩ := exists_lt_of_ciInf_lt h; eventually_of_tw (P.semi_tw (.of_norm σ.isNorm) j · E) l

theorem vert_le_of_tw {M : ℝ} (h : ∀ n : ℕ, σ.mass (P.tw n E) ≤ M + n * c) : P.vert σ E ≤ c :=
  le_of_forall_gt_imp_ge_of_dense fun _ l => let ⟨j, k⟩ := (eventually_of_tw h l).exists; (P.vert_le σ j E).trans k

variable (P σ)

theorem le_mul_vert {x : ℝ} (p : 0 ≤ c) (h : ∀ j, x ≤ c * σ.mass (P.fib j E)) : x ≤ c * P.vert σ E := by
  rw [vert, Real.mul_iInf_of_nonneg p]; exact le_ciInf h

theorem mass_tw (n : ℕ) (E) : σ.mass (P.tw n E) ≤ σ.mass E + n * P.vert σ E :=
  sub_le_iff_le_add'.1 (P.le_mul_vert σ n.cast_nonneg fun j => sub_le_iff_le_add'.2 (P.semi_tw (.of_norm σ.isNorm) j n E))

theorem isSemi : IsSemi (P.vert σ) := by
  have key {A B C : D} (h : ∀ n : ℕ, σ.mass (P.tw n A) ≤ σ.mass (P.tw n B) + σ.mass (P.tw n C)) : P.vert σ A ≤ P.vert σ B + P.vert σ C :=
    vert_le_of_tw (M := σ.mass B + σ.mass C) fun n => by linarith [h n, P.mass_tw σ n B, P.mass_tw σ n C]
  exact ⟨fun t => key fun n => σ.isNorm.le_add (t.map _), fun t => key fun n => σ.isNorm.le₁ (t.map _), fun t => key fun n => σ.isNorm.le₃ (t.map _),
    le_antisymm (vert_le_of_tw (M := 0) fun n => by simp [σ.mass_zero ((P.T n).map_isZero (isZero_zero D))]) (le_ciInf (by simp))⟩

theorem vert_tw (a E) : P.vert σ (P.tw a E) = P.vert σ E := iInf_congr fun j => σ.mass_iso (P.fib_tw j a E).some

theorem exists_near (j n : ℕ) (E : D) : ∃ Y, IsExt E (P.tw n E) Y ∧ σ.mass Y ≤ n * σ.mass (P.fib j E) := by
  obtain ⟨y, -, h⟩ := P.pow j n
  exact ⟨_, ext_cone (y E), h _ σ.isNorm E⟩

def Gentle : Prop := σ.Turns σ.toSlicing (P.T 1).obj (π / 6)

namespace Gentle
variable {P σ} (t : P.Gentle σ)
include t

theorem below_of_up (h : σ.below θ (P.tw 1 E)) : σ.below (θ + π / 6) E :=
  σ.below_iff.2 fun _ k => (Perp.map_iff (P.T 1)).1 (h.perp (Turns.above t k))

theorem below_fib (j) (h : σ.below θ (P.tw a E)) : σ.below θ (P.fib j E) :=
  (P.ext j (sub_add_cancel a 1) E).below₃ (t.below_of_up (h.of_iso (P.add (sub_add_cancel a 1) E).symm)) h

theorem exists_below (l : a ≤ b) {c} (h : σ.below θ (P.tw c E)) : ∃ Y, IsExt (P.tw a E) (P.tw b E) Y ∧ σ.below θ Y := by
  obtain ⟨n, e⟩ := Int.le.dest l
  obtain ⟨s, -, -, u⟩ := P.exists_fibre_sum_isExt (.of_forall fun _ => trivial) n e E
  exact ⟨_, u, P.fibre_sum_induction (.zero (isZero_zero D)) (fun _ _ => below.biprod) fun j _ => t.below_fib j h⟩

theorem up (l : a ≤ b) (h : σ.below θ (P.tw a E)) : σ.below θ (P.tw b E) := let ⟨_, u, k⟩ := t.exists_below l h; u.below₂ h k

theorem down (l : a ≤ b) (h : σ.below θ (P.tw b E)) : σ.below (θ + π) (P.tw a E) := let ⟨_, u, k⟩ := t.exists_below l h; u.below₁ h.mono k

theorem below_tw (n : ℕ) (h : σ.below θ E) : σ.below θ (P.tw n E) := t.up (a := 0) (by simp) (h.of_iso (P.zero E).symm)

theorem above_tw (n : ℕ) (h : σ.above θ E) : σ.above (θ - π) (P.tw n E) := σ.above_iff.2 fun A k =>
  ((Perp.map_iff (P.T n)).2 ((t.down (a := -n) (b := 0) (by simp) (k.of_iso (P.zero A).symm)).perp h)).of_iso
    (P.add (neg_add_cancel _) A ≪≫ P.zero A) (.refl _)

end Gentle
end Pencil
end FormsAsCovers.Rate.Fast
