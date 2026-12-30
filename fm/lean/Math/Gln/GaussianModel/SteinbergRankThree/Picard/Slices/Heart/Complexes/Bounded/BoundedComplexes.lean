import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.Bounded.EulerTriangles
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.Defs
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Ranks.Basic
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.CutAdditivity
import Mathlib.CategoryTheory.Triangulated.Subcategory

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Cubes
open CategoryTheory Limits Pretriangulated Triangles Finset ZeroObject

variable {T ι : Type} [DecidableEq ι] [Category.{0} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T] [IsTriangulated T] [AddAction (ι → ℤ) (Cls T)]

theorem twist_of_steps [Fintype ι] {C : Type} [Triangles C] [AddAction (ι → ℤ) C] (𝓛 : Lines C ι) {D : ι → ℕ} {Y : (ι → ℕ) → C} {ε : ℝ} (p : 0 ≤ ε)
    (h : ∀ a k, a + Pi.single k 1 + 1 ≤ D →
      ∃ N, Tri ((Pi.single k 1 : ι → ℤ) +ᵥ Y a) (Y (a + Pi.single k 1)) N ∧ ∀ c, 𝓛.base.mass ((corner c : ι → ℤ) +ᵥ N) ≤ ε) {a} (l : a + 1 ≤ D) :
    ∃ N, Tri ((fun k => (a k : ℤ)) +ᵥ Y 0) (Y a) N ∧ ∀ c, 𝓛.base.mass ((corner c : ι → ℤ) +ᵥ N) ≤ 4 ^ (∑ k, a k) * ε := by
  induction e : ∑ k, a k generalizing a with
  | zero =>
    obtain rfl : a = 0 := by simpa [funext_iff] using e
    refine ⟨shift zero, (zero_vadd (ι → ℤ) (Y 0)).symm.subst (motive := (Tri · _ _)) (rotate.1 (tri_zero _)), fun c => ?_⟩
    simpa [← 𝓛.shift_vadd, 𝓛.vadd_zero, Angles.mass_shift, Angles.mass_zero]
  | succ n ih =>
    obtain ⟨k, -, z⟩ := exists_ne_zero_of_sum_ne_zero (e.trans_ne n.succ_ne_zero)
    obtain ⟨a, rfl⟩ : ∃ b, a = b + Pi.single k 1 := ⟨a - Pi.single k 1, funext fun j => by by_cases e : j = k <;> simp [e]; omega⟩
    obtain ⟨N, S, m⟩ := ih (a := a) (le_trans (by simp) l) (by simpa [sum_add_distrib] using e)
    obtain ⟨K, U, u⟩ := h a k l
    obtain ⟨R, V, W⟩ := Triangles.assoc (𝓛.tri _ S) U
    refine ⟨R, ?_, fun c => ?_⟩
    · rw [← add_vadd] at V
      convert V using 2; ext j; simp [Pi.single_apply, add_comm]
    have q : ε ≤ 4 ^ n * ε := le_mul_of_one_le_left p (one_le_pow₀ (by norm_num))
    have w := 𝓛.base.mass_le (𝓛.tri (corner c) W)
    rw [vadd_comm] at w
    rw [pow_succ]
    by_cases i : k ∈ c
    · obtain ⟨B, x, y⟩ := 𝓛.euler k ((corner c : ι → ℤ) +ᵥ N)
      rw [← add_vadd, show (-Pi.single k 1 + corner c : ι → ℤ) = corner (c.erase k) by ext j; by_cases e : j = k <;> simp [corner, e, i]] at y
      have := 𝓛.base.mass_le y.next
      rw [Angles.mass_shift] at this
      linarith [𝓛.base.mass_le x, m c, m (c.erase k), u c]
    · rw [← add_vadd, show (Pi.single k 1 + corner c : ι → ℤ) = corner (insert k c) by ext j; by_cases e : j = k <;> simp [corner, e, i]] at w
      linarith [m (insert k c), u c]

namespace Loose

variable (O : Loose (Cls T) ι)

def bounded : ObjectProperty T := fun X => O.Bounded (cls X)

instance : O.bounded.IsClosedUnderIsomorphisms := ⟨fun e h => (congrArg O.Bounded (cls_eq.2 ⟨e⟩)).mp h⟩

instance : O.bounded.IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun a => .of_forall fun n => (congrArg _ (O.vadd_zero a)).trans (O.r_zero n)⟩
  isStableUnderShiftBy n := ⟨fun X h => show O.bounded (X⟦n⟧) by
    have s (n : ℤ) : O.bounded (X⟦n + 1⟧) ↔ O.bounded (X⟦n⟧) :=
      (O.bounded.prop_iff_of_iso (shiftAdd X n 1)).trans (O.thick_bounded.shift (E := cls (X⟦n⟧)))
    induction n with
    | zero => exact O.bounded.prop_of_iso (shiftZero ℤ X).symm h
    | succ n ih => exact (s n).2 ih
    | pred n ih => exact (s _).1 (by rwa [sub_add_cancel])⟩
  toIsTriangulatedClosed₂ := .mk' fun _ m => O.thick_bounded.mid (tri_of_mem m)

abbrev Core : Type := O.bounded.FullSubcategory

variable {O} {A E Q : Cls O.Core} {X Y Z : O.Core}

def val : Cls O.Core → Cls T := Quotient.map (·.obj) fun _ _ => Nonempty.map O.bounded.ι.mapIso

theorem val_injective : Function.Injective (val (O := O)) := cls_surjective.forall₂.2 fun X Y (h : cls X.obj = cls Y.obj) =>
  cls_eq.2 ((cls_eq.1 h).map O.bounded.isoMk)

theorem bounded_val : ∀ E : Cls O.Core, O.Bounded (val E) := cls_surjective.forall.2 fun X => X.2

theorem Bounded.exists_val : ∀ {E}, O.Bounded E → ∃ F : Cls O.Core, val F = E := @(cls_surjective.forall.2 fun X h => ⟨cls ⟨X, h⟩, rfl⟩)

theorem val_shift : ∀ E : Cls O.Core, val (shift E) = shift (val E) := cls_surjective.forall.2 fun X => cls_eq.2 ⟨(O.bounded.ι.commShiftIso (1 : ℤ)).app X⟩

theorem val_zero : val (zero : Cls O.Core) = zero := cls_eq.2 ⟨O.bounded.ι.mapZeroObject⟩

theorem val_cone (f : X ⟶ Y) : val (cone f) = cone f.hom :=
  let ⟨_, _, _, m⟩ := distinguished_cocone_triangle f
  (congrArg val (cone_eq m)).trans (cone_eq (O.bounded.ι.map_distinguished _ m)).symm

theorem cone_of_isos {X Y X' Y' : T} {f : X ⟶ Y} {g : X' ⟶ Y'} (a : X ≅ X') (b : Y ≅ Y') (h : f ≫ b.hom = a.hom ≫ g) : cone f = cone g :=
  let ⟨_, _, _, m⟩ := distinguished_cocone_triangle f
  let ⟨_, _, _, n⟩ := distinguished_cocone_triangle g
  (cone_eq m).trans ((cls_eq.2 ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ m n a b h)⟩).trans (cone_eq n).symm)

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

theorem val_cone_lift (f : X ⟶ Y) (g : X ⟶ Z) : val (cone (biprod.lift f g)) = cone (biprod.lift f.hom g.hom) :=
  (val_cone _).trans (cone_of_isos (.refl _) (O.bounded.ι.mapBiprod Y Z) ((biprod.map_lift_mapBiprod O.bounded.ι _ _ f g).trans (Category.id_comp _).symm))

theorem val_cone_desc (f : X ⟶ Z) (g : Y ⟶ Z) : val (cone (biprod.desc f g)) = cone (biprod.desc f.hom g.hom) :=
  (val_cone _).trans (cone_of_isos (O.bounded.ι.mapBiprod X Y) (.refl _) ((Category.comp_id _).trans (biprod.mapBiprod_hom_desc O.bounded.ι _ _ f g).symm))

theorem tri_val : Tri (val A) (val E) (val Q) ↔ Tri A E Q := by
  refine ⟨fun h => ?_, by rintro ⟨t, m, rfl, rfl, rfl⟩; exact tri_of_mem (O.bounded.ι.map_distinguished _ m)⟩
  obtain ⟨Y, rfl⟩ := cls_surjective E
  obtain ⟨X, f, a, q⟩ := exists_of_tri (Y := Y.obj) h
  obtain ⟨X, rfl⟩ : ∃ Z : O.Core, Z.obj = X := ⟨⟨X, (congrArg O.Bounded a).mpr (bounded_val A)⟩, rfl⟩
  obtain rfl : cls X = A := val_injective a
  obtain rfl := val_injective ((val_cone (X := X) (Y := Y) (ObjectProperty.homMk f)).trans q)
  exact tri_cone _

instance : VAdd (ι → ℤ) (Cls O.Core) := ⟨fun a E => ((bounded_val E).vadd a).exists_val.choose⟩

theorem val_vadd (a : ι → ℤ) (E : Cls O.Core) : val (a +ᵥ E) = a +ᵥ val E := ((bounded_val E).vadd a).exists_val.choose_spec

instance : AddAction (ι → ℤ) (Cls O.Core) := val_injective.addAction _ val_vadd

theorem exists_tri {p : Cls T → Cls T → Prop} (h : ∃ A Q, O.Bounded A ∧ Tri A (val E) Q ∧ p A Q) : ∃ A Q, Tri A E Q ∧ p (val A) (val Q) := by
  obtain ⟨A, Q, b, t, h⟩ := h
  obtain ⟨Q, rfl⟩ := (O.thick_bounded.right t b (bounded_val E)).exists_val
  obtain ⟨A, rfl⟩ := b.exists_val
  exact ⟨A, Q, tri_val.1 t, h⟩

variable (O)

def betti : Betti (Cls O.Core) where
  r n E := O.r n (val E)
  r_zero n := by rw [val_zero, O.r_zero]
  r_shift n E := by rw [val_shift, O.r_shift]
  long t := O.long (tri_val.2 t)

theorem bdd_betti (E) : O.betti.Bdd E := show O.Bdd (val E) by simpa using bounded_val E 0

variable [Fintype ι]

def lines : Lines (Cls O.Core) ι where
  base := Betti.angles O.bdd_betti
  cuts := Betti.hasCuts _ fun m E => (exists_tri ((bounded_val E).cut m) :)
  tri a t := tri_val.1 (by simpa only [val_vadd] using O.tri a (tri_val.2 t))
  shift_vadd a E := val_injective (by simp only [val_shift, val_vadd, O.shift_vadd])
  vadd_zero a := val_injective (by simp only [val_zero, val_vadd, O.vadd_zero])
  euler k E := by
    obtain ⟨D, s, t⟩ := O.euler k (val E)
    obtain ⟨D, rfl⟩ := (O.thick_bounded.mid s (bounded_val E) (bounded_val E)).exists_val
    exact ⟨D, tri_val.1 s, tri_val.1 (by simpa only [val_vadd])⟩
  beilinson k E := (exists_tri ((bounded_val E).beilinson k)).imp fun A ⟨Q, t, h⟩ => by
    simp only [← val_vadd] at h
    exact ⟨Q, t, fun a => ⟨fun e => Betti.mass_eq_zero _ ((h a).1 e), fun e => Betti.mass_eq_zero _ ((h a).2 e)⟩⟩

variable {O} {D : ι → ℕ} {F : (ι → ℕ) → Cls T} {r s : (ι → ℕ) → ℝ} {η : ℝ}

theorem IsModule.bounded (h : O.IsModule D F r η) (a) : O.Bounded (F a) := fun b =>
  O.of_corners O.thick_bdd b fun c _ => (Filter.eventually_cofinite_ne 0).mono fun _ => h.pure a c

theorem IsModule.lines (h : O.IsModule D F r η) (p : 0 ≤ η) {G : (ι → ℕ) → Cls O.Core} (e : ∀ a, val (G a) = F a) (q : ∀ a ≤ 1, r a = s a) :
    O.lines.IsModule D G s (4 ^ (∑ k, D k) * unitMass * η) := by
  obtain rfl := funext e
  have z a c n (m : n ≠ 0) : O.betti.r n ((corner c : ι → ℤ) +ᵥ G a) = 0 := (congrArg _ (val_vadd ..)).trans (h.pure a c m)
  have u := mul_nonneg unitMass_nonneg p
  refine ⟨fun c => (Betti.Z_eq O.bdd_betti (z 0 c)).trans (congrArg _ ?_),
    fun c => Betti.above_eq_zero O.bdd_betti fun n l => z _ _ _ (by rintro rfl; simp at l),
    fun _ c => Betti.below_eq_zero O.bdd_betti fun n l => z _ _ _ (by rintro rfl; simp at l), fun {a} l => ?_⟩
  · exact ((congrArg _ (val_vadd ..)).trans (h.r_eq c)).trans (q _ fun k => by unfold corner; split <;> simp)
  refine (twist_of_steps O.lines (Y := G) u (fun a k l => ?_) l).imp fun N ⟨t, m⟩ => ⟨t, fun c => (m c).trans ?_⟩
  · obtain ⟨N, t, m⟩ := h.step rfl l
    rw [← val_vadd] at t
    obtain ⟨N, rfl⟩ := (O.thick_bounded.right t (bounded_val _) (bounded_val _)).exists_val
    simp only [← val_vadd] at m
    exact ⟨N, tri_val.1 t, fun c => (Betti.mass_eq O.bdd_betti _).elim fun s e => e.trans_le (mul_le_mul_of_nonneg_left (m c s) unitMass_nonneg)⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (sum_le_sum fun k _ => Nat.le_of_succ_le (l k))) u

end Loose

end SteinbergRankThree.Picard.Slices.Cubes
