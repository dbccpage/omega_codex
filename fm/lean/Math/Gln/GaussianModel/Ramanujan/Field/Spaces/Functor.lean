import Gln.GaussianModel.Ramanujan.Field.Spaces.Basic
import Gln.GaussianModel.Ramanujan.Field.Spaces.Morita

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits
open GaussianFoundations.Laurent (OpField)

variable {K R : Type} [Field K] [OpField R] [Algebra K R] {D : Type*} [Category D] [Abelian D] {Y : D}

theorem rank_action [SemiLength D] (φ : R →+* End Y) (x : R) : rank (φ x) = len Y * ‖x‖ := by
  have mul {x y z} (h : x * y = z) : φ y ≫ φ x = φ z := h ▸ (φ.map_mul x y).symm
  refine (rank_unique (r := fun x => rank (φ x)) (fun x y => mul rfl ▸ rank_comp_le_right ..) (fun x y => mul rfl ▸ rank_comp_le_left ..)
    (fun {e f} a b c d => ?_) x).trans (by simp [End.one_def])
  rw [map_add]
  exact rank_add_of_orthogonal (φ e) (φ f) (mul a) ((mul d).trans φ.map_zero) ((mul d).trans φ.map_zero) (mul b)

namespace Space

attribute [local instance] Abelian.hasFiniteBiproducts

theorem exists_frame {X : Space K R} {n : ℕ} (l : len X ≤ n) : ∃ (u : Fin n → (X ⟶ W K R)) (v : Fin n → (W K R ⟶ X)), ∑ i, u i ≫ v i = 𝟙 X := by
  obtain ⟨u, v, e⟩ := exists_retract (X := X) (Y := ⨁ fun _ : Fin n => W K R) (by simpa)
  refine ⟨fun i => u ≫ biproduct.π _ i, fun i => biproduct.ι (fun _ => W K R) i ≫ v, ?_⟩
  conv_rhs => rw [← e, ← Category.id_comp v, ← biproduct.total]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]

theorem through (X : Space K R) : Through (W K R) (𝟙 X) := ⟨_, exists_frame (Nat.le_ceil _)⟩

variable (K) in
theorem exists_additive [Length D] (k : Type*) [Semiring k] [Linear k D] (φ : R →+* End Y) : ∃ (F : Space K R ⥤ D) (_ : F.Additive) (ι : F.obj (W K R) ≅ Y),
    (∀ x, F.map (op K x) ≫ ι.hom = ι.hom ≫ φ x) ∧ (∀ {X Z} (f : X ⟶ Z), rank (F.map f) = len Y * rank f) ∧
      ∀ (a : K) (b : k), φ (algebraMap K R a) = b • 1 → ∀ X, F.map (a • 𝟙 X) = b • 𝟙 _ := by
  obtain ⟨F, _, ι, e, r, s⟩ := exists_functor_of_rank k (c := len Y) (φ.comp (op K).symm.toRingHom)
    ((op K).surjective.forall.2 fun x => by rw [rank_op, ← rank_action φ]; exact congrArg (rank <| φ ·) ((op K).symm_apply_apply x))
    fun X => ⟨_, through X, by simp⟩
  refine ⟨F, ‹_›, ι, fun x => (e _).trans (congrArg (ι.hom ≫ φ ·) ((op K).symm_apply_apply x)), r, fun a b h X => s _ _ fun v u => ?_⟩
  have (x : End (W K R)) : φ ((op K).symm (a • x)) = b • φ ((op K).symm x) := by
    rw [map_smul, Algebra.smul_def, map_mul, h]; exact (Linear.comp_smul ..).trans (congrArg _ (Category.comp_id _))
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp]; exact this _

theorem _root_.RamanujanBound.linear_of_id {K C : Type*} [Semiring K] [Category C] [Preadditive C] [Linear K C] [Linear K D] {F : C ⥤ D}
    (h : ∀ (a : K) X, F.map (a • 𝟙 X) = a • 𝟙 _) : F.Linear K := ⟨fun f a => by have := F.map_comp (a • 𝟙 _) f; rw [h] at this; simpa using this⟩

theorem exists_functor [Length D] [Linear K D] (φ : R →ₐ[K] End Y) {c : ℝ} (l : len Y = c) :
    ∃ (F : LenFunctor K (Space K R) D c) (ι : F.obj (W K R) ≅ Y), ∀ x, F.map (op K x) ≫ ι.hom = ι.hom ≫ φ x := by
  obtain ⟨F, _, ι, e, r, s⟩ := exists_additive K K φ.toRingHom
  have := linear_of_id fun a => s a a ((φ.commutes a).trans (Algebra.algebraMap_eq_smul_one a))
  exact ⟨.ofRank F (l ▸ r), ι, e⟩

theorem nonempty_functor {R' : Type} [OpField R'] [Algebra K R'] (φ : R →ₐ[K] R') : Nonempty (LenFunctor K (Space K R) (Space K R') 1) :=
  (exists_functor ((op K).toAlgHom.comp φ) len_W).nonempty

end Space

def appRingHom {C D : Type*} [Category C] [Category D] [Preadditive D] (J : C ⥤ D) (X : C) : End J →+* End (J.obj X) :=
  ⟨⟨⟨fun τ : End J => NatTrans.app τ X, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

def conjRingHom {D : Type*} [Category D] [Preadditive D] {X Y : D} (ι : X ≅ Y) : End Y →+* End X :=
  .mk' ι.symm.conj.toMonoidHom fun x y : Y ⟶ Y => show ι.hom ≫ (x + y) ≫ ι.inv = ι.hom ≫ x ≫ ι.inv + ι.hom ≫ y ≫ ι.inv by simp

theorem comp_conjRingHom {D : Type*} [Category D] [Preadditive D] {X Y : D} {ι : X ≅ Y} {f : X ⟶ X} {x y : Y ⟶ Y} (e : f ≫ ι.hom = ι.hom ≫ x)
    (c : x ≫ y = y ≫ x) : f ≫ conjRingHom ι y = conjRingHom ι y ≫ f :=
  show f ≫ ι.hom ≫ y ≫ ι.inv = (ι.hom ≫ y ≫ ι.inv) ≫ f by simp [ι.eq_comp_inv.2 e, reassoc_of% c]

theorem exists_action_image {A : Type*} [Ring A] (φ : A →+* End Y) {q : Y ⟶ Y} (h : q ≫ q = q) (c : ∀ a, q ≫ φ a = φ a ≫ q) :
    ∃ (Z : D) (i : Z ⟶ Y) (p : Y ⟶ Z) (ψ : A →+* End Z), i ≫ p = 𝟙 Z ∧ p ≫ i = q ∧ ∀ a, ψ a ≫ i = i ≫ φ a := by
  obtain ⟨Z, i, p, ip, rfl⟩ := IsIdempotentComplete.idempotents_split Y q h
  have k {x : Y ⟶ Y} (c : (p ≫ i) ≫ x = x ≫ p ≫ i) : (i ≫ x ≫ p) ≫ i = i ≫ x := by simp [← c, reassoc_of% ip]
  have m {x y : Y ⟶ Y} (c : (p ≫ i) ≫ x = x ≫ p ≫ i) : i ≫ (x ≫ y) ≫ p = (i ≫ x ≫ p) ≫ i ≫ y ≫ p := by rw [← Category.assoc _ i, k c]; simp
  have s (x y : Y ⟶ Y) : i ≫ (x + y) ≫ p = i ≫ x ≫ p + i ≫ y ≫ p := by simp
  exact ⟨Z, i, p, .mk' ⟨⟨fun a => i ≫ φ a ≫ p, by simpa [End.one_def]⟩, fun a b => (congrArg (i ≫ · ≫ p) (φ.map_mul a b)).trans (m (c b))⟩
    fun a b => (congrArg (i ≫ · ≫ p) (φ.map_add a b)).trans (s ..), ip, rfl, fun a => k (c a)⟩

end RamanujanBound
