import Gln.GaussianModel.Ramanujan.Pigeonhole.MatchingError
import Gln.GaussianModel.Ramanujan.LengthCategory.Product
import Gln.GaussianModel.Ramanujan.Field.LengthCategories

noncomputable section
namespace RamanujanBound.Pigeon
open CategoryTheory Limits Finset

attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {B D D' : Type*} [Category B] [Category D] [Abelian D] [SemiLength D] [Category D'] [Abelian D'] [SemiLength D'] (Φ : Bool → B ⥤ D)
  {V X : Type} [Fintype V] [Fintype X] (s t : X → V) (E : V → B) (f : ∀ x, E (s x) ⟶ E (t x))

def defect {P Q : B} (g : P ⟶ Q) (φ : (Φ true).obj P ⟶ (Φ false).obj P) (ψ : (Φ true).obj Q ⟶ (Φ false).obj Q) :=
  (Φ true).map g ≫ ψ - φ ≫ (Φ false).map g

def err (φ : ∀ v, (Φ true).obj (E v) ⟶ (Φ false).obj (E v)) : ℝ := ∑ v, isoError (φ v) + ∑ x, rank (defect Φ (f x) (φ (s x)) (φ (t x)))

omit [SemiLength D] [SemiLength D'] in
theorem defect_comp (G : D ⥤ D') [G.Additive] {P Q : B} (g : P ⟶ Q) (φ ψ) :
    defect (Φ · ⋙ G) g (G.map φ) (G.map ψ) = G.map (defect Φ g φ ψ) := by simp [defect]

theorem rank_defect_comp (G : D ⥤ D') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] {c} [Scales G c] {P Q : B} (g : P ⟶ Q) (φ ψ) :
    rank (defect (Φ · ⋙ G) g (G.map φ) (G.map ψ)) = c * rank (defect Φ g φ ψ) := (congrArg rank (defect_comp ..)).trans (rank_map G _)

theorem err_comp (G : D ⥤ D') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] {c} [Scales G c] (φ) :
    err (Φ · ⋙ G) s t E f (fun v => G.map (φ v)) = c * err Φ s t E f φ := by
  simp only [err, mul_add, mul_sum]; congr! 2
  exacts [isoError_map G _, rank_defect_comp ..]

variable {Φ} in
theorem err_iso {Ψ : Bool → B ⥤ D} (e : ∀ b, Φ b ≅ Ψ b) (φ) : ∃ ψ, err Ψ s t E f ψ = err Φ s t E f φ := by
  refine ⟨fun v => (e true).inv.app _ ≫ φ v ≫ (e false).hom.app _, ?_⟩
  unfold err; congr! 2 with v _ x
  · simp [isoError_eq, fun b => len_congr ((e b).app (E v))]
  · exact (rank_congr ((e true).app _) ((e false).app _) (by simp [defect])).symm

end

variable {K : Type} [Field K] {A : Type} [Fintype A] {C D : LenCat K} {w : A → ℝ}

@[reducible] def sumFunctor (T : ∀ a, LenFunctor K C D (w a)) : (A → C) ⥤ D where
  obj X := ⨁ fun a => (T a).obj (X a)
  map f := biproduct.map fun a => (T a).map (f a)
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

instance (T : ∀ a, LenFunctor K C D (w a)) : (sumFunctor T).Additive := ⟨by intros; ext; simp⟩
instance (T : ∀ a, LenFunctor K C D (w a)) : (sumFunctor T).Linear K := ⟨by intros; ext; simp⟩

theorem rank_biproduct {ι : Type} [Fintype ι] {X Y : ι → D} (f : ∀ i, X i ⟶ Y i) : rank (biproduct.map f) = ∑ i, rank (f i) :=
  (rank_eq_len (biproduct.map fun i => factorThruImage (f i)) (biproduct.map fun i => image.ι (f i)) (by ext; simp)).trans (by simp)

theorem rank_sumFunctor (T : ∀ a, LenFunctor K C D (w a)) {X Y : A → C} (f : X ⟶ Y) : rank ((sumFunctor T).map f) = ∑ a, w a * rank (f a) :=
  (rank_biproduct _).trans (sum_congr rfl fun a _ => rank_map (T a).toFunctor _)

@[reducible] def single [DecidableEq A] (a : A) : C ⥤ (A → C) where
  obj X a' := ⨁ fun _ : PLift (a = a') => X
  map f _ := biproduct.map fun _ => f
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

instance [DecidableEq A] (a : A) : (single (C := C) a).Additive := ⟨by intros; ext; simp⟩
instance [DecidableEq A] (a : A) : (single (C := C) a).Linear K := ⟨by intros; ext; simp⟩

structure Means {p : ℕ} (F : Fld p) (A : Type) [Fintype A] (C : LenCat K) (σ : ℝ) where
  D : LenCat K
  Φ : Bool → (A → C) ⥤ D
  w : Bool → A → ℝ
  isOver : D.Over F
  nonneg (b a) : 0 ≤ w b a
  sum_eq (b) : ∑ a, w b a = σ
  disjoint (a) : w true a = 0 ∨ w false a = 0
  rank_eq (b) {X Y : A → C} (f : X ⟶ Y) : rank ((Φ b).map f) = ∑ a, w b a * rank (f a)
  additive (b) : (Φ b).Additive := by infer_instance
  linear (b) : (Φ b).Linear K := by infer_instance

variable {p : ℕ} {F : Fld p} {σ : ℝ}

namespace Means
attribute [instance] additive linear

abbrev comp (P : Means F A C σ) {c σ' : ℝ} (G : LenFunctor K P.D D c) (o : D.Over F) (l : 0 ≤ c) (e : c * σ = σ') : Means F A C σ' where
  D := D
  Φ b := P.Φ b ⋙ G.toFunctor
  w b a := c * P.w b a
  isOver := o
  nonneg b a := mul_nonneg l (P.nonneg b a)
  sum_eq b := by rw [← mul_sum, P.sum_eq, e]
  disjoint a := (P.disjoint a).imp (by simp +contextual) (by simp +contextual)
  rank_eq b _ _ f := (rank_map G.toFunctor _).trans (by simp [P.rank_eq, mul_sum, mul_assoc])

variable (P : Means F A C 1) {X Y : A → C} {r : ℝ}

theorem rank_le (b) {f : X ⟶ Y} (h : ∀ a, rank (f a) ≤ r) : rank ((P.Φ b).map f) ≤ r := by
  rw [P.rank_eq, ← one_mul r, ← congrArg (· * r) (P.sum_eq b), sum_mul]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (P.nonneg b a)

theorem len_le (b) (h : ∀ a, len (X a) ≤ r) : len ((P.Φ b).obj X) ≤ r := by simpa using P.rank_le b (f := 𝟙 X) (by simpa)

theorem exists_mean (b) : ∃ T : ∀ a, LenFunctor K C P.D (P.w b a), Nonempty (P.Φ b ≅ sumFunctor T) := by
  classical
  let i (X : A → C) (a) : (single a).obj (X a) ⟶ X := fun a' => biproduct.desc fun h => eqToHom (congrArg X h.down)
  let r (X : A → C) (a) : X ⟶ (single a).obj (X a) := fun a' => biproduct.lift fun h => eqToHom (congrArg X h.down.symm)
  have ir (X a) : i X a ≫ r X a = 𝟙 _ := by ext a' ⟨rfl⟩ ⟨_⟩; simp [i, r]
  have zero (X a a') (n : a ≠ a') : i X a ≫ r X a' = 0 := by ext _ ⟨rfl⟩ ⟨h⟩; exact (n h).elim
  have ri (X) : ∑ a, r X a ≫ i X a = 𝟙 X := funext fun a => ((Pi.eval _ a).map_sum ..).trans <| by
    refine (Fintype.sum_eq_single a fun a' n => ?_).trans ?_
    · exact biproduct.lift_desc.trans (sum_eq_zero fun h => (n h.down).elim)
    exact biproduct.lift_desc.trans ((Fintype.sum_subsingleton _ ⟨rfl⟩).trans (Category.id_comp _))
  have nat {X Y} (f : X ⟶ Y) (a) : f ≫ r Y a = r X a ≫ (single a).map (f a) := by ext _ ⟨rfl⟩; simp [r]
  clear_value i r
  refine ⟨fun a => .ofRank (single a ⋙ P.Φ b) fun f => (P.rank_eq ..).trans ?_, ⟨NatIso.ofComponents (fun X =>
    (⟨biproduct.lift fun a => (P.Φ b).map (r X a), biproduct.desc fun a => (P.Φ b).map (i X a), ?_, ?_⟩ :
      _ ≅ ⨁ fun a => (P.Φ b).obj ((single a).obj (X a)))) fun {X Y} f => ?_⟩⟩
  · refine (Fintype.sum_eq_single a fun a' n => ?_).trans ?_
    · exact mul_eq_zero_of_right _ ((rank_biproduct fun _ : PLift (a = a') => f).trans (sum_eq_zero fun h => (n h.down.symm).elim))
    · congr 1; exact (rank_biproduct fun _ : PLift (a = a) => f).trans (Fintype.sum_subsingleton _ (PLift.up rfl))
  · simp only [biproduct.lift_desc, ← Functor.map_comp, ← Functor.map_sum, ri, CategoryTheory.Functor.map_id]
  · refine biproduct.hom_ext' _ _ fun a => biproduct.hom_ext _ _ fun a' => ?_
    obtain rfl | n := eq_or_ne a a' <;> simp [-Functor.map_comp, ← Functor.map_comp, *]
  · change _ = _ ≫ biproduct.map fun a => (P.Φ b).map ((single a).map (f a))
    exact biproduct.hom_ext _ _ fun a => by simp [-Functor.map_comp, ← Functor.map_comp, nat]

end Means

variable (F) {V X : Type} [Fintype V] [Fintype X] (s t : X → V) (E : V → A → C) (f : ∀ x, E (s x) ⟶ E (t x)) {η η' : ℝ}

def Related (η : ℝ) : Prop := ∃ (P : Means F A C 1) (φ : _), err P.Φ s t E f φ ≤ η

variable {F s t E f}

theorem Related.mono (h : Related F s t E f η) (l : η ≤ η') : Related F s t E f η' := h.imp fun _ => .imp fun _ h => h.trans l

theorem Means.related (P : Means F A C σ) (pos : 0 < σ) (φ) (h : err P.Φ s t E f φ ≤ σ * η) : Related F s t E f η := by
  obtain ⟨D, o, ⟨G⟩⟩ := P.isOver.exists_scale (inv_pos.2 pos).le
  exact ⟨P.comp G o (by positivity) (inv_mul_cancel₀ pos.ne'), _, (err_comp P.Φ s t E f G.toFunctor φ).trans_le ((inv_mul_le_iff₀ pos).2 h)⟩

end RamanujanBound.Pigeon
