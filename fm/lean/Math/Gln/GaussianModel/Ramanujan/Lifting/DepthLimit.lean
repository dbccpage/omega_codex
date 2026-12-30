import Gln.GaussianModel.Ramanujan.Lifting.Operation
import Gln.GaussianModel.Ramanujan.LengthCategory.Ultraproduct
import Mathlib.CategoryTheory.Center.Linear
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.PowerSeries.Basic

noncomputable section

namespace RamanujanBound.Lift
open CategoryTheory Limits Filter Topology

attribute [local instance] Abelian.hasFiniteBiproducts

variable {Λ : Type} [CommRing Λ] (ϖ : Λ) (K : Type) [Field K] [Algebra Λ K] [IsLocalization.Away ϖ K]
  (C₀ : Type) [SmallCategory C₀] [Abelian C₀] [Length C₀]

structure Deep (T : Cat Λ) (d : ℕ) extends C₀ ⥤ T where
  additive : toFunctor.Additive
  len_obj (W : C₀) : len (obj W) = (d + 1) * len W
  le_rank (W : C₀) : d * len W ≤ rank (ϖ • 𝟙 (obj W))

attribute [instance] Deep.additive

def Cat.rescale (C : Cat Λ) (d : ℕ) : Cat Λ :=
  @of Λ _ C _ _ _ {
    len X := 1 / (d + 1) * len X
    len_nonneg X := mul_nonneg (by positivity) (len_nonneg X)
    len_add := (isAdditive_len (C := C)).const_mul (1 / (d + 1))
    isZero_of_len h := isZero_of_len ((mul_eq_zero.1 h).resolve_left (by positivity)) }

def Cat.toRescale (C : Cat Λ) (d : ℕ) : LenFunctor Λ C (C.rescale d) (1 / (d + 1)) :=
  ⟨𝟭 C, ⟨rfl⟩, ⟨fun _ _ => rfl⟩, (LenFunctor.id Λ C).leftExact, (LenFunctor.id Λ C).rightExact, ⟨fun _ => rfl⟩⟩

section
variable (D : Type) [SmallCategory D] [Abelian D] [Linear Λ D]

open scoped IsMulCommutative in
theorem exists_linear (h : ∀ X : D, IsIso (ϖ • 𝟙 X)) : ∃ _ : Linear K D, ∀ (a : Λ) {X Y : D} (f : X ⟶ Y), algebraMap Λ K a • f = a • f := by
  have u : IsUnit (Linear.toCatCenter Λ D ϖ) := (isUnit_iff_isIso _).2 ((NatTrans.isIso_iff_isIso_app _).2 h)
  refine ⟨.ofRingMorphism (IsLocalization.Away.lift ϖ u), fun a X Y f => ?_⟩
  change (IsLocalization.Away.lift ϖ u (algebraMap Λ K a)).app X ≫ f = _
  rw [IsLocalization.Away.lift_eq]
  exact (Linear.smul_comp _ _ _ a (𝟙 X) f).trans (by simp)

def inverts : ObjectProperty D := fun X => IsIso (ϖ • 𝟙 X)

variable [Length D]

variable {D} in
theorem inverts_iff {X : D} : inverts ϖ D X ↔ len X ≤ rank (ϖ • 𝟙 X) := by
  rw [inverts, isIso_iff_rank, and_self]; exact (rank_le_src _).ge_iff_eq.symm

instance : (inverts ϖ D).IsSerreClass where
  exists_zero := ⟨_, isZero_zero D, by simp [inverts_iff]⟩
  prop_of_mono {X Y} f _ (_ : IsIso _) :=
    (inverts_iff ϖ).2 ((mono_iff_rank _).1 (mono_of_mono_fac (by simp : (ϖ • 𝟙 X) ≫ f = f ≫ (ϖ • 𝟙 Y)))).ge
  prop_of_epi {X Y} f _ (_ : IsIso _) :=
    (inverts_iff ϖ).2 ((epi_iff_rank _).1 (epi_of_epi_fac (by simp : f ≫ (ϖ • 𝟙 Y) = (ϖ • 𝟙 X) ≫ f))).ge
  prop_X₂_of_shortExact {S} h a b := by
    rw [inverts_iff] at *
    have := h.mono_f
    have := h.epi_g
    linarith [len_add S h, rank_τ₁_add_τ₃_le (ShortComplex.homMk (S₁ := S) (S₂ := S) (ϖ • 𝟙 _) (ϖ • 𝟙 _) (ϖ • 𝟙 _) (by simp) (by simp))
      |>.trans' (add_le_add a b) |>.trans_eq (rfl : _ = rank (ϖ • 𝟙 S.X₂))]

instance : Length (inverts ϖ D).FullSubcategory where
  toSemiLength := .comap (inverts ϖ D).ι
  isZero_of_len {X} h := .of_full_of_faithful_of_isZero (inverts ϖ D).ι _ (isZero_of_len (X := X.obj) h)

end

variable {ϖ C₀} {T : Cat Λ}

theorem Act.rank_smul {k : Type} [CommRing k] [Algebra k Λ] [Linear k C₀] {U : Act k ϖ C₀} (a : Λ) : rank (a • 𝟙 U) = rank (U.obj.e a) :=
  ((rank_map (Act.forget k ϖ C₀) _).trans (one_mul _)).symm.trans (congrArg rank (Category.comp_id (U.obj.e a)))

theorem exists_limit (deep : ∀ d, Deep ϖ C₀ T d) (C : Cat Λ) : ∃ (D : LenCat K) (M : ExactLengthFunctor T C ⥤ C₀ ⥤ D), M.Additive ∧ (∀ F, (M.obj F).Additive) ∧
    (∀ (a : Λ) {F G} (f : F ⟶ G) W, (M.map (a • f)).app W = algebraMap Λ K a • (M.map f).app W) ∧
    (∀ {F c} W, IsLen F.obj c → len ((M.obj F).obj W) = c * len W) ∧
    ∀ {F G H : ExactLengthFunctor T C} {f : F ⟶ G} {g : G ⟶ H}, (∀ U, Short (f.hom.app U) (g.hom.app U)) → ∀ W, Short ((M.map f).app W) ((M.map g).app W) := by
  let 𝒰 := hyperfilter ℕ
  let B := BddFamily 𝒰 fun d => C.rescale d
  let P := inverts ϖ (NullSerreQuotient B)
  obtain ⟨_, lin⟩ := exists_linear ϖ K P.FullSubcategory fun X => (P.isIso_hom_iff _).1 X.2
  have l {F : T ⥤ C} {c} (h : IsLen F c) (W d) : len ((C.toRescale d).obj (F.obj ((deep d).obj W))) = c * len W := by
    rw [len_obj (C.toRescale d).toFunctor, h.len_obj, Deep.len_obj]; field_simp
  let N : ExactLengthFunctor T C ⥤ C₀ ⥤ B := {
    obj F := BddFamily.lift 𝒰 (fun d => (deep d).toFunctor ⋙ F.obj ⋙ (C.toRescale d).toFunctor) fun W =>
      F.2.elim fun _ h => isBdd_of_le fun d => (l h W d).le
    map f := ⟨fun W => BddFamily.homMk fun d => (C.toRescale d).map (f.hom.app _), fun _ _ _ => BddFamily.hom_ext fun _ => f.hom.naturality _⟩
    map_id _ := rfl
    map_comp _ _ := rfl }
  have lN {F : ExactLengthFunctor T C} {c} (h : IsLen F.obj c) (W) : len ((N.obj F).obj W) = c * len W :=
    tendsto_nhds_unique (BddFamily.tendsto_len _) (tendsto_const_nhds.congr fun d => (l h W d).symm)
  have inv (F W) : P ((NullSerreQuotient.Q B).obj ((N.obj F).obj W)) := by
    obtain ⟨c, h⟩ := F.2
    obtain ⟨_, _⟩ := h.preserves
    have := h.linear
    have : Scales F.obj c := ⟨h.len_obj⟩
    refine (inverts_iff ϖ).2 ?_
    rw [← (NullSerreQuotient.Q B).map_id, ← Functor.map_smul, NullSerreQuotient.rank_map, NullSerreQuotient.len_obj, lN h]
    obtain n | n := le_total c 0
    · exact (mul_nonpos_of_nonpos_of_nonneg n (len_nonneg W)).trans (rank_nonneg _)
    refine le_of_tendsto_of_tendsto' (by simpa using ((tendsto_natCast_div_add_atTop (1 : ℝ)).mul_const (c * len W)).mono_left Nat.hyperfilter_le_atTop)
      (BddFamily.tendsto_rank _) fun d => ?_
    change _ ≤ rank ((C.toRescale d).map (ϖ • 𝟙 (F.obj.obj ((deep d).obj W))))
    rw [← F.obj.map_id, ← F.obj.map_smul, rank_map, rank_map]
    grw [← (deep d).le_rank]; exact le_of_eq (by ring)
  refine ⟨.of P.FullSubcategory, {
    obj F := P.lift (N.obj F ⋙ NullSerreQuotient.Q B) (inv F)
    map f := ⟨fun W => ObjectProperty.homMk ((NullSerreQuotient.Q B).map ((N.map f).app W)), fun _ _ g =>
      P.hom_ext ((Functor.whiskerRight (N.map f) (NullSerreQuotient.Q B)).naturality g)⟩
    map_id _ := NatTrans.ext (funext fun _ => P.hom_ext ((NullSerreQuotient.Q B).map_id _))
    map_comp f g := NatTrans.ext (funext fun W => P.hom_ext ((NullSerreQuotient.Q B).map_comp ((N.map f).app W) ((N.map g).app W))) },
    ⟨fun {_ _ f g} => NatTrans.ext (funext fun W => P.hom_ext ((NullSerreQuotient.Q B).map_add (f := (N.map f).app W) (g := (N.map g).app W)))⟩,
    fun F => ?_, fun a _ _ f W => ?_, fun W h => lN h W, fun {_ _ _ f g} h W => ?_⟩
  · have := F.2.choose_spec.additive
    have : (N.obj F).Additive := by dsimp only [N]; infer_instance
    exact ⟨P.hom_ext (N.obj F ⋙ NullSerreQuotient.Q B).map_add⟩
  · exact (P.hom_ext ((NullSerreQuotient.Q B).map_smul a ((N.map f).app W))).trans (lin ..).symm
  · have s (d) := (h ((deep d).obj W)).map (C.toRescale d).toFunctor
    have : Short ((N.map f).app W) ((N.map g).app W) :=
      ⟨⟨fun _ _ e => BddFamily.hom_ext fun d => (s d).mono.1 _ _ (congrArg (·.hom d) e)⟩,
        ⟨BddFamily.hom_ext fun d => (s d).zero, (BddFamily.exact_iff _).2 fun d => (s d).exact.2⟩,
        ⟨fun _ _ e => BddFamily.hom_ext fun d => (s d).epi.1 _ _ (congrArg (·.hom d) e)⟩⟩
    have q := this.map (NullSerreQuotient.Q B)
    exact ⟨P.ι.mono_of_mono_map q.mono, ⟨P.hom_ext q.zero, P.ι.reflects_exact_of_faithful _ q.exact.2⟩, P.ι.epi_of_epi_map q.epi⟩

section
open PowerSeries
variable {k : Type} [Field k] {C : LenCat k} (d : ℕ) (W : C)

def toeplitz (a : k⟦X⟧) : (⨁ fun _ : Fin (d + 1) => W) ⟶ ⨁ fun _ : Fin (d + 1) => W :=
  biproduct.matrix fun i j : Fin (d + 1) => coeff j (X ^ i.1 * a) • 𝟙 W

theorem isAct_toeplitz : IsAct k (X : k⟦X⟧) ⟨_, toeplitz d W⟩ := by
  refine ⟨fun c => ?_, fun a b => ?_, fun a b => ?_, d + 1, ?_⟩ <;> dsimp only [toeplitz] <;>
    refine biproduct.hom_ext _ _ fun l => biproduct.hom_ext' _ _ fun i => ?_
  · obtain rfl | n := eq_or_ne i l <;> simp [coeff_X_pow, Fin.val_inj, Ne.symm, *]
  · simp [mul_add, add_smul]
  · simp only [Category.assoc, biproduct.matrix_π, biproduct.ι_desc, biproduct.ι_matrix_assoc, biproduct.lift_desc, Linear.smul_comp,
      Category.id_comp, smul_smul, ← Finset.sum_smul, ← mul_assoc]
    generalize X ^ i.1 * a = u
    rw [Fin.sum_univ_eq_sum_range (fun j => coeff j u * coeff l (X ^ j * b)), coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    congr 1
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_subset_range.2 l.2) ?_ ?_ <;> intro j h <;> rw [coeff_X_pow_mul'] <;> grind
  · simp [← pow_add, coeff_X_pow]; omega

theorem le_rank_toeplitz : d * len W ≤ rank (toeplitz d W X) := by
  have : (biproduct.desc fun i : Fin d => biproduct.ι (fun _ : Fin (d + 1) => W) i.castSucc) ≫ toeplitz d W X ≫
      (biproduct.lift fun i : Fin d => biproduct.π (fun _ : Fin (d + 1) => W) i.succ) = 𝟙 _ := by
    refine biproduct.hom_ext _ _ fun l => biproduct.hom_ext' _ _ fun i => ?_
    obtain rfl | n := eq_or_ne i l <;> simp [toeplitz, coeff_X_pow, ← pow_succ, Fin.val_inj, Ne.symm, *]
  exact le_of_eq_of_le (by simp) ((congrArg rank this).ge.trans (rank_comp_comp_le ..))

variable (C) in
def deep : Deep (X : k⟦X⟧) C (.of (Act k (X : k⟦X⟧) C)) d where
  obj W := ⟨_, isAct_toeplitz d W⟩
  map f := ObjectProperty.homMk ⟨biproduct.map fun _ => f, fun a =>
    biproduct.hom_ext _ _ fun l => biproduct.hom_ext' _ _ fun i => by simp [toeplitz]⟩
  map_id W := Act.hom_ext (biproduct.hom_ext _ _ fun l => by simp)
  map_comp f g := Act.hom_ext (biproduct.hom_ext _ _ fun l => by simp)
  additive := ⟨Act.hom_ext (biproduct.hom_ext _ _ fun l => .trans (by simp) (Preadditive.add_comp ..).symm)⟩
  len_obj W := (len_biproduct fun _ : Fin (d + 1) => W).trans (by simp)
  le_rank W := (le_rank_toeplitz d W).trans (Act.rank_smul (U := ⟨_, isAct_toeplitz d W⟩) X).ge

end

end RamanujanBound.Lift
