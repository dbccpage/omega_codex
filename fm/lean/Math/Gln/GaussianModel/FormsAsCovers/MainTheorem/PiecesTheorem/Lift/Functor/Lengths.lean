import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Constants.WildTensor
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Matrices.GradedPencil

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language GenericFibreTheory.Rational
open GaussianFoundations.Laurent (OpField)
open Grand (AxesMap)
open Grand.Lift (Carrier)
open FormsAsCovers.Summit.Far.Lift (Support numbers huge charge huge_pos)
open FormsAsCovers.Summit.Near.Second (wildTensorOnComplex)
open Language.Thick (coh)
open Transport.Frame (irreg)

variable {G B S G' B' S' K R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  [AddCommGroup G'] [DecidableEq G'] [Module ℝ G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜'] {r r' : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r'} {𝔸' : Axes 𝒜' r}
  [OpField K] [Ring R] [Algebra ℚ R] [BigLength R]

variable (𝔸) in
structure Probe (A : Rich 𝔸') where
  D : Support A
  t ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] : 𝔸'.Mod R → ℝ
  isTest (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] : D.IsTest (t (R := R))
  f : AxesMap 𝔸' 𝔸
  affine : f.Affine

namespace Probe

variable {A : Rich 𝔸'} (τ : Probe 𝔸 A)

instance : Fact τ.f.Affine := ⟨τ.affine⟩

def measure : Measure (Far.Lift.Sym A) where
  c R _ _ _ X := τ.D.length (τ.t (R := R)) ((onOps _ (blur R)).obj X) / huge r
  isSylvester R _ _ _ := isSylvester_div ((τ.isTest R).isSylvester.comap (onOps _ (blur R))) huge_pos.le
  le R _ _ _ _ := (div_le_iff₀' huge_pos).2 ((τ.isTest R).length_le _)

def size (V : Carrier K R) (X : Ops (Far.Lift.Sym A) (Spaces Kᵐᵒᵖ)) : ℝ := τ.D.length (τ.t (R := R)) ((onOps _ (onSpaces V)).obj X) / huge r / (moduleLength R V.V).toReal

theorem isSylvester (V : Carrier K R) : Far.Lift.IsSylvester (τ.size V) :=
  isSylvester_div (isSylvester_div ((τ.isTest R).isSylvester.comap (onOps _ (onSpaces V))) huge_pos.le) ENNReal.toReal_nonneg

theorem via_eq (V : Carrier K R) (X) : τ.measure.via V X = τ.size V ((onOps _ (blur _)).obj X) :=
  congrArg (· / huge r / _) ((τ.isTest R).isSylvester.congr (Ops.isoMk ((spacesIso V).app X.obj) fun s => (spacesIso V).hom.naturality (X.e s)))

theorem size_le (V : Carrier K R) {X M} (p : Pencil τ.D X M) : τ.size V X ≤ len (M.obj (high τ.D)) := by
  refine div_le_of_le_mul₀ ENNReal.toReal_nonneg (len_nonneg _) ((div_le_iff₀' huge_pos).2 ((Far.Lift.Rule.size_le_len (s := τ.D.rule R) (τ.isTest R).cls _).trans ?_))
  refine mul_le_mul (show 10 ^ 9 * (numbers r).C ≤ _ by linarith [Far.Lift.le_huge (r := r) (n := 1), Far.Lift.C_pos (r := r)]) ?_ (len_nonneg _) huge_pos.le
  let q := p.map (onSpaces V)
  have e := cokernel.condition (𝟙 _ - (onSpaces V).map (X.e .row))
  rw [Preadditive.sub_comp, sub_eq_zero, Category.id_comp] at e
  have := epi_of_epi_fac ((Category.assoc ..).symm.trans ((q.row.symm =≫ _).trans e.symm))
  rw [mul_comm, ← len_onSpaces]
  exact (rank_of_epi (q.inr ≫ cokernel.π (𝟙 _ - (onSpaces V).map (X.e .row)))).ge.trans (rank_le_src _)

structure Weighs (g : G) (Q : 𝔸.Mod Kᵐᵒᵖ) (ν η : ℝ) : Prop where
  has {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] (V : Carrier K R) : τ.D.Has ((wildTensorOnComplex V τ.f g).obj Q)
  eq {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] (V : Carrier K R) : 0 < (moduleLength R V.V).toReal →
    (charge τ.D.h ((wildTensorOnComplex V τ.f g).obj Q)).re + τ.t ((wildTensorOnComplex V τ.f g).obj Q) = (moduleLength R V.V).toReal * ν
  irreg : ∀ n ∈ Finset.Icc 1 (numbers r).N, irreg Q (τ.f.deg (n • τ.D.h) + g) ≤ η

namespace Weighs

variable {τ} {g : G} {Q : 𝔸.Mod Kᵐᵒᵖ} {ν η : ℝ} (w : τ.Weighs g Q ν η) (V : Carrier K R)
include w

theorem irreg_le (n) (m : n ∈ Finset.Icc 1 (numbers r).N) : Transport.Frame.irreg ((wildTensorOnComplex V τ.f g).obj Q) (n • τ.D.h) ≤ (moduleLength R V.V).toReal * η := by
  refine .trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (w.irreg n m) ENNReal.toReal_nonneg)
  rw [Transport.Frame.irreg, Transport.Frame.irreg, Near.Second.len_coh_onCx, mul_sub, ← ENNReal.toReal_ofReal (r := Tests.Mods.row Q _) ENNReal.toReal_nonneg,
    ← ENNReal.toReal_ofReal (r := Tests.Mods.row ((wildTensorOnComplex V τ.f g).obj Q) _) ENNReal.toReal_nonneg, Transport.ofReal_row, Transport.ofReal_row, ← ENNReal.toReal_mul, ← ENNReal.tsum_mul_left]
  exact congrArg (·.toReal - _) (tsum_congr fun j => Near.Second.hl_derive_eq_mlen_mul V τ.f g Q.obj _ j)

variable {X : Ops (Far.Lift.Sym A) (Spaces Kᵐᵒᵖ)} {M : GrMod 𝒜 (Spaces Kᵐᵒᵖ)} {N : GrMod 𝒜' (Spaces Kᵐᵒᵖ)} (p : Pencil τ.D X N) (e : N ≅ moved τ.f g M) (pos : 0 < (moduleLength R V.V).toReal)

omit w in
theorem error_le {Z N : GrMod 𝒜 (Spaces Kᵐᵒᵖ)} (u : Z ⟶ N) {Z' N'} (i : Z' ≅ _) (j : N' ≅ _) {a} (l : isoError (u.app (τ.f.deg a + g)) ≤ η) :
    isoError ((i.hom ≫ (GrMod.mapCoefficientsFunctor 𝒜' (onSpaces V)).map (movedHom τ.f g u) ≫ j.inv).app a) ≤ (moduleLength R V.V).toReal * η := by
  refine .trans (le_of_eq (.trans ?_ (isoError_onSpaces V _))) (mul_le_mul_of_nonneg_left l ENNReal.toReal_nonneg)
  have key {X Y X' Y' : Spaces R} (f : X ⟶ Y) (i : X' ≅ X) (j : Y' ≅ Y) : isoError (i.hom ≫ f ≫ j.inv) = isoError f := by
    rw [isoError_eq, isoError_eq, rank_epi_comp, rank_comp_mono, len_congr i, len_congr j]
  exact key _ ((GrMod.eval 𝒜' _ a).mapIso i) ((GrMod.eval 𝒜' _ a).mapIso j)

include p e pos

theorem abs_le (v : M ⟶ coh 0 Q) (l : ∀ a ∈ [low τ.D, high τ.D], isoError (v.app (τ.f.deg a + g)) ≤ η) : |τ.size V X - ν / huge r| ≤ η := by
  obtain ⟨j⟩ := nonempty_coh_onCx_iso V τ.f g Q
  have key := (p.map (onSpaces V)).abs_le (τ.isTest R) (w.has V) (w.irreg_le V) _ fun a m => error_le V v ((GrMod.mapCoefficientsFunctor 𝒜' (onSpaces V)).mapIso e) j (l a m)
  have h := huge_pos (r := r)
  rw [w.eq V pos, ← mul_assoc, ← div_le_iff₀' (by positivity), ← abs_of_pos (mul_pos h pos), ← abs_div, sub_div] at key
  refine (congrArg _ (congrArg₂ _ (div_div ..) ?_)).trans_le key
  field_simp

theorem le (total : p.IsTotal) {Z : GrMod 𝒜 (Spaces Kᵐᵒᵖ)} (inv : Inverts τ.D (moved τ.f g Z)) (u : Z ⟶ M) (v : Z ⟶ coh 0 Q)
    (l : ∀ a ∈ [low τ.D, high τ.D], isoError (u.app (τ.f.deg a + g)) ≤ η ∧ isoError (v.app (τ.f.deg a + g)) ≤ η) : τ.size V X ≤ ν / huge r + 3 * η := by
  obtain ⟨j⟩ := nonempty_coh_onCx_iso V τ.f g Q
  have key := (p.map (onSpaces V)).length_le (τ.isTest R) (w.has V) (w.irreg_le V) (total.map _) (inv.map (onSpaces V)) _ _ fun a m =>
    ⟨error_le V u (.refl _) ((GrMod.mapCoefficientsFunctor 𝒜' (onSpaces V)).mapIso e) (l a m).1, error_le V v (.refl _) j (l a m).2⟩
  have h := huge_pos (r := r)
  rw [w.eq V pos] at key
  exact (div_le_iff₀ pos).2 ((div_le_iff₀ h).2 (key.trans_eq (by field_simp)))

end Weighs

end Probe

end FormsAsCovers.Summit.Prime.Lift
