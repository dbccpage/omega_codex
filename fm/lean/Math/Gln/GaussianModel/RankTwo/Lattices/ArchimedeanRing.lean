import Mathlib

noncomputable section
namespace RankTwoForms
open NumberField MeasureTheory Topology
variable (F : Type) [Field F]

def archAlg : Subalgebra ℝ (InfinitePlace F → ℂ) where
  carrier := {x | ∀ v, v.IsReal → (x v).im = 0}
  mul_mem' a b v r := by simp [a v r, b v r]
  add_mem' a b v r := by simp [a v r, b v r]
  algebraMap_mem' _ _ _ := rfl

def ArchOf : Type := archAlg F

namespace ArchOf
variable {F} [NumberField F]

instance instNormedCommRing : NormedCommRing (ArchOf F) := inferInstanceAs (NormedCommRing (archAlg F))
instance : NormedAlgebra ℝ (ArchOf F) := inferInstanceAs (NormedAlgebra ℝ (archAlg F))
instance : FiniteDimensional ℝ (ArchOf F) := inferInstanceAs (FiniteDimensional ℝ (archAlg F))
instance : NormOneClass (ArchOf F) := ⟨norm_one (α := InfinitePlace F → ℂ)⟩
instance instNontrivial : Nontrivial (ArchOf F) := NormOneClass.nontrivial
instance instCharZero : CharZero (ArchOf F) := charZero_of_injective_algebraMap (algebraMap ℝ _).injective
instance : IsArtinianRing (ArchOf F) := .of_finite ℝ _
instance : ProperSpace (ArchOf F) := FiniteDimensional.proper_real _
instance instMeasurableSpace : MeasurableSpace (ArchOf F) := borel _
instance instBorelSpace : BorelSpace (ArchOf F) := ⟨rfl⟩
irreducible_def haar : Measure (ArchOf F) := .addHaar
instance : MeasureSpace (ArchOf F) := ⟨haar⟩
instance instIsAddHaarMeasureVolume : (volume : Measure (ArchOf F)).IsAddHaarMeasure := by rw [show volume = _ from haar_def (F := F)]; infer_instance
instance : FunLike (ArchOf F) (InfinitePlace F) ℂ := ⟨Subtype.val, Subtype.val_injective⟩

variable (x y : ArchOf F) (v : InfinitePlace F)
set_option linter.unusedSectionVars false

def of (f : InfinitePlace F → ℂ) (h : ∀ v, v.IsReal → (f v).im = 0) : ArchOf F := ⟨f, h⟩
@[simp] theorem of_apply (f h) : of f h v = f v := rfl
@[ext] theorem ext {x y : ArchOf F} (h : ∀ v, x v = y v) : x = y := DFunLike.ext _ _ h
theorem im_eq_zero {v : InfinitePlace F} (r : v.IsReal) : (x v).im = 0 := Subtype.prop x v r
def toPi : ArchOf F →ₐ[ℝ] InfinitePlace F → ℂ := (archAlg F).val
def eval : ArchOf F →ₐ[ℝ] ℂ := (Pi.evalAlgHom ℝ _ v).comp toPi
@[simp] theorem toPi_apply : toPi x = x := rfl
@[simp] theorem eval_apply : eval v x = x v := rfl
@[simp] theorem zero_apply : (0 : ArchOf F) v = 0 := rfl
@[simp] theorem one_apply : (1 : ArchOf F) v = 1 := rfl
@[simp] theorem add_apply : (x + y) v = x v + y v := rfl
@[simp] theorem sub_apply : (x - y) v = x v - y v := rfl
@[simp] theorem neg_apply : (-x) v = -x v := rfl
@[simp] theorem mul_apply : (x * y) v = x v * y v := rfl
@[simp] theorem pow_apply (n : ℕ) : (x ^ n) v = x v ^ n := rfl
@[simp] theorem smul_apply (t : ℝ) : (t • x) v = t • x v := rfl
@[simp] theorem natCast_apply (n : ℕ) : (n : ArchOf F) v = n := rfl
@[simp] theorem intCast_apply (n : ℤ) : (n : ArchOf F) v = n := rfl
@[simp] theorem ofNat_apply (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : ArchOf F) v = ofNat(n) := rfl
@[simp] theorem algebraMap_apply (t : ℝ) : algebraMap ℝ (ArchOf F) t v = t := rfl
@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → ArchOf F) : (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := map_sum (eval v) ..
@[simp] theorem prod_apply {ι : Type*} (s : Finset ι) (f : ι → ArchOf F) : (∏ i ∈ s, f i) v = ∏ i ∈ s, f i v := map_prod (eval v) ..

theorem norm_def : ‖x‖ = ‖(x : _ → ℂ)‖ := rfl
theorem norm_apply_le : ‖x v‖ ≤ ‖x‖ := norm_le_pi_norm (x : _ → ℂ) v
theorem norm_le_iff {x : ArchOf F} {r : ℝ} : ‖x‖ ≤ r ↔ ∀ v, ‖x v‖ ≤ r := pi_norm_le_iff_of_nonempty (x : _ → ℂ)
theorem isClosedEmbedding_coe : IsClosedEmbedding fun x : ArchOf F => (x : _ → ℂ) := (AddMonoidHomClass.isometry_of_norm toPi fun _ => rfl).isClosedEmbedding
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → ArchOf F} : Continuous f ↔ ∀ v, Continuous (f · v) :=
  isClosedEmbedding_coe.continuous_iff.trans continuous_pi_iff
theorem measurable_iff {X : Type*} [MeasurableSpace X] {f : X → ArchOf F} : Measurable f ↔ ∀ v, Measurable (f · v) :=
  isClosedEmbedding_coe.measurableEmbedding.measurable_comp_iff.symm.trans measurable_pi_iff
@[fun_prop] theorem continuous_apply : Continuous fun x : ArchOf F => x v := continuous_iff.1 continuous_id v
@[fun_prop] theorem measurable_apply : Measurable fun x : ArchOf F => x v := (continuous_apply v).measurable
section
variable {X : Type*} {f : X → ArchOf F}
@[fun_prop] theorem continuous_apply' [TopologicalSpace X] (h : Continuous f) : Continuous (f · v) := (continuous_apply v).comp h
@[fun_prop] theorem continuousOn_apply [TopologicalSpace X] {s} (h : ContinuousOn f s) : ContinuousOn (f · v) s := (continuous_apply v).comp_continuousOn h
@[fun_prop] theorem continuousAt_apply [TopologicalSpace X] {a} (h : ContinuousAt f a) : ContinuousAt (f · v) a := (continuous_apply v).continuousAt.comp h
@[fun_prop] theorem measurable_apply' [MeasurableSpace X] (h : Measurable f) : Measurable (f · v) := (measurable_apply v).comp h
end

instance instInv : Inv (ArchOf F) := ⟨fun x => of (fun v => (x v)⁻¹) fun _ r => by simp [x.im_eq_zero r]⟩
instance : Star (ArchOf F) := ⟨fun x => of (fun v => star (x v)) fun _ r => by simp [x.im_eq_zero r]⟩
protected def exp : ArchOf F := of (fun v => (x v).exp) fun _ r => by simp [Complex.exp_im, x.im_eq_zero r]
def ofReal (f : InfinitePlace F → ℝ) : ArchOf F := of (f ·) fun _ _ => rfl
@[simp] theorem inv_apply : x⁻¹ v = (x v)⁻¹ := rfl
@[simp] theorem star_apply : star x v = star (x v) := rfl
@[simp] theorem exp_apply : x.exp v = (x v).exp := rfl
@[simp] theorem ofReal_apply (f) : ofReal f v = f v := rfl
@[fun_prop] theorem continuous_exp : Continuous (ArchOf.exp (F := F)) := continuous_iff.2 fun v => (continuous_apply v).cexp
instance : ContinuousStar (ArchOf F) := ⟨continuous_iff.2 fun v => (continuous_apply v).star⟩

def ofField : F →+* ArchOf F := (RingHom.pi fun v : InfinitePlace F => v.embedding).codRestrict (archAlg F) fun x _ r =>
  congrArg Complex.im (InfinitePlace.embedding_of_isReal_apply r x).symm

end ArchOf
end RankTwoForms
