import Gln.GaussianModel.TensorProducts.LocalCalculus.LocalClasses
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
namespace GaussianTensorProducts
open NNReal Finset MeasureTheory

section
variable {A M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

theorem exists_extend (β : (A → ℂ) →ₗ[ℂ] M →ₗ[ℂ] N) : ∃ L : (A → M) →ₗ[ℂ] N, ∀ f m, L (fun x => f x • m) = β f m := by
  classical
  let T := TensorProduct.lift (LinearMap.mk₂ ℂ (fun (f : A → ℂ) (m : M) x => f x • m) (fun _ _ _ => funext fun _ => add_smul ..)
    (fun _ _ _ => funext fun _ => mul_smul ..) (fun _ _ _ => funext fun _ => smul_add ..) fun _ _ _ => funext fun _ => smul_comm ..)
  let b := Module.Free.chooseBasis ℂ M
  have key (t : TensorProduct ℂ (A → ℂ) M) (k x) : TensorProduct.equivFinsuppOfBasisRight b t k x = b.repr (T t x) k := by
    induction t with
    | tmul f m => simp [T, mul_comm]
    | add _ _ h k => simp [h, k]
  obtain ⟨g, e⟩ := T.exists_leftInverse_of_injective <| LinearMap.ker_eq_bot'.2 fun t z =>
    (TensorProduct.equivFinsuppOfBasisRight b).injective (by ext; simp [key, z])
  exact ⟨TensorProduct.lift β ∘ₗ g, fun f m => congrArg (TensorProduct.lift β) (LinearMap.congr_fun e (f ⊗ₜ m))⟩

theorem exists_coords [Fintype A] (v : A → M) : ∃ c : A → M →ₗ[ℂ] ℂ, (∀ l k, ‖c l (v k)‖ ≤ 1) ∧ ∀ k, ∑ l, c l (v k) • v l = v k := by
  classical
  let T : EuclideanSpace ℂ A →ₗ[ℂ] M := Fintype.linearCombination ℂ v ∘ₗ (WithLp.linearEquiv 2 ℂ (A → ℂ)).toLinearMap
  obtain ⟨g, e⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨g, rfl⟩ := g.exists_extend
  have back (x) : T (g (T x)) = T x := congrArg Subtype.val (LinearMap.congr_fun e (T.rangeRestrict x))
  let π := (LinearMap.ker T)ᗮ.starProjection
  have same (x) : π (g (T x)) = π x := by
    rw [← sub_eq_zero, ← map_sub]; exact Submodule.starProjection_orthogonal_apply_eq_zero (by simp [back])
  have val (k) : v k = T (EuclideanSpace.single k 1) := by simp [T]
  refine ⟨fun l => EuclideanSpace.projₗ l ∘ₗ π.toLinearMap ∘ₗ g, fun l k => ?_, fun k => ?_⟩
  · change ‖π (g (v k)) l‖ ≤ 1
    rw [val, same]
    exact (PiLp.norm_apply_le _ l).trans ((Submodule.norm_starProjection_apply_le ..).trans (by simp))
  change T (π (g (v k))) = v k
  rw [val, same, Submodule.starProjection_orthogonal_val, map_sub, sub_eq_self]
  exact (LinearMap.ker T).starProjection_apply_mem _

end

variable {P P' : Type} {X : Loc P} {f g : P → ℝ → ℂ}

def scal : (P → ℝ → ℂ) →ₐ[ℂ] Loc P where
  toFun f p s := algebraMap ℂ _ (f p s)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  commutes' _ := rfl

@[simp] theorem scal_apply (p s) : scal f p s = algebraMap ℂ _ (f p s) := rfl
theorem cut_eq (U : P → ℝ) : cut U = scal fun p s => if s < U p then 1 else 0 := by ext; simp [cut]
theorem lab_eq_scal (w : P → ℂ) : lab w = scal fun p _ => w p := rfl

theorem exists_mass : ∃ L : (ℝ≥0 → ℂ) →ₗ[ℂ] ℂ, ∀ (f : ℝ → ℂ) U, IntervalIntegrable f volume 0 (max U 0) →
    L (fun s => if s < U then f s else 0) = ∫ s in 0..max U 0, f s := by
  let V : Submodule ℂ (ℝ≥0 → ℂ) := ⟨⟨⟨{g | IntegrableOn (fun s : ℝ => g s.toNNReal) (.Ioi 0) volume}, fun a b => Integrable.add a b⟩, integrableOn_zero⟩, fun c _ h => h.smul c⟩
  obtain ⟨L, e⟩ := LinearMap.exists_extend (⟨⟨fun g => ∫ s : ℝ in .Ioi 0, g.1 s.toNNReal, fun a b => integral_add a.2 b.2⟩, fun c _ => integral_smul c _⟩ : V →ₗ[ℂ] ℂ)
  refine ⟨L, fun f U i => ?_⟩
  have eq : (Set.Ioi 0).EqOn ((Set.Ioo 0 (max U 0)).indicator f) fun s : ℝ => if s.toNNReal < U then f s.toNNReal else 0 := fun s (z : 0 < s) => by
    simp [Set.indicator, z, z.le, z.not_gt]
  refine (LinearMap.congr_fun e ⟨fun s => if s < U then f s else 0,
    ((i.1.mono_set Set.Ioo_subset_Ioc_self).integrable_indicator measurableSet_Ioo).integrableOn.congr_fun eq measurableSet_Ioi⟩).trans ?_
  refine (setIntegral_congr_fun measurableSet_Ioi eq.symm).trans ?_
  rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.2 Set.Ioo_subset_Ioi_self, intervalIntegral.integral_of_le (le_max_right ..), integral_Ioc_eq_integral_Ioo]

def mass : (ℝ≥0 → ℂ) →ₗ[ℂ] ℂ := exists_mass.choose

variable (P) in
theorem exists_total : ∃ L : Loc P →ₗ[ℂ] Poly P, ∀ f η, L (scal f * poly η) = Poly.of (fun p => mass fun s => f p s) * η := by
  obtain ⟨L, e⟩ := exists_extend (LinearMap.mul ℂ (Poly P) ∘ₗ Poly.of ∘ₗ .pi fun p : P => mass ∘ₗ LinearMap.funLeft ℂ ℂ (Prod.mk p))
  refine ⟨L ∘ₗ (LinearEquiv.curry ℂ (Poly P) P ℝ≥0).symm.toLinearMap, fun f η => Eq.trans (congrArg L ?_) (e (fun x => f x.1 x.2) η)⟩
  ext x; exact (Algebra.smul_def (f x.1 x.2) η).symm

def Loc.total : Loc P →ₗ[ℂ] Poly P := (exists_total P).choose

def integ : Loc P →ₗ[ℂ] Loc P := poly.toLinearMap ∘ₗ Loc.total

theorem integ_apply (X : Loc P) : integ X = poly X.total := rfl
theorem Loc.total_scal (f : P → ℝ → ℂ) (η) : total (scal f * poly η) = Poly.of (fun p => mass fun s => f p s) * η := (exists_total P).choose_spec f η

theorem Loc.total_cut (U : P → ℝ) (i : ∀ p s, IntervalIntegrable (f p) volume 0 s) (η) :
    total (cut U * (scal f * poly η)) = Poly.of (fun p => ∫ s in 0..max (U p) 0, f p s) * η := by
  rw [← mul_assoc, cut_eq, ← map_mul, total_scal]
  congr with p
  simpa [mass] using exists_mass.choose_spec (f p) (U p) (i ..)

@[elab_as_elim] theorem Step.induction {M : Loc P → Prop} (h : Step X) (base : ∀ f η, M (scal f * GaussianTensorProducts.poly η)) (add : ∀ X Y, M X → M Y → M (X + Y)) : M X := by
  induction h generalizing M with
  | lab w => simpa [lab_eq_scal] using base (fun p _ => w p) 1
  | cut U => rw [cut_eq]; simpa using base _ 1
  | poly η => simpa using base 1 η
  | add _ _ a b => exact add _ _ (a base add) (b base add)
  | @mul X Y _ _ a b =>
    refine a (M := fun X => M (X * Y)) (fun f η => b (M := fun Y => M (_ * Y)) (fun g ζ => ?_) fun _ _ x y => mul_add (_ : Loc P) .. ▸ add _ _ x y)
      fun _ _ x y => add_mul (_ : Loc P) .. ▸ add _ _ x y
    rw [mul_mul_mul_comm, ← map_mul, ← map_mul]; exact base ..

theorem Step.total_mul (h : Step X) (η) : Loc.total (X * GaussianTensorProducts.poly η) = X.total * η := by
  refine h.induction (fun f ζ => ?_) fun _ _ a b => by simp only [add_mul, map_add, a, b]
  rw [mul_assoc, ← map_mul, Loc.total_scal, Loc.total_scal, mul_assoc]

@[simp] theorem Loc.pull_scal (e : P' → P) : Loc.pull e (scal f) = scal fun p => f (e p) := by ext; simp [Loc.pull_apply]
theorem Loc.pull_poly (e : P' → P) (η) : Loc.pull e (poly η) = poly (Poly.lift (Poly.of ∘ₗ LinearMap.funLeft ℂ ℂ e) η) := rfl

theorem Step.pull_integ (h : Step X) (e : P' → P) : Loc.pull e (integ X) = integ (Loc.pull e X) := by
  refine h.induction (fun f ζ => ?_) fun _ _ a b => by simp only [map_add, a, b]
  rw [map_mul (Loc.pull e), Loc.pull_scal, integ_apply, integ_apply, Loc.pull_poly, Loc.pull_poly, Loc.total_scal, Loc.total_scal, map_mul (Poly.lift _), Poly.lift_of]; rfl

theorem Loc.total_cut_mul_label (U : P → ℝ) (w : P → ℂ) : total (cut U * lab w) = Poly.of fun p => w p * max (U p) 0 := by
  simpa [lab_eq_scal, mul_comm (w _)] using total_cut (f := fun p _ => w p) U (by simp) 1

theorem integral_cut_mul_label (U : P → ℝ) (w : P → ℂ) : integ (cut U * lab w) = divisorCondition fun p => w p * max (U p) 0 := congrArg poly (Loc.total_cut_mul_label U w)
theorem integ_cut (U : P → ℝ) : integ (cut U) = dv fun p => max (U p) 0 := by simpa using integral_cut_mul_label U fun _ => 1

end GaussianTensorProducts
