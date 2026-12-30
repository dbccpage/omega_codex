import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.RationalDegreeRing
import Mathlib.RingTheory.GradedAlgebra.TensorProduct
import Mathlib.RingTheory.AdjoinRoot

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory RamanujanBound Finset TensorProduct
open Summit.Model (block block_apply)

structure Jets (m N : ℕ) where
  Λ : Type
  [ring : CommRing Λ]
  t : Fin m → Λ
  nil (j : Fin m) : IsNilpotent (t j)
  basis : Module.Basis (Fin m → Fin (N + 1)) ℤ Λ
  eq (α : Fin m → Fin (N + 1)) : basis α = ∏ j, t j ^ (α j).1

attribute [instance] Jets.ring

open Polynomial in
instance (m N) : Nonempty (Jets m N) := by
  let p := AdjoinRoot.powerBasis' (monic_X_pow (R := ℤ) ((N + 1) ^ m))
  have nil : IsNilpotent p.gen := ⟨_, (map_pow (AdjoinRoot.mk _) X _).symm.trans AdjoinRoot.mk_self⟩
  have : ∀ i : Module ℤ (AdjoinRoot (X ^ (N + 1) ^ m : ℤ[X])), ∃ b : @Module.Basis (Fin m → Fin (N + 1)) ℤ _ _ _ i, ∀ α, b α = ∏ j : Fin m, (AdjoinRoot.root _ ^ (N + 1) ^ j.1) ^ (α j).1 :=
    fun i => by
      obtain rfl := Subsingleton.elim (AdjoinRoot.instAlgebra _).toModule i
      exact ⟨p.basis.reindex (finFunctionFinEquiv.trans (finCongr (by simp [p]))).symm, fun α => by simp [← pow_mul, prod_pow_eq_pow_sum, mul_comm]; rfl⟩
  exact ⟨_, _, fun j : Fin m => nil.pow_of_pos (n := (N + 1) ^ j.1) (by positivity), _, (this _).choose_spec⟩

namespace Jets
variable {m N r : ℕ} (J : Jets m N) {G B R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] {𝒜 : G → AddSubgroup B} [GradedRing 𝒜] [Ring R] {g a b s : G} {y : J.Λ ⊗[ℤ] B} {x : B}

variable (𝒜) in
def grade (g : G) : Submodule J.Λ (J.Λ ⊗[ℤ] B) := (𝒜 g).toIntSubmodule.baseChange J.Λ

instance : GradedRing (J.grade 𝒜) :=
  letI : GradedAlgebra fun g => (𝒜 g).toIntSubmodule := { ‹GradedRing 𝒜› with }
  GradedAlgebra.baseChange _

def coord (α : Fin m → Fin (N + 1)) : J.Λ ⊗[ℤ] B →+ B := (Finsupp.applyAddHom α).comp (equivFinsuppOfBasisLeft J.basis).toAddMonoidHom

@[simp] theorem coord_tmul (α c) (x : B) : J.coord α (c ⊗ₜ x) = J.basis.repr c α • x := equivFinsuppOfBasisLeft_apply_tmul_apply ..
theorem sum_coord (y : J.Λ ⊗[ℤ] B) : ∑ α, J.basis α ⊗ₜ J.coord α y = y := by
  induction y with
  | add _ _ a b => simp [tmul_add, sum_add_distrib, a, b]
  | tmul c x => simp only [coord_tmul, ← smul_tmul, ← sum_tmul, Module.Basis.sum_repr]
theorem ext {y'} (h : ∀ α, J.coord α y = J.coord α y') : y = y' := by rw [← J.sum_coord y, ← J.sum_coord y']; simp only [h]
theorem coord_sum (f : _ → B) (α) : J.coord α (∑ β, J.basis β ⊗ₜ f β) = f α := by simp [Finsupp.single_apply]
theorem coord_mul (α) : J.coord α (y * 1 ⊗ₜ x) = J.coord α y * x := by induction y <;> simp [*, add_mul, mul_assoc]

omit [AddCommGroup G] [DecidableEq G] [GradedRing 𝒜] in
theorem tmul_mem (c) (h : x ∈ 𝒜 g) : c ⊗ₜ x ∈ J.grade 𝒜 g := Submodule.tmul_mem_baseChange_of_mem c h
omit [AddCommGroup G] [DecidableEq G] [GradedRing 𝒜] in
theorem coord_mem (h : y ∈ J.grade 𝒜 g) (α) : J.coord α y ∈ 𝒜 g := by
  obtain ⟨y, rfl⟩ := h
  induction y with
  | add _ _ a b => simpa using add_mem a b
  | tmul c x => rw [LinearMap.baseChange_tmul, coord_tmul]; exact zsmul_mem (K := 𝒜 g) x.2 _

def cen : Subring.center B →+* Subring.center (J.Λ ⊗[ℤ] B) := Algebra.TensorProduct.includeRight.toRingHom.restrict _ _ fun _ h =>
  Subring.mem_center_iff.2 fun y => by induction y <;> simp_all [add_mul, mul_add, Subring.mem_center_iff.1 h]
def const : J.Λ →+* Subring.center (J.Λ ⊗[ℤ] B) := (algebraMap ..).codRestrict _ Set.algebraMap_mem_center
@[simp] theorem coe_cen (z : Subring.center B) : (J.cen z).1 = 1 ⊗ₜ z.1 := rfl

theorem coord_cen (α) (z : Subring.center B) (y : J.Λ ⊗[ℤ] B) : J.coord α (J.cen z • y) = z • J.coord α y := by
  simp only [Subring.smul_def, smul_eq_mul]
  rw [← Subring.mem_center_iff.1 (J.cen z).2, ← Subring.mem_center_iff.1 z.2, coe_cen, coord_mul]

abbrev line (L : Line 𝒜 r) : Line (J.grade 𝒜) r where
  deg := L.deg
  x t i := J.cen (L.x t i)
  mem p i := J.tmul_mem 1 (L.mem p i)
  exact {t} p n c mem z := by
    have k (α) := Tests.map_koszul (J.coord (B := B) α) (x := fun i => J.cen (L.x t i)) (y := L.x t) fun i => J.coord_cen α _
    choose b mb e using fun α => L.exact p n (J.coord α ∘ c) (fun T => J.coord_mem (mem T) α) (funext fun T => by rw [← k, z]; exact map_zero _)
    exact ⟨fun T => ∑ α, J.basis α ⊗ₜ b α T, fun T => sum_mem fun α _ => J.tmul_mem _ (mb α T), funext fun T => J.ext fun α => by
      simp only [k, Function.comp_def, coord_sum, e]⟩

variable (M : GrMod 𝒜 (ModuleCat.{0} R))

abbrev mod : GrMod (J.grade 𝒜) (ModuleCat.{0} R) where
  obj a := .of R ((Fin m → Fin (N + 1)) → M.obj a)
  act a b := .mk' (fun y => ModuleCat.ofHom (block M (fun _ => a) (fun _ => b) fun α β => J.coord α (J.basis β • y))) fun _ _ =>
    ModuleCat.hom_ext (LinearMap.ext fun v => funext fun α => by simp [sum_add_distrib])
  act_of_ne h ne := ModuleCat.hom_ext (LinearMap.ext fun v => funext fun α => by simp [M.act_of_ne (J.coord_mem (Submodule.smul_mem _ _ h) _) ne]; rfl)
  act_one a := ModuleCat.hom_ext (LinearMap.ext fun v => funext fun α => by
    simp [Algebra.TensorProduct.one_def, smul_tmul', Finsupp.single_apply, -zsmul_eq_mul, apply_ite, DFunLike.ite_apply])
  act_mul {_ a b x} c y h e := ModuleCat.hom_ext (LinearMap.ext fun v => funext fun α => by
    have k (γ) : J.coord α (J.basis γ • (y * x)) = ∑ β, J.coord α (J.basis β • y) * J.coord β (J.basis γ • x) := by
      simp only [← coord_mul, ← map_sum, smul_mul_assoc, ← mul_smul_comm, ← mul_sum, smul_tmul', smul_eq_mul, mul_one, sum_coord]
    simpa [k, M.act_mul c _ (J.coord_mem (Submodule.smul_mem _ _ h) _) e] using sum_comm)

variable {M}

theorem act_tmul (x v α) : (J.mod M).act a b (1 ⊗ₜ x) v α = M.act a b x (v α) := by
  simp [smul_tmul', Finsupp.single_apply, -zsmul_eq_mul, apply_ite, DFunLike.ite_apply]

theorem act_single (y v α) : (J.mod M).act a b y (Pi.single 0 v) α = M.act a b (J.coord α y) v :=
  (block_apply M (fun _ => a) (fun _ => b) ..).trans ((Fintype.sum_eq_single 0 fun β ne => by simp [ne]).trans (by simp [J.eq]))

def shifted (u : Shifted M s) : Shifted (J.mod M) s := ⟨fun a b => (u.app a b).compLeft _, fun _ _ _ _ p q y v => funext fun α => by simp [u.comm p q]⟩

end Jets
end FormsAsCovers.Summit.Products.Spans
