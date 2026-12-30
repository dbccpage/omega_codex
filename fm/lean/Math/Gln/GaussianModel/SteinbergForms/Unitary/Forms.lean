import Gln.GaussianModel.SteinbergForms.Unitary.Defs

noncomputable section
namespace SteinbergForms.Unitary
open Minors Finset TensorProduct Module
open ExteriorAlgebra (ι algebraMapInv ιInv)
open CliffordAlgebra (contractLeft)

section
variable {A N N' : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup N] [Module ℝ N] [AddCommGroup N'] [Module ℝ N'] (f g : A) (φ ψ : Dual ℝ A)
  (y : ExteriorAlgebra ℝ A) (x : N ⊗[ℝ] ExteriorAlgebra ℝ A)

@[elab_as_elim] theorem form_induction {P : ExteriorAlgebra ℝ A → Prop} (y) (scalar : ∀ r, P (algebraMap ℝ _ r)) (add : ∀ x y, P x → P y → P (x + y))
    (mul : ∀ x f, P x → P (ι ℝ f * x)) : P y := CliffordAlgebra.left_induction _ scalar add mul y

theorem contract_mul : contractLeft φ (ι ℝ f * y) = φ f • y - ι ℝ f * contractLeft φ y := CliffordAlgebra.contractLeft_ι_mul ..

theorem mul_swap : ι ℝ f * (ι ℝ g * y) = -(ι ℝ g * (ι ℝ f * y)) := by
  rw [← mul_assoc, eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap f g), neg_mul, mul_assoc]

theorem contract_map (r : End ℝ A) : contractLeft φ (ExteriorAlgebra.map r y) = ExteriorAlgebra.map r (contractLeft (φ ∘ₗ r) y) := by
  induction y using form_induction <;> simp [contract_mul, *]

@[simp] theorem scalar_ι : algebraMapInv (ι ℝ f) = 0 := by simp [algebraMapInv]

@[simp] theorem scalar_map (r : End ℝ A) : algebraMapInv (ExteriorAlgebra.map r y) = algebraMapInv y := by induction y using form_induction <;> simp [*]

theorem exists_vector : ∃ f : A, ∀ φ : Dual ℝ A, algebraMapInv (contractLeft φ y) = φ f :=
  form_induction y (fun _ => ⟨0, by simp⟩) (fun _ _ ⟨a, h⟩ ⟨b, k⟩ => ⟨a + b, by simp [h, k]⟩) fun x f _ => ⟨algebraMapInv x • f, by simp [contract_mul, mul_comm]⟩

def part (n : ℕ) : End ℝ (ExteriorAlgebra ℝ A) := GradedAlgebra.proj (⋀[ℝ]^· A) n

theorem part_mem (n) : part n y ∈ ⋀[ℝ]^n A := (DirectSum.decompose (⋀[ℝ]^· A) y n).2

variable {y} in
theorem part_of_mem {k} (h : y ∈ ⋀[ℝ]^k A) (n) : part n y = if k = n then y else 0 := by
  split
  exacts [DirectSum.decompose_of_mem_same (⋀[ℝ]^· A) (‹k = n› ▸ h), DirectSum.decompose_of_mem_ne (⋀[ℝ]^· A) h ‹_›]

theorem part_scalar (n r) : part n (algebraMap ℝ (ExteriorAlgebra ℝ A) r) = algebraMap ℝ _ (if 0 = n then r else 0) := by
  rw [part_of_mem (k := 0) (by simp), apply_ite (algebraMap _ _), map_zero]

theorem part_mul (n) : part n (ι ℝ f * y) = if 1 ≤ n then ι ℝ f * part (n - 1) y else 0 :=
  DirectSum.coe_decompose_mul_of_left_mem (⋀[ℝ]^· A) n (by simp)

theorem contract_part : contractLeft φ (part 0 y) = 0 := by induction y using form_induction <;> simp [part_scalar, part_mul, *]

theorem part_contract (n) : part n (contractLeft φ y) = contractLeft φ (part (n + 1) y) := by
  induction y using form_induction generalizing n with
  | scalar => simp [part_scalar]
  | add => simp [*]
  | mul => cases n <;> simp [contract_mul, part_mul, contract_part, *]

theorem part_map (n) (r : End ℝ A) : part n (ExteriorAlgebra.map r y) = ExteriorAlgebra.map r (part n y) := by
  induction y using form_induction generalizing n with
  | scalar => simp only [AlgHom.commutes, part_scalar]
  | add => simp [*]
  | mul => cases n <;> simp [part_mul, *]

@[simp] theorem scalar_part : algebraMapInv (part 0 y) = algebraMapInv y := by induction y using form_induction <;> simp [part_scalar, part_mul, *]

def wedge : A →ₗ[ℝ] End ℝ (N ⊗[ℝ] ExteriorAlgebra ℝ A) := LinearMap.lTensorHom N ∘ₗ LinearMap.mul ℝ _ ∘ₗ ι ℝ

def con : Dual ℝ A →ₗ[ℝ] End ℝ (N ⊗[ℝ] ExteriorAlgebra ℝ A) := LinearMap.lTensorHom N ∘ₗ contractLeft

def slice (μ : Dual ℝ (ExteriorAlgebra ℝ A)) : N ⊗[ℝ] ExteriorAlgebra ℝ A →ₗ[ℝ] N := (TensorProduct.rid ℝ N).toLinearMap ∘ₗ μ.lTensor N

@[simp] theorem wedge_tmul (n : N) : wedge f (n ⊗ₜ y) = n ⊗ₜ (ι ℝ f * y) := rfl

@[simp] theorem con_tmul (n : N) : con φ (n ⊗ₜ y) = n ⊗ₜ contractLeft φ y := rfl

@[simp] theorem slice_tmul (μ) (n : N) : slice μ (n ⊗ₜ y) = μ y • n := rfl

theorem con_wedge : con φ (wedge f x) = φ f • x - wedge f (con φ x) := by
  induction x using TensorProduct.inductionOn <;> simp [contract_mul, tmul_sub, add_sub_add_comm, *]

theorem wedge_wedge : wedge f (wedge g x) = -wedge g (wedge f x) := by
  induction x using TensorProduct.inductionOn <;> simp [mul_swap f g, tmul_neg, add_comm, *]

theorem con_con : con φ (con ψ x) = -con ψ (con φ x) := by
  induction x using TensorProduct.inductionOn <;> simp [CliffordAlgebra.contractLeft_comm φ ψ, tmul_neg, add_comm, *]

theorem rTensor_lTensor (T : N →ₗ[ℝ] N') (L : End ℝ _) : T.rTensor _ (L.lTensor N x) = L.lTensor N' (T.rTensor _ x) := by
  induction x using TensorProduct.inductionOn <;> simp [*]

theorem rTensor_wedge (T : N →ₗ[ℝ] N') : T.rTensor _ (wedge f x) = wedge f (T.rTensor _ x) := rTensor_lTensor ..

theorem rTensor_con (T : N →ₗ[ℝ] N') : T.rTensor _ (con φ x) = con φ (T.rTensor _ x) := rTensor_lTensor ..

theorem rTensor_comm {T U : End ℝ N} (h : Commute T U) : T.rTensor _ (U.rTensor _ x) = U.rTensor _ (T.rTensor _ x) := by
  simp only [← End.mul_apply, ← LinearMap.rTensor_mul, h.eq]

theorem lTensor_comm {T U T' U' : End ℝ _} (h : ∀ y, T (U y) = U' (T' y)) : T.lTensor N (U.lTensor N x) = U'.lTensor N (T'.lTensor N x) := by
  induction x using TensorProduct.inductionOn <;> simp [*]

theorem slice_rTensor (μ) (T : N →ₗ[ℝ] N') : slice μ (T.rTensor _ x) = T (slice μ x) := by induction x using TensorProduct.inductionOn <;> simp [*]

theorem slice_lTensor (μ) (L : End ℝ _) : slice μ (L.lTensor N x) = slice (μ ∘ₗ L) x := by induction x using TensorProduct.inductionOn <;> simp [*]

end

variable {m q : ℕ} {J N : Type} [AddCommGroup N] [Module ℝ N] {s t : J × Fin (m + 1)} {p : Pos J (Fin (m + 1))} {S S' : Set (J × Fin (m + 1))}

@[simps] def coord (s : J × Fin (m + 1)) : affine J (Fin (m + 1)) := ⟨fun p => p s.1 s.2, Submodule.subset_span ⟨some s, rfl⟩⟩

theorem sum_coord (j : J) : ∑ k : Fin (m + 1), coord (j, k) = affineOne _ _ := by ext; simp

def evalAt (p : Pos J (Fin (m + 1))) : Dual ℝ (affine J (Fin (m + 1))) := .proj p ∘ₗ Submodule.subtype _

@[simp] theorem evalAt_apply (f) : evalAt p f = f.1 p := rfl

theorem affine_ext {a b : affine J (Fin (m + 1)) →ₗ[ℝ] N} (one : a (affineOne _ _) = b (affineOne _ _)) (h : ∀ s, a (coord s) = b (coord s)) : a = b :=
  LinearMap.ext_on Submodule.span_span_coe_preimage fun | ⟨_, _⟩, ⟨s, e⟩ => by subst e; cases s; exacts [by convert one <;> simp [Pos.cone, Subtype.ext_iff, funext_iff], h _]

instance [Finite J] : FiniteDimensional ℝ (Forms m J) :=
  have : FiniteDimensional ℝ (affine J (Fin (m + 1))) := .span_of_finite _ (Set.finite_range _)
  .of_basis (finBasis ℝ (affine J (Fin (m + 1)))).ExteriorAlgebra

variable [DecidableEq J] {e : J → Fin (m + 1) → End ℝ N} {x : N ⊗[ℝ] Forms m J}

variable (q s) in
def tangent : Dual ℝ (affine J (Fin (m + 1))) := evalAt (.corner fun _ => s.2) - evalAt (push q s (.corner fun _ => s.2))

@[simp] theorem tangent_one : tangent q s (affineOne _ _) = 0 := by simp [tangent]

theorem tangent_coord : tangent q s (coord t) = (if t.1 = s.1 then Simplex.vertex s.2 t.2 - foot q s.2 t.2 else 0 : ℚ) := by
  split <;> simp [tangent, push_val, Pos.corner, *]

theorem pull_eq (f) : pull q s f = f - tangent q s f • coord s :=
  congr($(affine_ext (a := pull q s) (b := .id - (tangent q s).smulRight (coord s)) (by ext; simp) fun t => by
    ext; by_cases e : t.1 = s.1 <;> simp [tangent_coord, push_val, e]; ring) f)

theorem map_pull (y) : ExteriorAlgebra.map (pull q s) y = y - ι ℝ (coord s) * contractLeft (tangent q s) y := by
  induction y using form_induction with
  | scalar => simp
  | add => simp [mul_add, add_sub_add_comm, *]
  | mul x f i =>
    have z (y) : ι ℝ (coord s) * (ι ℝ (coord s) * y) = 0 := by simp [← mul_assoc]
    simp [i, pull_eq, contract_mul, mul_sub, sub_mul, z, mul_swap f (coord s)]; abel

theorem mem_balanced' : x ∈ balanced q e S ↔ ∀ s ∉ S, (e s.1 s.2).rTensor _ x = (ExteriorAlgebra.map (pull q s)).toLinearMap.lTensor N x := by
  simp only [balanced, Submodule.mem_iInf, LinearMap.mem_eqLocus]

variable (q e s) in
def wall : Submodule ℝ (N ⊗[ℝ] Forms m J) := ((e s.1 s.2).rTensor _ + wedge (coord s) ∘ₗ con (tangent q s)).eqLocus .id

theorem mem_wall : x ∈ wall q s e ↔ (e s.1 s.2).rTensor _ x + wedge (coord s) (con (tangent q s) x) = x := .rfl

theorem mem_balanced : x ∈ balanced q e S ↔ ∀ s ∉ S, x ∈ wall q s e := by
  refine mem_balanced'.trans (forall₂_congr fun s _ => .trans (Eq.congr_right ?_) (eq_sub_iff_add_eq.trans mem_wall.symm))
  induction x using TensorProduct.inductionOn <;> simp [map_pull, tmul_sub, add_sub_add_comm, *]

theorem balanced_mono : Monotone (balanced q e) := fun _ _ s => biInf_mono fun _ => mt (@s _)

theorem con_mem_wall {φ : Dual ℝ _} (z : φ (coord s) = 0) (h : x ∈ wall q s e) : con φ x ∈ wall q s e :=
  mem_wall.2 (by simpa [rTensor_con, con_wedge, z, con_con φ] using congrArg (con φ) (mem_wall.1 h))

theorem wedge_mem_wall (n : t.1 ≠ s.1) (h : x ∈ wall q s e) : wedge (coord t) x ∈ wall q s e :=
  mem_wall.2 (by simpa [rTensor_wedge, con_wedge, tangent_coord, n, wedge_wedge (coord t)] using congrArg (wedge (coord t)) (mem_wall.1 h))

theorem rTensor_mem_wall {T} (c : Commute (e s.1 s.2) T) (h : x ∈ wall q s e) : T.rTensor _ x ∈ wall q s e :=
  mem_wall.2 (by simpa [rTensor_wedge, rTensor_con, rTensor_comm _ c] using congrArg (T.rTensor _) (mem_wall.1 h))

theorem part_mem_balanced (h : x ∈ balanced q e S) (n) : (part n).lTensor N x ∈ balanced q e S :=
  mem_balanced'.2 fun s k => by rw [rTensor_lTensor, mem_balanced'.1 h s k]; exact lTensor_comm _ (part_map · _ _)

theorem tmul_mem_wall {F y} (h : e s.1 s.2 F = 0) (k : ι ℝ (coord s) * y = 0) [NeZero m] : F ⊗ₜ y ∈ wall q s e := by
  have := congrArg (contractLeft (tangent q s)) k
  rw [contract_mul, map_zero, sub_eq_zero] at this
  simp [mem_wall, h, ← this, tangent_coord, foot, eq_sub_iff_add_eq, NeZero.ne m]

theorem isContraction (M) : IsContraction M (balanced q e) (con <| evalAt ·) where
  mono := balanced_mono
  sq p x := by linear_combination (norm := module) (2⁻¹ : ℝ) • con_con (evalAt p) (evalAt p) x
  mem l h := mem_balanced.2 fun s n => con_mem_wall (by simpa [Pos.face] using mt (@l s) n) (mem_balanced.1 h s n)
  poly h := M.map₂_mem con.flip h <| by
    convert! sum_mem (t := univ) fun (v : M.V) _ => M.smul_mem (M.linear_mem (M.hat_mem v)) (M.const_mem (evalAt (M.pt v))) using 1
    ext p f; simpa using affine_le M f.2 p

end SteinbergForms.Unitary
