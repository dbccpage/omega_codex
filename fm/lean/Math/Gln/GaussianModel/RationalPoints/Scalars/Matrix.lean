import Gln.GaussianModel.RationalPoints.Scalars.Defs

noncomputable section
namespace GaussianFoundations
open Lin.Sub Points
open scoped Kronecker
variable {k : Type} [Field k] {ι ι' κ κ' μ α : Type} [Finite ι] [Finite ι'] {V : Type} [AddCommGroup V] [Module k V]

namespace Points

open Classical in
def scalarMatrixOf (k : Type) [Field k] (F : ∀ {V : Type} [AddCommGroup V] [Module k V], (ι → V) → κ → V)
    (_ : ∀ {V V' : Type} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'] (g : V →ₗ[k] V') (x : ι → V) (a : κ),
      F (fun i => g (x i)) a = g (F x a) := by intros; first | rfl | (simp [apply_ite, act_natural]; done) | aesop) : Matrix κ ι k :=
  .of (F fun i => Pi.single i 1)

@[simp] theorem act_scalarMatrix_of_formula (F : ∀ {V : Type} [AddCommGroup V] [Module k V], (ι → V) → κ → V) (h) (x : ι → V) : act (scalarMatrixOf k @F @h) x = F x := by
  classical
  have := Fintype.ofFinite ι
  ext a
  have e := h (Fintype.linearCombination k x) (fun i => Pi.single i 1) a
  simp only [Fintype.linearCombination_apply_single, one_smul] at e
  rw [e, act_apply, Fintype.linearCombination_apply]; rfl

theorem ext_act {f g : Matrix κ ι k} (h : ∀ x : ι → k, act f x = act g x) : f = g := by
  have := Fintype.ofFinite ι
  exact Matrix.ext_iff_mulVec.2 (by simpa only [act_eq_mulVec] using h)

variable (k) in
def _root_.GaussianFoundations.Mat.toK (f : Mat ι κ) : Matrix κ ι k := scalarMatrixOf k (fun x => f.app x) fun g => f.app_natural g.toAddMonoidHom

def scalarComp (g : Matrix μ ι' k) (f : Matrix ι' ι k) : Matrix μ ι k := scalarMatrixOf k (fun x => act g (act f x)) fun h x a => by simp only [← act_natural]

def kroneckerOneRight (α : Type) (f : Matrix κ ι k) : Matrix (κ × α) (ι × α) k := scalarMatrixOf k (fun x p => act f (fun i => x (i, p.2)) p.1) fun _ _ _ => act_natural ..

def blockSum₃ (f : α → Matrix κ ι k) : Matrix (α × κ) (α × ι) k := scalarMatrixOf k (fun x p => act (f p.1) (fun i => x (p.1, i)) p.2) fun _ _ _ => act_natural ..

def kroneckerOneLeft (α : Type) (f : Matrix κ ι k) : Matrix (α × κ) (α × ι) k := blockSum₃ fun _ => f

def scalarBlockSum₂ (f : Matrix κ ι k) (g : Matrix κ' ι' k) : Matrix (κ ⊕ κ') (ι ⊕ ι') k := .fromBlocks f 0 0 g

open Classical in
def matrixOf (f : (ι → k) →ₗ[k] κ → k) : Matrix κ ι k := .of fun a i => f (Pi.single i 1) a

@[simp] theorem act_toK (f : Mat ι κ) (x : ι → V) : act (f.toK k) x = f.app x := act_scalarMatrix_of_formula ..
@[simp] theorem act_scalarComp (g : Matrix μ ι' k) (f : Matrix ι' ι k) (x : ι → V) : act (scalarComp g f) x = act g (act f x) := act_scalarMatrix_of_formula ..
@[simp] theorem act_kroneckerOneRight [Finite α] (f : Matrix κ ι k) (x : ι × α → V) : act (kroneckerOneRight α f) x = fun p => act f (fun i => x (i, p.2)) p.1 := act_scalarMatrix_of_formula ..
@[simp] theorem act_scalarPi [Finite α] (f : α → Matrix κ ι k) (x : α × ι → V) : act (blockSum₃ f) x = fun p => act (f p.1) (fun i => x (p.1, i)) p.2 :=
  act_scalarMatrix_of_formula ..
@[simp] theorem act_kroneckerOneLeft [Finite α] (f : Matrix κ ι k) (x : α × ι → V) : act (kroneckerOneLeft α f) x = fun p => act f (fun i => x (p.1, i)) p.2 := act_scalarPi ..

@[simp] theorem act_matrixOf (f : (ι → k) →ₗ[k] κ → k) (x : ι → k) : act (matrixOf f) x = f x := by
  classical
  have := Fintype.ofFinite ι
  rw [act_eq_mulVec, ← LinearMap.toMatrix'_mulVec]; congr 1

omit [Finite ι] in
@[simp] theorem act_fromRows (f : Matrix κ ι k) (g : Matrix κ' ι k) (x : ι → V) : act (f.fromRows g) x = Sum.elim (act f x) (act g x) := by
  ext (a | a) <;> rfl

@[simp] theorem act_fromCols (f : Matrix κ ι k) (g : Matrix κ ι' k) (x : ι ⊕ ι' → V) :
    act (f.fromCols g) x = (act f fun i => x (.inl i)) + act g fun i => x (.inr i) := by
  have := Fintype.ofFinite ι; have := Fintype.ofFinite ι'
  ext; simp [act_apply]

@[simp] theorem act_fromBlocks (f : Matrix κ ι k) (g : Matrix κ ι' k) (f' : Matrix κ' ι k) (g' : Matrix κ' ι' k) (x : ι ⊕ ι' → V) :
    act (.fromBlocks f g f' g') x = Sum.elim ((act f fun i => x (.inl i)) + act g fun i => x (.inr i))
      ((act f' fun i => x (.inl i)) + act g' fun i => x (.inr i)) := by
  rw [← Matrix.fromRows_fromCols_eq_fromBlocks, act_fromRows, act_fromCols, act_fromCols]

@[simp] theorem act_scalarBlockSum₂ (f : Matrix κ ι k) (g : Matrix κ' ι' k) (x : ι ⊕ ι' → V) :
    act (scalarBlockSum₂ f g) x = Sum.elim (act f fun i => x (.inl i)) (act g fun i => x (.inr i)) := by simp [scalarBlockSum₂]

theorem act_kronecker (f : Matrix κ ι k) (g : Matrix κ' ι' k) (x : ι × ι' → V) :
    act (f ⊗ₖ g) x = fun p => act f (fun i => act g (fun j => x (i, j)) p.2) p.1 := by
  have := Fintype.ofFinite ι; have := Fintype.ofFinite ι'
  ext; simp [act_apply, Fintype.sum_prod_type, Finset.smul_sum, mul_smul]

theorem act_comm (f : Matrix κ ι k) (g : Matrix κ' ι' k) (x : ι → ι' → V) (a b) :
    act f (fun i => act g (x i) b) a = act g (fun j => act f (x · j) a) b := by
  have := Fintype.ofFinite ι; have := Fintype.ofFinite ι'
  simp only [act_apply, Finset.smul_sum, smul_comm (f _ _)]; exact Finset.sum_comm

theorem act_app_comm (f : Matrix κ ι k) (g : Mat ι' κ') (x : ι → ι' → V) (a b) :
    act f (fun i => g.app (x i) b) a = g.app (fun j => act f (x · j) a) b := by simpa using act_comm f (g.toK k) x a b

theorem scalarComp_eq_mul {ι' : Type} [Fintype ι'] (g : Matrix μ ι' k) (f : Matrix ι' ι k) : scalarComp g f = g * f := ext_act (by simp [act_mul])
theorem kroneckerOneRight_eq [Finite α] [DecidableEq α] (f : Matrix κ ι k) : kroneckerOneRight α f = f ⊗ₖ 1 := ext_act (by simp [act_kronecker])
theorem kroneckerOneLeft_eq [Finite α] [DecidableEq α] (f : Matrix κ ι k) : kroneckerOneLeft α f = 1 ⊗ₖ f := ext_act (by simp [act_kronecker])
theorem kronecker_eq [Finite κ'] (f : Matrix κ ι k) (g : Matrix κ' ι' k) : f ⊗ₖ g = scalarComp (kroneckerOneRight κ' f) (kroneckerOneLeft ι g) := ext_act (by simp [act_kronecker])

end Points

namespace Lin.Sub
variable {L : Lin} [Module k L.M] [Linear k L] [Finite κ] [Finite κ'] [Finite μ] [Finite α] (f : Matrix κ ι k) (X : L.Sub ι) (Y : L.Sub κ)

@[simp] theorem scalarMap_toK_eq_map (f : Mat ι κ) : X.scalarMap₂ (f.toK k) = X.map f := by ext; simp
@[simp] theorem scalarComap_toK (f : Mat ι κ) : Y.scalarComap (f.toK k) = Y.comap f := by ext; simp
@[simp] theorem scalarMap_scalarComp (g : Matrix μ κ k) : X.scalarMap₂ (scalarComp g f) = (X.scalarMap₂ f).scalarMap₂ g := by ext; simp
@[simp] theorem scalarComap_kcomp (g : Matrix ι μ k) : Y.scalarComap (scalarComp f g) = (Y.scalarComap f).scalarComap g := by ext; simp
@[simp] theorem scalarMap_zero : X.scalarMap₂ (0 : Matrix κ ι k) = ⊥ := le_bot_iff.1 (scalarMap_le_iff_le_scalarComap.2 fun _ _ => by simp)
@[simp] theorem scalarComap_zero : Y.scalarComap (0 : Matrix κ ι k) = ⊤ := by ext; simp

theorem smul_mem_iff {a : k} (h : a ≠ 0) {x} : a • x ∈ X ↔ x ∈ X := (X.toSubmodule k).smul_mem_iff h
theorem fun_smul_mem (a : k) {x} (h : x ∈ X) : (fun i => a • x i) ∈ X := X.smul_mem a h
theorem scalarComap_smul {a : k} (h : a ≠ 0) : Y.scalarComap (a • f) = Y.scalarComap f := by ext; simp [smul_mem_iff _ h]
theorem scalarMap_smul {a : k} (h : a ≠ 0) : X.scalarMap₂ (a • f) = X.scalarMap₂ f := eq_of_forall_ge_iff fun _ => by simp only [scalarMap_le_iff_le_scalarComap, scalarComap_smul _ _ h]
theorem act_mem_scalarMap {X : L.Sub ι} {x} (h : x ∈ X) : act f x ∈ X.scalarMap₂ f := ⟨x, h, rfl⟩
theorem le_scalarComap_scalarMap : X ≤ (X.scalarMap₂ f).scalarComap f := (scalarMap_galoisConnection f).le_u_l X
theorem scalarMap_scalarComap_le : (Y.scalarComap f).scalarMap₂ f ≤ Y := (scalarMap_galoisConnection f).l_u_le Y
theorem scalarMap_add_le_sup (g : Matrix κ ι k) : X.scalarMap₂ (f + g) ≤ X.scalarMap₂ f ⊔ X.scalarMap₂ g :=
  scalarMap_le_iff_le_scalarComap.2 fun _ h => mem_scalarComap.2 (mem_sup.2 ⟨_, act_mem_scalarMap f h, _, act_mem_scalarMap g h, by simp⟩)

theorem scalarMap_finsetSup {β : Type*} (s : Finset β) (X : β → L.Sub ι) : (s.sup X).scalarMap₂ f = s.sup fun a => (X a).scalarMap₂ f := by
  induction s using Finset.cons_induction <;> simp [scalarMap_sup, *]
theorem scalarComap_finsetInf {β : Type*} (s : Finset β) (Y : β → L.Sub κ) : (s.inf Y).scalarComap f = s.inf fun a => (Y a).scalarComap f := by ext; simp
theorem scalarComap_inter (Y : α → L.Sub κ) : (inter Y).scalarComap f = inter fun a => (Y a).scalarComap f := by ext; simp

theorem act_mem {X : L.Sub α} {x : ι → α → L.M} (h : ∀ i, x i ∈ X) (b : κ) : (fun a => act f (x · a) b) ∈ X := by
  have := Fintype.ofFinite ι
  convert sum_mem (t := .univ) fun i _ => X.smul_mem (f b i) (h i); simp [act_apply]

theorem pow_le_scalarComap (Q : L.Sub Unit) : Q.pow ι ≤ (Q.pow κ).scalarComap f := fun _ h => mem_scalarComap.2 (mem_pow.2 (act_mem f (mem_pow.1 h)))
theorem right_le_scalarComap (X : L.Sub α) : X.right ι ≤ (X.right κ).scalarComap (kroneckerOneRight α f) := fun _ h => by simpa using act_mem f (mem_right.1 h)
theorem left_le_scalarComap (X : L.Sub α) : X.left ι ≤ (X.left κ).scalarComap (kroneckerOneLeft α f) := fun _ h => by simpa using act_mem f (mem_left.1 h)

@[simp] theorem scalarComap_kroneckerOneRight : (Y.left α).scalarComap (kroneckerOneRight α f) = (Y.scalarComap f).left α := by ext; simp
@[simp] theorem scalarComap_kroneckerOneLeft : (Y.right α).scalarComap (kroneckerOneLeft α f) = (Y.scalarComap f).right α := by ext; simp
@[simp] theorem scalarComap_scalarPi (f : α → Matrix κ ι k) (Y : α → L.Sub κ) : (pi Y).scalarComap (blockSum₃ f) = pi fun a => (Y a).scalarComap (f a) := by ext; simp
@[simp] theorem scalarComap_kprod (g : Matrix κ' ι' k) (Y' : L.Sub κ') : (Y.prod Y').scalarComap (scalarBlockSum₂ f g) = (Y.scalarComap f).prod (Y'.scalarComap g) := by ext; simp

theorem _root_.GaussianFoundations.Lin.Map.ofMatrix_kroneckerOneRight : Map.ofMatrix (L := L) (kroneckerOneRight α f) = (Map.ofMatrix f).left α := by ext; simp
theorem _root_.GaussianFoundations.Lin.Map.ofMatrix_scalarPi (f : α → Matrix κ ι k) : Map.ofMatrix (L := L) (blockSum₃ f) = .pi fun a => .ofMatrix (f a) := by ext; simp
theorem _root_.GaussianFoundations.Lin.Map.ofMatrix_kprod (g : Matrix κ' ι' k) : Map.ofMatrix (L := L) (scalarBlockSum₂ f g) = (Map.ofMatrix f).prod (.ofMatrix g) := by
  ext; simp

@[simp] theorem scalarMap_left_kroneckerOneRight : (X.left α).scalarMap₂ (kroneckerOneRight α f) = (X.scalarMap₂ f).left α := by simp only [← Map.image_ofMatrix, Map.ofMatrix_kroneckerOneRight, Map.image_left]
@[simp] theorem scalarMap_scalarPi (f : α → Matrix κ ι k) (X : α → L.Sub ι) : (pi X).scalarMap₂ (blockSum₃ f) = pi fun a => (X a).scalarMap₂ (f a) := by
  simp only [← Map.image_ofMatrix, Map.ofMatrix_scalarPi, Map.image_pi]
@[simp] theorem scalarMap_right_kroneckerOneLeft : (X.right α).scalarMap₂ (kroneckerOneLeft α f) = (X.scalarMap₂ f).right α := scalarMap_scalarPi ..
@[simp] theorem scalarMap_scalarProd (g : Matrix κ' ι' k) (X' : L.Sub ι') : (X.prod X').scalarMap₂ (scalarBlockSum₂ f g) = (X.scalarMap₂ f).prod (X'.scalarMap₂ g) := by
  simp only [← Map.image_ofMatrix, Map.ofMatrix_kprod, Map.image_prod]

theorem scalarComap_inf_pow (Q : L.Sub Unit) : Y.scalarComap f ⊓ Q.pow ι = (Y ⊓ Q.pow κ).scalarComap f ⊓ Q.pow ι := by
  rw [scalarComap_inf, inf_assoc, inf_eq_right.2 (pow_le_scalarComap f Q)]
theorem scalarComap_tens (Z : L.Sub α) : (Y.scalarComap f).tens Z = (Y.tens Z).scalarComap (kroneckerOneRight α f) ⊓ Z.right ι := by
  rw [tens, tens, scalarComap_inf, inf_assoc, inf_eq_right.2 (right_le_scalarComap f Z), scalarComap_kroneckerOneRight]
theorem tens_scalarComap (Z : L.Sub α) : Z.tens (Y.scalarComap f) = Z.left ι ⊓ (Z.tens Y).scalarComap (kroneckerOneLeft α f) := by
  rw [tens, tens, scalarComap_inf, ← inf_assoc, inf_eq_left.2 (left_le_scalarComap f Z), scalarComap_kroneckerOneLeft]

theorem scalarMap_eq_scalarComap_of_inverse {f : Matrix κ ι k} {g : Matrix ι κ k} (h : ∀ x : ι → k, act g (act f x) = x) (h' : ∀ y : κ → k, act f (act g y) = y)
    (X : L.Sub ι) : X.scalarMap₂ f = X.scalarComap g := by
  have e (x : ι → L.M) : act g (act f x) = x := by
    rw [← act_scalarComp, show scalarComp g f = Mat.toK k 1 from ext_act (by simpa using h)]; simp
  have e' (y : κ → L.M) : act f (act g y) = y := by
    rw [← act_scalarComp, show scalarComp f g = Mat.toK k 1 from ext_act (by simpa using h')]; simp
  exact ext fun y => ⟨by rintro ⟨x, m, rfl⟩; simpa [e] using m, fun m => ⟨_, m, e' y⟩⟩

end Lin.Sub
end GaussianFoundations
