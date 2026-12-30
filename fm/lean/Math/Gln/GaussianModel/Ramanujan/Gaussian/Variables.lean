import Gln.GaussianModel.Ramanujan.Gaussian.Entropy.Shannon
import Mathlib.Data.Setoid.Basic

noncomputable section

namespace RamanujanBound
open Entropy Function

def Var (Ω : Type) : Type := (Setoid Ω)ᵒᵈ

namespace Var
variable {Ω Ω' Ω'' : Type} {α β ι : Type*} {P Q R : Var Ω} {x y : Ω}

instance instCompleteLattice : CompleteLattice (Var Ω) := inferInstanceAs (CompleteLattice (Setoid Ω)ᵒᵈ)

def of (k : Ω → α) : Var Ω := Setoid.ker k

def Val (P : Var Ω) : Type := Quotient (P : Setoid Ω)

def val (P : Var Ω) : Ω → P.Val := Quotient.mk _

theorem val_surjective (P : Var Ω) : Surjective P.val := Quotient.mk_surjective

instance [Finite Ω] (P : Var Ω) : Finite P.Val := .of_surjective _ P.val_surjective

private theorem val_eq : P.val x = P.val y ↔ @Setoid.r Ω P x y := Quotient.eq

@[simp] theorem val_of {k : Ω → α} : (of k).val x = (of k).val y ↔ k x = k y := val_eq

theorem le_def : P ≤ Q ↔ ∀ x y, Q.val x = Q.val y → P.val x = P.val y := by simp only [val_eq]; rfl

@[ext] theorem ext (h : ∀ x y, P.val x = P.val y ↔ Q.val x = Q.val y) : P = Q :=
  le_antisymm (le_def.2 fun x y => (h x y).2) (le_def.2 fun x y => (h x y).1)

instance instFinite [Finite Ω] : Finite (Var Ω) :=
  .of_injective (fun (P : Var Ω) x y => P.val x = P.val y) fun _ _ h => ext fun x y => iff_of_eq (congrFun₂ h x y)

@[simp] theorem of_val (P : Var Ω) : of P.val = P := by ext; simp

@[simp] theorem val_sup : (P ⊔ Q).val x = (P ⊔ Q).val y ↔ P.val x = P.val y ∧ Q.val x = Q.val y := by simp only [val_eq]; rfl

@[simp] theorem val_bot : (⊥ : Var Ω).val x = (⊥ : Var Ω).val y ↔ True := val_eq

@[simp] theorem val_top : (⊤ : Var Ω).val x = (⊤ : Var Ω).val y ↔ x = y := val_eq

theorem of_le_of {k : Ω → α} {k' : Ω → β} : of k ≤ of k' ↔ k.FactorsThrough k' := by simp [le_def, FactorsThrough]

theorem of_eq_of {k : Ω → α} {k' : Ω → β} : of k = of k' ↔ ∀ x y, k x = k y ↔ k' x = k' y := by simp [Var.ext_iff]

theorem of_sup_of (k : Ω → α) (k' : Ω → β) : of k ⊔ of k' = of fun x => (k x, k' x) := by ext; simp

@[simp] theorem of_const (a : α) : of (fun _ : Ω => a) = ⊥ := by ext; simp

@[simp] theorem of_id : of (fun x : Ω => x) = ⊤ := by ext; simp

theorem iSup_of {A : ι → Type*} (k : ∀ i, Ω → A i) : ⨆ i, of (k i) = of fun x i => k i x :=
  le_antisymm (iSup_le fun i => of_le_of.2 fun _ _ h => congrFun h i) (le_def.2 fun x y h =>
    val_of.2 (funext fun i => val_of.1 (le_def.1 (le_iSup (fun i => of (k i)) i) x y h)))

@[simp] theorem val_iSup {ι : Sort*} {P : ι → Var Ω} : (⨆ i, P i).val x = (⨆ i, P i).val y ↔ ∀ i, (P i).val x = (P i).val y := by
  have := iSup_of fun i : PLift ι => (P i.down).val
  simp only [of_val, iSup_plift_down] at this
  rw [this]; simp [funext_iff, PLift.forall]

@[simp] theorem val_finsetSup {s : Finset ι} {P : ι → Var Ω} : (s.sup P).val x = (s.sup P).val y ↔ ∀ i ∈ s, (P i).val x = (P i).val y := by
  rw [Finset.sup_eq_iSup]; simp

def comap (f : Ω' → Ω) (P : Var Ω) : Var Ω' := of fun x => P.val (f x)

section
variable (f : Ω' → Ω)

@[simp] theorem val_comap {x y} : (P.comap f).val x = (P.comap f).val y ↔ P.val (f x) = P.val (f y) := val_of
@[simp] theorem comap_of (k : Ω → α) : (of k).comap f = of fun x => k (f x) := by ext; simp
@[simp] theorem comap_sup (P Q : Var Ω) : (P ⊔ Q).comap f = P.comap f ⊔ Q.comap f := by ext; simp
@[simp] theorem comap_bot : (⊥ : Var Ω).comap f = ⊥ := by ext; simp
@[simp] theorem comap_iSup {ι : Sort*} (P : ι → Var Ω) : (⨆ i, P i).comap f = ⨆ i, (P i).comap f := by ext; simp
theorem comap_comap (g : Ω'' → Ω') (P : Var Ω) : (P.comap f).comap g = P.comap fun x => f (g x) := by ext; simp
@[simp] theorem comap_id (P : Var Ω) : P.comap (fun x => x) = P := by ext; simp
@[gcongr] theorem comap_mono (h : P ≤ Q) : P.comap f ≤ Q.comap f := by
  simp only [le_def, val_comap] at *; exact fun _ _ => h _ _

end

variable [Fintype Ω] [Fintype Ω']

def H (P : Var Ω) : ℝ := ent P.val

@[simp] theorem H_of (k : Ω → α) : (of k).H = ent k := ent_congr (by simp)

theorem H_sup (P Q : Var Ω) : (P ⊔ Q).H = ent fun x => (P.val x, Q.val x) := ent_congr (by simp)

theorem given_eq (k : Ω → α) (k' : Ω → β) : given k k' = (of k ⊔ of k').H - (of k').H := by simp [of_sup_of, given]

theorem H_nonneg (P : Var Ω) : 0 ≤ P.H := ent_nonneg _

@[simp] theorem H_bot : (⊥ : Var Ω).H = 0 := by rw [← of_const (), H_of, ent_const]

theorem H_top : (⊤ : Var Ω).H = Real.logb 2 (Fintype.card Ω) := by rw [← of_id, H_of]; exact ent_id

@[gcongr] theorem H_mono (h : P ≤ Q) : P.H ≤ Q.H := ent_mono fun x y => le_def.1 h x y

theorem H_sup_le (P Q : Var Ω) : (P ⊔ Q).H ≤ P.H + Q.H := (H_sup P Q).trans_le (ent_pair_le ..)

theorem H_sup_add_le (h : R ≤ P) (h' : R ≤ Q) : (P ⊔ Q).H + R.H ≤ P.H + Q.H := by
  have := ent_le_info (c := R.val) (k := P.val) (k' := Q.val) (fun x y => le_def.1 h x y) fun x y => le_def.1 h' x y
  rw [info_eq, ← H_sup] at this; unfold H at *; linarith

theorem eq_of_le_of_H_le (h : P ≤ Q) (e : Q.H ≤ P.H) : P = Q := by
  suffices z : given Q.val P.val = 0 from h.antisymm (le_def.2 fun _ _ e => given_eq_zero.1 z e)
  rw [given_eq, of_val, of_val, sup_eq_left.2 h]; linarith [H_mono h]

theorem H_comap {f : Ω' → Ω} (h : Uniform f) (P : Var Ω) : (P.comap f).H = P.H := by rw [comap, H_of, h.ent_eq]; rfl

end Var
end RamanujanBound
