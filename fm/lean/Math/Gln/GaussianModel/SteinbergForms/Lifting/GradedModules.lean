import Gln.GaussianModel.Ramanujan.LengthCategory.Basic
import Mathlib.Data.Pi.Interval
import Mathlib.Algebra.Algebra.Rat

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Finset

structure Degrees (B J : Type) [Ring B] [Algebra ℚ B] where
  hom : J → J → Submodule ℚ B
  one_mem (a) : 1 ∈ hom a a
  mul_mem {a b c s t} : s ∈ hom b c → t ∈ hom a b → s * t ∈ hom a c

namespace Degrees

variable {B B' J J' : Type} [Ring B] [Algebra ℚ B] [Ring B'] [Algebra ℚ B']

structure Mod (A : Degrees B J) (C : Type*) [Category* C] [Preadditive C] where
  obj : J → C
  act (a b) : B → (obj a ⟶ obj b)
  act_one (a) : act a a 1 = 𝟙 _
  act_add {a b s t} : s ∈ A.hom a b → t ∈ A.hom a b → act a b (s + t) = act a b s + act a b t
  act_mul {a b c s t} : s ∈ A.hom b c → t ∈ A.hom a b → act a c (s * t) = act a b t ≫ act b c s

namespace Mod

attribute [simp] act_one

variable {A : Degrees B J} {C D : Type*} [Category* C] [Category* D]

section
variable [Preadditive C] [Preadditive D] {M N P : A.Mod C}

@[ext] structure Hom (M N : A.Mod C) where
  app (a) : M.obj a ⟶ N.obj a
  comm {a b s} : s ∈ A.hom a b → M.act a b s ≫ app b = app a ≫ N.act a b s

attribute [reassoc] Hom.comm

instance instCategory : Category (A.Mod C) where
  Hom := Hom
  id _ := ⟨fun _ => 𝟙 _, by simp⟩
  comp u v := ⟨fun a => u.app a ≫ v.app a, fun h => by simp [u.comm_assoc h, v.comm h]⟩

@[ext] theorem hom_ext {u v : M ⟶ N} (h : ∀ a, u.app a = v.app a) : u = v := Hom.ext (funext h)
@[simp] theorem id_app (a) : Hom.app (𝟙 M) a = 𝟙 _ := rfl
@[simp] theorem comp_app (u : M ⟶ N) (v : N ⟶ P) (a) : (u ≫ v).app a = u.app a ≫ v.app a := rfl

instance : Zero (M ⟶ N) := ⟨⟨fun _ => 0, by simp⟩⟩
instance : Add (M ⟶ N) := ⟨fun u v => ⟨fun a => u.app a + v.app a, fun h => by simp [u.comm h, v.comm h]⟩⟩
instance : Neg (M ⟶ N) := ⟨fun u => ⟨fun a => -u.app a, fun h => by simp [u.comm h]⟩⟩
instance : Sub (M ⟶ N) := ⟨fun u v => ⟨fun a => u.app a - v.app a, fun h => by simp [u.comm h, v.comm h]⟩⟩
instance : SMul ℕ (M ⟶ N) := ⟨fun n u => ⟨fun a => n • u.app a, fun h => by simp [u.comm h]⟩⟩
instance : SMul ℤ (M ⟶ N) := ⟨fun n u => ⟨fun a => n • u.app a, fun h => by simp [u.comm h]⟩⟩

@[simp] theorem zero_app (a) : Hom.app (0 : M ⟶ N) a = 0 := rfl
@[simp] theorem add_app (u v : M ⟶ N) (a) : (u + v).app a = u.app a + v.app a := rfl
@[simp] theorem neg_app (u : M ⟶ N) (a) : (-u).app a = -u.app a := rfl
@[simp] theorem sub_app (u v : M ⟶ N) (a) : (u - v).app a = u.app a - v.app a := rfl

instance : AddCommGroup (M ⟶ N) := Function.Injective.addCommGroup (fun u : M ⟶ N => u.app) (fun _ _ => Hom.ext) rfl
  (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance instPreadditive : Preadditive (A.Mod C) where

abbrev map (N : A.Mod C) (F : C ⥤ D) [F.Additive] : A.Mod D where
  obj a := F.obj (N.obj a)
  act a b s := F.map (N.act a b s)
  act_one := by simp
  act_add h k := by simp [N.act_add h k]
  act_mul h k := by simp [N.act_mul h k]

abbrev comap (N : A.Mod C) (A' : Degrees B' J') (φ : B' →+* B) (e : J' → J) (h : ∀ {a b s}, s ∈ A'.hom a b → φ s ∈ A.hom (e a) (e b)) :
    A'.Mod C where
  obj a := N.obj (e a)
  act _ _ s := N.act _ _ (φ s)
  act_one := by simp
  act_add p q := by simp [N.act_add (h p) (h q)]
  act_mul p q := by simp [N.act_mul (h p) (h q)]

def Kills [Add J] (N : A.Mod C) (I : J → Submodule ℚ B) : Prop := ∀ a d, ∀ s ∈ I d, N.act a (a + d) s = 0

def Torsion (N : A.Mod C) (ϖ : B) : Prop := ∃ k : ℕ, ∀ a, N.act a a (ϖ ^ k) = 0

def koszul [HasFiniteBiproducts C] (N : A.Mod C) (a : ℕ → J) {n : ℕ} (x : Fin n → B) :
    (⨁ fun I : Finset (Fin n) => N.obj (a #I)) ⟶ ⨁ fun I : Finset (Fin n) => N.obj (a #I) :=
  biproduct.matrix fun I K => ∑ i ∈ K, if K.erase i = I then (-1 : ℤ) ^ #(K.filter (· < i)) • N.act _ _ (x i) else 0

end

attribute [instance 50] Abelian.hasFiniteBiproducts

variable [Abelian C] {M N P : A.Mod C}

def IsShort (u : M ⟶ N) (v : N ⟶ P) : Prop := ∀ a, ∃ w, (ShortComplex.mk (u.app a) (v.app a) w).ShortExact

def homology [SemiLength C] (N : A.Mod C) (a : ℕ → J) {n : ℕ} (x : Fin n → B) : ℝ :=
  ∑ I : Finset (Fin n), len (N.obj (a #I)) - 2 * rank (N.koszul a x)

end Mod
end Degrees

structure Forms (G : Type) [AddCommMonoid G] where
  B : Type
  [ring : Ring B]
  [algebra : Algebra ℚ B]
  sec : G → Submodule ℚ B
  one_mem : 1 ∈ sec 0
  mul_mem {a b s t} : s ∈ sec a → t ∈ sec b → s * t ∈ sec (a + b)

namespace Forms

attribute [instance] ring algebra

variable {G : Type} [AddCancelCommMonoid G] (A : Forms G) {a b d : G} {s : A.B}

def hom (a b : G) : Submodule ℚ A.B := ⨆ (d) (_ : a + d = b), A.sec d

theorem hom_eq (h : a + d = b) : A.hom a b = A.sec d := by subst h; simp [hom]

variable {A} in
theorem mem_hom (m : s ∈ A.sec d) (h : a + d = b := by first | rfl | (simp; done) | abel1) : s ∈ A.hom a b := A.hom_eq h ▸ m

variable {A} in
theorem hom_cases (m : s ∈ A.hom a b) : s = 0 ∨ ∃ d, a + d = b ∧ s ∈ A.sec d := by
  by_cases h : ∃ d, a + d = b
  · exact .inr (h.imp fun _ e => ⟨e, A.hom_eq e ▸ m⟩)
  · simp_all [hom]

abbrev degrees : Degrees A.B G where
  hom := A.hom
  one_mem _ := mem_hom A.one_mem
  mul_mem p q := by
    obtain rfl | ⟨_, rfl, u⟩ := hom_cases p; · simp
    obtain rfl | ⟨_, rfl, v⟩ := hom_cases q; · simp
    exact mem_hom (A.mul_mem u v)

abbrev Mod (C : Type*) [Category* C] [Preadditive C] := A.degrees.Mod C

structure IsIdeal (I : G → Submodule ℚ A.B) : Prop where
  le (a : G) : I a ≤ A.sec a
  mul_left {a b s t} : s ∈ A.sec a → t ∈ I b → s * t ∈ I (a + b)
  mul_right {a b s t} : s ∈ I a → t ∈ A.sec b → s * t ∈ I (a + b)

structure Parts where
  ϖ : A.B
  ϖ_mem : ϖ ∈ A.sec 0
  ϖ_comm (s : A.B) : Commute ϖ s
  ideal : Bool → G → Submodule ℚ A.B
  isIdeal (p) : A.IsIdeal (ideal p)
  cover {p a b s t} : s ∈ ideal p a → t ∈ ideal (!p) b → ∃ r ∈ A.sec (a + b), s * t = ϖ * r

end Forms

structure Nets (κ : Type) [DecidableEq κ] (n : ℕ) extends Forms (κ → ℕ) where
  x : κ → Fin n → B
  x_mem (k i) : x k i ∈ sec (Pi.single k 1)
  x_comm (k i s) : Commute (x k i) s
  generates {a} (k) : (∀ k, n < a k) → ∀ s ∈ sec (a + Pi.single k 1), ∃ t : Fin n → B, (∀ i, t i ∈ sec a) ∧ s = ∑ i, x k i * t i

namespace Nets

variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (A : Nets κ n) {C : Type*} [Category* C] [Abelian C] [SemiLength C]

variable (κ) in
abbrev window (W : ℕ) : Finset (κ → ℕ) := Iic fun _ => W

def size (W : ℕ) (N : A.Mod C) : ℝ := ∑ a ∈ window κ W, len (N.obj a)

def defect (W : ℕ) (N : A.Mod C) : ℝ := ∑ a ∈ window κ W, ∑ k, N.homology (fun j => a + Pi.single k j) (A.x k)

end Nets
end SteinbergForms.Lifting
