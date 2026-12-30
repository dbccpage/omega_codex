import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.Length
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.RegularModules.Defs

noncomputable section
namespace SteinbergRankThree.Bundles.Curves
open CategoryTheory Filter
open scoped ENNReal
universe u

structure Weights where
  Λ : Type
  [group : AddCommGroup Λ]
  nef : AddSubmonoid Λ
  exists_nef (μ : Λ) : ∃ a ∈ nef, μ + a ∈ nef
  S : Type
  [ring : CommRing S]
  [algebra : Algebra ℚ S]
  sec : Λ → Submodule ℚ S
  one_mem : 1 ∈ sec 0
  mul_mem {μ ν s t} : s ∈ sec μ → t ∈ sec ν → s * t ∈ sec (μ + ν)
  IsNet {n : ℕ} : Λ → (Fin n → S) → Prop
  net_nef {n μ} {s : Fin n → S} : IsNet μ s → μ ∈ nef
  net_mem {n μ} {s : Fin n → S} : IsNet μ s → ∀ i, s i ∈ sec μ
  nef_le : nef ≤ .closure {μ | ∃ (n : ℕ) (s : Fin n → S), IsNet μ s}
  Vert : Type
  [vertGroup : AddCommGroup Vert]
  [lattice : Lattice Vert]
  [ordered : IsOrderedAddMonoid Vert]
  wt : Vert →+ Λ
  one_mem_wt {δ} : 0 ≤ δ → 1 ∈ sec (wt δ)
  coprime {δ ε} : δ ⊓ ε = 0 → ∃ (μ : Λ) (n : ℕ) (s : Fin n → S), IsNet μ s ∧ ∀ i, s i ∈ sec (μ - wt δ) ⊔ sec (μ - wt ε)
  unit : Vert
  unit_nonneg : 0 ≤ unit
  unit_nef : wt unit ∈ nef
  le_unit (δ) : ∃ n : ℕ, δ ≤ n • unit
  cones : Set (AddSubmonoid Λ)
  cone_le {c} : c ∈ cones → c ≤ .closure {μ ∈ c | ∃ (n : ℕ) (s : Fin n → S), IsNet μ s}

attribute [instance] Weights.group Weights.ring Weights.algebra Weights.vertGroup Weights.lattice Weights.ordered

variable (M : Weights)

def Weights.Generates (c : AddSubmonoid M.Λ) (I : Set (M.S × M.Λ)) : Prop := (∀ p ∈ I, p.1 ∈ M.sec p.2) ∧
  ∃ μ ∈ c, ∃ (n : ℕ) (s : Fin n → M.S), M.IsNet μ s ∧ ∀ i, s i ∈ ⨆ p ∈ I, (M.sec (μ - p.2)).map (.mulLeft ℚ p.1)

structure NefGradedModule (R : Type u) [Ring R] where
  obj : M.nef → Type u
  [group : ∀ a, AddCommGroup (obj a)]
  [module : ∀ a, Module R (obj a)]
  act (a b : M.nef) : M.S → obj a →ₗ[R] obj b
  act_one (a x) : act a a 1 x = x
  act_add {a b : M.nef} {s t} : s ∈ M.sec (b - a) → t ∈ M.sec (b - a) → ∀ x, act a b (s + t) x = act a b s x + act a b t x
  act_act {a b c : M.nef} {s t} : s ∈ M.sec (c - b) → t ∈ M.sec (b - a) → ∀ x, act b c s (act a b t x) = act a c (s * t) x

attribute [instance] NefGradedModule.group NefGradedModule.module
attribute [simp] NefGradedModule.act_one

namespace NefGradedModule
variable {M} {R : Type u} [Ring R] (P Q : NefGradedModule M R)

@[ext] structure Hom where
  app (a) : P.obj a →ₗ[R] Q.obj a
  comm {a b : M.nef} {s} : s ∈ M.sec (b - a) → ∀ x, app b (P.act a b s x) = Q.act a b s (app a x)

instance instCategory : Category (NefGradedModule M R) where
  Hom := Hom
  id _ := ⟨fun _ => .id, fun _ _ => rfl⟩
  comp u v := ⟨fun a => v.app a ∘ₗ u.app a, fun h x => by simp [u.comm h, v.comm h]⟩

section
variable {P Q} {T : NefGradedModule M R}

@[ext] theorem hom_ext {u v : P ⟶ Q} (h : ∀ a x, u.app a x = v.app a x) : u = v := Hom.ext (funext fun a => LinearMap.ext (h a))
@[simp] theorem id_app (a) : Hom.app (𝟙 P) a = .id := rfl
@[simp] theorem comp_app (u : P ⟶ Q) (w : Q ⟶ T) (a) : (u ≫ w).app a = w.app a ∘ₗ u.app a := rfl

instance : Zero (P ⟶ Q) := ⟨⟨fun _ => 0, by simp⟩⟩
instance : Add (P ⟶ Q) := ⟨fun u v => ⟨fun a => u.app a + v.app a, fun h x => by simp [u.comm h, v.comm h]⟩⟩
instance : Neg (P ⟶ Q) := ⟨fun u => ⟨fun a => -u.app a, fun h x => by simp [u.comm h]⟩⟩
instance : Sub (P ⟶ Q) := ⟨fun u v => ⟨fun a => u.app a - v.app a, fun h x => by simp [u.comm h, v.comm h]⟩⟩
instance : SMul ℕ (P ⟶ Q) := ⟨fun n u => ⟨fun a => n • u.app a, fun h x => by simp [u.comm h]⟩⟩
instance : SMul ℤ (P ⟶ Q) := ⟨fun n u => ⟨fun a => n • u.app a, fun h x => by simp [u.comm h]⟩⟩

section
variable (u v : P ⟶ Q) (a : M.nef)

@[simp] theorem zero_app : Hom.app (0 : P ⟶ Q) a = 0 := rfl
@[simp] theorem add_app : (u + v).app a = u.app a + v.app a := rfl
@[simp] theorem neg_app : (-u).app a = -u.app a := rfl
@[simp] theorem sub_app : (u - v).app a = u.app a - v.app a := rfl

end

instance : AddCommGroup (P ⟶ Q) := Function.Injective.addCommGroup (fun u : P ⟶ Q => u.app) (fun _ _ => Hom.ext) rfl
  (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance instPreadditive : Preadditive (NefGradedModule M R) where

end

@[reducible] def shift (c : M.nef) : NefGradedModule M R where
  obj a := P.obj (c + a)
  act a b := P.act (c + a) (c + b)
  act_one _ := P.act_one _
  act_add h k := P.act_add (by simpa using h) (by simpa using k)
  act_act h k := P.act_act (by simpa using h) (by simpa using k)

variable {P Q} in
@[simps] def Hom.shift (u : P ⟶ Q) (c : M.nef) : P.shift c ⟶ Q.shift c := ⟨fun a => u.app (c + a), fun h => u.comm (by simpa using h)⟩

theorem act_comm {a b c d : M.nef} {s t} (h : s ∈ M.sec (b - a)) (k : t ∈ M.sec (c - a)) (e : a + d = b + c) (x) :
    P.act c d s (P.act a c t x) = P.act b d t (P.act a b s x) := by
  replace e : (a + d : M.Λ) = b + c := congrArg Subtype.val e
  rw [P.act_act (by convert h using 2; grind) k, P.act_act (by convert k using 2; grind) h, mul_comm]

@[simps] def scalar {s : M.S} (h : s ∈ M.sec 0) : P ⟶ P := ⟨fun a => P.act a a s, fun k => P.act_comm (by simpa) k rfl⟩

@[ext] structure Sub where
  obj (a) : Submodule R (P.obj a)
  act_mem {a b : M.nef} {s x} : s ∈ M.sec (b - a) → x ∈ obj a → P.act a b s x ∈ obj b

variable {P} in
open Classical in
@[reducible] def Sub.quot (A : P.Sub) : NefGradedModule M R where
  obj a := P.obj a ⧸ A.obj a
  act a b s := if h : s ∈ M.sec (b - a) then Submodule.mapQ _ _ (P.act a b s) fun _ => A.act_mem h else 0
  act_one a := Submodule.mkQ_surjective _ |>.forall.2 fun x => by simp [M.one_mem]
  act_add h k := Submodule.mkQ_surjective _ |>.forall.2 fun x => by simp [h, k, add_mem h k, P.act_add h k]
  act_act {a _ c s t} h k := Submodule.mkQ_surjective _ |>.forall.2 fun x => by
    simp [h, k, show s * t ∈ M.sec (c - a) by simpa using M.mul_mem h k, P.act_act h k]

variable {P} in
theorem Sub.quot_act (A : P.Sub) {a b : M.nef} {s} (h : s ∈ M.sec (b - a)) (x) :
    A.quot.act a b s (Submodule.Quotient.mk x) = Submodule.Quotient.mk (P.act a b s x) := by simp [h]

def lower (a b : M.nef) : (P.shift b).Sub where
  obj c := ⨆ _ : 1 ∈ M.sec (b - a), LinearMap.range (P.act (a + c) (b + c) 1)
  act_mem {c d s x} k m := by
    by_cases h : 1 ∈ M.sec (b - a)
    · rw [iSup_pos h] at m ⊢; obtain ⟨y, rfl⟩ := m
      exact ⟨_, P.act_comm (by simpa) (by simpa using k) (by abel) y⟩
    · rw [iSup_neg h] at m ⊢; simp_all

abbrev quot (a b : M.nef) : NefGradedModule M R := (P.lower a b).quot

def koszul (a μ : M.nef) {n : ℕ} (s : Fin n → M.S) : Module.End R (∀ I : Finset (Fin n), P.obj (a + I.card • μ)) :=
  .pi fun I => ∑ i ∈ I, (-1 : ℤ) ^ (I.filter (· < i)).card • (P.act (a + (I.erase i).card • μ) _ (s i) ∘ₗ .proj (I.erase i))

section
variable {V : Type u} [AddCommGroup V] [Module R V] (φ : M.S →+* Module.End R V) (T : M.nef → Submodule R V)
  (h : ∀ {a b : M.nef} {s x}, s ∈ M.sec (b - a) → x ∈ T a → φ s x ∈ T b)

open Classical in
@[reducible] def of : NefGradedModule M R where
  obj a := T a
  act a b s := if m : s ∈ M.sec (b - a) then (φ s).restrict fun _ => h m else 0
  act_one a x := by ext; simp [M.one_mem]
  act_add m k x := by ext; simp [m, k, add_mem m k]
  act_act {a _ c s t} m k x := by ext; simp [m, k, show s * t ∈ M.sec (c - a) by simpa using M.mul_mem m k]

theorem of_act {a b : M.nef} {s} (m : s ∈ M.sec (b - a)) (x : T a) : ((of φ T h).act a b s x).1 = φ s x := by simp [m]

end

def Supported (δ : M.Vert) : Prop := ∃ n : ℕ, ∀ a b : M.nef, b - a = M.wt (n • δ) → P.act a b 1 = 0

variable [Length R]

def Regular : Prop := ∀ (a μ : M.nef) {n} (s : Fin n → M.S), M.IsNet μ s →
  lenMod (LinearMap.ker (P.koszul a μ s)) (LinearMap.range (P.koszul a μ s)) = 0

def length (a : M.nef) : ℝ≥0∞ := len (⊤ : Submodule R (P.obj a))

def Grows (c : AddSubmonoid M.Λ) (n : ℕ) : Prop :=
  ∀ a μ : M.nef, μ.1 ∈ c → ∃ C : ℝ, ∃ᶠ k : ℕ in atTop, P.length (a + k • μ) ≤ .ofReal (C * k ^ n)

structure Good : Prop where
  regular : P.Regular
  finite (a) : P.length a ≠ ⊤
  torsion : P.Supported M.unit
  grows {c} : c ∈ M.cones → P.Grows c 4

structure Flat : Prop where
  exact (a μ : M.nef) {n} (s : Fin n → M.S) : M.IsNet μ s → LinearMap.ker (P.koszul a μ s) ≤ LinearMap.range (P.koszul a μ s)
  injective {a b : M.nef} {δ} : 0 ≤ δ → b - a = M.wt δ → Function.Injective (P.act a b 1)
  finite {a b : M.nef} {δ} : 0 ≤ δ → b - a = M.wt δ → (P.quot a b).length 0 ≠ ⊤
  grows {a b : M.nef} {δ c} : 0 ≤ δ → b - a = M.wt δ → c ∈ M.cones → (P.quot a b).Grows c 4

end NefGradedModule

structure Coefficients where
  X : Type
  [measurableSpace : MeasurableSpace X]
  m : ℕ
  colour : X → Fin m
  measurable_colour : Measurable colour
  T : Type
  [fintype : Fintype T]
  coef : X → T → ℝ
  nonneg (x t) : 0 ≤ coef x t
  bounded : ∃ C, ∀ x t, coef x t ≤ C
  measurable (t) : Measurable (coef · t)

attribute [instance] Coefficients.measurableSpace Coefficients.fintype

structure Weights.IsForm (c : AddSubmonoid M.Λ) (I : Set (M.S × M.Λ)) (B : M.Λ →+ M.Λ →+ M.Λ →+ ℝ) : Prop where
  swap (μ ν) : B μ ν = B ν μ
  swap' (μ ν κ) : B μ ν κ = B μ κ ν
  unit {s μ} : μ ∈ AddSubgroup.closure (c : Set M.Λ) → M.Generates c (insert (s, μ) I) → B μ = 0
  apart {s t μ ν} : μ ∈ AddSubgroup.closure (c : Set M.Λ) → ν ∈ AddSubgroup.closure (c : Set M.Λ) → M.Generates c {(s, μ), (t, ν)} → B μ ν = 0

structure Factor (C : Coefficients) where
  cone : AddSubmonoid M.Λ
  cone_mem : cone ∈ M.cones
  bump : Set C.X → M.Vert
  bump_nonneg {U} : MeasurableSet U → 0 ≤ bump U
  bump_union {U U'} : MeasurableSet U → MeasurableSet U' → Disjoint U U' → bump (U ∪ U') = bump U + bump U'
  bump_univ : bump .univ = M.unit
  bump_mem {U} : MeasurableSet U → M.wt (bump U) ∈ AddSubgroup.closure (cone : Set M.Λ)
  bump_inf {U U' j} : MeasurableSet U → MeasurableSet U' → Disjoint U U' → U ∪ U' ⊆ C.colour ⁻¹' {j} → bump U ⊓ bump U' = 0
  coprime {U U'} (n : ℕ) : MeasurableSet U → MeasurableSet U' → bump U ⊓ bump U' = 0 →
    M.Generates cone {(1, M.wt (n • bump U)), (1, M.wt (n • bump U'))}
  principal : ∃ s, M.Generates cone {(s, M.wt M.unit)}
  curve : C.T → Fin 3 → M.Λ
  curve_mem (t i) : curve t i ∈ cone
  base : M.Λ
  base_mem : base ∈ cone
  le_base (j t) : base - M.wt (bump (C.colour ⁻¹' .Iio j)) - ∑ i, curve t i ∈ cone
  agree {U U' j j'} : MeasurableSet U → MeasurableSet U' → U ⊆ C.colour ⁻¹' {j} → U' ⊆ C.colour ⁻¹' {j'} → j ≠ j' → bump U ⊓ bump U' ≠ 0 →
    ∃ x ∈ U, ∃ x' ∈ U', ∀ B, M.IsForm cone {(1, M.wt (bump (C.colour ⁻¹' {j}))), (1, M.wt (bump (C.colour ⁻¹' {j'})))} B →
      ∑ t, (C.coef x t - C.coef x' t) * B (curve t 0) (curve t 1) (curve t 2) = 0

end SteinbergRankThree.Bundles.Curves
