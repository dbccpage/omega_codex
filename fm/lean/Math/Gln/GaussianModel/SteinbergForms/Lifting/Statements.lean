import Gln.GaussianModel.SteinbergForms.Lifting.Defs
import Gln.GaussianModel.Ramanujan.LengthCategory.Homology
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.Length
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Finset Degrees
open SteinbergRankThree.Bundles.Curves (Rank)

variable {C : Type*} [Category* C] {J : Type} {r n q : ℕ}

abbrev poly (r : ℕ) : Forms ℕ where
  B := MvPolynomial (Fin r) ℚ
  sec := MvPolynomial.homogeneousSubmodule _ ℚ
  one_mem := MvPolynomial.isHomogeneous_one _ _
  mul_mem := MvPolynomial.IsHomogeneous.mul

def poly.defect [Abelian C] [SemiLength C] (w : ℕ) (P : (poly r).Mod C) : ℝ := ∑ a ∈ range w, P.homology (a + ·) MvPolynomial.X

structure Levels (J : Type) (r : ℕ) where
  B : Type
  [ring : Ring B]
  [algebra : Algebra ℚ B]
  sec : J → J → ℕ → Submodule ℚ B
  one_mem (γ) : 1 ∈ sec γ γ 0
  mul_mem {α β γ d e s t} : s ∈ sec β γ d → t ∈ sec α β e → s * t ∈ sec α γ (d + e)
  x : Fin r → B
  x_mem (γ i) : x i ∈ sec γ γ 1
  x_comm (i s) : Commute (x i) s
  generates {α β d} : 0 < d → ∀ s ∈ sec α β (d + 1), ∃ t : Fin r → B, (∀ i, t i ∈ sec α β d) ∧ s = ∑ i, x i * t i

namespace Levels

attribute [instance] ring algebra

variable (A : Levels J r)

def hom (a b : J × ℕ) : Submodule ℚ A.B := ⨆ (d) (_ : a.2 + d = b.2), A.sec a.1 b.1 d

theorem hom_eq {α β a b d} (h : a + d = b) : A.hom (α, a) (β, b) = A.sec α β d := by subst h; simp [hom]

variable {A} in
theorem mem_hom {α β a b d s} (m : s ∈ A.sec α β d) (h : a + d = b := by omega) : s ∈ A.hom (α, a) (β, b) := A.hom_eq h ▸ m

variable {A} in
theorem hom_cases {α β a b s} (m : s ∈ A.hom (α, a) (β, b)) : s = 0 ∨ ∃ d, a + d = b ∧ s ∈ A.sec α β d := by
  by_cases h : ∃ d, a + d = b
  · exact .inr (h.imp fun _ e => ⟨e, A.hom_eq e ▸ m⟩)
  · simp_all [hom]

abbrev degrees : Degrees A.B (J × ℕ) where
  hom := A.hom
  one_mem := fun ⟨_, _⟩ => mem_hom (A.one_mem _)
  mul_mem := by
    rintro ⟨α, a⟩ ⟨β, b⟩ ⟨γ, c⟩ s t p q
    obtain rfl | ⟨_, _, u⟩ := hom_cases p; · simp
    obtain rfl | ⟨_, _, v⟩ := hom_cases q; · simp
    exact mem_hom (A.mul_mem u v)

abbrev base : Degrees A.B J := ⟨(A.sec · · 0), A.one_mem, A.mul_mem⟩

abbrev Mod (C : Type*) [Category* C] [Preadditive C] := A.degrees.Mod C

def eval : MvPolynomial (Fin r) ℚ →ₐ[ℚ] A.B :=
  (Subalgebra.center ℚ A.B).val.comp (MvPolynomial.aeval fun i => ⟨A.x i, Subalgebra.mem_center_iff.2 fun s => (A.x_comm i s).symm⟩)

@[simp] theorem eval_X (i) : A.eval (.X i) = A.x i := by simp [eval]

theorem eval_mem (γ) {d p} (h : p ∈ (poly r).sec d) : A.eval p ∈ A.sec γ γ d := by
  dsimp only at h
  rw [← MvPolynomial.homogeneousSubmodule_one_pow] at h
  induction h using Submodule.pow_induction_on_right' with
  | algebraMap c => simpa only [AlgHom.commutes, Algebra.algebraMap_eq_smul_one (A := A.B)] using Submodule.smul_mem _ c (A.one_mem γ)
  | add _ _ _ _ _ h k => simpa using add_mem h k
  | mul_mem _ _ _ h x m =>
    rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X] at m
    rw [map_mul]; exact A.mul_mem h (Submodule.span_le (p := (A.sec γ γ 1).comap A.eval.toLinearMap).2 (by simp [Set.range_subset_iff, A.x_mem]) m)

theorem eval_hom (γ) {a b p} (h : p ∈ (poly r).hom a b) : A.eval p ∈ A.hom (γ, a) (γ, b) := by
  obtain rfl | ⟨_, _, u⟩ := Forms.hom_cases h
  exacts [by simp, mem_hom (A.eval_mem γ u)]

theorem eval_comm (p s) : Commute (A.eval p) s := (Subalgebra.mem_center_iff.1 (Subtype.property _) s).symm

abbrev ray [Preadditive C] (N : A.Mod C) (γ : J) : (poly r).Mod C := N.comap _ A.eval.toRingHom (γ, ·) (A.eval_hom γ)

def rayMap [Preadditive C] (N : A.Mod C) {α β s} (h : s ∈ A.sec α β 0) : A.ray N α ⟶ A.ray N β where
  app a := N.act (α, a) (β, a) s
  comm m := (N.act_mul (mem_hom h) (A.eval_hom α m)).symm.trans (A.eval_comm _ s ▸ N.act_mul (A.eval_hom β m) (mem_hom h))

@[simp] theorem rayMap_app [Preadditive C] (N : A.Mod C) {α β s} (h : s ∈ A.sec α β 0) (a) : (A.rayMap N h).app a = N.act (α, a) (β, a) s := rfl

open Classical in
abbrev rays [Preadditive C] (N : A.Mod C) : A.base.Mod ((poly r).Mod C) where
  obj := A.ray N
  act α β s := if h : s ∈ A.sec α β 0 then A.rayMap N h else 0
  act_one _ := by ext; simp [A.one_mem]
  act_add h k := by ext; simpa [h, k, add_mem h k] using N.act_add (mem_hom h) (mem_hom k)
  act_mul h k := by ext; simpa [h, k, A.mul_mem h k] using N.act_mul (mem_hom h) (mem_hom k (by rfl))

structure IsNet (γ : ℕ → J) (y : Fin n → A.B) : Prop where
  mem {j} (k) : j < n → y k ∈ A.sec (γ j) (γ (j + 1)) 0
  comm (k l) : Commute (y k) (y l)
  generates (i) : ∃ c : Fin n → A.B, A.x i = ∑ k, y k * c k ∧ (∀ k l, Commute (c k) (y l)) ∧ ∀ k, ∀ j < n, c k ∈ A.sec (γ (j + 1)) (γ j) 1

structure Rounding (w : ℕ) (K : ℝ) (c : ℕ → ℝ) {C : LenCat ℚ} (N : A.Mod C) where
  D : LenCat ℚ
  T : (poly r).Mod C ⥤ D
  [additive : T.Additive]
  exact {P Q S : (poly r).Mod C} (u : P ⟶ Q) (v : Q ⟶ S) : (∀ a, Epi (v.app a) ∧ ∃ z, (ShortComplex.mk (u.app a) (v.app a) z).Exact) →
    rank (T.map v) = len (T.obj S) ∧ rank (T.map u) + len (T.obj S) = len (T.obj Q)
  len_le (P) : len (T.obj P) ≤ K * ∑ j ∈ range w, len (P.obj j)
  len_near (P) : |len (T.obj P) - ∑ j ∈ range w, c j * len (P.obj j)| ≤ K * poly.defect w P
  (P M : A.base.Mod D)
  p : P ⟶ (A.rays N).map T
  q : P ⟶ M
  epi (γ) : Epi (q.app γ)
  near (γ) : isoError (p.app γ) + isoError (q.app γ) ≤ K * poly.defect w (A.ray N γ)
  isIso {γ} : (∀ a < w, r ≤ a + 1 → Epi (biproduct.desc fun i => N.act (γ, a) (γ, a + 1) (A.x i))) → IsIso (p.app γ)
  kills {α β : J} {s : A.B} : s ∈ A.sec α β 0 → (∀ a, N.act (α, a) (β, a) s = 0) → M.act α β s = 0
  regular {γ n} {y : Fin n → A.B} : A.IsNet γ y → M.homology γ y = 0

attribute [instance] Rounding.additive

end Levels

structure IsSections {κ : Type} [Fintype κ] [DecidableEq κ] {A : Nets κ n} (S : A.Parts) (ν : Bool → ((κ → ℕ) → ℝ) →ₗ[ℝ] ℝ) (W : ℕ) (K : ℝ)
    [Abelian C] [SemiLength C] (ρ : Rank fun N : A.Mod C => N.Torsion S.ϖ) : Prop where
  size_le {N : A.Mod C} : N.Torsion S.ϖ → ρ.size N ≤ K * A.size W N
  chain {k : ℕ} {N P : ℕ → A.Mod C} {u : ∀ j, P j ⟶ N j} {v : ∀ j, N j ⟶ N (j + 1)} : (N 0).Torsion S.ϖ → (∀ j < k, Mod.IsShort (u j) (v j)) →
    ∑ j ∈ range k, (ρ.size (P j) + ρ.size (N j) + ρ.size (N (j + 1)) - 2 * (ρ.rk (u j) + ρ.rk (v j))) ≤
      K * (A.defect W (N k) + ∑ j ∈ range k, A.defect W (P j))
  side {N : A.Mod C} {p} : N.Torsion S.ϖ → N.Kills (S.ideal p) → |ρ.size N - ν p fun a => len (N.obj a)| ≤ K * A.defect W N

def sides (n q W : ℕ) (c : (Fin 2 → ℕ) → ℝ) (p : Bool) : ((Fin 2 → ℕ) → ℝ) →ₗ[ℝ] ℝ :=
  ∑ a ∈ Nets.window _ W, c a • LinearMap.proj a + if p then beta n q else 0

end SteinbergForms.Lifting
