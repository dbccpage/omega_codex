import Gln.GaussianModel.MaassForms.Variety.Defs

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology Finsupp
open scoped Nat
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] (𝓕 : Varieties Ω ι) {X Y : ∀ n, Sys (Ω n)}

def PositivePartCoversNegativePart {α : Type} (s : Finset α) (c : α → ℝ) (X : α → ∀ n, Sys (Ω n)) : Prop := ∑ a ∈ s, c a = 0 ∧
  ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∀ M : Sys (Ω n), M.Over (𝓕.const n) ⊤ → ∀ Λ, 0 ≤ Λ → -(ε * Λ) ≤ ∑ a ∈ s, c a * (X a n * M).hull (𝓕.const n) Λ

inductive Eff : ((∀ n, Sys (Ω n)) →₀ ℝ) → Prop
  | zero : Eff 0
  | add {ξ η} : Eff ξ → Eff η → Eff (ξ + η)
  | smul {t : ℝ} {ξ} : 0 ≤ t → Eff ξ → Eff (t • ξ)
  | limit {ξ} (ρ : (∀ n, Sys (Ω n)) →₀ ℝ) : (∀ m : ℕ, Eff (ξ + (m + 1 : ℝ)⁻¹ • ρ)) → Eff ξ
  | junk {X : _} (t : ℝ) : ¬𝓕.Rational X → Eff (t • single X 1)
  | null {X : _} (t : ℝ) : 𝓕.Rational X → (∀ i, 𝓕.deg X i = 0) → Eff (t • single X 1)
  | mul {X Y : _} (t : ℝ) : 𝓕.Rational X → 𝓕.Rational Y → Eff (t • (single (X * Y) 1 - single X 1 - single Y 1))
  | covers {α : Type} {s : Finset α} {c X : _} : (∀ a ∈ s, 𝓕.Rational (X a)) → 𝓕.PositivePartCoversNegativePart s c X → Eff (∑ a ∈ s, c a • single (X a) 1)

def trivialSums : Submodule ℝ ((∀ n, Sys (Ω n)) →₀ ℝ) where
  carrier := {ξ | ∀ t : ℝ, 𝓕.Eff (t • ξ)}
  zero_mem' _ := by simpa using .zero
  add_mem' h k t := by simpa using (h t).add (k t)
  smul_mem' c _ h t := by simpa only [mul_smul] using h (t * c)

def Cl : Type := ((∀ n, Sys (Ω n)) →₀ ℝ) ⧸ 𝓕.trivialSums

instance : AddCommGroup 𝓕.Cl := inferInstanceAs (AddCommGroup (_ ⧸ 𝓕.trivialSums))
instance : Module ℝ 𝓕.Cl := inferInstanceAs (Module ℝ (_ ⧸ 𝓕.trivialSums))

def clsOf : ((∀ n, Sys (Ω n)) →₀ ℝ) →ₗ[ℝ] 𝓕.Cl := 𝓕.trivialSums.mkQ

def cls (X : ∀ n, Sys (Ω n)) : 𝓕.Cl := 𝓕.clsOf (single X 1)

theorem clsOf_surjective : Function.Surjective 𝓕.clsOf := 𝓕.trivialSums.mkQ_surjective

theorem clsOf_eq_zero {ξ} : 𝓕.clsOf ξ = 0 ↔ ∀ t : ℝ, 𝓕.Eff (t • ξ) := Submodule.Quotient.mk_eq_zero 𝓕.trivialSums

@[simp] theorem clsOf_single (X) (t : ℝ) : 𝓕.clsOf (single X t) = t • 𝓕.cls X := by rw [cls, ← map_smul, smul_single_one]

instance : LE 𝓕.Cl := ⟨fun ξ η => ∃ ρ, 𝓕.Eff ρ ∧ 𝓕.clsOf ρ = η - ξ⟩

theorem clsOf_le_iff {ξ η} : 𝓕.clsOf ξ ≤ 𝓕.clsOf η ↔ 𝓕.Eff (η - ξ) :=
  ⟨fun ⟨ρ, h, e⟩ => by simpa using h.add ((𝓕.clsOf_eq_zero (ξ := η - ξ - ρ)).1 (by simp [e]) 1), fun h => ⟨_, h, by simp⟩⟩

instance : PartialOrder 𝓕.Cl where
  le_refl _ := ⟨0, .zero, by simp⟩
  le_trans _ _ _ := fun ⟨_, h, e⟩ ⟨_, k, f⟩ => ⟨_, h.add k, by simp [e, f]⟩
  le_antisymm ξ η h k := by
    obtain ⟨ξ, rfl⟩ := 𝓕.clsOf_surjective ξ
    obtain ⟨η, rfl⟩ := 𝓕.clsOf_surjective η
    rw [clsOf_le_iff] at h k
    rw [← sub_eq_zero, ← map_sub, clsOf_eq_zero]
    intro t
    obtain l | l := le_total 0 t
    · exact k.smul l
    · convert h.smul (neg_nonneg.2 l) using 1; module

instance : IsOrderedAddMonoid 𝓕.Cl where
  add_le_add_left _ _ := fun ⟨ρ, h, e⟩ _ => ⟨ρ, h, by simp [e]⟩

instance : IsOrderedModule ℝ 𝓕.Cl := .of_smul_nonneg fun _ t _ ⟨_, h, e⟩ => ⟨_, h.smul t, by simp [e]⟩

variable {𝓕} {ξ η : 𝓕.Cl}

theorem cls_of_not (h : ¬𝓕.Rational X) : 𝓕.cls X = 0 := 𝓕.clsOf_eq_zero.2 fun t => .junk t h

theorem cls_eq_zero (h : ∀ i, 𝓕.deg X i = 0) : 𝓕.cls X = 0 := by
  by_cases r : 𝓕.Rational X
  exacts [𝓕.clsOf_eq_zero.2 fun t => .null t r h, cls_of_not r]

theorem cls_mul (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : 𝓕.cls (X * Y) = 𝓕.cls X + 𝓕.cls Y := by
  simpa only [map_sub, sub_sub, sub_eq_zero, cls, map_add] using 𝓕.clsOf_eq_zero.2 fun t => .mul t x y

@[simp] theorem cls_one : 𝓕.cls 1 = 0 := by
  by_cases r : 𝓕.Rational 1
  exacts [by simpa using cls_mul r r, cls_of_not r]

theorem PositivePartCoversNegativePart.nonneg {α : Type} {s : Finset α} {c X} (h : 𝓕.PositivePartCoversNegativePart s c X) (r : ∀ a ∈ s, 𝓕.Rational (X a)) : 0 ≤ ∑ a ∈ s, c a • 𝓕.cls (X a) :=
  ⟨_, .covers r h, by simp⟩

theorem Covers.cls_le (h : 𝓕.Covers X Y) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : 𝓕.cls Y ≤ 𝓕.cls X := by
  have : 𝓕.PositivePartCoversNegativePart .univ ![1, -1] ![X, Y] := ⟨by simp, fun ε e => (h ε e).mono fun n h M m Λ l => by
    have := h M m Λ l; simp; linarith⟩
  simpa using this.nonneg (by simp [x, y])

theorem le_of_forall_le_add (ρ : 𝓕.Cl) (h : ∀ ε > (0 : ℝ), ξ ≤ η + ε • ρ) : ξ ≤ η := by
  obtain ⟨ξ, rfl⟩ := 𝓕.clsOf_surjective ξ
  obtain ⟨η, rfl⟩ := 𝓕.clsOf_surjective η
  obtain ⟨ρ, rfl⟩ := 𝓕.clsOf_surjective ρ
  simp only [← map_smul, ← map_add, clsOf_le_iff, add_sub_right_comm] at h ⊢
  exact .limit ρ fun m => h _ (by positivity)

@[elab_as_elim] theorem Cl.induction {P : 𝓕.Cl → Prop} (zero : P 0) (of : ∀ X, 𝓕.Rational X → ∀ t : ℝ, P (t • 𝓕.cls X))
    (add : ∀ ξ η, P ξ → P η → P (ξ + η)) (ξ) : P ξ := by
  obtain ⟨ξ, rfl⟩ := 𝓕.clsOf_surjective ξ
  induction ξ using Finsupp.induction_linear with
  | zero => simpa
  | add _ _ a b => simpa using add _ _ a b
  | single X t => by_cases r : 𝓕.Rational X; exacts [by simpa using of X r t, by simpa [cls_of_not r]]

inductive Nef : 𝓕.Cl → Prop
  | cls (X : _) : Nef (𝓕.cls X)
  | add {ξ η : _} : Nef ξ → Nef η → Nef (ξ + η)
  | smul {t : ℝ} {ξ : _} : 0 ≤ t → Nef ξ → Nef (t • ξ)

attribute [simp] Nef.cls

@[simp] theorem Nef.zero : Nef (0 : 𝓕.Cl) := cls_one (𝓕 := 𝓕) ▸ .cls 1

theorem Nef.sum {α : Type*} {s : Finset α} {ξ : α → 𝓕.Cl} (h : ∀ a ∈ s, Nef (ξ a)) : Nef (∑ a ∈ s, ξ a) :=
  Finset.sum_induction _ Nef (fun _ _ => .add) .zero h

theorem Cl.exists_sub (ξ : 𝓕.Cl) : ∃ α β, Nef α ∧ Nef β ∧ ξ = α - β := by
  induction ξ using Cl.induction with
  | zero => exact ⟨0, 0, by simp⟩
  | of X _ t => exact ⟨t⁺ • 𝓕.cls X, t⁻ • 𝓕.cls X, .smul (posPart_nonneg t) (.cls X), .smul (negPart_nonneg t) (.cls X), by rw [← sub_smul, posPart_sub_negPart]⟩
  | add _ _ p q =>
    obtain ⟨_, _, a, b, rfl⟩ := p
    obtain ⟨_, _, c, d, rfl⟩ := q
    exact ⟨_, _, a.add c, b.add d, by abel⟩

variable (𝓕)

open Classical in
def ruling (i : ι) : 𝓕.Cl := 𝓕.cls (epsilon fun X => 𝓕.Box X (Pi.single i 1))

def rulings : 𝓕.Cl := ∑ i, 𝓕.ruling i

@[simp] theorem nef_ruling (i) : Nef (𝓕.ruling i) := .cls _
@[simp] theorem nef_rulings : Nef 𝓕.rulings := .sum (by simp)

abbrev Chow : Type := SymmetricAlgebra ℝ 𝓕.Cl

variable {𝓕}

@[coe] def Cl.toChow (ξ : 𝓕.Cl) : 𝓕.Chow := SymmetricAlgebra.ι ℝ 𝓕.Cl ξ

instance : Coe 𝓕.Cl 𝓕.Chow := ⟨Cl.toChow⟩

@[simp, norm_cast] theorem Cl.coe_zero : ((0 : 𝓕.Cl) : 𝓕.Chow) = 0 := map_zero (SymmetricAlgebra.ι ℝ 𝓕.Cl)
@[simp, norm_cast] theorem Cl.coe_add (ξ η : 𝓕.Cl) : ((ξ + η : 𝓕.Cl) : 𝓕.Chow) = ξ + η := map_add (SymmetricAlgebra.ι ℝ 𝓕.Cl) ..
@[simp, norm_cast] theorem Cl.coe_neg (ξ : 𝓕.Cl) : ((-ξ : 𝓕.Cl) : 𝓕.Chow) = -ξ := map_neg (SymmetricAlgebra.ι ℝ 𝓕.Cl) ..
@[simp, norm_cast] theorem Cl.coe_sub (ξ η : 𝓕.Cl) : ((ξ - η : 𝓕.Cl) : 𝓕.Chow) = ξ - η := map_sub (SymmetricAlgebra.ι ℝ 𝓕.Cl) ..
@[simp, norm_cast] theorem Cl.coe_smul (t : ℝ) (ξ : 𝓕.Cl) : ((t • ξ : 𝓕.Cl) : 𝓕.Chow) = t • (ξ : 𝓕.Chow) := map_smul (SymmetricAlgebra.ι ℝ 𝓕.Cl) ..
@[simp, norm_cast] theorem Cl.coe_sum {α : Type*} (s : Finset α) (ξ : α → 𝓕.Cl) : ((∑ a ∈ s, ξ a : 𝓕.Cl) : 𝓕.Chow) = ∑ a ∈ s, (ξ a : 𝓕.Chow) :=
  map_sum (SymmetricAlgebra.ι ℝ 𝓕.Cl) ..

inductive Moving : 𝓕.Chow → Prop
  | one : Moving 1
  | of {ξ : 𝓕.Cl} : Nef ξ → Moving ξ
  | add {c c'} : Moving c → Moving c' → Moving (c + c')
  | mul {c c'} : Moving c → Moving c' → Moving (c * c')
  | smul {t : ℝ} {c} : 0 ≤ t → Moving c → Moving (t • c)

theorem Moving.prod {α : Type*} {s : Finset α} {c : α → 𝓕.Chow} (h : ∀ a ∈ s, Moving (c a)) : Moving (∏ a ∈ s, c a) :=
  Finset.prod_induction _ Moving (fun _ _ => .mul) .one h

theorem Moving.pow {c : 𝓕.Chow} (h : Moving c) (m : ℕ) : Moving (c ^ m) := by simpa using Moving.prod (s := .range m) fun _ _ => h

variable (𝓕)

def HasVolume (X : ∀ n, Sys (Ω n)) (v : ℝ) : Prop := ∀ Λ, 0 ≤ Λ → ∀ ε > 0, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ m : ℕ in atTop,
  |𝓕.hullAt (X ^ m) (fun _ => η * m) (Λ * m ^ Fintype.card ι) / m ^ Fintype.card ι - min v Λ| ≤ ε

structure IsInter (f : 𝓕.Chow →ₗ[ℝ] ℝ) : Prop where
  volume {X : _} : 𝓕.Rational X → 𝓕.HasVolume X (f ((𝓕.cls X : 𝓕.Chow) ^ Fintype.card ι) / (Fintype.card ι)!)
  other {α : Type} (s : Finset α) (ξ : α → 𝓕.Cl) : s.card ≠ Fintype.card ι → f (∏ a ∈ s, (ξ a : 𝓕.Chow)) = 0

@[irreducible] def inter : 𝓕.Chow →ₗ[ℝ] ℝ := Classical.epsilon 𝓕.IsInter

def vol (ξ : 𝓕.Cl) : ℝ := 𝓕.inter ((ξ : 𝓕.Chow) ^ Fintype.card ι) / (Fintype.card ι)!

open Classical in
def degree (i : ι) : 𝓕.Cl →ₗ[ℝ] ℝ := 𝓕.inter ∘ₗ LinearMap.mulRight ℝ (∏ j ∈ {i}ᶜ, (𝓕.ruling j : 𝓕.Chow)) ∘ₗ SymmetricAlgebra.ι ℝ 𝓕.Cl

theorem degree_apply [DecidableEq ι] (i) (ξ : 𝓕.Cl) : 𝓕.degree i ξ = 𝓕.inter (ξ * ∏ j ∈ {i}ᶜ, (𝓕.ruling j : 𝓕.Chow)) := by
  obtain rfl : ‹DecidableEq ι› = fun _ _ => Classical.propDecidable _ := Subsingleton.elim ..
  rfl

open Classical in
def up (k : I → ℕ) : 𝓕.Cl →ₗ[ℝ] (𝓕.scale k).Cl := linearCombination ℝ (fun X => if 𝓕.Rational X then (𝓕.scale k).cls fun n => X n ^ k n else 0) ∘ₗ
  (𝓕.clsOf.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 𝓕.clsOf_surjective)).choose

def upChow (k : I → ℕ) : 𝓕.Chow →ₐ[ℝ] (𝓕.scale k).Chow := SymmetricAlgebra.lift (SymmetricAlgebra.ι ℝ _ ∘ₗ 𝓕.up k)

@[simp] theorem upChow_coe (k) (ξ : 𝓕.Cl) : 𝓕.upChow k ξ = 𝓕.up k ξ := SymmetricAlgebra.lift_ι_apply ..

def Roof (ε : ℝ) (X Y : ∀ n, Sys (Ω n)) : Prop := ∃ R, 𝓕.Rational R ∧ 𝓕.Incl X R ∧ 𝓕.Incl Y R ∧ 𝓕.cls R ≤ 𝓕.cls Y + ε • 𝓕.rulings

def Precedes (X Y : ∀ n, Sys (Ω n)) : Prop := ∀ ε > 0, ∀ᶠ k in 𝓕.slow, ∃ᶠ l in 𝓕.slow,
  (𝓕.scale (k * l)).Roof ε (fun n => X n ^ (k * l) n) fun n => Y n ^ (k * l) n

end
end Maass.Varieties
