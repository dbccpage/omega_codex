import Gln.Motives.WeilConjectures.Cohomology.Triangle

open Function MvPolynomial Sum Classical
open scoped Finset

universe u
noncomputable section
namespace Weil

structure Point (k : Type u) [CommRing k] (σ : Type) : Type (u + 1) where
  {E : Type u}
  [field : Field E]
  [algebra : Algebra k E]
  O : ValuationSubring E
  algebraMap_mem (c : k) : algebraMap k E c ∈ O
  val : σ → E

attribute [instance] Point.field Point.algebra
variable {k : Type u} [CommRing k] {σ τ ρ : Type}

abbrev Point.proj (e : τ → σ) (x : Point k σ) : Point k τ := { x with val := x.val ∘ e }

open Point

inductive Line | 𝔸 | 𝔻

namespace Line
variable (a : Line)

@[simp] abbrev pick {α : Type*} : Line → α → α → α
  | 𝔸, x, _ => x
  | 𝔻, _, y => y

abbrev ring (x : Point k σ) : ValuationSubring x.E := a.pick ⊤ x.O

def space : Set (Point k σ) := {x | ∀ v, x.val v ∈ a.ring x}

def null (h : ρ → MvPolynomial σ k) : Set (Point k σ) :=
  {x | ∀ i, aeval x.val (h i) ∈ (a.ring x).nonunits}

@[simp] theorem space_affine : 𝔸.space = (.univ : Set (Point k σ)) := by simp [space]

theorem aeval_mem {x : Point k σ} (hx : x ∈ a.space) (f : MvPolynomial σ k) :
    aeval x.val f ∈ a.ring x :=
  eval₂_mem (by cases a <;> simp [x.algebraMap_mem]) hx

end Line
export Line (𝔸 𝔻)
variable {h : ρ → MvPolynomial σ k} {x : Point k σ}

abbrev disc : Set (Point k σ) := 𝔻.space

@[simp] theorem mem_disc : x ∈ disc ↔ ∀ v, x.val v ∈ x.O := .rfl

abbrev tube (h : ρ → MvPolynomial σ k) : Set (Point k σ) := 𝔻.null h

@[simp] theorem mem_tube : x ∈ tube h ↔ ∀ i, x.O.valuation (aeval x.val (h i)) < 1 := .rfl

abbrev zeros (h : ρ → MvPolynomial σ k) : Set (Point k σ) := 𝔸.null h

@[simp] theorem mem_zeros : x ∈ zeros h ↔ ∀ i, aeval x.val (h i) = 0 := by
  simp [Line.null, ValuationSubring.mem_nonunits_iff_or]

abbrev times (S : Set (Point k σ)) (T : Set (Point k τ)) : Set (Point k (σ ⊕ τ)) :=
  proj inl ⁻¹' S ∩ proj inr ⁻¹' T

abbrev atOne (S : Set (Point k σ)) : Set (Point k (σ ⊕ Fin 1)) := times S (zeros ![X 0 - 1])

section Polynomials
variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Fintype ρ] (f : MvPolynomial σ R)
  (h : ρ → MvPolynomial σ R)

@[simp] theorem pderiv_inr_rename (i : τ) : (f.rename inl).pderiv (inr i) = 0 :=
  pderiv_eq_zero_of_notMem_vars fun h ↦ by simpa using f.mem_vars_rename _ h

@[simp] theorem killCompl_expand {e : τ → σ} (he : e.Injective) (n) [NeZero n] :
    (f.expand n).killCompl he = (f.killCompl he).expand n := by
  simp [killCompl, expand, bind₁_bind₁, apply_dite, NeZero.ne]

theorem _root_.MvPolynomial.IsWeightedHomogeneous.rename_zero {M} [AddCommMonoid M] {c : τ → M}
    {e : σ → τ} (he : ∀ v, c (e v) = 0 := by simp) :
    (f.rename e).IsWeightedHomogeneous c 0 := by
  intro d hd
  obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero _ _ _ hd
  simp [Finsupp.weight_apply, Finsupp.sum_mapDomain_index, add_smul, he]

def lagrange : MvPolynomial (σ ⊕ ρ) R := rename inl f + ∑ j, X (inr j) * rename inl (h j)

@[simp] theorem aeval_lagrange [Algebra R A] (x : σ ⊕ ρ → A) :
    aeval x (lagrange f h) = aeval (x ∘ inl) f + ∑ j, x (inr j) * aeval (x ∘ inl) (h j) := by
  simp [lagrange, aeval_rename]

theorem pderiv_inr_lagrange (i : ρ) : pderiv (inr i) (lagrange f h) = rename inl (h i) := by
  simp [lagrange, Pi.single_apply]

theorem map_lagrange (c : R →+* A) :
    (lagrange f h).map c = lagrange (f.map c) fun j ↦ (h j).map c := by
  simp [lagrange, map_rename]

end Polynomials

def level (I : Finset σ) (a : σ → ℤ) (v : σ) : ℤ :=
  if a v < 0 then -2 else if 0 < a v then 1 else if v ∈ I then -1 else 0

abbrev Box (σ : Type) := σ → ℤ × ℤ

@[simps -isSimp (attr := grind =)]
instance Box.instMembership : Membership (σ → ℤ) (Box σ) :=
  ⟨fun W l ↦ ∀ v, l v ∈ Set.Ico (W v).1 (W v).2⟩

abbrev Line.box (a : Line) : Box σ := fun _ ↦ a.pick (-2, 0) (0, 2)

@[class] structure System (S : Set (Point k σ)) where
  {ρ : Type}
  [finite : Fintype ρ]
  h : ρ → MvPolynomial σ k
  line : ρ → Line
  null : ρ → Prop
  inside : Set σ := ∅
  outside : Set σ := ∅
  mem x : x ∈ S ↔ (∀ j, x ∈ (line j).null ![h j] ↔ null j) ∧
    (∀ v ∈ inside, x.val v ∈ x.O) ∧ ∀ v ∈ outside, x.val v ∉ x.O

attribute [instance] System.finite

@[simp] def System.levels {S : Set (Point k σ)} (T : System S) : Box (σ ⊕ T.ρ)
  | inl v =>
    let b := if v ∈ T.outside then 2 else 0
    if v ∈ T.inside then (b, 2) else (-2, b)
  | inr j =>
    let b := if T.null j then 0 else (T.line j).pick (-1) 1
    (T.line j).pick (-2, b) (b, 2)

variable (k) in
structure Rules {G : Type} [CommGroup G] (δ 𝕃 : G) where
  forms {σ : Type} [Fintype σ] (W : Box σ) (P : MvPolynomial σ k) : Mult G
  filtration {σ : Type} [Fintype σ] (W : Box σ) (P : MvPolynomial σ k) (v : σ) (a b c : ℤ)
    (le : a ≤ b ∧ b ≤ c) :
    let F side := forms (update W v side) P
    Triangle δ (F (b, c)) (F (a, c)) (F (a, b))
  residue {σ τ : Type} [Fintype σ] [Fintype τ] (e : τ ↪ σ) {W : Box σ} (P : MvPolynomial σ k)
    (A : Finset σ) (hA : ∀ v, e v ∉ A)
    (origin : ∀ v ∉ Set.range e, W v = if v ∈ A then (-1, 0) else (0, 1)) :
    forms W P = (𝕃 / δ) ^ #A • forms (W ∘ e) (P.killCompl e.injective)
  euler {σ : Type} [Fintype σ] {W : Box σ} {P : MvPolynomial σ k} (c : σ → ℤ)
    (hP : P.IsWeightedHomogeneous c 0)
    (weight_ne : ∀ I a, level I a ∈ W → c ⬝ᵥ a ≠ 0) : forms W P = 0
  empty {σ : Type} [Fintype σ] (T : System (∅ : Set (Point k σ))) f :
    forms T.levels (lagrange f T.h) = 0

end Weil
