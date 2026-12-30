import Gln.GaussianModel.SteinbergForms.Unitary.BalancedForms.Defs
import Gln.GaussianModel.SteinbergForms.Minors.MatchingRelation

noncomputable section
namespace SteinbergForms.Unitary
open Minors Finset TensorProduct

section
variable {m : ℕ} {J N : Type} [DecidableEq J] [AddCommGroup N] [Module ℝ N] (q : ℕ)

def foot (k : Fin (m + 1)) : Simplex (Fin (m + 1)) :=
  Simplex.mix ⟨![q / (q + 1), 1 / (q + 1)], Fin.forall_fin_two.2 ⟨by dsimp; positivity, by dsimp; positivity⟩, by simp; field_simp⟩ ![.vertex (k - 1), .vertex (k + 1)]

def push (s : J × Fin (m + 1)) (p : Pos J (Fin (m + 1))) : Pos J (Fin (m + 1)) :=
  Function.update p s.1 ((p s.1).mix fun k => if k = s.2 then foot q k else .vertex k)

theorem push_val (s : J × Fin (m + 1)) (p j k) :
    push q s p j k = p j k + (if j = s.1 then foot q s.2 k - Simplex.vertex s.2 k else 0) * p s.1 s.2 := by
  unfold push; split
  swap; · simp [*]
  subst j
  have e (l) : p s.1 l * (if l = s.2 then foot q l else .vertex l) k =
      p s.1 l * Simplex.vertex l k + if l = s.2 then (foot q l k - Simplex.vertex l k) * p s.1 l else 0 := by split <;> ring
  rw [Function.update_self, Simplex.mix_val]; simp only [e, sum_add_distrib]; simp

def pull (s : J × Fin (m + 1)) : Module.End ℝ (affine J (Fin (m + 1))) :=
  (LinearMap.funLeft ℝ ℝ (push q s)).restrict fun _ h => (Submodule.span_le (p := (affine J _).comap _)).2 (by
    rintro _ ⟨_ | t, rfl⟩
    · exact Submodule.subset_span ⟨none, rfl⟩
    refine Submodule.mem_comap.2 ?_
    convert (affine J _).add_mem (Submodule.subset_span ⟨some t, rfl⟩)
      (Submodule.smul_mem _ ((if t.1 = s.1 then foot q s.2 t.2 - Simplex.vertex s.2 t.2 else 0 : ℚ) : ℝ) (Submodule.subset_span ⟨some s, rfl⟩)) using 1
    ext p; simp only [LinearMap.funLeft_apply, Pos.cone, Option.elim, push_val, Rat.cast_add, Rat.cast_mul]; rfl) h

@[simp] theorem pull_val (s : J × Fin (m + 1)) (f p) : (pull q s f).1 p = f.1 (push q s p) := rfl

def balanced (e : J → Fin (m + 1) → Module.End ℝ N) (S : Set (J × Fin (m + 1))) : Submodule ℝ (N ⊗[ℝ] Forms m J) :=
  ⨅ s ∉ S, ((e s.1 s.2).rTensor _).eqLocus ((ExteriorAlgebra.map (pull q s)).toLinearMap.lTensor N)

variable (m) in
structure Coupling where
  val : Fin (m + 1) → Fin (m + 1) → Pos Bool (Fin (m + 1)) → ℝ
  isPiecewiseLinear₂ (k l) : IsPiecewiseLinear₃ (coords _ _) (val k l)
  nonneg (k l p) : 0 ≤ val k l p
  row (k p) : ∑ l, val k l p = p true k
  col (l p) : ∑ k, val k l p = p false l

def Coupling.minor (P : Coupling m) (β p : Pos Bool (Fin (m + 1))) : ℝ := Matrix.det <| .of fun i j : Fin m =>
  P.val i.succ j.succ p - β true i.succ * p false j.succ - p true i.succ * β false j.succ + β true i.succ * β false j.succ

end

variable [Datum] {ι : Type}

def units (S : Set ((ι × Fin 2) × Fin (m + 1))) : Submodule ℝ ((ι → LeafGroup) → Spot ι → ℝ) where
  carrier := {w | ∀ g, ∃ u ∈ Submodule.span ℝ (unitLogs m (ι × Fin 2)), ∀ δ ∈ fixes S, w (δ • g) = u (mats δ)}
  zero_mem' _ := ⟨0, by simp⟩
  add_mem' a b g := let ⟨⟨_, a, h⟩, _, b, k⟩ := And.intro (a g) (b g); ⟨_, add_mem a b, by simp +contextual [h, k]⟩
  smul_mem' c _ a g := let ⟨_, a, h⟩ := a g; ⟨_, Submodule.smul_mem _ c a, by simp +contextual [h]⟩

variable [DecidableEq ι]

variable (ι) in
structure Coeffs where
  N : Type
  [group : AddCommGroup N]
  [module : Module ℝ N]
  val : N →ₗ[ℝ] (ι → LeafGroup) → ℝ
  e : ι × Fin 2 → Fin (m + 1) → Module.End ℝ N
  hecke (j) : IsHecke ℓ (e j)
  comm {i j} (k l) : i ≠ j → Commute (e i k) (e j l)
  tame (f) : Measurable (val f) ∧ ∃ C, ∀ g, |val f g| ≤ C
  invariant {v S f} : hull [v] ⊆ S → (∀ s ∉ S, e s.1 s.2 f = f) → ∀ δ ∈ fixes S, ∀ g, val f (δ • g) = val f g
  mem_units {v S} {u : Spot ι → N} : hull [v] ⊆ S → (∀ φ : Module.Dual ℝ N, φ ∘ u ∈ affine _ _) → (∀ s ∉ S, ∀ p, e s.1 s.2 (u p) = u (push ℓ s p)) →
    (fun g p => val (u p) g) ∈ units S

attribute [instance] Coeffs.group Coeffs.module

structure Expansion (a b : ι) (K : LeafGroup → LeafGroup → ℝ) extends Coeffs ι where
  Q : Type
  [fintype : Fintype Q]
  coeff : Q → N
  h : Q → Fin 2 → Bool → Matrix.SpecialLinearGroup (Fin (m + 1)) ℚ_[ℓ]
  theta_eq (g v p) : theta a b K g v p =
    ∑ x, val (coeff x) g * ∏ i, ExteriorAlgebra.algebraMapInv (diagonal id (h x i) (p ∘ halves a b i) [v ∘ halves a b i])
  mem_balanced {i j} (μ : _ → ℝ) (p l) : i ≠ j →
    ∑ x, (μ (diagonal id (h x j)) • coeff x) ⊗ₜ[ℝ] diagonal id (h x i) p l ∈ balanced ℓ (e ∘ halves a b i) (p.face ∪ hull l)

attribute [instance] Expansion.fintype

end SteinbergForms.Unitary
