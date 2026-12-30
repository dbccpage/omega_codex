import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.ThetaOrder
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Basic
import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.Defs

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Polytopes
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Blur FormsAsCovers.Blur.Hodge Set
open FormsAsCovers.Blur.True (thetas)
open FormsAsCovers.Tests.Flat (IsUnits)
open scoped Pointwise

section
variable {P : Type} [Divisors P] {A B : P → ℝ} {t : ℝ}

def IsHull (A : P → ℝ) : Prop := ∃ S : Set (P → ℝ), S.Finite ∧ (∀ u ∈ S, u ∈ units P ∧ u ≤ A) ∧ ∀ p, ∃ u ∈ S, u p = A p

theorem isHull_iff : IsHull A ↔ IsPoly A := by
  constructor
  · rintro ⟨S, f, a, b⟩
    lift S to Finset (P → ℝ) using f
    exact ⟨S, (b (Divisors.nonempty P).some).imp fun _ => And.left, fun u m => (a u m).1, fun p =>
      let ⟨u, m, e⟩ := b p; le_antisymm (Finset.le_sup'_of_le _ m e.ge) (Finset.sup'_le _ _ fun u m => (a u m).2 p)⟩
  · exact fun ⟨s, ne, a, b⟩ => ⟨s, s.finite_toSet, fun u m => ⟨a u m, fun p => b p ▸ Finset.le_sup' (fun v : P → ℝ => v p) m⟩, fun p =>
      (s.exists_mem_eq_sup' ne (· p)).imp fun _ h => ⟨h.1, ((b p).trans h.2).symm⟩⟩

namespace IsHull

theorem poly : IsHull A → IsPoly A := isHull_iff.1

theorem convex (h : IsHull A) : IsConvex A := h.poly.convex

theorem of_unit (h : A ∈ units P) : IsHull A := ⟨{A}, by simpa⟩

theorem add : IsHull A → IsHull B → IsHull (A + B)
  | ⟨S, f, a, b⟩, ⟨T, g, c, e⟩ => ⟨S + T, f.add g, forall_mem_image2.2 fun u m v k => ⟨add_mem (a u m).1 (c v k).1, add_le_add (a u m).2 (c v k).2⟩, fun p =>
    let ⟨_, m, x⟩ := b p; let ⟨_, k, y⟩ := e p; ⟨_, add_mem_add m k, congrArg₂ (· + ·) x y⟩⟩

theorem sup : IsHull A → IsHull B → IsHull (A ⊔ B)
  | ⟨S, f, a, b⟩, ⟨T, g, c, e⟩ => ⟨S ∪ T, f.union g, fun u => Or.rec (a u · |>.imp_right le_sup_of_le_left) (c u · |>.imp_right le_sup_of_le_right), fun p =>
    (max_choice (A p) (B p)).elim (fun k => (b p).imp fun _ h => ⟨.inl h.1, h.2.trans k.symm⟩) fun k => (e p).imp fun _ h => ⟨.inr h.1, h.2.trans k.symm⟩⟩

theorem smul (z : 0 ≤ t) : IsHull A → IsHull (t • A)
  | ⟨S, f, a, b⟩ => ⟨(t • ·) '' S, f.image _, forall_mem_image.2 fun u m => ⟨Submodule.smul_mem _ _ (a u m).1, smul_le_smul_of_nonneg_left (a u m).2 z⟩, fun p =>
    let ⟨u, m, e⟩ := b p; ⟨_, ⟨u, m, rfl⟩, congrArg (t * ·) e⟩⟩

end IsHull
end

variable {n : ℕ} {P : Type} (c : P → Chain n)

def legs : P → ℝ := (c · |>.z) + (c · |>.mirror.z)

def hull (γ : Test (Fin n) ℝ) (Φ : Set (Test (Fin n) ℝ)) (p : P) : ℝ := (c p).G γ - sInf ((c p).G '' Φ)

theorem legs_nonneg : 0 ≤ legs c := fun _ => add_nonneg (Chain.z_nonneg _) (Chain.z_nonneg _)

variable {c} {γ φ : Test (Fin n) ℝ} {Φ Ψ : Set (Test (Fin n) ℝ)}

theorem hull_origin (γ γ') : hull c γ Φ = hull c γ' Φ + fun p => (c p).G (γ - γ') := by ext; simp [hull]

theorem le_hull (f : Φ.Finite) (m : φ ∈ Φ) (γ p) : (c p).G γ - (c p).G φ ≤ hull c γ Φ p :=
  sub_le_sub_left (csInf_le (f.image _).bddBelow (mem_image_of_mem _ m)) _

theorem exists_vertex (f : Φ.Finite) (ne : Φ.Nonempty) (γ p) : ∃ φ ∈ Φ, (c p).G γ - (c p).G φ = hull c γ Φ p :=
  Exists.imp (fun _ => .imp_right (congrArg _)) ((ne.image (c p).G).csInf_mem (f.image _))

theorem hull_mono (f : Ψ.Finite) (ne : Φ.Nonempty) (l : Φ ⊆ Ψ) : hull c γ Φ ≤ hull c γ Ψ := fun p =>
  let ⟨_, m, e⟩ := exists_vertex (c := c) (f.subset l) ne γ p; e ▸ le_hull f (l m) γ p

theorem isHull_hull [Divisors P] (U : IsUnits c) (f : Φ.Finite) (ne : Φ.Nonempty) (γ) : IsHull (hull c γ Φ) :=
  ⟨(fun φ p => (c p).G γ - (c p).G φ) '' Φ, f.image _, forall_mem_image.2 fun φ m => ⟨sub_mem (U.unit γ) (U.unit φ), le_hull f m γ⟩,
    fun p => exists_mem_image.2 (exists_vertex f ne γ p)⟩

variable (n) in
structure Thetas [HasField n] where
  γ : ℕ → Test (Fin n) ℝ
  Φ : ℕ → Set (Test (Fin n) ℝ)
  finite (j) : (Φ j).Finite
  mono : Monotone Φ
  origin : γ 0 ∈ Φ 0
  subset (j) : Φ j ⊆ thetas n
  mixed : ∃ φ₀ ∈ thetas n, ∀ i, γ i = Equation.mixed 1 i φ₀
  divisor_small : ∀ w > 0, ∃ j, ∀ c : Chain n, IsGeneric c → ∃ φ ∈ Φ j, divisor c φ ≤ w * divisor c (bell n)

namespace Thetas
variable [HasField n] (Θ : Thetas n) (c)

abbrev Q (j : ℕ) : P → ℝ := hull c (Θ.γ 0) (Θ.Φ j)

abbrev div (j i : ℕ) : P → ℝ := hull c (Θ.γ i) (Θ.Φ j)

theorem nonempty (j) : (Θ.Φ j).Nonempty := ⟨_, Θ.mono j.zero_le Θ.origin⟩

theorem div_eq (j i) : Θ.div c j i = Θ.Q c j + fun p => (c p).G (Θ.γ i - Θ.γ 0) := hull_origin ..

theorem div_mono (i) : Monotone (Θ.div c · i) := fun _ _ l => hull_mono (Θ.finite _) (Θ.nonempty _) (Θ.mono l)

theorem Q_mono : Monotone (Θ.Q c) := Θ.div_mono c 0

theorem Q_nonneg (j) : 0 ≤ Θ.Q c j := fun p => (sub_self _).ge.trans (le_hull (Θ.finite j) (Θ.mono j.zero_le Θ.origin) _ p)

variable {c} in
theorem isHull [Divisors P] (U : IsUnits c) (j) {γ} : IsHull (hull c γ (Θ.Φ j)) := isHull_hull U (Θ.finite j) (Θ.nonempty j) _

end Thetas
end FormsAsCovers.Summit.Robustness.Polytopes
