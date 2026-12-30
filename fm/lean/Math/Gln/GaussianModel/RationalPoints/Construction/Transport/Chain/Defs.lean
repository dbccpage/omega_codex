import Gln.GaussianModel.RationalPoints.Construction.Transport.Pushforward
import Gln.GaussianModel.RationalPoints.Construction.Family.Curve.IntegerVectorSections

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open Filter Finset Function Matrix
variable {k : Type} [Field k] [Ground k] {L : Lin} [Ranked L] [Module k L.M] [Linear k L] {ι J : Type} [Finite ι] [Finite J]

def Graded (Y : ℕ → Torus k → L.Sub ι) (n : ℕ) (t : Fin 2 → ℤ) (r g : ℕ → ℝ) (δ : ℝ) (P : Class L) : Prop :=
  ∀ ⦃ω : Torus k⦄ (ξ : LineBundle (M k)) ⦃F : Type⦄ [Finite F] ⦃z : F → tors k⦄, (∀ j, ω j ∈ tors k) → Injective z → ∃ N : ℕ → L.Sub (F × ι), Monotone N ∧
    (∀ j, Fibres.Has ⟨Y 0, Y j, 1⟩ P (fun a => along ω t (z a)) (N j) ∧ Fibres.Valued ⟨Y 0, Y j, 1⟩ ω t ξ (z · = ·) (N j)) ∧
    ∑ j ∈ range n, r j * min (ξ.deg + g j) (Nat.card F) - δ ≤ ∑ j ∈ range n, exc (N (j + 1)) (.pi fun a => Y j (along ω t (z a)))

def Fibres.AtMost (W : Fibres k L ι) (t : Fin 2 → ℤ) (h : ℤ → ℝ) : Prop :=
  ∀ ⦃ω : Torus k⦄ ⦃ξ⦄ ⦃F : Type⦄ [Finite F] ⦃z : F → tors k⦄ ⦃N⦄, (∀ j, ω j ∈ tors k) → Injective z → W.Valued ω t ξ (z · = ·) N →
    exc N (W.bot fun a => along ω t (z a)) ≤ h ξ.deg

variable (A : Matrix J (Fin 2) ℤ) (p : J → M k)

def place (ω : Torus k) (i : J) : M k := p i + ∑ j, A i j • ω j

omit [Ground k] [Finite J] in
@[simp] theorem place_along (ω t s) : place A p (along ω t s) = move (A *ᵥ t) s (place A p ω) := by
  ext; simp only [place, along, move, mulVec, dotProduct, Fin.sum_univ_two]; module

variable [Uncountable k]

theorem general_place {P : (J → M k) → Prop} (h : ∀ᶠ p in general _, P p) : ∀ᶠ p in general _, ∀ ω : Torus k, (∀ j, ω j ∈ tors k) → P (place A p ω) := by
  have (ω : Fin 2 → tors k) : Tendsto (fun p : J → M k => place A p fun j => (ω j).1) (general _) (general _) :=
    Morphism.general (.pi fun i => (Morphism.apply i).add (.const _)) (add_right_surjective fun i => ∑ j, A i j • (ω j).1)
  exact (eventually_countable_forall.2 fun ω => (this ω).eventually h).mono fun _ h ω m => h fun j => ⟨ω j, m j⟩

@[simps] def Fibres.of (Y Y' : (Fam (J → M k) L).Sub ι) (twist : LineBundle (Torus k)) : Fibres k L ι :=
  ⟨fun ω => Y.fibre (place A p ω), fun ω => Y'.fibre (place A p ω), twist⟩

end GaussianFoundations.Points.Construction.Transport
