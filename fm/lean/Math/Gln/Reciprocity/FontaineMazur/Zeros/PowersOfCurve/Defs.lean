import Gln.Reciprocity.FontaineMazur.Zeros.EulerCharacteristic.Defs

noncomputable section

open MetricLattice Finset

namespace FontaineMazurTheory.Zeros

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {G : Ground Λ} {Q : Form K} {ι : Type}

structure Ample (Q : Form K) (β A B : ℝ) (s : Finset ι) (P D : ι → Pt K → ℝ) : Prop where
  test : ∀ j, IsTestDivisor (P j)
  bounded : ∀ j, Bounded Q A B (D j)
  room : ∀ j ∈ s, deg (P j) + A + #s * β < 1

def Euler.chi [DecidableEq ι] {E : ι → ι → Pt K → ℝ} (χ : Euler Q E) (s : Finset ι) (P D : ι → Pt K → ℝ) (e : ℝ) : ℝ :=
  χ.degree s (fun l => 1 - deg (P l)) D + e * χ.rank s fun l => 1 - deg (P l) - deg (D l)

variable [Countable ι]

variable (K G) in
structure Flag (j : ι) where
  step : (Pt K → ℝ) → G.Sub
  Allowed : (Pt K → ℝ) → Prop
  on_step : ∀ L, G.IsSupportedOnFactors {j} (step L)

def Flag.Leads {j : ι} (F : Flag K G j) (x : Pt K) (U Y : G.Sub) : Prop :=
  ∀ ε > 0, ∃ Y' : G.Sub, Y'.FinDeg ∧ G.IsSupportedOnFactors {j}ᶜ Y' ∧ relVal Y' Y ≤ ε ∧ ∃ η > 0, ∀ L ψ, IsTestDivisor L → IsTestDivisor ψ →
    F.Allowed (L + ψ) → ThinAt η x ψ → U ⊓ F.step L ≤ F.step (L + ψ) ⊔ Y'

namespace Curves

variable (C : Curves G Q ι)

def space (E : ι → ι → Pt K → ℝ) (s : Finset ι) (P D : ι → Pt K → ℝ) : G.Sub :=
  (s.inf fun i => s.inf fun j => C.link i j (E i j)) ⊓ s.inf fun j => C.old j (P j) ⊓ C.far j (D j)

def baseCurveFlag (j : ι) (P : Pt K → ℝ) : Flag K G j := ⟨fun L => C.old j (P + L), fun _ => True, fun _ => C.onSingleton _ _⟩

def farFlag (j : ι) (P D : Pt K → ℝ) : Flag K G j :=
  ⟨fun L => C.old j P ⊓ C.far j (D + L), fun L => IsSlight (D + L), fun _ => (C.onSingleton _ _).inf (C.on_far _ _)⟩

end Curves

end FontaineMazurTheory.Zeros
