import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.Dimension.Lemmas
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.IsogenyMatrices
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers.Ulrich
open Filter Topology
variable {S ι I : Type} [Ring S] [Algebra ℂ S] [HasDim S] [DecidableEq ι] {t : ℂ} {m : ℕ}

def segreTensorMatrix {R : Type*} [CommRing R] (i : R) (P : Bool → ι → Pt R) (p : Fin m → Pencil ι) (r c : Fin m → Fin 2) : R :=
  ∏ j, (P (p j).flavour (p j).a).segre ((P (p j).flavour (p j).b).turn (i ^ (p j).n)) (r j) (c j)

variable (S ι t) in
structure Stage where
  (X M : Type)
  [group : AddCommGroup M]
  [module : Module S M]
  [complex : Module ℂ M]
  [tower : IsScalarTower ℂ S M]
  P : Bool → ι → X → Pt ℂ
  lies (f j x) : (P f j x).Lies (bif f then 0 else t)
  ne_zero (f j x) : (P f j x).x₀ ≠ 0 ∨ (P f j x).x₁ ≠ 0
  W : (Bool → ι → ℤ) → Submodule S (X → M)
  small (γ) : FinDim (W γ)
  mem_iff (f j) {γ Φ} : Φ ∈ W γ ↔ (fun x => (P f j x).x₀ • Φ x) ∈ W (γ + Pi.single f (Pi.single j 1)) ∧
    (fun x => (P f j x).x₁ • Φ x) ∈ W (γ + Pi.single f (Pi.single j 1))
  η_mem (f j) {γ Φ} : Φ ∈ W γ → (fun x => (P f j x).η • Φ x) ∈ W (γ + Pi.single f (Pi.single j 2))
  κ : ℝ
  κ_pos : 0 < κ

attribute [instance] Stage.group Stage.module Stage.complex Stage.tower Stage.small

def Stage.segre (s : Stage S ι t) (p : Fin m → Pencil ι) : ((Fin m → Fin 2) → s.X → s.M) →ₗ[S] (Fin m → Fin 2) → s.X → s.M where
  toFun Φ r x := ∑ c, segreTensorMatrix Complex.I (s.P · · x) p r c • Φ c x
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' r _ := by ext; simp [Finset.smul_sum, smul_comm r]

structure Counts [Fintype ι] (l : Filter I) (s : I → Stage S ι t) : Prop where
  tendsto {γ : Bool → ι → ℤ} : (∀ j, 0 ≤ γ true j + γ false j) →
    Tendsto (fun n => realDim ((s n).W γ) / (s n).κ) l (𝓝 (∏ j, (γ true j + γ false j : ℝ)))
  segre_le {m : ℕ} (p : Fin m → Pencil ι) {γ : Bool → ι → ℤ} {a : ι →₀ ℕ} : (∀ j, γ true j + γ false j = a j + 1) → ∀ r > hilbert p a,
    ∀ᶠ n in l, realDim ((Submodule.pi .univ fun _ => (s n).W γ).map ((s n).segre p)) / (s n).κ < r
