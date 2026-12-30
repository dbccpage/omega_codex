import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.Classes

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Filter Topology
variable {G : HaarGroup}

@[simps] def Scaling.exp (s : ℝ) : Scaling G := ⟨Real.exp s, .refl _, Real.exp_pos s, .id _⟩

@[simp] theorem Scaling.exp_app (s : ℝ) (ψ : Profile G) : (Scaling.exp s).app ψ = Real.exp s • ψ := by
  ext; simp [Scaling.app, (Real.exp_pos s).le]; rfl

namespace Descent.Base
variable (A : Base G)

structure Flow where
  hom (s : ℝ) : A.v.toGround.Hom A.v.toGround (.exp s)
  onto {ι : Type} [Finite ι] (s) {Y : A.Ω.Sub ι} : A.v.const Y → ∃ X, A.v.const X ∧ (hom s).emb X = Y
  onto_K {T} (s) : T ∈ A.v.frames → ∃ U ∈ A.v.frames, Real.exp s * U.width = T.width ∧ ∀ ψ, ((hom s).frame U).K A.v.pt ψ = T.K A.v.pt ψ

namespace Flow
variable {A} (Φ : A.Flow)

structure Fixes (x : A.P) : Prop where
  rational : A.v.Rational x
  map_K {T} (s) : T ∈ A.v.frames → ∀ ψ, (Φ.hom s).emb (T.K x ψ) = ((Φ.hom s).frame T).K x (Real.exp s • ψ)

def Pointed : Prop := ∃ᶠ x in A.S.generic, Φ.Fixes x

def fn (s : ℝ) : A.v.Map A.v (.exp s) := .ofHom (Φ.hom s) le_rfl
abbrev sys (s : ℝ) (X : Sys A.Ω) : Sys A.Ω := X.map (Φ.fn s).emb.toPPoint
def cl (s : ℝ) : A.SurfaceClass →L[ℝ] A.SurfaceClass := (Φ.fn s).towerHom.cl

def Scales (ξ : A.SurfaceClass) : Prop := ∀ s, Φ.cl s ξ = Real.exp s • ξ

structure IsNull (N : A.SurfaceClass) : Prop where
  nef : Nef N
  null : N ⬝ N = 0
  degree : A.H ⬝ N = 1
  le : N ≤ A.H
  scales : Φ.Scales N

end Flow

def IsCell (x : A.P) (ζ : Profile G) (e : A.SurfaceClass) : Prop := ∃ C, ∀ T ∈ A.v.frames, ∀ t : ℝ, 0 ≤ t → C * t ≤ T.width →
  Tendsto (fun α => A.V.cls (sys (T.K x (t • ζ)) (T.K A.v.pt α))) (thin G) (𝓝 (T.width • A.H - t • e))

structure Packings where
  flow : A.Flow
  old : A.S.Ground
  auxiliary_comparison : old.GroundLe A.v.toGround
  base_frames_eq : old.frames = A.v.frames
  point : ℕ → A.P
  independent : old.Independent point
  fixes (n) : flow.Fixes (point n)
  cell : Profile G
  cell_ne_zero : cell ≠ 0
  small : tsupport cell ⊆ interior A.S.nhd
  e : ℕ → A.SurfaceClass
  isCell (n) : A.IsCell (point n) cell (e n)
  e_nonneg (n) : 0 ≤ e n
  H_dot (n) : A.H ⬝ e n = 0
  e_dot (m n) : e m ⬝ e n = if m = n then -cell.area else 0
  thick : Fin 2 → ℕ → ℝ
  thick_nonneg (i n) : 0 ≤ thick i n
  thick_zero (n) : thick 0 n = 0 ∨ thick 1 n = 0
  full (i) : HasSum (fun n => thick i n ^ 2 * cell.area) 1
  N : Fin 2 → A.SurfaceClass
  hasSum (i) : HasSum (fun n => thick i n • e n) (A.H - N i)
  isNull (i) : flow.IsNull (N i)
  N_dot : N 0 ⬝ N 1 = 1
  ample : ∃ ε > (0 : ℝ), Nef (N 0 + N 1 - ε • A.H)

end Descent.Base
end SteinbergRankThree
