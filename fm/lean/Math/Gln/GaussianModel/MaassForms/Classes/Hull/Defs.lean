import Gln.GaussianModel.MaassForms.Classes.Height

noncomputable section
namespace Maass.Product
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι κ : Type} [Finite κ] (V : Product Ω ι)

theorem exists_frame_off (i : ι) (w : ℝ) (A : Ω.Sub κ) : ∃ T ∈ V.frames i, T.width = w ∧ On T.sitesᶜ A :=
  let ⟨_, c, o⟩ := exists_on A
  let ⟨T, m, e, d⟩ := (V.defined i).ground.exists_frame w c
  ⟨T, m, e, On.compl o d⟩

def h0List (a : ι → ℝ) : List ι → Ω.Sub κ → ℝ
  | [], A => rk A
  | i :: l, A => let T := (V.exists_frame_off i (a i) A).choose; h0List a l ((V.var i).Γ T A) / T.unit

@[irreducible] def sectionRankOn (s : Finset ι) (A : Ω.Sub κ) (a : ι → ℝ) : ℝ := V.h0List a s.toList A

def hilbertOn (s : Finset ι) (N A : Ω.Sub κ) (a : ι → ℝ) : ℝ := V.sectionRankOn s N a - V.sectionRankOn s (N ⊓ A) a

def hullOn (s : Finset ι) (N A : Ω.Sub κ) (a : ι → ℝ) (Λ : ℝ) : ℝ :=
  ⨅ B : {B : Ω.Sub κ // V.fieldOn s B}, V.hilbertOn s N B.1 a + Λ * exc B.1 A

def cell (i : ι) (T : Frame Ω (V.curve i).G (V.curve i).P) (α : Profile (V.curve i).G) : Sys Ω := sys (T.K 0) (T.K (α.about (V.pt i)))

structure IsCell [Fintype ι] (i : ι) (E : Sys Ω) (w ε : ℝ) : Prop where
  «over» : E.Over V.const (V.fieldOn {i})
  fixed : V.Fixed E
  even : (V.height i).Even E w ε ε
  degree : |(V.var i).degree E - w| ≤ ε
  linear {t : ι → ℝ} : 0 ≤ t → w + ε ≤ t i → V.Linear E t

end Maass.Product
