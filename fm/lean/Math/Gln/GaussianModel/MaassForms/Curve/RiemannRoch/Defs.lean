import Gln.GaussianModel.MaassForms.Curve.GroundField

noncomputable section

namespace Maass

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι : Type} [Finite ι]

variable (Ω G P ι) in
abbrev Marking := Set (Divisor G P × Ω.Sub ι)

def Frame.marks (T : Frame Ω G P) (M : Marking Ω G P ι) : Ω.Sub ι := (T.K 0).pow ι ⊓ ⨅ m ∈ M, T.mark m.1 m.2

namespace Curve

variable {C : Curve Ω G P}

structure Ground.IsMarking (F : C.Ground) (M : Marking Ω G P ι) : Prop where
  finite : M.Finite
  div : ∀ m ∈ M, F.Div m.1
  const : ∀ m ∈ M, F.const m.2

namespace Var

variable (v : C.Var)

def dom (T : Frame Ω G P) : Class Ω := v.field.toClass ⊓ On T.sitesᶜ

@[irreducible] def Γ (T : Frame Ω G P) (A : Ω.Sub ι) : Ω.Sub ι :=
  sSup {S | v.const S ∧ S ≤ (T.K 0).pow ι ∧ Tendsto (fun α : Profile G => T.jets (α.about v.pt) S A / α.mass) (thin G) (𝓝 0)}

@[irreducible] def h0 (A : Ω.Sub ι) (w : ℝ) : ℝ := sSup {r | ∃ T ∈ v.frames, T.width = w ∧ On T.sitesᶜ A ∧ rk (v.Γ T A) / T.unit = r}

@[irreducible] def ht (A : Ω.Sub ι) : ℝ := ⨆ w, w * rk A - v.h0 A w

def h1 (A : Ω.Sub ι) (w : ℝ) : ℝ := v.h0 A w + v.ht A - w * rk A

@[irreducible] def step (A : Ω.Sub ι) (w : ℝ) : Ω.Sub ι := sInf {X | v.field X ∧ X ≤ A ∧ v.h0 X w = v.h0 A w}

@[irreducible] def h0m (M : Marking Ω G P ι) (A : Ω.Sub ι) (w : ℝ) : ℝ :=
  sSup {r | ∃ T ∈ v.frames, T.width = w ∧ On T.sitesᶜ A ∧ (∀ m ∈ M, On T.sitesᶜ m.2) ∧ rk (v.Γ T A ⊓ T.marks M) / T.unit = r}

@[irreducible] def htm (M : Marking Ω G P ι) (A : Ω.Sub ι) : ℝ := ⨆ w, w * rk A - v.h0m M A w

@[irreducible] def markedStep (M : Marking Ω G P ι) (A : Ω.Sub ι) (w : ℝ) : Ω.Sub ι := sInf {X | v.field X ∧ X ≤ A ∧ v.h0m M X w = v.h0m M A w}

end Var

end Curve

end Maass
