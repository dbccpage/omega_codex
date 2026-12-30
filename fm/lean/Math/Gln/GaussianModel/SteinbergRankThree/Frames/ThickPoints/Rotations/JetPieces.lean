import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.PlateauLimit
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Defs

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

@[ext] structure JetPiece (Ω : Lin) where
  (src rel ker : Ω.Sub Unit)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)

namespace JetPiece

@[simps] instance instMul : Mul (JetPiece Ω) := ⟨fun p q => ⟨p.src ⊓ q.src, p.rel ⊔ q.rel, p.ker ⊔ q.ker⟩⟩

structure In (C : Class Ω) (p : JetPiece Ω) : Prop where
  src : C p.src
  rel : C p.rel
  ker : C p.ker

omit [Tensor Ω] [Complete Ω] [IsRich Ω] in
theorem In.mul {C : Class Ω} {p q : JetPiece Ω} (h : p.In C) (k : q.In C) : (p * q).In C := ⟨C.inf h.src k.src, C.sup h.rel k.rel, C.sup h.ker k.ker⟩

end JetPiece

namespace Surface.Var

def sizeOn (E : Profile G) (p : JetPiece Ω) : ℝ := v.acts E (p.src ⊔ p.rel) p.ker - v.acts E p.rel p.ker

def sizeAt (t : ℝ) (p : JetPiece Ω) : ℝ := v.weight t (p.src ⊔ p.rel) p.ker - v.weight t p.rel p.ker

@[simps] def equation (T T' : Frame Ω G P) (α : Profile G) (U : Ω.Sub Unit) (u u' : G) : JetPiece Ω := ⟨U, T.K (u • v.pt) α, T'.K (u' • v.pt) α⟩

@[simps] def framed (T T' : Frame Ω G P) (β : Profile G) (Y Z : Ω.Sub Unit) : JetPiece Ω := ⟨Y, Z ⊔ T.space ⊓ T'.K v.pt β, T.K v.pt β⟩

variable {p : JetPiece Ω} {E : Profile G} {t : ℝ} {R : Set Site}

theorem tendsto_sizeOn (h : 0 < t) (f : p.In v.field.toClass) : Tendsto (v.sizeOn · p) (plateau G t) (𝓝 (v.sizeAt t p)) :=
  (v.tendsto_weight h (Class.sup _ f.src f.rel) f.ker).sub (v.tendsto_weight h f.rel f.ker)

def Deep (q : JetPiece Ω) (a τ d : ℝ) : Prop :=
  q.src = ⊤ ∧ d ≤ τ ^ 2 * v.sizeAt τ q - a ^ 2 * v.sizeAt a q ∨ q.rel = ⊥ ∧ ∃ t > 0, t + a < τ ∧ d ≤ t ^ 2 * v.sizeAt t q

def Turns : Prop := ∃ C : ℕ, ∃ V ∈ 𝓝 (1 : G), ∃ F ⊆ v.frames, (∀ (w : ℝ) (R : Set Site), R.Countable → ∃ T ∈ F, w ≤ T.width ∧ Disjoint T.sites R) ∧
  ∀ {s t τ η c d : ℝ} {T T' : Frame Ω G P} {φ φ' α : Profile G} {U : Ω.Sub Unit} {q : JetPiece Ω} {R : Set Site},
    0 < s → 0 < t → t + 3 * s ≤ τ → 0 < η → η ≤ τ → R.Countable → q.In v.field.toClass → q.In (On R) → v.Deep q (t + 3 * s) τ d →
    (∀ X ∈ [T, T'], X ∈ F ∧ C * τ ≤ X.width ∧ S.Fits X α ∧ Disjoint X.sites R) → Disjoint T.sites T'.sites →
    v.const U → On Rᶜ U → U ≤ T.space ⊓ T'.space → (∀ ψ ∈ [φ, φ', α], tsupport ψ ⊆ V) → φ.peak ≤ s → φ'.peak ≤ t →
    (∀ h, 0 < φ h ∨ 0 < φ' h → η ≤ α h) → (∀ u, v.sizeAt τ (v.equation T T' α U u u * q) ≤ c) →
      exc U (T.K v.pt φ ⊔ T'.K v.pt φ') * d * η ^ 4 ≤ (τ / s) ^ C * τ ^ 6 * c

end Surface.Var
end SteinbergRankThree
