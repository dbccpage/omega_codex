import Gln.GaussianModel.Foundations.Galois.Field
import Gln.GaussianModel.Foundations.Sites.Independence

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois

variable {Ω Ω' : Lin} [Sited Ω] [Sited Ω'] {ι κ : Type} [Finite ι] [Finite κ]

inductive IsPower (A : Ω.Sub ι) : ∀ {κ : Type} [Finite κ], Ω.Sub κ → Prop
  | top : IsPower A (⊤ : Ω.Sub Unit)
  | copy (g) : IsPower A (perm g A)
  | tens {κ μ : Type} [Finite κ] [Finite μ] {X : Ω.Sub κ} {Y : Ω.Sub μ} : IsPower A X → IsPower A Y → Indep X Y → IsPower A (X.tens Y)

variable {A : Ω.Sub ι} {X : Ω.Sub κ}

theorem IsPower.mem (h : IsPower A X) {F : SubField Ω} (a : F A) : F X := by
  induction h with
  | top => exact F.top
  | copy g => exact F.perm_mem g a
  | tens _ _ _ x y => exact F.tens x y

theorem IsPower.image (h : IsPower A X) (σ : SitedFieldEmbedding Ω Ω') : IsPower (σ A) (σ X) := by
  induction h with
  | top => rw [Lax.map_top]; exact .top
  | copy g => rw [σ.map_perm]; exact .copy g
  | tens _ _ i x y => simpa [Lin.Sub.tens] using x.tens y (i.imp fun _ o => ⟨σ.on o.1, σ.on o.2⟩)

end LanglandsGroupTheory
