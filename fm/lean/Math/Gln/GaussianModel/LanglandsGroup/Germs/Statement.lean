import Gln.GaussianModel.LanglandsGroup.Defs
import Gln.GaussianModel.LanglandsGroup.HardSubspaces.Defs
import Gln.GaussianModel.MaassForms.RichFields.Subfield

namespace LanglandsGroupTheory.Statement
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology

def AreGerms {K Ω : Lin} [Sited K] [Sited Ω] (k : SubField K) (ϑ : ℝ → K.Sub Unit) (j : PartialFieldEmb k Ω) (germ : ℝ → Ω.Sub Unit) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] (e : Expr k.toClass (fun _ : Equiv.Perm Site × ℝ => Unit) ι),
    Tendsto (fun x => rk (e.eval (.id _) fun p => perm p.1 (ϑ (x + p.2)))) atTop (𝓝 (rk (e.eval j.toPHom fun p => perm p.1 (germ p.2))))

def FieldOfGerms : Prop := ∀ (L : Lin) [World L] [Integers.Large L] (Θ : Integers.Theta L) (Z : Flow) (N : Cover Θ Z), IsAbsolute N →
  Hard (constants L) → ∃ (k₀ : SubField L) (ϑ : ℝ → L.Sub Unit) (C : NNReal),
    k₀ ≤ constants L ∧ (∃ s : Set (Σ n, L.Sub (Fin n)), s.Countable ∧ k₀ = ⨆ X ∈ s, .single X.2) ∧ (∀ x, k₀ (ϑ x)) ∧ LipschitzWith C ϑ ∧
    (∃ germ, AreGerms (constants L) ϑ (.refl _) germ ∧ fieldOf germ = Θ.field ∧ ∀ z t, N.act z (germ t) = germ (t + Z.pos z)) ∧
    ∀ (k : Lin) [Tensor k] [Complete k] (e : PartialFieldEmb k₀ k), (⊤ : SubField k).Rich → IsClosure (⊤ : SubField k) ⊤ →
      ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (j : SitedFieldEmbedding k Ω) (germ : ℝ → Ω.Sub Unit), AreGerms ⊤ (fun x => e (ϑ x)) (j.toPartialFieldEmb ⊤) germ ∧
        IsClosure (j.range.adjoin germ) ⊤ ∧ Nonempty (GalExt (j.range.adjoin germ) ⊤ Z.ker)

end LanglandsGroupTheory.Statement
