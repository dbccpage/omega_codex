import Gln.GaussianModel.RationalPoints.Construction.BellInequality.Comparison.RoundedCentres
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Main

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Stages.Degeneration
open Lin.Sub Filter Topology Galois Poincare
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.Equipped k] {W₀ W : Stages c U I}
  {𝒰 : Ultrafilter I} {K₀ K : Lin} [Ranked K₀] [Module k K₀.M] [Linear k K₀] [Ranked K] [Module k K.M] [Linear k K]
  (D : Degeneration W₀ W) (Λ₀ : W₀.Limit 𝒰 k K₀) (Λ : W.Limit 𝒰 k K)

def IsGr (gr : Spec K₀ K) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : W₀.Family ι⦄ ⦃Y⦄, Λ₀.To X Y → Λ.To (D.gr X) (gr Y)

theorem exists_gr : ∃ gr : Spec K₀ K, gr.KeepsScalars k ∧ D.IsGr Λ₀ Λ gr := D.commonGrading₂.exists_gr Λ₀ Λ (.of_forall D.strict.spans)

variable {W' : Stages c U I} {K' : Lin} [Ranked K'] [Module k K'.M] [Linear k K'] (R : Refinement W W') (Λ' : W'.Limit 𝒰 k K')

theorem _root_.GaussianFoundations.Points.Construction.Flat.Stages.Refinement.exists_spec : ∃ gr : Spec K K', gr.KeepsScalars k ∧
    ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : W.Family ι⦄ ⦃Y⦄, Λ.To X Y → Λ'.To (R.gr X) (gr Y) :=
  (R.commonGrading₂.exists_gr Λ Λ' (.of_forall R.strict.spans)).imp fun _ h => ⟨h.1, fun _ _ _ _ t => R.commonGrading₂_gr t.has ▸ h.2 t⟩

variable {D Λ₀ Λ Λ'} [Unbounded (𝒰 : Filter I)]

theorem IsGr.exists_compares {gr B₀ B B' F₀ F F' γ g x v e l₀ l} (h : D.IsGr Λ₀ Λ gr) (flat₀ : W₀.IsFlat 𝒰 B₀) (flat : W.IsFlat 𝒰 B) (G₀ : Λ₀.Gives F₀)
    (G : Λ.Gives F) (c₀ : W₀.Centred 𝒰 γ (fun n j => (D.V n (D.over₀ n j)).form) x v e) (c₁ : W.Centred 𝒰 g (fun n j => (D.V n (D.over₁ n j)).form) x v e)
    (a₀ : Λ₀.Labels γ l₀) (a : Λ.Labels g l) (flat' : W'.IsFlat 𝒰 B') (G' : Λ'.Gives F') {gr₂ : Spec K K'}
    (h₂ : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : W.Family ι⦄ ⦃Y⦄, Λ.To X Y → Λ'.To (R.gr X) (gr₂ Y)) :
    ∃ (N : Submodule ℝ c.spectrum.N) (_ : IsProbeSpace N) (m : e ∈ N) (S₀ : F₀.AllSections x N) (S : F.AllSections x N) (S' : F'.AllSections x N) (μ : ℝ),
      ∀ A (p : 0 < A), (∃ gr', Compares (S₀.on A p).toValues (S.on A p).toValues A μ v m m l₀ l gr gr') ∧
        ∃ gr', (S.on A p).Refines (S'.on A p).toValues A gr₂ gr' := by
  obtain ⟨N, _, m, mem⟩ := Compare.exists_twists x e
  obtain ⟨τ⟩ := nonempty_polesAndGrids_of_countable (c := c) W.countable
  have secs {W₁ : Stages c U I} {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {Λ : W₁.Limit 𝒰 k K} {B F} (h : W₁.IsFlat 𝒰 B) (G : Λ.Gives F) (s : W₁.sites = W.sites) :
      ∃ f, W₁.Rounds 𝒰 f ∧ ∃ S : F.AllSections x N, ∀ A p, Nonempty ((τ.master (W₁.recentre f) s x).Realises (Λ.recentre f) (S.on A p).toValues A) :=
    h.exists_recentre.imp fun f r => ⟨r.1, (τ.master (W₁.recentre f) s x).exists_sections N r.2.1 r.2.2 (fun _ _ => rfl) (Curve.Equipped.swaps k) (G.recentre r.1)⟩
  obtain ⟨_, r₀, S₀, R₀⟩ := secs flat₀ G₀ D.sites
  obtain ⟨_, r, S, R₁⟩ := secs flat G rfl
  obtain ⟨_, r', S', R'⟩ := secs flat' G' R.sites
  obtain ⟨μ, moment⟩ := c₁.moment
  refine ⟨N, ‹_›, m, S₀, S, S', μ, fun A p => ⟨?_, ?_⟩⟩
  · exact (D.strict.compares mem r₀ r (R₀ A p).some (R₁ A p).some h G).imp fun _ h =>
      h m ⟨fun _ _ => by positivity, c₀.near⟩ ⟨fun _ _ => by positivity, c₁.near⟩ a₀ a moment
  · exact (R.strict.compares mem r r' (R₁ A p).some (R' A p).some (gr := gr₂) (fun _ _ _ _ t => R.commonGrading₂_gr t.has ▸ h₂ t) G').imp fun _ h =>
      Compare.refines fun v e => h e.2 (by simpa [Compare.Predicts] using Compare.Null.zero) (by simpa [Compare.Predicts, R.form] using Compare.Null.zero)
        Compare.labels_origin Compare.labels_origin (by simp)

end GaussianFoundations.Points.Construction.Flat.Stages.Degeneration
