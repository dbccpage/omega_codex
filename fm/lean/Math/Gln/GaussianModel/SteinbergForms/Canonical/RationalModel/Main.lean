import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.ModelsFromPurity
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalFunctions.Main

noncomputable section

namespace SteinbergForms.Sections.Mapping

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filling Canonical Canonical.Model Canonical.Model.Const

variable [SteinbergRankThree.Datum] {k K Ω : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor K] [ValuedField K] [HasRationals K] {n q : ℕ} [n.AtLeastTwo] [NeZero q] {G : DimGroup}
  [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] {V : Variety Ω G P} {F : V.Ground} {Y : Fibre n K} {Z : Y.Pt → Bool} {μ : Sections.Mapping G Y}
  {W : ValuedPow (Filter.hyperfilter ℕ) 1 K} {S : Set Site} {A : Acting S q Y Z} {c : SitedFieldEmbedding k K} {D : SubField K}

theorem Over.hasModels (o : μ.Over F) (v : SteinbergRankThree.Limit.Scaled W) (has : Y.HasScheme Z q) (plain : A.IsPlain) (good : Canonical.Model.Good c D) (points : HasPoints D)
    (const : μ.var.const ≤ D) (all : μ.var.frames = μ.V.frames) {x} (dense : ∃ᶠ y in μ.V.generic, ∃ g : G, g • x = y) (flags : μ.T.Flags) (dim : G.m + 1 = n)
    (wide : ∀ j, ¬μ.φ.Collapses j) (atom : ∀ Φ : Cover.Framed Y μ.V μ.φ.pt, ∀ m > 0, ∃ g > 0, Φ.kernels.Atom g m)
    (sep : ∀ p, ∃ B, (Canonical.Labels.exprs μ.V μ.φ.pt).Separates Y.gauss.mean B ∧ ∀ᶠ y in Y.gauss.mean.ae, Z y = p ↔ y ∈ B) : o.HasModels D.incl W A := by
  obtain ⟨_, forms⟩ := μ.var.exists_isForms Nat.hyperfilter_le_atTop
  obtain ⟨ρ, Φ, onto, -, inv⟩ := μ.φ.exists_framed μ.ergodic flags dim all dense wide forms
  obtain ⟨_, lim⟩ := good.exists_limit W (by simpa using v.scalar)
  obtain ⟨τ, s, pos, eq⟩ := Φ.diagonal
  let σ : PairedFactors.Scales := ⟨fun k => (s (τ⁻¹ k))⁻¹, τ⁻¹, fun _ => inv_pos.2 (pos _)⟩
  have e (w : Width) (p : w.Pos) : (σ.div w : Filling.Divisor n).Ample ∧ Φ.width (Divisor.deg (σ.div w : Filling.Divisor n)) = w :=
    ⟨fun k => by simpa only [PairedFactors.Scales.div, Divisor.deg_std] using mul_pos (σ.pos k) (p _), funext fun k => by simp [eq, PairedFactors.Scales.div, σ, (pos k).ne']⟩
  have h := μ.contains good points const
  have flat := μ.φ.flat forms all dense h Φ (atom Φ)
  intro _ _ _ _ _
  refine o.hasModels_of_plain v has plain lim (fun p θ t ε z => ?_) h Φ dim e
    (Const.plain (𝒮 := _) (L := Ultra.ultra Y v) (c := h) (Φ := Φ) (dim := dim) (scale := e) (all := all) (flat := flat) (flags := flags) (onto := onto) (inv := inv))
    (Const.unit (𝒮 := _) (σ := σ) (L := _) (c := h) (flat := flat) (flags := flags) (onto := onto))
  obtain ⟨B, sep, same⟩ := sep p
  exact (sep θ t ε z).imp fun I i => ⟨i.1, i.2.1, (Y.gauss.mean.congr_ae (same.mono fun y e => by by_cases m : y ∈ B <;> simp [e, m])).trans_le i.2.2⟩

end SteinbergForms.Sections.Mapping
