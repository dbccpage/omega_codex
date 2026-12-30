import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.FunctionFieldEmbedding
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.ValuedFields.IntegralOperators
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField
open SteinbergRankThree (Bop)
open GaussianFoundations.Nullstellensatz.Constants (le_baseConstantPart auxiliary_comparison)

variable {k K : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor K] [ValuedField K] {j : SitedFieldEmbedding k K} {C : SubField K}

private theorem range_comp {A B : Lin} [Tensor A] [Complete A] [Tensor B] [Complete B] (σ : SitedFieldEmbedding B K) (c : SitedFieldEmbedding A B) : (σ.comp c).range = c.range.image σ := by
  ext; simp

private theorem exists_proj {F : Lin} [Tensor F] [Complete F] {σ : SitedFieldEmbedding F K} {τ : SitedFieldEmbedding k F} (h : IsTrivialValuationOn (σ.comp τ)) (o : ⊤ ≤ old τ.range) (X : F.Sub Unit) :
    ∃ p : F.Map Unit Unit, (σ.onMap p).act (ball 0) ≤ ball 0 ∧ (1 - p).ker = X := by
  obtain ⟨x, e⟩ : ∃ x : Galois.Point F K.Res, ∀ {ι : Type} [Finite ι] (X : F.Sub ι), x X = red (σ X) := ⟨red.comp σ.toPoint, fun _ => rfl⟩
  obtain ⟨i, res⟩ := Sheets.Valuations.exists_residue h
  have const : Maass.Reduction.Valuation.HasConstants x τ.range := ⟨τ.rich_range, fun _ => o trivial, fun ι _ Y Z a b => by
    obtain ⟨⟨Y, rfl⟩, Z, rfl⟩ := And.intro (τ.range_apply.1 a) (τ.range_apply.1 b)
    simp only [SitedFieldEmbedding.comp_apply] at res
    rw [e, e, res, res, ← Hom.map_sup τ.toHom, ← Hom.map_sup i.toHom, τ.rk_eq, i.rk_eq]⟩
  obtain ⟨p, int, fix, mem⟩ := (Absolute.Valued.hasBases const).exists_proj X
  refine ⟨p, pol_le_iff.1 ?_, by ext x; simpa [sub_eq_zero] using ⟨fun h => h ▸ mem x, fun h => (fix x h).symm⟩⟩
  unfold Reduction.ValuationRanks.Valuations.pol Reduction.ValuationRanks.Valuations.poles at int ⊢
  rwa [← Hom.map_graph σ.toHom, ← e]

theorem IsTrivialValuationOn.exists_kernel (h : IsTrivialValuationOn j) (le : j.range ≤ C) {X : K.Sub Unit} (m : C X) (o : old j.range X) : ∃ a ∈ Absolute.integers C, (Bop.val a).ker = X := by
  obtain ⟨F, _, _, σ, r⟩ : ∃ (F : Lin) (_ : Tensor F) (_ : Complete F) (σ : SitedFieldEmbedding F K), σ.range = C ⊓ old j.range :=
    ⟨_, inferInstance, inferInstance, (C ⊓ old j.range).incl, SubField.range_incl _⟩
  have iff {ι : Type} [Finite ι] (X : K.Sub ι) : σ.range X ↔ C X ∧ old j.range X := by rw [r]; rfl
  obtain ⟨X, rfl⟩ := σ.range_apply.1 ((iff X).2 ⟨m, o⟩)
  obtain ⟨τ, e⟩ := σ.exists_lift j fun _ _ Y => (iff (j Y)).2 ⟨le (j.range_self Y), le_baseConstantPart (k := j.range) (j.range_self Y)⟩
  replace e : σ.comp τ = j := SitedFieldEmbedding.ext fun _ _ => e
  obtain ⟨p, int, rfl⟩ := exists_proj (σ := σ) (τ := τ) (by rwa [e]) (fun _ _ Y _ => by
    rw [← τ.rich_range.exchangeable_image_iff σ, ← range_comp, e]; exact ((iff _).1 (σ.range_self Y)).2) X
  obtain ⟨a, e⟩ : ∃ a : Bop K, a.val = σ.onMap p := ⟨.mk _ ⟨0, int⟩, rfl⟩
  have : a ∈ Absolute.integers C := ⟨by rw [e]; exact int, by rw [e, ← Hom.map_graph]; exact ((iff _).1 (σ.range_self p.graph)).1⟩
  exact ⟨1 - a, sub_mem (one_mem _) this, by simp [e]⟩

theorem IsTrivialValuationOn.isRational [SteinbergRankThree.Datum] (h : IsTrivialValuationOn j) (le : j.range ≤ C) {Ω : Lin} [Tensor Ω] [Complete Ω] {ψ : SitedFieldEmbedding Ω K} (m : ψ.range ≤ C) (o : ψ.range ≤ old j.range) :
    Cover.Points.IsRational C ψ := fun X => h.exists_kernel le (m (ψ.range_self X)) (o (ψ.range_self X))

theorem Local.isRational [Datum] [SteinbergRankThree.Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [Legs.Claims O.W] {T : TrueCover O} [T.Large] {E E' Ek Fn : Lin} [Tensor E] [Complete E]
    [IsRich E] [Tensor E'] [Complete E'] [Tensor Ek] [Complete Ek] [Tensor Fn] [Complete Fn] {𝔰 : Scope T E} (𝓔 : SteinbergRankThree.Constants.Enlargement T.N k Ek) {i : SitedFieldEmbedding E E'} {a : SitedFieldEmbedding E' Fn}
    {β u} (free : IsFree i 𝔰.const a β) (gen : a.range ⊔ β.range = ⊤) {b : SitedFieldEmbedding Ek K} (h : IsTrivialValuationOn (b.comp 𝓔.const)) (le : (b.comp 𝓔.const).range ≤ C) {ψ : SitedFieldEmbedding Fn K}
    (e : ψ.comp a = b.comp u) (m : ψ.range ≤ C) : Cover.Points.IsRational C ψ := by
  have map {A B : Lin} [Tensor A] [Complete A] [IsRich A] [Tensor B] [Complete B] {c : SitedFieldEmbedding A B} (o : ⊤ ≤ old c.range) (σ : SitedFieldEmbedding B K) {ι : Type} [Finite ι] (X : B.Sub ι) :
      old (σ.comp c).range (σ X) := range_comp σ c ▸ (c.rich_range.exchangeable_image_iff σ).2 (o trivial)
  have const {ι : Type} [Finite ι] (X : E'.Sub ι) : old (b.comp 𝓔.const).range (ψ (a X)) := by
    rw [show ψ (a X) = _ from congr($e X)]; exact map (Sheets.Sheet.Below.top_le_from_base_const_range 𝓔) b _
  have : ⊤ ≤ (old (b.comp 𝓔.const).range).preimage ψ := gen.ge.trans (sup_le (a.range_le.2 fun _ _ => const) (β.range_le.2 fun _ _ X =>
    auxiliary_comparison ((SitedFieldEmbedding.range_le _).2 fun _ _ Y => by rw [SitedFieldEmbedding.comp_apply, SitedFieldEmbedding.comp_apply, free.agree]; exact const _) (map (𝔰.const.rich_range.swaps_iff_le_exchangeable.1 𝔰.swaps) (ψ.comp β) X)))
  exact h.isRational le m (ψ.range_le.2 fun _ _ X => this (X := X) trivial)

end SteinbergForms
