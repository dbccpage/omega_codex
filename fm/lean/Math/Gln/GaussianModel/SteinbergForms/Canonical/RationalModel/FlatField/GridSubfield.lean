import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.FlatField.Main
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.FlatFields.Main
import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.KunnethForFibres

noncomputable section

namespace SteinbergForms.Canonical.Model

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Absolute Lifting.Field
open Absolute.Flat (slowField)

variable {k K Ω : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor K] [ValuedField K] [Tensor Ω] [ValuedField Ω]

def HasPoints (D : SubField K) : Prop := ∀ {G : DimGroup} {P : Type} [MulAction G P] {S : Variety K G P} (F : S.Ground), F.const ≤ D → ∀ T ∈ F.frames, ∀ x ψ, D (T.K x ψ)

theorem good_slow {c : SitedFieldEmbedding k K} (u : IsTrivialValuationOn c) : Good c (slowField c.range ⊓ old c.range) :=
  ⟨u, u.imitable.mono inf_le_left fun _ _ X => ⟨u.imitable.mem X, le_baseConstantPart ⟨X, trivial, rfl⟩⟩, inf_le_right, fun t => Prevaluation.scalarRel_unit (K := K) t ▸
    ⟨by simpa using (Flat.nonempty_halves c.rich_range).some.mem_slowField (s := scalarMap t) (by simp), isOriginal_scalarRel_of_rich c.rich_range t⟩⟩

theorem exists_flat {c : SitedFieldEmbedding k K} (u : IsTrivialValuationOn c) {e : ℕ → SitedFieldEmbedding K Ω} (v : ∀ r, IsScalingEmbedding (e r) 1) (same : ∀ r, (e r).comp c = (e 0).comp c) {E : SubField K}
    (o : E ≤ old c.range) (slow : ∀ r, E ≤ (slowField ((e 0).comp c).range).preimage (e r)) :
    ∃ D D', Good c D ∧ Good ((e 0).comp c) D' ∧ E ≤ D ∧ HasPoints D ∧ ∀ r, D ≤ D'.preimage (e r) := by
  obtain ⟨D, le, max⟩ := (good_slow (c := (e 0).comp c) fun _ p _ _ _ _ f X => ((v 0).test_eq f _ p).trans (by simpa using u p f X)).exists_maximal
  have keep r : old c.range ≤ (old ((e 0).comp c).range).preimage (e r) := fun _ _ _ x =>
    auxiliaryOperator_mono (by rw [← same r]; rintro _ _ _ ⟨_, ⟨X, -, rfl⟩, rfl⟩; exact ⟨X, trivial, rfl⟩) ((c.rich_range.exchangeable_image_iff (e r)).2 x)
  have l r : (⨅ r, D.preimage (e r)) ⊓ old c.range ≤ D.preimage (e r) := inf_le_of_left_le (iInf_le _ r)
  refine ⟨(⨅ r, D.preimage (e r)) ⊓ old c.range, D, ⟨u, max.1.imitable.comap (e 0) one_pos (fun _ p _ _ _ _ f A => by simpa using (v 0).test_eq f A p) (fun _ _ X => ⟨⟨?_, le_baseConstantPart ⟨X, trivial, rfl⟩⟩, rfl⟩) (l 0),
    inf_le_right, fun t => ?_⟩, max.1, le_inf (le_iInf fun r _ _ _ x => le ⟨slow r x, keep r (o x)⟩) o, fun F m T t x ψ => ⟨?_, ?_⟩, l⟩
  · exact SubField.iInf_apply.2 fun r => (same r ▸ max.1.imitable).mem X
  · have x := isOriginal_scalarRel_of_rich (ι := Unit) c.rich_range t
    refine Prevaluation.scalarRel_unit (K := K) t ▸ ⟨SubField.iInf_apply.2 fun r => le ⟨?_, keep r x⟩, x⟩
    rw [← graph_scalarMap, Hom.map_graph]
    exact (Flat.nonempty_halves (SitedFieldEmbedding.rich_range _)).some.mem_slowField (by rw [← Hom.map_graph]; exact (e r).on (by simp))
  · exact SubField.iInf_apply.2 fun r => kernel_mem F max (e r) (m.trans (l r)) t x ψ
  · exact auxiliary_comparison (m.trans inf_le_right) ((Generation.stable_mem le_baseConstantPart x).kernel (F := F) ⟨le_rfl, le_rfl⟩ Filter.univ_mem 0 (fun _ m _ f _ _ => isOriginal_frame_kernel F m f x) t ψ)

omit [IsRich k] in
theorem exists_incl (σ : SitedFieldEmbedding k K) {D : SubField K} (l : σ.range ≤ D) : ∃ i, D.incl.comp i = σ := ⟨σ.codRestrict D fun _ _ X => l ⟨X, trivial, rfl⟩, SitedFieldEmbedding.ext (by simp)⟩

open Descent in
theorem exists_copies [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E : Lin} [Tensor E] [Complete E] [IsRich E] {𝔰 : Scope C E}
    {𝓜 : SteinbergForms.Model 𝔰} {f : 𝔾c → ℝ} (B : Descent.Basis 𝓜 f) {σ : SitedFieldEmbedding B.K K} {c : SitedFieldEmbedding B.k K} (u : IsTrivialValuationOn c) {e : ℕ → SitedFieldEmbedding K Ω} (v : ∀ r, IsScalingEmbedding (e r) 1)
    (same : ∀ r, (e r).comp c = (e 0).comp c) (o : σ.range ≤ old c.range) (slow : ∀ r, σ.range ≤ (slowField ((e 0).comp c).range).preimage (e r))
    (row : Lifting.Field.IsRow B ((e 0).comp c) fun r => (e r).comp σ) :
    ∃ (D : SubField K) (i : SitedFieldEmbedding B.K D.lin), Good c D ∧ HasPoints D ∧ D.incl.comp i = σ ∧ Nonempty (Lifting.Field.Copies B i D.incl) := by
  obtain ⟨D, D', g, g', le, points, into⟩ := exists_flat u v same o slow
  obtain ⟨i, eq⟩ := exists_incl σ le
  choose emb comm using fun r => exists_incl (D := D') ((e r).comp D.incl) (by rintro _ _ _ ⟨X, -, rfl⟩; exact into r (D.incl_mem X))
  obtain ⟨j, tame, const⟩ : ∃ j, Tame j D'.incl ∧ D'.incl.comp j = (e 0).comp c := ⟨_, g'.tame, g'.incl_comp⟩
  have k r {ι : Type} [Finite ι] (X : D.lin.Sub ι) : D'.incl (emb r X) = e r (D.incl X) := congr($(comm r) X)
  have copy r : D'.incl.comp ((emb r).comp i) = (e r).comp σ := eq ▸ SitedFieldEmbedding.ext fun _ _ X => k r (i X)
  exact ⟨D, i, g, points, eq, ⟨D'.lin, Ω, D'.incl, j, emb, ⟨_, g.tame⟩, tame, fun r _ _ _ _ m X _ p => by rw [k, (v r).test_eq m _ p, mul_one],
    (isRow_comp D'.incl).1 (by simpa only [const, copy] using row)⟩⟩

theorem IsLimit.isLimit {C : SubField K} {V D} (h : Model.IsLimit C V D) {ι : Type} [Finite ι] {A : V.K.Sub ι} (a : D A) : Lifting.Field.IsLimit C.incl V A :=
  (h.iff.1 a).elim fun X m => ⟨(C.toLin <| X ·), by simpa [m.1] using m.2⟩

end SteinbergForms.Canonical.Model
