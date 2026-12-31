import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Covers.GroupSurjective
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Covers.Main

namespace SteinbergRankThree.Constants.Small
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Maass Filter MeasureTheory
open GaussianFoundations.Ideles (Place)
open RankTwoForms (finitary)

variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow}

theorem eventually_lift (N : Cover Θ Z) (theta : ∀ t, finitary (Θ.A t)) : ∀ᶠ 𝔽 : SmallField N in atTop,
    ∀ ⦃L' k K M : Lin⦄ [World L'] [Integers.Large L'] [Tensor k] [Complete k] [IsRich k] [Tensor K] [Complete K] [Tensor M] [Complete M]
      ⦃Θ' : Integers.Theta L'⦄ (𝓔 : Enlargement 𝔽 k K) ⦃i : SitedFieldEmbedding K L'⦄ ⦃m : SitedFieldEmbedding K M⦄ ⦃s : Set (M.Sub Unit)⦄,
        (∀ (ι : Type) [Finite ι] (X : k.Sub ι), Neutral (i (𝓔.const X))) → (∀ t, Θ'.A t = i (𝓔.old (Θ.A t))) → IsClosure m.range ⊤ → s.Countable →
          ∃ (Z' : Flow) (N' : Cover Θ' Z') (𝓛 : Lift 𝓔.act m N'), 𝓛.emb.comp 𝓛.base = i ∧ ∀ X ∈ s, 𝓛.part X := by
  filter_upwards [eventually_isFlat N, eventually_isCover N theta] with 𝔽 flat cover L' k K M _ _ _ _ _ _ _ _ _ Θ' 𝓔 i m s neutral theta closure count
  have : IsRich K := ⟨𝓔.const.rich_range.packings.mono le_top, (flat.swaps 𝓔).mono le_top le_rfl⟩
  have keeps : KeepsTheta (push 𝓔.old i) Θ' := ⟨cover, flat, theta, fun x n => by rw [push_apply, 𝓔.eq_const_base x n]; exact neutral _ _⟩
  have inside {Z'} (N' : Cover Θ' Z') (le : (push 𝓔.old i).range ≤ N'.field) : ⊤ ≤ N'.field.preimage i :=
    𝓔.generate ▸ sup_le (𝓔.const.range_le.2 fun _ _ X => N'.act.constants_le (neutral _ X))
      (𝓔.old.range_le.2 fun _ _ _ x => le (PartialFieldEmb.range_self _ x))
  obtain ⟨N₁, le₁⟩ := keeps.eventually_le.exists
  obtain ⟨τ, rfl, large⟩ := exists_emb_closure N₁.2 closure (inside _ le₁)
  obtain ⟨⟨Z', N'⟩, le, mem⟩ := (keeps.eventually_le.and ((eventually_countable_ball count).2 fun X _ => large _ X)).exists
  obtain ⟨f, e⟩ := keeps.exists_extends (N' := N') le
  have base ⦃ι : Type⦄ [Finite ι] (X : K.Sub ι) : N'.field.preimage τ (m X) := inside N' le (X := X) trivial
  have act z (ι : Type) [Finite ι] (X : K.Sub ι) : N'.act z (τ (m X)) = τ (m (𝓔.act (f z) X)) := by
    refine (𝓔.generate.ge.trans (sup_le (c := .equalizer ((N'.act z).after (τ.comp m) base) ((τ.comp m).comp (𝓔.act (f z))))
      (𝓔.const.range_le.2 fun _ _ X => ?_) (𝓔.old.range_le.2 fun _ _ X x => ?_))) (X := X) trivial
    · exact (N'.act.const z (neutral _ X)).trans (by simp)
    · exact (e.act z x).trans (by simp [𝓔.act_original _ x])
  let P := N'.field.preimage τ
  let emb := (τ.comp P.incl).codRestrict N'.field fun _ _ => P.incl_mem
  have incl {ι : Type} [Finite ι] (X : P.lin.Sub ι) : N'.field.incl (emb X) = τ (P.incl X) := SitedFieldEmbedding.incl_codRestrict ..
  let ρ : PAction Z' N'.field := ⟨N'.act, N'.act.mem, N'.act.one_apply, N'.act.mul_apply, N'.act.continuous⟩
  have moved {ι : Type} [Finite ι] z (X : P.lin.Sub ι) : N'.field.incl (ρ.toAction z (emb X)) = N'.act z (τ (P.incl X)) := by
    rw [ρ.incl_toAction, incl]
  obtain ⟨β, eq⟩ := ρ.toAction.exists_induced emb fun z _ _ X => by
    obtain ⟨Y, y⟩ := closure_stable closure τ (N'.act z) _ (m.range_le.2 base) (act z) (P.incl_mem X)
    obtain ⟨Y, rfl⟩ := P.exists_incl (X := Y) (show N'.field (τ Y) from y ▸ N'.act.mem z (P.incl_mem X))
    exact emb.range_apply.2 ⟨Y, N'.field.incl.eq_iff.1 (by rw [moved, incl, y])⟩
  have act_emb {ι : Type} [Finite ι] z (X : P.lin.Sub ι) : N'.act z (τ (P.incl X)) = τ (P.incl (β z X)) := by rw [← moved, ← eq, incl]
  exact ⟨Z', N', {
    hom := f, onto := e.onto, pos := e.pos, part := P, base := m.codRestrict P base, incl_base := SitedFieldEmbedding.ext (by simp), act := β
    act_base := fun z X => P.incl.eq_iff.1 (τ.eq_iff.1 (by simp [← act_emb, act]))
    emb := τ.comp P.incl, mem := P.incl_mem, act_emb }, SitedFieldEmbedding.ext (by simp), mem⟩

end SteinbergRankThree.Constants.Small
