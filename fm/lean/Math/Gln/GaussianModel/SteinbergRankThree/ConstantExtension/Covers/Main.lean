import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Statement
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Covers.GroupSurjective

noncomputable section
namespace SteinbergRankThree.Constants
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter

variable {L K M : Lin} [Tensor K] [Complete K] [IsRich K] [Tensor M] [Complete M] {m : SitedFieldEmbedding K M} {ι : Type} [Finite ι]

theorem exists_emb_closure [World L] [HasCopies L] {Θ : Integers.Theta L} {Z : Flow} (N : Cover Θ Z) (closure : IsClosure m.range ⊤) {i : SitedFieldEmbedding K L}
    (le : ⊤ ≤ N.field.preimage i) : ∃ τ : SitedFieldEmbedding M L, τ.comp m = i ∧ ∀ (ι : Type) [Finite ι] (X : M.Sub ι), ∀ᶠ N in Legs.covers Θ, N.2.field (τ X) := by
  obtain ⟨Ω, cl⟩ := Legs.exists_isClosure Θ
  obtain ⟨τ, mem, eq⟩ := (cl.of_le (Integers.rich Θ.constants_le) N.le (cl.le N.galExt.isGaloisExt)).embeds closure.1 m.rich_range (m.transfer i) <|
    (PartialFieldEmb.range_le _).2 fun _ _ _ y => by
      obtain ⟨X, rfl⟩ := m.range_apply.1 y
      simpa using le (X := X) trivial
  exact ⟨τ.total, SitedFieldEmbedding.ext fun _ _ X => by simpa using eq (m.range_self X), fun _ _ X => Legs.eventually_mem_covers cl (mem (X := X) trivial).2⟩

theorem closure_stable [Tensor L] (closure : IsClosure m.range ⊤) (τ : SitedFieldEmbedding M L) {F : SubField L} (σ : PartialFieldEmb F L) (α : SitedFieldEmbedding K K)
    (le : m.range ≤ F.preimage τ) (h : ∀ (ι : Type) [Finite ι] (X : K.Sub ι), σ (τ (m X)) = τ (m (α X))) {X : M.Sub ι} (x : F (τ X)) :
    ∃ Y, σ (τ X) = τ Y := by
  obtain ⟨β, lift⟩ := closure.exists_extension m.rich_range α
  obtain ⟨Ω, _, _, e, σ', eq⟩ := (closure.1.of_le m.rich_range le le_top).extend (closure.1.rich_of_intermediate m.rich_range le le_top)
    (σ.comp (τ.toPartialFieldEmb (F.preimage τ)) fun _ _ _ x => x)
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := closure.1
  obtain ⟨g, conj⟩ := E.conjugate ((e.comp (τ.comp β)).toPartialFieldEmb ⊤) σ' fun _ _ _ y => by
    obtain ⟨X, rfl⟩ := m.range_apply.1 y
    exact (eq (le y)).trans (e.eq_iff.2 ((h _ X).trans (τ.eq_iff.2 (lift X).symm)))
  exact ⟨β (E g X), e.eq_iff.1 ((eq x).symm.trans (conj trivial))⟩

instance : HasLifts where
  out {L L' k K M} _ _ _ _ _ _ _ _ _ _ _ {Θ Θ' Z N} 𝓔 {i m s} const theta closure count := by
    have := 𝓔.isRich_holds
    have neutral {ι : Type} [Finite ι] (X : k.Sub ι) : Neutral (i (𝓔.const X)) := const (𝓔.const.range_self X)
    have keeps : KeepsTheta (push 𝓔.old i) Θ' := ⟨theta, fun x => by rw [push_apply, 𝓔.eq_const_base x]; exact neutral _⟩
    have inside {Z'} (N' : Cover Θ' Z') (le : (push 𝓔.old i).range ≤ N'.field) : ⊤ ≤ N'.field.preimage i :=
      𝓔.generate ▸ sup_le (fun _ _ _ x => N'.act.constants_le (const x)) (𝓔.old.range_le.2 fun _ _ _ x => le (PartialFieldEmb.range_self _ x))
    obtain ⟨N₁, le₁⟩ := keeps.eventually_le.exists
    obtain ⟨τ, rfl, large⟩ := exists_emb_closure N₁.2 closure (inside _ le₁)
    obtain ⟨⟨Z', N'⟩, le, mem⟩ := (keeps.eventually_le.and ((eventually_countable_ball count).2 fun X _ => large _ X)).exists
    obtain ⟨f, e⟩ := keeps.exists_extends (N' := N') le
    have base ⦃ι : Type⦄ [Finite ι] (X : K.Sub ι) : N'.field.preimage τ (m X) := inside N' le (X := X) trivial
    have act z (ι : Type) [Finite ι] (X : K.Sub ι) : N'.act z (τ (m X)) = τ (m (𝓔.act (f z) X)) := by
      refine (𝓔.generate.ge.trans (sup_le (c := .equalizer ((N'.act z).after (τ.comp m) base) ((τ.comp m).comp (𝓔.act (f z))))
        (𝓔.const.range_le.2 fun _ _ X => ?_) (𝓔.old.range_le.2 fun _ _ X x => ?_))) (X := X) trivial
      · exact (N'.act.const z (neutral X)).trans (by simp)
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

end SteinbergRankThree.Constants
