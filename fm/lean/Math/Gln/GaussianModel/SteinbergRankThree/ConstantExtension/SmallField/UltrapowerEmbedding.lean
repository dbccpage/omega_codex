import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Defs
import Gln.GaussianModel.MaassForms.RichFields.CompositumEmbedding
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants

namespace SteinbergRankThree.Constants.Small
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Topology

variable {L k k' K K' Ω : Lin} [World L] [Tensor k] [Complete k] [Tensor k'] [Complete k'] [Tensor K] [Tensor K'] [Tensor Ω]
  {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {𝔽 : SmallField N} {ι I : Type} [Finite ι] {𝒰 : Ultrafilter I} {A : L.Sub ι}

namespace Enlargement
variable (𝓔 : Enlargement 𝔽 k K)

noncomputable def baseFieldEmbedding : SitedFieldEmbedding 𝔽.field.lin K := 𝓔.old.toSitedFieldEmbedding

@[simp] theorem baseFieldEmbedding_apply (X : 𝔽.field.lin.Sub ι) : 𝓔.baseFieldEmbedding X = 𝓔.old (𝔽.field.incl X) := rfl

theorem act_baseFieldEmbedding (z) (X : 𝔽.field.lin.Sub ι) : 𝓔.act z (𝓔.baseFieldEmbedding X) = 𝓔.baseFieldEmbedding (𝔽.action z X) := by simp [𝓔.act_original]

structure IsValues (ξ : PartialFieldEmb 𝔽.field k) (z : I → Z) (e : SitedFieldEmbedding K (FieldUltrapower 𝒰 k)) : Prop where
  point : 𝓔.Over ξ
  far : Tendsto z 𝒰 (cocompact Z)
  const {ι : Type} [Finite ι] (X : k.Sub ι) : e (𝓔.const X) = udiag 𝒰 k X
  old {ι : Type} [Finite ι] {A : L.Sub ι} : 𝔽.field A → e (𝓔.old A) = ulim 𝒰 fun n => ξ (N.act (z n) A)

theorem eq_of_generators (σ τ : SitedFieldEmbedding K Ω) (const : ∀ {ι : Type} [Finite ι] (X : k.Sub ι), σ (𝓔.const X) = τ (𝓔.const X))
    (old : ∀ {ι : Type} [Finite ι] {A : L.Sub ι}, 𝔽.field A → σ (𝓔.old A) = τ (𝓔.old A)) (X : K.Sub ι) : σ X = τ X :=
  𝓔.generate.ge.trans (sup_le (c := .equalizer σ τ) (𝓔.const.range_le.2 fun _ _ => const) (𝓔.old.range_le.2 fun _ _ _ => old)) trivial

end Enlargement

namespace IsFlat
variable [Complete K] [Complete K'] [Complete Ω] (flat : IsFlat 𝔽) (𝓔 : Enlargement 𝔽 k K)
include flat

include 𝓔 in
theorem isRich_of_base [IsRich k] : IsRich K := ⟨𝓔.const.rich_range.packings.mono le_top, (flat.swaps 𝓔).mono le_top le_rfl⟩

omit flat in
private theorem exists_embedding_const_and_field (j : SitedFieldEmbedding k Ω) (ξ : PartialFieldEmb 𝔽.field Ω)
    (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : L.Sub ι⦄, 𝔽.field A → ∀ X, rk (ξ A ⊓ j X) = rk (𝓔.old A ⊓ 𝓔.const X)) :
    ∃ i : SitedFieldEmbedding K Ω, (∀ {ι : Type} [Finite ι] (X : k.Sub ι), i (𝓔.const X) = j X) ∧
      ∀ {ι : Type} [Finite ι] {A : L.Sub ι}, 𝔽.field A → i (𝓔.old A) = ξ A := by
  obtain ⟨τ, const, old⟩ := (𝓔.const.transfer j).exists_sup (ξ.comp 𝓔.old.symm fun _ _ _ => 𝓔.old.symm_mem) <| by
    intro ι _ A X a x
    obtain ⟨A, m, rfl⟩ := 𝓔.old.range_apply.1 a; obtain ⟨X, rfl⟩ := 𝓔.const.range_apply.1 x
    simpa [m] using h m X
  exact ⟨τ.after (.id K) fun _ _ _ => 𝓔.generate.ge trivial, fun X => (const (𝓔.const.range_self X)).trans (by simp),
    fun a => (old (𝓔.old.range_self a)).trans (by simp [a])⟩

theorem exists_of_conjugate (j : SitedFieldEmbedding k Ω) (ξ : PartialFieldEmb 𝔽.field Ω) (ρ : Z → SitedFieldEmbedding Ω Ω)
    (base : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, 𝔽.field X → Neutral X → ξ X = j (𝓔.base X))
    (const : ∀ {ι : Type} [Finite ι] (z) (X : k.Sub ι), ρ z (j X) = j X)
    (old : ∀ {ι : Type} [Finite ι] (z) {A : L.Sub ι}, 𝔽.field A → ρ z (ξ A) = ξ (N.act z A)) :
    ∃ i : SitedFieldEmbedding K Ω, (∀ {ι : Type} [Finite ι] (X : k.Sub ι), i (𝓔.const X) = j X) ∧
      ∀ {ι : Type} [Finite ι] {A : L.Sub ι}, 𝔽.field A → i (𝓔.old A) = ξ A :=
  exists_embedding_const_and_field 𝓔 j ξ fun _ _ A a X => tendsto_nhds_unique
    (tendsto_const_nhds.congr fun z => by rw [← (ρ z).rk_eq (ξ A ⊓ _), Hom.map_inf, const, old z a]) (flat.tendsto 𝓔 j ξ base a X)

theorem exists_grow (𝓔' : Enlargement 𝔽 k' K') (j : SitedFieldEmbedding k k')
    (base : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, 𝔽.field X → Neutral X → j (𝓔.base X) = 𝓔'.base X) :
    ∃ i : SitedFieldEmbedding K K', (∀ {ι : Type} [Finite ι] (X : k.Sub ι), i (𝓔.const X) = 𝓔'.const (j X)) ∧
      ∀ {ι : Type} [Finite ι] {A : L.Sub ι}, 𝔽.field A → i (𝓔.old A) = 𝓔'.old A :=
  flat.exists_of_conjugate 𝓔 (𝓔'.const.comp j) 𝓔'.old 𝓔'.act (fun _ _ _ x n => by simp [base x n, 𝓔'.eq_const_base x n]) (by simp) 𝓔'.act_original

variable {𝓔} {ξ : PartialFieldEmb 𝔽.field k} {z : I → Z} {e : SitedFieldEmbedding K (FieldUltrapower 𝒰 k)}

theorem exists_values (h : 𝓔.Over ξ) (far : Tendsto z 𝒰 (cocompact Z)) : ∃ e : SitedFieldEmbedding K (FieldUltrapower 𝒰 k), 𝓔.IsValues ξ z e := by
  let η (n) : PartialFieldEmb 𝔽.field k := ξ.comp ((N.act (z n)).restrict 𝔽.le) fun _ _ _ => 𝔽.act_mem _
  refine (exists_embedding_const_and_field 𝓔 (udiag 𝒰 k) (.ulim 𝒰 η) fun _ _ A a X => ?_).imp fun _ e => ⟨h, far, e.1, e.2⟩
  have := PartialFieldEmb.hasLim η a
  rw [PartialFieldEmb.ultralimit_apply, ← ulim_const_eq_ultrapowerDiagonal, ← ultralimit_inf]
  exact rk_ultralimit_eq ((flat.tendsto 𝓔 (.id k) ξ h a X).comp far)

theorem limits_comm [IsRich k] (h : 𝓔.IsValues ξ z e) {J : Type} (𝒱 : Ultrafilter J) (Y : K.Sub ι) (X : (FieldUltrapower 𝒱 k).Sub ι) :
    rk ((udiag 𝒱 k).upow 𝒰 (e Y) ⊓ udiag 𝒰 _ X) = rk (udiag 𝒱 _ (e Y) ⊓ (udiag 𝒰 k).upow 𝒱 X) := by
  obtain ⟨K', _, _, 𝓔', point⟩ := flat.exists_enlargement ((udiag 𝒱 k).compPartialFieldEmb ξ)
  have base ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ (x : 𝔽.field X) (n : Neutral X) : udiag 𝒱 k (𝓔.base X) = 𝓔'.base X := h.point x n ▸ point x n
  obtain ⟨i, const, old⟩ := flat.exists_grow 𝓔 𝓔' _ base
  obtain ⟨e', h'⟩ := flat.exists_values point h.far
  obtain ⟨f, const', old'⟩ := flat.exists_of_conjugate 𝓔' (𝓔.const.upow 𝒱) ((udiag 𝒱 K).compPartialFieldEmb 𝓔.old) (fun z => (𝓔.act z).upow 𝒱)
    (fun _ _ _ x n => by simp [← base x n, 𝓔.eq_const_base x n]) (fun z X => by obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X; simp)
    fun z _ a => by simp [𝓔.act_original z a]
  have left := 𝓔.eq_of_generators (((udiag 𝒱 k).upow 𝒰).comp e) (e'.comp i) (by simp [const, h.const, h'.const]) (fun {_ _ A} a => by
    have : HasLim fun n => ξ (N.act (z n) A) := PartialFieldEmb.hasLim (fun n => ξ.comp ((N.act (z n)).restrict 𝔽.le) fun _ _ _ => 𝔽.act_mem _) a
    simp [old a, h.old a, h'.old a]) Y
  have right := 𝓔.eq_of_generators (f.comp i) (udiag 𝒱 K) (by simp [const, const']) (fun a => by simp [old a, old' a]) Y
  simp only [SitedFieldEmbedding.comp_apply] at left right
  rw [left, ← h'.const, ← Hom.map_inf, Emb.rk_eq, ← ((e.upow 𝒱).comp f).rk_eq]
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  simp [right, const', h.const]

end IsFlat
end SteinbergRankThree.Constants.Small
