import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Defs
import Gln.GaussianModel.MaassForms.RichFields.CompositumEmbedding

namespace SteinbergRankThree.Constants.Small
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Lin.Sub Filter Topology

variable {L k Ω : Lin} [World L] [Tensor k] [Tensor Ω] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {𝔽 : SmallField N}
  {e : PartialFieldEmb (𝔽.field ⊓ constants L) k} {j : SitedFieldEmbedding k Ω} {ξ : PartialFieldEmb 𝔽.field Ω}

def translated (ξ : PartialFieldEmb 𝔽.field Ω) (z : Z) : PartialFieldEmb 𝔽.field Ω := ξ.comp ((N.act z).restrict 𝔽.le) fun _ _ _ x => 𝔽.act_mem z x

@[simp] theorem translated_apply {ι : Type} [Finite ι] (z) (X : L.Sub ι) : translated ξ z X = ξ (N.act z X) := rfl

def Stationary (j : SitedFieldEmbedding k Ω) (ξ : PartialFieldEmb 𝔽.field Ω) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : L.Sub ι⦄, 𝔽.field A → ∀ z X, rk (ξ (N.act z A) ⊓ j X) = rk (ξ A ⊓ j X)

variable [Complete k] [Complete Ω]

theorem Stationary.exists_action (h : Stationary j ξ) : ∃ ρ : PAction Z (j.range ⊔ ξ.range),
    (∀ z {ι : Type} [Finite ι] {X : Ω.Sub ι}, j.range X → ρ z X = X) ∧
      ∀ z {ι : Type} [Finite ι] {A : L.Sub ι}, 𝔽.field A → ρ z (ξ A) = ξ (N.act z A) := by
  have ex z := (PartialFieldEmb.refl j.range).exists_sup ((translated ξ z).comp ξ.symm fun _ _ _ => ξ.symm_mem) <| by
    intro ι _ A X a x
    obtain ⟨A, m, rfl⟩ := ξ.range_apply.1 a; obtain ⟨X, rfl⟩ := j.range_apply.1 x
    simpa [m] using h m z X
  choose τ const old using ex
  simp only [PartialFieldEmb.refl_apply] at const
  replace old z {ι : Type} [Finite ι] {A : L.Sub ι} (a : 𝔽.field A) : τ z (ξ A) = ξ (N.act z A) := (old z (ξ.range_self a)).trans (by simp [a])
  have mem z : j.range ⊔ ξ.range ≤ into (τ z) (j.range ⊔ ξ.range) :=
    sup_le (fun _ _ _ x => into_apply.2 ⟨SubField.sup_left x, (const z x).symm ▸ SubField.sup_left x⟩) <| ξ.range_le.2 fun _ _ _ a =>
      into_apply.2 ⟨SubField.sup_right (ξ.range_self a), old z a ▸ SubField.sup_right (ξ.range_self (𝔽.act_mem z a))⟩
  have cont : j.range ⊔ ξ.range ≤ PartialFieldEmb.continuity τ :=
    sup_le (fun _ _ _ x => PartialFieldEmb.continuity_apply.2 ⟨SubField.sup_left x, by simp only [const _ x, continuous_const]⟩) <|
      ξ.range_le.2 fun _ _ _ a => PartialFieldEmb.continuity_apply.2 ⟨SubField.sup_right (ξ.range_self a),
        by simpa only [old _ a] using ξ.continuous (𝔽.act_mem · a) (N.act.continuous (𝔽.le a))⟩
  refine ⟨⟨τ, fun z _ x => (mem z x).2, (τ 1).ext_sup (.refl _) (fun _ => const 1) fun X x => ?_,
    fun z u _ => (τ _).ext_sup ((τ u).comp (τ z) fun _ _ _ x => (mem z x).2) (fun _ x => by simp [const _ x]) fun X x => ?_,
    fun x => (PartialFieldEmb.continuity_apply.1 (cont x)).2⟩, const, old⟩ <;> obtain ⟨A, a, rfl⟩ := ξ.range_apply.1 x <;> simp [old, a, 𝔽.le a, 𝔽.act_mem, N.act.one_apply]

theorem Stationary.exists_enlargement (h : Stationary j ξ) (base : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, 𝔽.field X → Neutral X → ξ X = j (e X)) :
    ∃ 𝓔 : Enlargement 𝔽 k (j.range ⊔ ξ.range).lin, 𝓔.base = e := by
  obtain ⟨ρ, fix, move⟩ := h.exists_action
  let F := j.range ⊔ ξ.range
  let old := F.toLin.comp ξ fun _ _ _ a => SubField.sup_right (ξ.range_self a)
  let const := j.codRestrict F fun _ _ X => SubField.sup_left (j.range_self X)
  have o {ι : Type} [Finite ι] {A : L.Sub ι} (a : 𝔽.field A) : F.incl (old A) = ξ A := SubField.incl_retract (SubField.sup_right (ξ.range_self a))
  have c {ι : Type} [Finite ι] (X : k.Sub ι) : F.incl (const X) = j X := SitedFieldEmbedding.incl_codRestrict ..
  have le : F ≤ (const.range ⊔ old.range).image F.incl := sup_le (j.range_le.2 fun _ _ X => ⟨_, SubField.sup_left (const.range_self X), c X⟩)
    (ξ.range_le.2 fun _ _ _ a => ⟨_, SubField.sup_right (old.range_self a), o a⟩)
  refine ⟨⟨e, old, const, ρ.toAction, fun x n => F.incl.eq_iff.1 ?_, top_unique fun _ _ X _ => (SubField.preimage_image F.incl).le (le (F.incl_mem X)),
    fun z _ a => F.incl.eq_iff.1 ?_, fun z X => F.incl.eq_iff.1 ?_⟩, rfl⟩
  · rw [o x, c, base x n]
  · rw [ρ.incl_toAction, o a, o (𝔽.act_mem z a), move z a]
  · rw [ρ.incl_toAction, c, fix z (j.range_self X)]

end SteinbergRankThree.Constants.Small
