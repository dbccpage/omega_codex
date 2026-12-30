import Gln.GaussianModel.Foundations.Galois.Defs

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology Function
variable {K L Ω : Lin} {ι : Type} [Finite ι] {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

theorem PartialFieldEmb.on [Tensor L] [Sited Ω] {F : SubField L} (σ : PartialFieldEmb F Ω) {X : L.Sub ι} {S} (x : F X) (o : On S X) : On S (σ X) := by
  obtain ⟨X, rfl⟩ := F.exists_incl x
  exact σ.toSitedFieldEmbedding.on (F.incl.on_iff.1 o)

def PartialFieldEmb.preimage [Sited L] [Sited Ω] {F : SubField L} (σ : PartialFieldEmb F Ω) (N : SubField Ω) : SubField L :=
  ⟨σ.toPHom.preimage N.toClass, σ.closed_preimage F.closed N.closed, by simp +contextual [σ.map_perm]⟩

@[simp] theorem PartialFieldEmb.preimage_apply [Sited L] [Sited Ω] {F : SubField L} (σ : PartialFieldEmb F Ω) {N} {X : L.Sub ι} :
    σ.preimage N X ↔ F X ∧ N (σ X) := .rfl

theorem SubField.image_preimage [Sited L] [Complete L] [Sited Ω] {i : SitedFieldEmbedding L Ω} {F : SubField Ω} (l : F ≤ i.range) : (F.preimage i).image i = F :=
  ((gc i).l_u_le F).antisymm fun _ _ _ x => let ⟨X, _, e⟩ := l x; ⟨X, show F (i X) from e ▸ x, e⟩

theorem SubField.Rich.preimage [Sited L] [Complete L] [Sited Ω] {i : SitedFieldEmbedding L Ω} {F : SubField Ω} (h : F.Rich) (l : F ≤ i.range) :
    (F.preimage i).Rich := .of_image i (by rwa [image_preimage l])

namespace Action
section
variable [Sited K] [Sited L] (ρ : Action G L)

theorem exists_induced [Complete K] (i : SitedFieldEmbedding K L) (h : ∀ g ⦃ι : Type⦄ [Finite ι] (X : K.Sub ι), i.range (ρ g (i X))) :
    ∃ ρ' : Action G K, ∀ {ι : Type} [Finite ι] (g) (X : K.Sub ι), i (ρ' g X) = ρ g (i X) := by
  choose f e using fun g => i.exists_lift ((ρ g).comp i) (h g)
  simp only [SitedFieldEmbedding.comp_apply] at e
  exact ⟨⟨f, fun X => i.eq_iff.1 (by rw [e, one_apply]), fun g k X => i.eq_iff.1 (by simp only [e, mul_apply]),
    fun X => i.isometry.comp_continuous_iff.1 (by simpa only [comp_def, e] using ρ.continuous (i X))⟩, fun g => e g⟩

theorem exists_descend [CompactSpace G] [T2Space H] (π : G →* H) (c : Continuous π) (s : Surjective π) (h : π.ker ≤ ρ.fixing ⊤) :
    ∃ ρ' : Action H L, ∀ g, ρ' (π g) = ρ g := by
  have e g : ρ (surjInv s (π g)) = ρ g := SitedFieldEmbedding.ext fun ι _ X => by
    simpa [mul_apply] using h (x := g⁻¹ * surjInv s (π g)) (by simp [surjInv_eq s]) (X := ρ g X) trivial
  exact ⟨⟨fun k => ρ (surjInv s k), fun X => by rw [← π.map_one, e, one_apply], s.forall₂.2 fun g k X => by simp only [← map_mul, e, mul_apply],
    fun X => (c.isClosedMap.isQuotientMap c s).continuous_iff.2 (by simpa only [comp_def, e] using ρ.continuous X)⟩, e⟩

theorem exists_faithful [IsTopologicalGroup G] [CompactSpace G] : ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
    (_ : CompactSpace H) (_ : T2Space H) (π : G →* H) (ρ' : Action H L), Continuous π ∧ Surjective π ∧ ρ'.Faithful ∧ ∀ g, ρ' (π g) = ρ g := by
  have : (ρ.fixing ⊤).Normal := ⟨fun n h g ι _ X _ => by simp [mul_apply, h (X := ρ g X) trivial]⟩
  have := ρ.isClosed_fixing ⊤
  have s := QuotientGroup.mk'_surjective (ρ.fixing ⊤)
  obtain ⟨ρ', e⟩ := ρ.exists_descend _ QuotientGroup.continuous_mk s (by simp)
  exact ⟨_, _, _, inferInstance, inferInstance, inferInstance, _, ρ', QuotientGroup.continuous_mk, s,
    s.forall.2 fun g h => (QuotientGroup.eq_one_iff g).2 fun ι _ X _ => e g ▸ h ι X, e⟩

theorem isGalois [IsTopologicalGroup G] [CompactSpace G] : ρ.fixed.IsGalois :=
  let ⟨H, _, _, _, _, _, _, ρ', _, s, f, e⟩ := ρ.exists_faithful
  ⟨H, _, _, ‹_›, ‹_›, ‹_›, ρ', f, by ext; simp [s.forall, e]⟩

theorem exists_galExt [Complete L] [Sited Ω] (f : ρ.Faithful) (i : SitedFieldEmbedding L Ω) {F N : SubField Ω} (hF : ρ.fixed.image i = F) (hN : i.range = N) :
    ∃ E : GalExt F N G, ∀ {ι : Type} [Finite ι] (g) (X : L.Sub ι), E g (i X) = i (ρ g X) := by
  subst hF hN
  obtain ⟨r, e⟩ : ∃ r : PartialFieldEmb i.range L, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), r (i X) = X := by
    let r : PartialRankEmbedding i.range.toClass L := (i.toPartialRankEmbedding ⊤).symm
    have e {ι : Type} [Finite ι] (X : L.Sub ι) : r (i X) = X := (i.toPartialRankEmbedding ⊤).symm_apply_apply trivial
    exact ⟨⟨r, by rintro ι _ g _ ⟨X, -, rfl⟩; rw [← i.map_perm, e, e]⟩, e⟩
  refine ⟨⟨fun g => (i.comp (ρ g)).compPartialFieldEmb r, by simp, by simp [e], by simp [e, mul_apply], ?_, fun g h => f g ?_, ?_⟩, by simp [e]⟩
  · exact fun _ => i.continuous.comp (ρ.continuous _)
  · simpa [e] using h
  · intro ι _ X; constructor
    · rintro ⟨X, h, rfl⟩; simpa [e] using h
    · rintro ⟨⟨X, -, rfl⟩, h⟩; simpa [e] using h

end

variable [Tensor L] [Complete L] [IsTopologicalGroup G] [CompactSpace G] (ρ : Action G L)

theorem exists_small (X : L.Sub ι) : ∃ (F : SubField L) (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
    (_ : CompactSpace H) (_ : T2Space H) (_ : SecondCountableTopology H) (π : G →* H) (ρ' : Action H F.lin), F X ∧ ρ.fixed ≤ F ∧
      Continuous π ∧ Surjective π ∧ ρ'.Faithful ∧ ρ'.fixed = ρ.fixed.preimage F.incl ∧
      ∀ {κ : Type} [Finite κ] (g) (Y : F.lin.Sub κ), F.incl (ρ' (π g) Y) = ρ g (F.incl Y) := by
  let F := ρ.fixedBy {n | ∀ g, ρ n (ρ g X) = ρ g X}
  have m g : F (ρ g X) := ρ.fixedBy_apply.2 fun _ h => h g
  obtain ⟨ρ₁, e₁⟩ := ρ.exists_induced F.incl fun g κ _ Y => by
    rw [F.range_incl, fixedBy_apply]; intro n h
    have := ρ.fixedBy_apply.1 (F.incl_mem Y) (g * n * g⁻¹) fun k => by rw [mul_apply, mul_apply, ← mul_apply _ k, h, mul_apply, inv_apply_apply]
    simpa [mul_apply] using congrArg (ρ g ·) this
  obtain ⟨H, _, _, _, _, _, π, ρ', c, s, f, e⟩ := ρ₁.exists_faithful
  simp only [← e] at e₁
  refine ⟨F, H, _, _, ‹_›, ‹_›, ‹_›, ?_, π, ρ', by simpa using m 1, fun _ _ _ h => ρ.fixedBy_apply.2 fun g _ => ρ.fixed_apply.1 h g, c, s, f,
    by ext; simp [s.forall, ← e₁], e₁⟩
  obtain ⟨D, l, n, d⟩ := (isCompact_range (ρ.continuous X)).isSeparable.exists_countable_dense_subset
  have := n.to_subtype
  choose Y y using fun Z : D => F.exists_incl (X := Z.1) (let ⟨g, e⟩ := l Z.2; e ▸ m g)
  have emb := (continuous_pi fun Z => ρ'.continuous (Y Z)).isClosedEmbedding fun a b h => by
    obtain ⟨n, q⟩ := s (a * b⁻¹)
    refine mul_inv_eq_one.1 (f _ fun κ _ Z => F.incl.eq_iff.1 ?_)
    rw [← q, e₁]
    refine ρ.fixedBy_apply.1 (F.incl_mem Z) n fun g => closure_minimal (fun Z z => ?_) (isClosed_eq (ρ n).continuous continuous_id) (d ⟨g, rfl⟩)
    rw [← show _ = Z from y ⟨Z, z⟩]
    simp [← e₁, q, mul_apply, show ρ' a _ = _ from congrFun h ⟨Z, z⟩]
  have := emb.metrizableSpace
  infer_instance

end Action

namespace GalExt
variable [Tensor L] [Complete L] [Sited Ω] {F N : SubField L} (E : GalExt F N G)

theorem rich_action_fixed (h : F.Rich) : E.action.fixed.Rich := E.fixed_action ▸ h.preimage (N.range_incl.symm ▸ E.le)

theorem exists_map (σ : PartialFieldEmb N Ω) {F' N'} (hF : (σ.restrict E.le).range = F') (hN : σ.range = N') :
    ∃ E' : GalExt F' N' G, ∀ {ι : Type} [Finite ι] (g) {X : L.Sub ι}, N X → E' g (σ X) = σ (E g X) := by
  subst hF hN
  obtain ⟨E', e⟩ := E.action.exists_galExt E.faithful_action σ.toSitedFieldEmbedding (F := (σ.restrict E.le).range) (N := σ.range)
    (by rw [fixed_action]; ext; exact ⟨fun ⟨X, x, e⟩ => ⟨_, x, e⟩, fun ⟨X, x, e⟩ => ⟨N.toLin X, by simpa [E.le x, x] using e⟩⟩)
    (by ext; exact ⟨fun ⟨X, _, e⟩ => ⟨_, N.incl_mem X, e⟩, fun ⟨X, x, e⟩ => ⟨N.toLin X, by simpa [x] using e⟩⟩)
  exact ⟨E', fun g X x => by simpa [x] using e g (N.toLin X)⟩

end GalExt

theorem IsGaloisExt.le [Tensor L] {F N : SubField L} : IsGaloisExt F N → F ≤ N := fun ⟨_, _, _, _, _, _, ⟨E⟩⟩ => E.le

theorem IsGaloisExt.map [Tensor L] [Complete L] [Tensor Ω] {F N : SubField L} (h : IsGaloisExt F N) (σ : PartialFieldEmb N Ω) :
    IsGaloisExt (σ.restrict h.le).range σ.range :=
  let ⟨G, _, _, _, _, _, ⟨E⟩⟩ := h; ⟨G, _, _, ‹_›, ‹_›, ‹_›, (E.exists_map σ rfl rfl).nonempty⟩

theorem IsGaloisExt.image [Tensor L] [Complete L] [Tensor Ω] {F N : SubField L} (h : IsGaloisExt F N) (j : SitedFieldEmbedding L Ω) :
    IsGaloisExt (F.image j) (N.image j) := h.map (j.toPartialFieldEmb N)

theorem SubField.IsGalois.ext [Sited L] [Complete L] [Tensor Ω] {F : SubField L} (h : F.IsGalois) (i : SitedFieldEmbedding L Ω) : IsGaloisExt (F.image i) i.range :=
  let ⟨G, _, _, _, _, _, ρ, f, e⟩ := h; ⟨G, _, _, ‹_›, ‹_›, ‹_›, (ρ.exists_galExt f i (by rw [e]) rfl).nonempty⟩

theorem isGaloisExt_iff [Tensor L] [Complete L] {F N : SubField L} : IsGaloisExt F N ↔ F ≤ N ∧ (F.preimage N.incl).IsGalois :=
  ⟨fun ⟨G, _, _, _, _, _, ⟨E⟩⟩ => ⟨E.le, G, _, _, ‹_›, ‹_›, ‹_›, _, E.faithful_action, E.fixed_action⟩,
    fun ⟨l, h⟩ => by simpa [SubField.image_preimage (N.range_incl.symm ▸ l)] using h.ext N.incl⟩

end GaussianFoundations.Galois
