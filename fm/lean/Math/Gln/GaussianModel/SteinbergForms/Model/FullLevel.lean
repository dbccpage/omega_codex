import Gln.GaussianModel.SteinbergForms.Model.FreeComposita
import Gln.GaussianModel.SteinbergForms.Model.DoubleCosetMaps
import Gln.GaussianModel.Foundations.Galois.EmbeddingExtension
import Gln.GaussianModel.Foundations.Galois.Compositum

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {E k F F₁ A Ω : Lin} [Tensor E] [Tensor k] [Tensor F] [Tensor F₁] [Tensor A] [Tensor Ω] [Complete E] [Complete k] [Complete F] [Complete F₁]
  [Complete A] [Complete Ω] {G I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {j : SitedFieldEmbedding E k} {c : SitedFieldEmbedding E F} {a : SitedFieldEmbedding k A}
  {U : Subgroup G} {ι : Type} [Finite ι]

variable (c U I) in
structure Translates where
  act : Action G F
  gen : I → F.Sub Unit
  act_const {ι : Type} [Finite ι] (g) (X : E.Sub ι) : act g (c X) = c X
  act_gen {u} (i) : u ∈ U → act u (gen i) = gen i
  generates : (c.range.adjoin fun p : I × G => act p.2 (gen p.1)) = ⊤

namespace Translates
attribute [simp] act_const
variable (ρ : Translates I c U) (τ : Translates I a U)
set_option linter.unusedSectionVars false

theorem mem {N : SubField F} (const : ∀ ⦃ι : Type⦄ [Finite ι] (X : E.Sub ι), N (c X)) (gen : ∀ i g, N (ρ.act g (ρ.gen i))) (X : F.Sub ι) : N X :=
  (ρ.generates ▸ SubField.adjoin_le.2 ⟨c.range_le.2 const, fun _ => gen ..⟩ : ⊤ ≤ N) trivial

structure IsGalois : Prop where
  compact : IsCompact (U : Set G)
  faithful : τ.act.Faithful
  fixed : τ.act.fixedBy U ≤ a.range.adjoin τ.gen
  packings : a.range.HasPackings
  swaps : a.range.Swaps ⊤
  entropy (X) : ZeroEntropy a.range X

structure Matches (β : SitedFieldEmbedding F A) (f : G → G) : Prop where
  keeps : KeepsCosets U f
  eq (i g) : β (ρ.act g (ρ.gen i)) = τ.act (f g) (τ.gen i)

theorem dist_gen (i g g') : dist (ρ.act g (ρ.gen i)) (ρ.act g' (ρ.gen i)) = dist (ρ.act (g * g'⁻¹) (ρ.gen i)) (ρ.gen i) := by
  rw [← (ρ.act g'⁻¹).dist_eq, ρ.act.inv_apply_apply, ρ.act.mul_apply]

variable {ρ τ} {β : SitedFieldEmbedding F A} {f : G → G}

theorem Matches.dist_eq (m : ρ.Matches τ β f) (i g g') :
    dist (ρ.act g (ρ.gen i)) (ρ.act g' (ρ.gen i)) = dist (τ.act g (τ.gen i)) (τ.act g' (τ.gen i)) := by
  have one : β (ρ.gen i) = τ.gen i := by
    obtain ⟨u, p, v, q, e⟩ := m.keeps 1
    simpa [e, Action.one_apply, τ.act_gen i (mul_mem p q)] using m.eq i 1
  obtain ⟨u, p, v, q, e⟩ := m.keeps (g * g'⁻¹)
  rw [dist_gen, dist_gen, ← β.dist_eq, m.eq, one, e, τ.act.mul_apply _ v, τ.act.mul_apply u, τ.act_gen i p, eq_comm, ← (τ.act v).dist_eq, τ.act_gen i q]

theorem Matches.exists_ultrafilter_tendsto_act_iterate (m : ρ.Matches τ β f) (t : IsCompact (U : Set G)) :
    ∃ 𝒰 : Ultrafilter ℕ, ∀ i g, Tendsto (fun n => τ.act (f (f^[n] g)) (τ.gen i)) 𝒰 (𝓝 (τ.act g (τ.gen i))) :=
  m.keeps.exists_ultrafilter_tendsto_iterate t (fun i => τ.act.continuous (τ.gen i)) fun i g g' => by rw [← m.eq, ← m.eq, β.dist_eq, m.dist_eq]

theorem Matches.range (m : ρ.Matches τ β f) (t : IsCompact (U : Set G)) (i g) : β.range (τ.act g (τ.gen i)) :=
  let ⟨_, h⟩ := m.exists_ultrafilter_tendsto_act_iterate t
  (β.range.closed _).mem_of_tendsto (h i g) (.of_forall fun _ => β.range_apply.2 ⟨_, m.eq ..⟩)

namespace IsGalois
variable (h : τ.IsGalois)
include h

theorem eq {g g'} (e : ∀ i w, τ.act g (τ.act w (τ.gen i)) = τ.act g' (τ.act w (τ.gen i))) : g = g' :=
  h.faithful.eq fun _ _ => τ.mem (N := .equalizer (τ.act g) (τ.act g')) (by simp) e

theorem conjugate (x y : SitedFieldEmbedding A Ω) (const : ∀ {ι : Type} [Finite ι] (C : k.Sub ι), y (a C) = x (a C)) (gen : ∀ i, y (τ.gen i) = x (τ.gen i)) :
    ∃ u ∈ U, ∀ {ι : Type} [Finite ι] (X : A.Sub ι), y X = x (τ.act u X) :=
  have : CompactSpace U := isCompact_iff_compactSpace.1 h.compact
  let ⟨u, e⟩ := (τ.act.restrict U).conjugate x.toPoint y.toPoint fun _ _ _ m =>
    y.ext_adjoin x (by rintro _ _ _ ⟨C, -, rfl⟩; exact const C) gen (h.fixed (τ.act.fixed_restrict U ▸ m))
  ⟨u, u.2, e⟩

theorem extend {N : SubField A} (l : a.range ≤ N) (gen : ∀ i, N (τ.gen i)) (σ : PartialFieldEmb N Ω) :
    ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (e : SitedFieldEmbedding Ω Ω') (t : SitedFieldEmbedding A Ω'), ∀ {ι : Type} [Finite ι] {X : A.Sub ι}, N X → t X = e (σ X) := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 h.compact
  have rich {N : SubField A} (l : a.range ≤ N) : N.Rich := ⟨h.packings.mono l, h.swaps.mono l le_top⟩
  have g : (τ.act.fixedBy U).IsGalois := ⟨U, _, _, inferInstance, this, inferInstance, τ.act.restrict U, h.faithful.restrict U, τ.act.fixed_restrict U⟩
  obtain ⟨Ω', _, _, e, t, r⟩ := (g.top.of_le (rich (a.range_le.2 (by simp))) (h.fixed.trans (SubField.adjoin_le.2 ⟨l, gen⟩)) le_top).extend (rich l) σ
  exact ⟨Ω', _, ‹_›, e, t.total, r⟩

variable [IsRich E]

theorem exists_matches {c₁ : SitedFieldEmbedding E F₁} {b : SitedFieldEmbedding F₁ A} {a' : SitedFieldEmbedding k Ω} {b' : SitedFieldEmbedding F Ω} (free : IsFree j c₁ a b) (far : IsFree j c a' b')
    (incl : SitedFieldEmbedding F₁ F) (const : ∀ {ι : Type} [Finite ι] (X : E.Sub ι), incl (c₁ X) = c X)
    (cartan : ∀ g, ∃ u ∈ U, ∀ i, ∃ X, incl X = ρ.act (g * u⁻¹) (ρ.gen i) ∧ b X = τ.act (g * u⁻¹) (τ.gen i)) :
    ∃ β f, IsFree j c a β ∧ ρ.Matches τ β f ∧ β.comp incl = b := by
  choose B p q using show ∀ i, ∃ X, incl X = ρ.gen i ∧ b X = τ.gen i by
    obtain ⟨u, m, e⟩ := cartan 1
    simpa only [one_mul, act_gen _ _ (inv_mem m)] using e
  have z X := free.zeroEntropy (h.entropy (b X))
  have extend {Ω : Lin} [Tensor Ω] [Complete Ω] {a' : SitedFieldEmbedding k Ω} {b' : SitedFieldEmbedding F₁ Ω} (f : IsFree j c₁ a' b') :
      ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (e : SitedFieldEmbedding Ω Ω') (t : SitedFieldEmbedding A Ω'),
        (∀ {ι : Type} [Finite ι] (C : k.Sub ι), t (a C) = e (a' C)) ∧ ∀ {ι : Type} [Finite ι] (X : F₁.Sub ι), t (b X) = e (b' X) := by
    obtain ⟨σ, l, r⟩ := free.exists_emb z f
    obtain ⟨Ω', _, _, e, t, s⟩ := h.extend le_sup_left (fun i => SubField.sup_right (b.range_apply.2 ⟨_, q i⟩)) σ
    exact ⟨Ω', _, ‹_›, e, t, fun C => by rw [s (SubField.sup_left (a.range_self C)), l], fun X => by rw [s (SubField.sup_right (b.range_self X)), r]⟩
  obtain ⟨Ω', _, _, e, t, ta, tb⟩ := extend (far.comp incl const)
  have far := (IsFree.map_iff e).2 far
  have (g : G) : ∃ v ∈ U, ∀ i, e (b' (ρ.act g (ρ.gen i))) = t (τ.act (g * v) (τ.gen i)) := by
    obtain ⟨u, m, d⟩ := cartan g
    obtain ⟨_, _, _, e', t', l, r⟩ := extend (far.comp (c' := c₁) ((ρ.act u).comp incl) (by simp [const]))
    obtain ⟨v, n, s⟩ := h.conjugate (e'.comp t) t' (by simp [l, ta]) fun i => by simp [← q, r, tb, p, ρ.act_gen i m]
    refine ⟨u⁻¹ * v, mul_mem (inv_mem m) n, fun i => ?_⟩
    obtain ⟨X, x, y⟩ := d i
    simpa [x, y, Action.mul_apply] using (r X).symm.trans (s (b X))
  choose v m r using this
  obtain ⟨β, lift⟩ := t.exists_lift (e.comp b') fun _ _ => ρ.mem (N := t.range.preimage (e.comp b'))
    (fun _ _ X => t.range_apply.2 ⟨_, (ta _).trans (far.agree X).symm⟩) fun i g => t.range_apply.2 ⟨_, (r g i).symm⟩
  refine ⟨β, fun g => g * v g, (IsFree.map_iff t).1 ?_, ⟨fun g => ⟨1, one_mem _, _, m g, by simp⟩, fun i g => t.eq_iff.1 ((lift _).trans (r g i))⟩,
    SitedFieldEmbedding.ext fun _ _ X => t.eq_iff.1 ((lift _).trans (tb X).symm)⟩
  rwa [show t.comp a = e.comp a' from SitedFieldEmbedding.ext fun _ _ => ta, show t.comp β = e.comp b' from SitedFieldEmbedding.ext fun _ _ => lift]

theorem exists_hom (free : IsFree j c a β) (m : ρ.Matches τ β f) :
    ∃ α : G →* G, KeepsCosets U α ∧ ∀ {ι : Type} [Finite ι] (g) (X : F.Sub ι), β (ρ.act g X) = τ.act (α g) (β X) := by
  have (g : G) : ∃ u ∈ U, ∀ {ι : Type} [Finite ι] (X : F.Sub ι), β (ρ.act g X) = τ.act (u * f g) (β X) := by
    obtain ⟨σ, l, r⟩ := free.exists_emb (fun X => free.zeroEntropy (h.entropy _)) (free.comp (ρ.act g) (ρ.act_const g))
    have all ⦃ι : Type⦄ [Finite ι] (X : A.Sub ι) : (a.range ⊔ β.range) (SitedFieldEmbedding.id A X) :=
      τ.mem (fun _ _ C => SubField.sup_left (a.range_self C)) (fun i g => SubField.sup_right (m.range h.compact i g)) X
    obtain ⟨u, n, s⟩ := h.conjugate (τ.act (f g)) (σ.after (.id A) all) (by simp [l]) fun i => by
        obtain ⟨u, p, v, q, e⟩ := m.keeps 1
        have one : β (ρ.gen i) = τ.gen i := by simpa [e, Action.one_apply, τ.act_gen i (mul_mem p q)] using m.eq i 1
        simpa [one, m.eq] using r (ρ.gen i)
    exact ⟨u, n, fun X => by simpa [r, Action.mul_apply] using s (β X)⟩
  choose u n e using this
  refine ⟨.mk' (fun g => u g * f g) fun g g' => h.eq fun i w => ?_, fun g => ?_, fun g => e g⟩
  · obtain ⟨X, x⟩ := β.range_apply.1 (m.range h.compact i w)
    rw [← x, ← e, ρ.act.mul_apply, e, e, ← τ.act.mul_apply]
  · obtain ⟨w, p, v, q, r⟩ := m.keeps g
    exact ⟨_, mul_mem (n g) p, v, q, by simp [r, mul_assoc]⟩

theorem exists_twist [LocallyCompactSpace G] (free : IsFree j c a β) (m : ρ.Matches τ β f) :
    ∃ α : G ≃ₜ* G, KeepsCosets U α ∧ ∀ {ι : Type} [Finite ι] (g) (X : F.Sub ι), β (ρ.act g X) = τ.act (α g) (β X) := by
  obtain ⟨α, keeps, e⟩ := h.exists_hom free m
  choose B b using fun i w => β.range_apply.1 (m.range h.compact i w)
  have graph (g g') : α g = g' ↔ ∀ i w, β (ρ.act g (B i w)) = τ.act g' (τ.act w (τ.gen i)) := by
    simp only [e, b]; exact ⟨by simp +contextual, h.eq⟩
  have closed : IsClosed {p : G × G | α p.1 = p.2} := by
    simp only [graph, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun w => isClosed_eq (β.continuous.comp (ρ.act.continuous _)).fst' (τ.act.continuous _).snd'
  have inj : Function.Injective α := fun g g' r => h.eq fun i w => by
    rw [← dist_eq_zero, ← τ.act.mul_apply, ← τ.act.mul_apply, ← m.dist_eq, ← β.dist_eq, e, e, map_mul, map_mul, r, dist_self]
  have onto : Function.Surjective α := fun g => by
    have one (i) : β (ρ.gen i) = τ.gen i := by
      obtain ⟨u, p, v, q, e⟩ := m.keeps 1
      simpa [e, Action.one_apply, τ.act_gen i (mul_mem p q)] using m.eq i 1
    obtain ⟨𝒰, t⟩ := Matches.exists_ultrafilter_tendsto_act_iterate (ρ := ρ) (τ := τ) (β := β) ⟨keeps, fun i g => by rw [e, one]⟩ h.compact
    obtain ⟨s, l⟩ := keeps.exists_tendsto h.compact 𝒰 g
    refine ⟨s, (graph ..).2 fun i w => tendsto_nhds_unique (((β.continuous.comp (ρ.act.continuous (B i w))).tendsto s).comp l) ?_⟩
    rw [← τ.act.mul_apply]
    refine (t i (w * g)).congr_dist ((tendsto_iff_dist_tendsto_zero.1 (t i w)).congr fun n => ?_)
    simp [e, b, Action.mul_apply]
  let γ := MulEquiv.ofBijective α ⟨inj, onto⟩
  refine ⟨⟨γ, keeps.continuous h.compact closed, (KeepsCosets.symm (f := γ.toEquiv) keeps).continuous h.compact ?_⟩, keeps, e⟩
  convert closed.preimage continuous_swap using 1
  exact Set.ext fun p => γ.toEquiv.symm_apply_eq.trans eq_comm

end IsGalois
end Translates
end SteinbergForms
