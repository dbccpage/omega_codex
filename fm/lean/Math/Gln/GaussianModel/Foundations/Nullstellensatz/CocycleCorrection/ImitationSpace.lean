import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Defs

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Correction
open Galois Set Equiv

variable {K₀ K N Ω : Lin} [Sited K₀] [Sited K] [Sited N] [Sited Ω] {ι : Type} [Finite ι] {u : Site ↪ Site} {S H R : Set Site}

theorem exists_embedding (s : S.Countable) (h : H.Countable) (d : Disjoint S H) : ∃ u : Site ↪ Site, range u = Hᶜ ∧ ∀ t ∈ S, u t = t := by
  obtain ⟨e⟩ : Nonempty (Site ≃ {s // s ∉ H}) := Cardinal.eq.1 (Cardinal.mk_compl_of_infinite H (h.le_aleph0.trans_lt (by simp))).symm
  have := s.to_subtype
  obtain ⟨g, f⟩ := Site.exists_perm (u := fun t : S => t) (v := fun t => e.symm ⟨t, disjoint_left.1 d t.2⟩) (by simp)
  exact ⟨(g.trans e).asEmbedding, by simp; rfl, fun t m => by simp [f ⟨t, m⟩]⟩

structure Reveals (u : Site ↪ Site) (i : SitedFieldEmbedding K N) (b : Emb N K) : Prop where
  countable : (range u)ᶜ.Countable
  inverse : ∃ a : Emb K N, ∀ {ι : Type} [Finite ι] (X : K.Sub ι), b (a X) = X
  map_perm {ι : Type} [Finite ι] (g : Perm Site) (X : N.Sub ι) : b (perm g X) = perm (g.viaEmbedding u) (b X)
  shift : IsShift u (b.comp i.toEmb)

theorem shift_perm {s : Emb K K} (h : IsShift u s) (g : Perm Site) (X : K.Sub ι) : s (perm g X) = perm (g.viaEmbedding u) (s X) :=
  (h.comp (isShift_perm g)).congr ((isShift_perm _).comp h) (on_univ X) (by simp [Perm.viaEmbedding_apply])

theorem shift_on {s : Emb K K} (h : IsShift u s) {X : K.Sub ι} (o : On S X) : On (u '' S) (s X) := by
  obtain ⟨T, l, c, o⟩ := On.exists_countable o
  obtain ⟨g, e⟩ := Site.exists_extend c u.injective.injOn
  rw [h.eq o e]; exact On.mono (On.image o g) ((image_congr e).trans_le (image_mono l))

theorem fix_of_fix {g : Perm Site} (f : ∀ s, u s ∈ S → g s = s) : ∀ t ∈ S, g.viaEmbedding u t = t := fun t m => by
  by_cases x : t ∈ range u
  · obtain ⟨s, rfl⟩ := x; rw [Perm.viaEmbedding_apply, f s m]
  · exact Perm.viaEmbedding_apply_of_notMem _ _ _ x

variable (K) in
theorem exists_reveals [Complete K] (c : (range u)ᶜ.Countable) : ∃ (N : Lin) (_ : Sited N) (_ : Complete N) (i : SitedFieldEmbedding K N) (b : Emb N K), Reveals u i b := by
  obtain ⟨N, _, _, a, b, e, q⟩ : ∃ (N : Lin) (_ : Sited N) (_ : Complete N) (a : Emb K N) (b : Emb N K), (∀ {ι : Type} [Finite ι] (X : K.Sub ι), b (a X) = X) ∧
      ∀ {ι : Type} [Finite ι] (g : Perm Site) (X : N.Sub ι), b (perm g X) = perm (g.viaEmbedding u) (b X) := by
    refine ⟨K, ⟨fun g => perm (Perm.viaEmbeddingHom u g), by simp, by simp [← perm_mul], fun X => ?_⟩, ‹_›, Emb.id K, Emb.id K, fun _ => rfl, fun _ _ => rfl⟩
    obtain ⟨S, c, o⟩ := exists_on X
    exact ⟨_, c.preimage u.injective, fun g f => On.fixed o (fix_of_fix f)⟩
  obtain ⟨s, h⟩ := exists_shift K u.injective
  exact ⟨N, ‹_›, ‹_›, ⟨a.comp s, fun g X => b.eq_iff.1 (by simp [e, q, shift_perm h])⟩, b, c, ⟨a, e⟩, q, u.injective, fun o f => by exact (e _).trans (h.eq o f)⟩

namespace Reveals
variable {i : SitedFieldEmbedding K N} {b : Emb N K} (h : Reveals u i b) {X : N.Sub ι}
include h

theorem «on» (o : On S X) : On ((range u)ᶜ ∪ u '' S) (b X) := by
  obtain ⟨T, l, c, o⟩ := On.exists_countable o
  obtain ⟨U, n, x⟩ := exists_on (b X)
  obtain ⟨g, f, d⟩ := exists_copy c ((n.preimage u.injective).mono (sdiff_subset (t := T))) (n.preimage u.injective) disjoint_sdiff_right
  have y := On.image x (g.viaEmbedding u)
  rw [← h.map_perm, On.fixed o f] at y
  refine On.mono (On.inter x y) ?_
  rintro _ ⟨m, t, k, rfl⟩
  by_cases r : t ∈ range u
  · obtain ⟨s, rfl⟩ := r
    rw [Perm.viaEmbedding_apply] at m ⊢
    have : s ∈ T := by_contra fun z => disjoint_left.1 d m ⟨s, ⟨k, z⟩, rfl⟩
    exact .inr ⟨s, l this, by rw [f s this]⟩
  · exact .inl (by rwa [Perm.viaEmbedding_apply_of_notMem _ _ _ r])

theorem exists_fEmb (e : Emb Ω K) (k : ∀ {ι : Type} [Finite ι] (g : Perm Site) (X : Ω.Sub ι), e (perm g X) = perm (g.viaEmbedding u) (e X)) :
    ∃ α : SitedFieldEmbedding Ω N, ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), b (α X) = e X :=
  let ⟨a, q⟩ := h.inverse
  ⟨⟨a.comp e, fun g X => b.eq_iff.1 (by simp [q, h.map_perm, k])⟩, fun _ => q _⟩

theorem exists_auto {k : Perm Site} (f : ∀ s, k (u s) = u s) : ∃ σ : SitedFieldEmbedding N N, σ.comp i = i ∧ ∀ {ι : Type} [Finite ι] (X : N.Sub ι), b (σ X) = perm k (b X) := by
  obtain ⟨σ, e⟩ := h.exists_fEmb ((perm k).comp b) fun g X => by
    have : Perm.Disjoint k (g.viaEmbedding u) := fun t => (em (t ∈ range u)).imp (fun ⟨s, e⟩ => e ▸ f s) (Perm.viaEmbedding_apply_of_notMem _ _ _)
    simp [h.map_perm, ← perm_mul, this.commute.eq]
  exact ⟨σ, SitedFieldEmbedding.ext fun _ _ X => b.eq_iff.1 ((e _).trans (On.fixed (shift_on h.shift (on_univ X)) (by simpa))), e⟩

theorem exists_imitation {j : SitedFieldEmbedding K₀ Ω} {d : SitedFieldEmbedding K₀ K} (e : Imitation j d R) (l : range u ⊆ Rᶜ) :
    ∃ α : SitedFieldEmbedding Ω N, α.comp j = i.comp d ∧ ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι} {S}, On S X → On (R ∪ u '' S) (b (α X)) := by
  obtain ⟨s, k⟩ := exists_shift Ω u.injective
  have m {ι : Type} [Finite ι] (X : Ω.Sub ι) : On Rᶜ (s X) := On.mono (shift_on k (on_univ X)) (by simpa)
  obtain ⟨α, q⟩ := h.exists_fEmb (e.compEmb s fun _ _ => m) fun g X => by
    simpa [shift_perm k] using e.map_perm (m X) (fix_of_fix (g := g) fun s x => (l ⟨s, rfl⟩ x).elim)
  refine ⟨α, SitedFieldEmbedding.ext fun _ _ X => b.eq_iff.1 ?_, fun {_ _ X _} o => by rw [q]; exact e.on (m X) (shift_on k o)⟩
  obtain ⟨T, c, o⟩ := exists_on X
  obtain ⟨g, f⟩ := Site.exists_extend c u.injective.injOn
  have z : s (j X) = j (perm g X) := by rw [k.eq (j.on o) f, j.map_perm]
  refine (q _).trans (.trans ?_ (h.shift.eq (d.on o) f).symm)
  rw [PartialRankEmbedding.compEmb_apply, z, e.const (j.on_iff.1 (z ▸ m _)), d.map_perm]

theorem flat : FlatExt i := fun S _ => subset_closure ⟨u, _, fun _ a => b a.1, h.shift, fun _ a => h.on a.2, funext fun ⟨n, e⟩ => by
  refine (b.rk_eq _).symm.trans (congrArg rk ?_)
  dsimp only
  induction e with
  | var a => cases a <;> rfl
  | _ => simp_all [h.map_perm]⟩

end Reveals
end GaussianFoundations.Nullstellensatz.Correction
