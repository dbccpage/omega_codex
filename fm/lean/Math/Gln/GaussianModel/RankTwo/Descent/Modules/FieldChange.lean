import Gln.GaussianModel.RankTwo.Descent.Modules.Basic

noncomputable section
namespace RankTwoForms.Descent.Presented
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology
variable {Ω k k' : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Tensor k'] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin k} {f' : SitedFieldEmbedding S.const.lin k'}
  {Y : Presented k S} {Y' : Presented k' S} {ι : Type} [Finite ι] {ρ Λ m μ ν : ℝ} {s : Multiset Member}
set_option linter.unusedSectionVars false

@[simps] def move (Y : Presented k S) (g : Equiv.Perm Site) (x : ∀ s ∈ Y.sites, g s = s) : Presented k S :=
  have e : g '' Y.sitesᶜ = Y.sitesᶜ := by rw [Set.image_compl_eq g.bijective, Site.image_of_fix x]
  { Y with
    base n := perm g (Y.base n), kernel n := perm g (Y.kernel n), rel n := perm g (Y.rel n)
    off n := ⟨e ▸ On.image (Y.off n).1 g, e ▸ On.image (Y.off n).2 g⟩ }

namespace Meaning

structure Restricts (M : Y'.Meaning f') (σ : SitedFieldEmbedding k k') (Y : Presented k S) (f : SitedFieldEmbedding S.const.lin k) : Prop where
  comm : σ.comp f = f'
  sites : Y'.sites ⊆ Y.sites
  source : σ Y.source = Y'.source
  rel (n) : M.Takes (σ (Y.rel n)) (Y.kernel n) (Y.err n)

theorem restricts {σ : SitedFieldEmbedding k k'} (M : (Y.map σ.toPoint).Meaning f') (c : σ.comp f = f') : M.Restricts σ Y f := ⟨c, le_rfl, rfl, M.rel⟩

namespace Restricts
variable {M : Y'.Meaning f'} {σ : SitedFieldEmbedding k k'} (h : M.Restricts σ Y f)

@[simps] def meaning : Y.Meaning f where
  Takes J A δ := On Y.sitesᶜ A ∧ M.Takes (σ J) A δ
  off t := t.1
  le t := σ.le_iff.1 (by simpa [h.source] using M.le t.2)
  nonneg t := M.nonneg t.2
  rel n := ⟨(Y.off n).2, h.rel n⟩
  const c := ⟨S.const.incl.on c, by simpa [h.source, ← h.comm] using M.const (On.mono c (Set.compl_subset_compl.2 h.sites))⟩
  mono t l b e := ⟨b, M.mono t.2 (σ.mono l) (On.mono b (Set.compl_subset_compl.2 h.sites)) e⟩
  sup t t' := ⟨t.1, by simpa using M.sup t.2 t'.2⟩
  inf t t' := ⟨Class.inf _ t.1 t'.1, M.inf t.2 t'.2⟩
  map m _ _ _ t := ⟨Class.map _ t.1, by simpa using M.map m t.2⟩
  comap m _ _ _ t := ⟨Class.comap _ t.1, by simpa [h.source] using M.comap m t.2⟩
  perm {_ _ _ _ _ g} t x := ⟨by simpa [Set.image_compl_eq g.bijective, Site.image_of_fix x] using On.image t.1 g,
    by simpa using M.perm t.2 fun s m => x s (h.sites m)⟩
  mul t l j a b := ⟨Class.sup _ t.1 (On.mono b (Set.compl_subset_compl.2 l)), M.mul t.2 (h.sites.trans l) (σ.on j) a b⟩

theorem spansAt (u : Y.unit = Y'.unit) {T A U} (p : M.SpansAt T A (σ U) Λ m) : h.meaning.SpansAt T A U Λ m := by
  intro T' B G J δ d b g t
  have := p T' B (σ G) _ δ (d.mono_left (Set.union_subset_union_left _ h.sites)) b (σ.on g) t.2
  rw [← h.source, ← Hom.map_inf, ← Hom.map_inf, Emb.excess_hom_eq, ← h.comm] at this
  obtain ⟨X, _, e⟩ := exists_ultralimit_eq (S.toFun B)
  rw [u, ← (Fun.map σ).excess_hom_eq]
  simpa [← e] using this

end Restricts

theorem exists_witnesses (M : Y'.Meaning f') {α : Type} [Countable α] {s : α → Multiset Member} {ρ Λ m : α → ℝ} (p : ∀ a, M.Spans (s a) (ρ a) (Λ a) (m a)) :
    ∃ U : α → k'.Sub Unit, ∀ {k : Lin} [Tensor k] {σ : SitedFieldEmbedding k k'} {Y f} (h : M.Restricts σ Y f), Y.unit = Y'.unit → ∀ a, (∃ X, σ X = U a) →
      h.meaning.Spans (s a) (ρ a) (Λ a) (m a) := by
  choose T A U t d a o e r p using p
  refine ⟨U, fun {k _ σ Y f} h u i ⟨X, x⟩ => ?_⟩
  obtain ⟨g, y, d'⟩ := exists_copy Y'.countable (t i) Y.countable (d i)
  exact ⟨_, _, _, (t i).image g, d', On.image (a i) g, On.image (σ.on_iff.1 (x ▸ o i)) g, by simpa [e] using sys_perm g ⊤ (A i),
    by simpa [← x] using r i, h.spansAt u (by simpa [x] using SpansAt.perm (p i) y)⟩

section
variable {Y' : Presented k S} {M : Y'.Meaning f} (h : M.Restricts (.id k) Y f) (u : Y.unit = Y'.unit)
include u

theorem Restricts.spans (p : M.Spans s ρ Λ m) : h.meaning.Spans s ρ Λ m :=
  (M.exists_witnesses fun _ : Unit => p).elim fun _ w => w h u () ⟨_, rfl⟩

theorem Restricts.generates (p : M.Generates) : h.meaning.Generates := fun ε e => (p ε e).mono fun _ ⟨s, ρ, b, p⟩ => ⟨s, ρ, b, h.spans u p⟩

theorem Restricts.hasHull (p : M.HasHull μ ν) : h.meaning.HasHull μ ν := fun ε e => (p ε e).mono fun _ ⟨s, b, p⟩ => ⟨s, b, h.spans u p⟩

end

@[simps] def extend (M : Y.Meaning f) (σ : SitedFieldEmbedding k k') (c : σ.comp f = f') : (Y.map σ.toPoint).Meaning f' where
  Takes J A δ := ∃ X, J ≤ σ X ∧ M.Takes X A δ
  off := fun ⟨_, _, t⟩ => M.off t
  le := fun ⟨_, l, t⟩ => l.trans ((σ.mono (M.le t)).trans (by simp [Presented.map]))
  nonneg := fun ⟨_, _, t⟩ => M.nonneg t
  rel n := ⟨_, le_rfl, M.rel n⟩
  const o := ⟨_, by simp [Presented.map, ← c], M.const o⟩
  mono := fun ⟨_, l, t⟩ l' b e => ⟨_, l'.trans l, M.mono t le_rfl b e⟩
  sup := fun ⟨_, l, t⟩ ⟨_, l', t'⟩ => ⟨_, by rw [Hom.map_sup]; gcongr, M.sup t t'⟩
  inf := fun ⟨_, l, t⟩ ⟨_, l', t'⟩ => ⟨_, by simp [l, l'], M.inf_inf t t'⟩
  map m _ _ _ := fun ⟨_, l, t⟩ => ⟨_, by rw [Hom.map_map]; gcongr, M.map m t⟩
  comap m _ _ _ := fun ⟨_, l, t⟩ => ⟨_, by rw [Hom.map_inf, Hom.map_comap, Lax.map_pow]; exact inf_le_inf_left _ (Lin.Sub.comap_mono m l), M.comap m t⟩
  perm := fun ⟨_, l, t⟩ x => ⟨_, by simpa, M.perm t x⟩
  mul {J A B δ T} := fun ⟨X, l, t⟩ (s : Y.sites ⊆ T) j a b => by
    obtain ⟨⟨T₁, l₁, c₁, j⟩, ⟨T₂, l₂, c₂, a⟩, T₃, l₃, c₃, b⟩ := And.intro (On.exists_countable j) (And.intro (On.exists_countable a) (On.exists_countable b))
    obtain ⟨g, R, x, -, -, d, o⟩ := exists_perm_fresh (Y.countable.union (c₁.union c₂)) c₃ X
    have t := M.perm t fun s m => x s (.inl m)
    rw [On.fixed (X := A) (by sites) x] at t
    exact ⟨_, by rw [← On.fixed (X := J) (by sites) x]; simpa, M.mul_top t (by sites) (by sites) (by sites) b⟩

end RankTwoForms.Descent.Presented.Meaning
