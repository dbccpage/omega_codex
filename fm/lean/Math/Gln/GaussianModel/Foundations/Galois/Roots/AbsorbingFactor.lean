import Gln.GaussianModel.Foundations.Galois.Quotient
import Gln.GaussianModel.Foundations.Classes.Extension

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Function Equiv Set
variable {L Ω : Lin} [Sited L] [Sited Ω] {ι : Type} [Finite ι] {R S : Set Site} {j j' : Site → Site} {s s' : Emb L L} {X : L.Sub ι}

structure IsShift (j : Site → Site) (s : Emb L L) : Prop where
  injective : Injective j
  eq {ι : Type} [Finite ι] {X : L.Sub ι} {S} {g : Perm Site} : On S X → (∀ t ∈ S, g t = j t) → s X = perm g X

variable (L) in
theorem exists_shift (hj : Injective j) : ∃ s : Emb L L, IsShift j s := by
  let m : Matching L L := ⟨fun X Y => ∀ᶠ S in Site.large, ∀ g : Perm Site, (∀ t ∈ S, g t = j t) → perm g X = Y, by simp,
    fun h k => (h.and k).mono fun _ h g e => by rw [Hom.map_inf, h.1 g e, h.2 g e],
    fun _ _ _ h => h.mono fun _ h g e => by rw [Hom.map_map, h g e], fun _ _ _ h => h.mono fun _ h g e => by rw [Hom.map_comap, h g e],
    fun h => let ⟨_, c, h⟩ := Site.exists_large h; let ⟨g, e⟩ := Site.exists_extend c hj.injOn; by rw [← h g e, Emb.rk_eq]⟩
  have key {ι : Type} [Finite ι] {X : L.Sub ι} {S} {g : Perm Site} (o : On S X) (e : ∀ t ∈ S, g t = j t) : m.Rel X (perm g X) :=
    let ⟨_, l, c, o⟩ := On.exists_countable o
    (Site.eventually_subset c).mono fun _ l' _ e' => On.congr o fun t h => (e' t (l' h)).trans (e t (l h)).symm
  obtain ⟨φ, e⟩ := m.exists_pEmb (P := ⊤) fun _ _ X _ =>
    let ⟨_, c, o⟩ := exists_on X; let ⟨_, e⟩ := Site.exists_extend c hj.injOn; ⟨_, key o e⟩
  exact ⟨φ.compEmb (.id L) fun _ _ _ => trivial, hj, fun o h => e (key o h)⟩

theorem isShift_perm (g : Perm Site) : IsShift g (perm g : Emb L L) := ⟨g.injective, fun o e => (On.congr o e).symm⟩

namespace IsShift
variable (h : IsShift j s) (h' : IsShift j' s')
include h

theorem exists_eq (o : On (range j) X) : ∃ Y, s Y = X := by
  obtain ⟨T, l, c, o⟩ := On.exists_countable o
  obtain ⟨g, e⟩ := Site.exists_extend (c.preimage h.injective) h.injective.injOn
  refine ⟨perm g⁻¹ X, (h.eq ((on_image_perm (g := g)).1 ?_) e).trans (by simp)⟩
  rwa [perm_perm_inv, image_congr e, image_preimage_eq_of_subset l]

include h'

theorem congr (o : On S X) (e : ∀ t ∈ S, j t = j' t) : s X = s' X := by
  obtain ⟨T, l, c, o⟩ := On.exists_countable o
  obtain ⟨g, q⟩ := Site.exists_extend c h.injective.injOn
  rw [h.eq o q, h'.eq o fun t m => (q t m).trans (e t (l m))]

theorem comp : IsShift (j ∘ j') (s.comp s') := ⟨h.injective.comp h'.injective, fun {ι _ X S g} o e => by
  obtain ⟨T, l, c, o⟩ := On.exists_countable o
  obtain ⟨k, q⟩ := Site.exists_extend c h'.injective.injOn
  rw [Emb.comp_apply, h'.eq o q, h.eq (g := g * k⁻¹) (On.image o k), perm_mul, perm_inv_perm]
  rintro _ ⟨t, m, rfl⟩; simpa [← q t m] using e t (l m)⟩

end IsShift

structure Hides (R : Set Site) (i : SitedFieldEmbedding L Ω) (b : Emb L Ω) : Prop where
  off {ι : Type} [Finite ι] {X : L.Sub ι} : On Rᶜ X → b X = i X
  map_perm {ι : Type} [Finite ι] {g : Perm Site} (X : L.Sub ι) : (∀ s ∈ R, g s = s) → b (perm g X) = perm g (b X)
  «on» {ι : Type} [Finite ι] {X : L.Sub ι} {S} : On (R ∪ S) X → On S (b X)
  onto {ι : Type} [Finite ι] {Y : Ω.Sub ι} : On Rᶜ Y → ∃ X, b X = Y

theorem Hides.on_iff {i : SitedFieldEmbedding L Ω} {b} (h : Hides R i b) (c : R.Countable) : On S (b X) ↔ On (R ∪ S) X :=
  ⟨fun ⟨T, l, n, e⟩ => ⟨R ∪ T, by gcongr, c.union n, fun g f => b.eq_iff.1 (by
    rw [h.map_perm X fun s m => f s (.inl m), e g fun s m => f s (.inr m)])⟩, h.on⟩

variable (L) in
theorem exists_hides (c : R.Countable) : ∃ (Ω : Lin) (_ : Sited Ω) (i : SitedFieldEmbedding L Ω) (b : Emb L Ω), Hides R i b := by
  classical
  obtain ⟨e⟩ : Nonempty (Site ≃ {s // s ∉ R}) := Cardinal.eq.1 (Cardinal.mk_compl_of_infinite R (c.le_aleph0.trans_lt (by simp))).symm
  have fix (g : Perm Site) {t} (m : t ∈ R) : g.extendDomain e t = t := g.extendDomain_apply_not_subtype e (not_not.2 m)
  have split t : t ∈ R ∨ ∃ s, e s = t := (em _).imp_right fun m => ⟨e.symm ⟨t, m⟩, by simp⟩
  have inj : Injective fun s => (e s).1 := Subtype.val_injective.comp e.injective
  obtain ⟨Ω, _, a, onto, q⟩ : ∃ (Ω : Lin) (_ : Sited Ω) (a : Emb L Ω), a.Surjective ∧
      ∀ {ι : Type} [Finite ι] (g : Perm Site) (X : L.Sub ι), perm g (a X) = a (perm (g.extendDomain e) X) := by
    refine ⟨L, ⟨fun g => perm (g.extendDomain e), by simp, by simp [← perm_mul], fun X => ?_⟩, Emb.id L, fun X => ⟨X, rfl⟩, fun _ _ => rfl⟩
    obtain ⟨S, c, o⟩ := exists_on X
    refine ⟨_, c.preimage inj, fun g f => On.fixed o fun t m => ?_⟩
    obtain r | ⟨s, rfl⟩ := split t
    exacts [fix g r, by simp [f s m]]
  let j t := if t ∈ R then t else e t
  obtain ⟨s, h⟩ := exists_shift L inj
  obtain ⟨s', h'⟩ := exists_shift L (j := j) fun x y => by have := (e x).2; have := (e y).2; have := @inj x y; grind
  refine ⟨Ω, ‹_›, ⟨a.comp s, fun g X => ?_⟩, a.comp s', fun o => ?_, fun {ι _ g} X f => ?_, fun {ι _ X S} o => ?_, fun {ι _ Y} o => ?_⟩
  · exact (congrArg (a ·) ((h.comp (isShift_perm g)).congr ((isShift_perm _).comp h) (on_univ X) (by simp))).trans (q g _).symm
  · exact congrArg (a ·) (h'.congr h o (by simp +contextual [j]))
  · refine (congrArg (a ·) ((h'.comp (isShift_perm g)).congr ((isShift_perm _).comp h') (on_univ X) fun t _ => ?_)).trans (q g _).symm
    by_cases m : t ∈ R
    · simp [j, m, f, fix]
    · simp [j, m, show g t ∉ R from fun k => m (g.injective (f _ k) ▸ k)]
  · obtain ⟨T, l, n, o⟩ := On.exists_countable o
    refine ⟨T ∩ S, inter_subset_right, n.mono inter_subset_left, fun g f =>
      (q g _).trans (congrArg (a ·) (((isShift_perm _).comp h').congr h' o fun t k => ?_))⟩
    by_cases m : t ∈ R
    · simp [j, m, fix]
    · simp [j, m, f t ⟨k, (l k).resolve_left m⟩]
  · obtain ⟨Y, rfl⟩ := onto Y
    obtain ⟨T, l, n, o⟩ := On.exists_countable o
    obtain ⟨U, u, y⟩ := exists_on Y
    obtain ⟨g, f, d⟩ := Site.exists_move_off n (u.preimage inj) c (disjoint_compl_left.mono_left l)
    rw [← On.fixed o f, q]
    refine (h'.exists_eq (On.mono (On.image y _) ?_)).imp fun _ => congrArg (a ·)
    rintro _ ⟨t, m, rfl⟩
    obtain r | ⟨s, rfl⟩ := split t
    · exact ⟨t, by simp [j, r, fix]⟩
    · exact ⟨g s, by simp [j, show g s ∉ R from disjoint_right.1 d ⟨s, m, rfl⟩]⟩

theorem exists_fEmb_of_off (c : R.Countable) (e : PartialRankEmbedding (On Rᶜ : Class L) Ω) (ho : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, On Rᶜ X → On Rᶜ (e X))
    (hp : ∀ {ι : Type} [Finite ι] {X : L.Sub ι} {g : Perm Site}, On Rᶜ X → (∀ s ∈ R, g s = s) → e (perm g X) = perm g (e X)) :
    ∃ τ : SitedFieldEmbedding L Ω, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, On Rᶜ X → τ X = e X := by
  have key {ι : Type} [Finite ι] {X : L.Sub ι} g (o : On Rᶜ X) (o' : On Rᶜ (perm g X)) : e (perm g X) = perm g (e X) := by
    obtain ⟨T, l, n, x⟩ := On.exists_countable (On.inter o (on_perm.1 o'))
    have y : On (R ∪ T) (e X) := (on_iff (c.union n)).2 fun k f => by rw [← hp o fun s m => f s (.inl m), On.fixed x fun s m => f s (.inr m)]
    replace y : On T (e X) := On.mono (On.inter y (ho o)) (by grind)
    obtain ⟨k, f, q⟩ := Site.exists_glue₂ c n 1 g (disjoint_right.2 fun _ m => (l m).1)
      (disjoint_right.2 (forall_mem_image.2 fun _ m => by simpa using (l m).2))
    rw [← On.congr x q, ← On.congr y q, hp o f]
  have (ι : Type) [Finite ι] (X : L.Sub ι) : ∃ Y, ∀ g, On Rᶜ (perm g X) → Y = perm g⁻¹ (e (perm g X)) :=
    let ⟨k, o⟩ := exists_on_compl c X
    ⟨perm k⁻¹ (e (perm k X)), fun g o' => by
      have := key (g * k⁻¹) o (by simpa [perm_mul])
      simp only [perm_mul, perm_inv_perm] at this; simp [this]⟩
  choose f q using this
  refine ⟨⟨⟨.mk' (f _) (fun X Y => ?inf) (fun m X => ?map) fun m X => ?comap, fun X => show rk (f _ X) = _ from ?rank⟩,
    fun g X => show f _ _ = perm g (f _ X) from ?perm⟩, fun o => (q _ _ 1 (by simpa)).trans (by simp)⟩
  case inf =>
    obtain ⟨k, o⟩ := exists_on_compl c (X.prod Y)
    have x : On Rᶜ (perm k X) := by simpa using (On _).map (f := .fst) o
    have y : On Rᶜ (perm k Y) := by simpa using (On _).map (f := .snd) o
    simp [q _ _ k x, q _ _ k y, q _ (X ⊓ Y) k (by simpa using (On _).inf x y), e.map_inf x y]
  all_goals obtain ⟨k, o⟩ := exists_on_compl c X; rw [q _ _ k o]
  case map => simp [q _ (X.map m) k (by simpa using (On _).map o), e.map_map m o]
  case comap => simp [q _ (X.comap m) k (by simpa using (On _).comap o), e.map_comap m o]
  case rank => simp [e.rk_eq o]
  case perm => simp [q _ (perm g X) (k * g⁻¹) (by simpa [perm_mul]), perm_mul]

end GaussianFoundations.Galois
