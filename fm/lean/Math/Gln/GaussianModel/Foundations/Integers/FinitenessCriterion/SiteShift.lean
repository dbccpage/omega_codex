import Gln.GaussianModel.Foundations.Galois.Field

noncomputable section
namespace GaussianFoundations.Integers.Criterion
open Galois Lin.Sub Equiv
variable {L N : Lin} [Sited L] [Sited N] {ι : Type} [Finite ι] {S T : Set Site} (e : Site ↪ Site) {X : L.Sub ι}

theorem exists_missing (h : T.Countable) : ∃ e : Site ↪ Site, Disjoint T (.range e) := by
  obtain ⟨f⟩ := Cardinal.eq.1 (Cardinal.mk_compl_of_infinite T (h.le_aleph0.trans_lt Cardinal.aleph0_lt_mk)).symm
  exact ⟨f.toEmbedding.trans (.subtype _), Set.disjoint_right.2 fun _ ⟨a, h⟩ => h ▸ (f a).2⟩

variable (L) in
theorem exists_shift : ∃ s : Emb L L, ∀ {ι : Type} [Finite ι] {S} {X : L.Sub ι} {g : Perm Site}, On S X → (∀ a ∈ S, g a = e a) → s X = perm g X := by
  have (ι : Type) [Finite ι] (X : L.Sub ι) : ∃ Y, ∀ {S} {g : Perm Site}, On S X → (∀ a ∈ S, g a = e a) → Y = perm g X := by
    obtain ⟨T, c, o⟩ := exists_on X
    obtain ⟨g, h⟩ := Site.exists_extend c e.injective.injOn
    exact ⟨perm g X, fun o' h' => On.congr (On.inter o o') fun a m => (h a m.1).trans (h' a m.2).symm⟩
  choose f h using this
  have k {ι : Type} [Finite ι] (X Y : L.Sub ι) : ∃ (P : Class L) (φ : Emb L L), P X ∧ P Y ∧ ∀ {κ : Type} [Finite κ] {Z : L.Sub κ}, P Z → f κ Z = φ Z := by
    obtain ⟨S, c, x, y⟩ := Site.exists_large ((eventually_on X).and (eventually_on Y))
    obtain ⟨g, a⟩ := Site.exists_extend c e.injective.injOn
    exact ⟨On S, perm g, x, y, fun o => h _ _ o a⟩
  refine ⟨⟨.mk' (f _) (fun X Y => ?_) (fun m X => ?_) fun m X => ?_, fun X => ?_⟩, h _ _⟩
  · obtain ⟨P, φ, x, y, k⟩ := k X Y; rw [k (P.inf x y), k x, k y, φ.map_inf]
  · obtain ⟨P, φ, x, -, k⟩ := k X X; rw [k (P.map x), k x, φ.map_map]
  · obtain ⟨P, φ, x, -, k⟩ := k X X; rw [k (P.comap x), k x, φ.map_comap]
  · obtain ⟨P, φ, x, -, k⟩ := k X X; exact (congrArg rk (k x)).trans (φ.rk_eq X)

def shift : Emb L L := (exists_shift L e).choose

theorem shift_eq {e : Site ↪ Site} {g : Perm Site} (o : On S X) (h : ∀ a ∈ S, g a = e a) : shift e X = perm g X :=
  (exists_shift L e).choose_spec o h

theorem on_shift (o : On S X) : On (e '' S) (shift e X) := by
  obtain ⟨T, l, c, o⟩ := On.exists_countable o
  obtain ⟨g, h⟩ := Site.exists_extend c e.injective.injOn
  exact shift_eq o h ▸ On.mono (On.image o g) (Set.image_congr h ▸ Set.image_mono l)

theorem map_shift (σ : SitedFieldEmbedding L N) : σ (shift e X) = shift e (σ X) := by
  obtain ⟨T, c, o⟩ := exists_on X
  obtain ⟨g, h⟩ := Site.exists_extend c e.injective.injOn
  rw [shift_eq o h, shift_eq (σ.on o) h, σ.map_perm]

theorem shift_perm (g : Perm Site) : shift e (perm g X) = perm (g.viaEmbedding e) (shift e X) := by
  obtain ⟨T, c, o⟩ := exists_on X
  obtain ⟨k, h⟩ := Site.exists_extend (c.union (c.image g)) e.injective.injOn
  rw [shift_eq (On.inl o) h, shift_eq (On.inr (On.image o g)) h, ← perm_mul, ← perm_mul]
  exact On.congr o fun a m => by simp [h a (.inl m), h _ (.inr ⟨a, m, rfl⟩), Perm.viaEmbedding_apply]

theorem perm_via {e : Site ↪ Site} (d : Disjoint T (.range e)) (o : On T X) (g : Perm Site) : perm (g.viaEmbedding e) X = X :=
  On.fixed o fun _ m => g.viaEmbedding_apply_of_notMem e _ (d.notMem_of_mem_left m)

variable (L) in
theorem exists_absorb : ∃ (N : Lin) (_ : Sited N) (j : Emb L N), ∀ {ι : Type} [Finite ι] (g) (X : L.Sub ι), perm g (j X) = j (perm (g.viaEmbedding e) X) :=
  ⟨L, ⟨fun g => perm (Perm.viaEmbeddingHom e g), by simp, by simp [perm_mul], fun X => by
    obtain ⟨S, c, o⟩ := exists_on X
    refine ⟨e ⁻¹' S, c.preimage e.injective, fun g f => On.fixed o fun s m => ?_⟩
    obtain ⟨a, rfl⟩ | n := em (s ∈ Set.range e)
    exacts [(g.viaEmbedding_apply e a).trans (congrArg e (f a m)), g.viaEmbedding_apply_of_notMem e s n]⟩, .id L, fun _ _ => rfl⟩

end GaussianFoundations.Integers.Criterion
