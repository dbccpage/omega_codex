import Gln.GaussianModel.MaassForms.RichFields.Point
import Gln.GaussianModel.MaassForms.RichFields.Subfield

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Equiv
variable {Ω Ω' Ω'' : Lin} [Sited Ω] [Sited Ω'] [Sited Ω''] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {G H T : Type*} {s : G → Type}
  [∀ g, Finite (s g)] {k k₀ F : SubField Ω} {k' : SubField Ω'} {j : PartialFieldEmb k Ω'} {A : ∀ g, Ω.Sub (s g)} {A' : ∀ g, Ω'.Sub (s g)}
  {A'' : ∀ g, Ω''.Sub (s g)} {X : Ω.Sub ι}

abbrev blockOf (A : ∀ g, Ω.Sub (s g)) (p : α → Perm Site) (g : α → G) : Ω.Sub (Σ a, s (g a)) := .sigma fun a => perm (p a) (A (g a))

theorem blockOf_mem (h : ∀ g, F (A g)) (p : α → Perm Site) (g) : F (blockOf A p g) := F.sigma fun _ => F.perm_mem _ (h _)

theorem tendsto_blockOf {l : Filter T} {B : T → ∀ g, Ω.Sub (s g)} (h : ∀ g, Tendsto (B · g) l (𝓝 (A g))) (p : α → Perm Site) (g) :
    Tendsto (fun t => blockOf (B t) p g) l (𝓝 (blockOf A p g)) := tendsto_sigma fun _ => ((perm _).continuous.tendsto _).comp (h _)

theorem continuous_rk_blockOf [TopologicalSpace G] {A : G → Ω.Sub ι} (c : Continuous A) (p : α → Perm Site) (K : Ω.Sub (Σ _ : α, ι)) :
    Continuous fun g : α → G => rk (blockOf A p g ⊓ K) :=
  continuous_rk.comp (((continuous_sigmaSub (ι := fun _ : α => ι)).comp (f := fun (g : α → G) a => perm (p a) (A (g a))) (by fun_prop)).inf
    continuous_const)

theorem PPoint.map_blockOf (x : PPoint F Ω') (h : ∀ g, F (A g)) (p : α → Perm Site) (g) : x (blockOf A p g) = blockOf (fun g => x (A g)) p g := by
  simp [blockOf, h, x.map_perm]

def SameType (j : PartialFieldEmb k Ω') (A : ∀ g, Ω.Sub (s g)) (A' : ∀ g, Ω'.Sub (s g)) : Prop :=
  ∀ ⦃α : Type⦄ [Finite α] (p : α → Perm Site) (g : α → G) (K), k K → rk (blockOf A' p g ⊓ j K) = rk (blockOf A p g ⊓ K)

structure Specialises (j : PartialFieldEmb k Ω') (A : ∀ g, Ω.Sub (s g)) (A' : ∀ g, Ω'.Sub (s g)) : Prop where
  rk_eq (g) : rk (A' g) = rk (A g)
  le {α : Type} [Finite α] (p : α → Perm Site) (g : α → G) (K) : k K → rk (blockOf A p g ⊓ K) ≤ rk (blockOf A' p g ⊓ j K)

theorem PPoint.Extends.specialises {x : PPoint F Ω'} (e : x.Extends j) (h : ∀ g, F (A g)) : Specialises j A fun g => x (A g) :=
  ⟨fun g => x.rk_eq (h g), fun p g _ c => by rw [← x.map_blockOf h, ← e.eq c]; exact x.le_rk_inf (blockOf_mem h p g) (e.le c)⟩

namespace SameType

theorem of_emb (σ : PartialFieldEmb F Ω') (l : k ≤ F) (m : ∀ g, F (A g)) (const : ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), k X → σ X = j X)
    (gen : ∀ g, σ (A g) = A' g) : SameType j A A' := fun α _ p g K c => by
  rw [← σ.rk_eq (F.inf (blockOf_mem m p g) (l c)), σ.map_inf (blockOf_mem m p g) (l c), const K c]
  simp [blockOf, m, σ.map_perm, gen]

theorem refl (k : SubField Ω) (A : ∀ g, Ω.Sub (s g)) : SameType (.refl k) A A := fun _ _ _ _ _ _ => rfl

theorem _root_.GaussianFoundations.Galois.SitedFieldEmbedding.sameType (σ : SitedFieldEmbedding Ω Ω') (k) (A : ∀ g, Ω.Sub (s g)) : SameType (σ.toPartialFieldEmb k) A fun g => σ (A g) :=
  of_emb (σ.toPartialFieldEmb ⊤) le_top (fun _ => trivial) (fun _ _ => rfl) fun _ => rfl

theorem iff_sameRanks : SameType j A A' ↔ SameRanks j.toPartialRankEmbedding (allCopies A) (allCopies A') :=
  ⟨fun h _ _ g => h (fun a => (g a).1) fun a => (g a).2, fun h _ _ p g => h fun a => (p a, g a)⟩

theorem of_pi {A : G → Ω.Sub ι} {A' : G → Ω'.Sub ι} (h : ∀ (n : ℕ) (p : Fin n → Perm Site) (g : Fin n → G) (K), k K →
    rk (.pi (fun a => perm (p a) (A' (g a))) ⊓ j K) = rk (.pi (fun a => perm (p a) (A (g a))) ⊓ K)) : SameType j A A' :=
  iff_sameRanks.2 (.of_pi (A := allCopies A) fun n _ => h n _ _)

theorem comp (h : SameType j A A') (e : H → G) : SameType j (fun h => A (e h)) fun h => A' (e h) := fun _ _ p g => h p fun a => e (g a)
theorem mono (h : SameType j A A') (l : k₀ ≤ k) : SameType (j.restrict l) A A' := fun _ _ p g K c => h p g K (l c)

theorem of_finset (h : ∀ S : Finset G, SameType j (fun g : S => A g) fun g => A' g) : SameType j A A' := fun α _ p g => by
  classical
  have := Fintype.ofFinite α
  exact h (.image g .univ) p fun a => ⟨g a, by simp⟩

theorem of_tendsto {l : Filter T} [l.NeBot] {B : T → ∀ g, Ω.Sub (s g)} {B' : T → ∀ g, Ω'.Sub (s g)} (h : ∀ t, SameType j (B t) (B' t))
    (a : ∀ g, Tendsto (B · g) l (𝓝 (A g))) (a' : ∀ g, Tendsto (B' · g) l (𝓝 (A' g))) : SameType j A A' :=
  iff_sameRanks.2 (.of_tendsto (l := l) (fun t => iff_sameRanks.1 (h t)) (fun _ => ((perm _).continuous.tendsto _).comp (a _))
    fun _ => ((perm _).continuous.tendsto _).comp (a' _))

theorem of_dense [TopologicalSpace G] {e : H → G} {A : G → Ω.Sub ι} {A' : G → Ω'.Sub ι} (d : DenseRange e) (c : Continuous A)
    (c' : Continuous A') (h : SameType j (fun h => A (e h)) fun h => A' (e h)) : SameType j A A' := fun α _ p g (K : Ω.Sub (Σ _ : α, ι)) m =>
  (DenseRange.piMap fun _ : α => d).induction_on (p := fun g => rk (blockOf A' p g ⊓ j K) = rk (blockOf A p g ⊓ K)) g
    (isClosed_eq (continuous_rk_blockOf c' ..) (continuous_rk_blockOf c ..)) fun g => h p g K m

theorem trans {j' : PartialFieldEmb k' Ω''} {j'' : PartialFieldEmb k Ω''} (h : SameType j A A') (h' : SameType j' A' A'')
    (e : ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), k X → k' (j X) ∧ j' (j X) = j'' X) : SameType j'' A A'' := fun _ _ p g K c => by
  rw [← h p g K c, ← h' p g _ (e K c).1, (e K c).2]

theorem symm {j' : PartialFieldEmb k' Ω} (h : SameType j A A') (e : ∀ {ι : Type} [Finite ι] (X : Ω'.Sub ι), k' X → k (j' X) ∧ j (j' X) = X) :
    SameType j' A' A := fun _ _ p g K c => by rw [← h p g _ (e K c).1, (e K c).2]

theorem symm' {A' : ∀ g, Ω.Sub (s g)} (h : SameType (.refl k) A A') : SameType (.refl k) A' A := h.symm fun _ c => ⟨c, rfl⟩
theorem trans' {B : ∀ g, Ω.Sub (s g)} (h : SameType (.refl k) B A) (h' : SameType j A A') : SameType j B A' := h.trans h' fun _ c => ⟨c, rfl⟩

theorem rk_eq (h : SameType j A A') (g) : rk (A' g) = rk (A g) := by
  obtain ⟨e, v⟩ := Expr.exists_gen k.toClass (fun p : Perm Site × G => s p.2) (1, g)
  simpa [v] using (iff_sameRanks.1 h).rk_eval e

theorem specialises (h : SameType j A A') : Specialises j A A' := ⟨h.rk_eq, fun p g K c => (h p g K c).ge⟩

variable [Complete Ω'] (h : SameType j A A')

include h in
theorem exists_emb : ∃ σ : PartialFieldEmb (k.adjoin A) Ω', (∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), k X → σ X = j X) ∧ ∀ g, σ (A g) = A' g := by
  have r := iff_sameRanks.1 h
  have e p g : r.extend (perm p (A g)) = perm p (A' g) := r.extend_gen (p, g)
  refine ⟨⟨r.extend.restrict (k.adjoin_toClass A).le, fun p X x => ?_⟩, fun _ => r.extend_const, fun g => by simpa using e 1 g⟩
  refine PartialRankEmbedding.ext_span (r.extend.comp ((perm p).toPartialRankEmbedding _) (by simp [← SubField.adjoin_iff_span])) ((perm p).compPEmb r.extend)
    (fun X c => ?_) (fun q => ?_) (SubField.adjoin_iff_span.1 x) <;> change r.extend (perm p _) = perm p (r.extend _)
  · simp [c, j.map_perm]
  · simp [allCopies, ← perm_mul, e]

def extend : PartialFieldEmb (k.adjoin A) Ω' := h.exists_emb.choose

@[simp] theorem extend_const (c : k X) : h.extend X = j X := h.exists_emb.choose_spec.1 X c
@[simp] theorem extend_gen (g) : h.extend (A g) = A' g := h.exists_emb.choose_spec.2 g

theorem range_extend [Complete Ω] : h.extend.range = j.range.adjoin A' := by
  simp only [PartialFieldEmb.range_adjoin, extend_gen]
  congr 1; ext; exact exists_congr fun X => and_congr_right fun c => by simp [c]

theorem continuous_extend [TopologicalSpace T] {B : T → ∀ g, Ω'.Sub (s g)} (h : ∀ t, SameType j A (B t)) (c : ∀ g, Continuous (B · g)) :
    k.adjoin A X → Continuous fun t => (h t).extend X :=
  PartialFieldEmb.continuous_adjoin _ (fun X x => by simp [x, continuous_const]) (by simpa)

end SameType

namespace Specialises

theorem of_tendsto {l : Filter T} [l.NeBot] {B : T → ∀ g, Ω.Sub (s g)} {B' : T → ∀ g, Ω'.Sub (s g)} (h : ∀ t, Specialises j (B t) (B' t))
    (a : ∀ g, Tendsto (B · g) l (𝓝 (A g))) (a' : ∀ g, Tendsto (B' · g) l (𝓝 (A' g))) : Specialises j A A' where
  rk_eq g := tendsto_nhds_unique (((continuous_rk.tendsto _).comp (a' g)).congr fun t => (h t).rk_eq g) ((continuous_rk.tendsto _).comp (a g))
  le p g K c := le_of_tendsto_of_tendsto' ((continuous_rk.tendsto _).comp ((tendsto_blockOf a p g).inf_nhds tendsto_const_nhds))
    ((continuous_rk.tendsto _).comp ((tendsto_blockOf a' p g).inf_nhds tendsto_const_nhds)) fun t => (h t).le p g K c

theorem of_dense [TopologicalSpace G] {e : H → G} {A : G → Ω.Sub ι} {A' : G → Ω'.Sub ι} (d : DenseRange e) (c : Continuous A)
    (c' : Continuous A') (h : Specialises j (fun h => A (e h)) fun h => A' (e h)) : Specialises j A A' where
  rk_eq g := d.induction_on (p := fun g => rk (A' g) = rk (A g)) g (isClosed_eq (by fun_prop) (by fun_prop)) h.rk_eq
  le {α} _ p g (K : Ω.Sub (Σ _ : α, ι)) m :=
    (DenseRange.piMap fun _ : α => d).induction_on (p := fun g => rk (blockOf A p g ⊓ K) ≤ rk (blockOf A' p g ⊓ j K)) g
      (isClosed_le (continuous_rk_blockOf c ..) (continuous_rk_blockOf c' ..)) fun g => h.le p g K m

theorem of_finset (h : ∀ S : Finset G, Specialises j (fun g : S => A g) fun g => A' g) : Specialises j A A' where
  rk_eq g := (h {g}).rk_eq ⟨g, by simp⟩
  le {α} _ p g := by
    classical
    have := Fintype.ofFinite α
    exact (h (.image g .univ)).le p fun a => ⟨g a, by simp⟩

section
variable (h : Specialises j A A')
include h

theorem comp (e : H → G) : Specialises j (fun h => A (e h)) fun h => A' (e h) := ⟨fun _ => h.rk_eq _, fun p g => h.le p fun a => e (g a)⟩
theorem mono (l : k₀ ≤ k) : Specialises (j.restrict l) A A' := ⟨h.rk_eq, fun p g K c => h.le p g K (l c)⟩

theorem trans {j' : PartialFieldEmb k' Ω''} {j'' : PartialFieldEmb k Ω''} (h' : Specialises j' A' A'')
    (e : ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), k X → k' (j X) ∧ j' (j X) = j'' X) : Specialises j'' A A'' :=
  ⟨fun g => (h'.rk_eq g).trans (h.rk_eq g), fun p g K c => (h.le p g K c).trans ((e K c).2 ▸ h'.le p g _ (e K c).1)⟩

theorem antisymm {j' : PartialFieldEmb k' Ω} (h' : Specialises j' A' A) (e : ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), k X → k' (j X) ∧ j' (j X) = X) :
    SameType j A A' := fun _ _ p g K c => (h.le p g K c).antisymm' ((h'.le p g _ (e K c).1).trans (by rw [(e K c).2]))

theorem rk_blockOf (p : α → Perm Site) (g) : rk (blockOf A' p g) = rk (blockOf A p g) := by
  have := Fintype.ofFinite α
  simp [h.rk_eq]

theorem rk_image_le (p : α → Perm Site) (g : α → G) {f : Ω.Map (Σ a, s (g a)) κ} (m : k.HasMap f) :
    rk ((j.onMap f).image (blockOf A' p g)) ≤ rk (f.image (blockOf A p g)) := by
  have := h.le p g f.ker (m.preimage k.bot)
  rw [j.map_preimage m k.bot, j.map_bot] at this
  rw [Lin.Map.rk_image, Lin.Map.rk_image, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, h.rk_blockOf]; linarith

theorem le_prod (p q : Perm Site) (a b : G) {K} (c : k K) :
    rk ((perm p (A a)).prod (perm q (A b)) ⊓ K) ≤ rk ((perm p (A' a)).prod (perm q (A' b)) ⊓ j K) := by
  let e : s a ⊕ s b ≃ Σ i : Bool, s (cond i b a) :=
    ⟨Sum.elim (⟨false, ·⟩) (⟨true, ·⟩), fun | ⟨false, x⟩ => .inl x | ⟨true, x⟩ => .inr x, by rintro (_ | _) <;> rfl, by rintro ⟨_ | _, _⟩ <;> rfl⟩
  have v {L : Lin} [Sited L] (A : ∀ g, L.Sub (s g)) (K) :
      rk (blockOf A (cond · q p) (cond · b a) ⊓ reindex e K) = rk ((perm p (A a)).prod (perm q (A b)) ⊓ K) := by
    rw [← rk_reindex e]; congr 1; ext
    simp only [Lin.Sub.mem_inf, Lin.Sub.mem_sigma, mem_reindex, Lin.Sub.mem_prod, Bool.forall_bool]; rfl
  rw [← v, ← v, ← j.map_reindex e c]; exact h.le _ _ _ (k.reindex c)

theorem excess_map_perm_le (p q : Perm Site) {a b : G} (f : Mat (s a) (s b)) :
    exc ((perm p (A' a)).map f) (perm q (A' b)) ≤ exc ((perm p (A a)).map f) (perm q (A b)) := by
  have v {L : Lin} [Ranked L] (X : L.Sub (s a)) (Y) : exc (X.map f) Y = rk X - rk (X.prod Y ⊓ ker (f.comp .fst + .snd)) := by
    have e : (X.prod Y).map (f.comp .fst + .snd) = X.map f ⊔ Y := by
      ext z; rw [Lin.Sub.mem_sup]
      exact ⟨fun ⟨x, m, e⟩ => ⟨_, ⟨_, m.1, rfl⟩, _, m.2, by simpa using e⟩,
        fun ⟨_, ⟨x, m, e⟩, y, n, e'⟩ => ⟨Sum.elim x y, Lin.Sub.mem_prod.2 ⟨m, n⟩, by simpa [← e] using e'⟩⟩
    have := rk_exact (f.comp .fst + .snd) (X.prod Y)
    rw [e, rk_prod] at this; rw [exc]; linarith
  have := h.le_prod p q a b (K := ker (f.comp .fst + .snd)) (k.comap k.bot)
  rw [j.map_comap _ k.bot, j.map_bot] at this
  rw [v, v, Emb.rk_eq, Emb.rk_eq, h.rk_eq]; linarith

protected theorem on {S : Set Site} {g} : On S (A g) → On S (A' g) := fun ⟨T, l, c, e⟩ =>
  ⟨T, l, c, fun p f => eq_of_le_of_rk_le (excess_eq_zero₂.1 (le_antisymm (by simpa [e p f] using h.excess_map_perm_le p 1 (a := g) (b := g) 1) (exc_nonneg ..)))
    (by simp)⟩

end

variable {A : G → Ω.Sub ι} {A' : G → Ω'.Sub ι} (h : Specialises j A A')
include h

theorem excess_specialisation_le₂ (a b) : exc (A' a) (A' b) ≤ exc (A a) (A b) := by simpa using h.excess_map_perm_le 1 1 (a := a) (b := b) (1 : Mat ι ι)
theorem dist_le (a b) : dist (A' a) (A' b) ≤ dist (A a) (A b) := add_le_add (h.excess_specialisation_le₂ a b) (h.excess_specialisation_le₂ b a)

protected theorem continuous [TopologicalSpace G] (c : Continuous A) : Continuous A' :=
  Metric.continuous_iff'.2 fun a ε pos => (Metric.continuous_iff'.1 c a ε pos).mono fun b => (h.dist_le b a).trans_lt

theorem le_pi (p : α → Perm Site) (g : α → G) {K} (c : k K) :
    rk (.pi (fun a => perm (p a) (A (g a))) ⊓ K) ≤ rk (.pi (fun a => perm (p a) (A' (g a))) ⊓ j K) := by
  let e := (sigmaEquivProd α ι).symm
  have v {L : Lin} [Sited L] (A : G → L.Sub ι) (K) : rk (blockOf A p g ⊓ reindex e K) = rk (.pi (fun a => perm (p a) (A (g a))) ⊓ K) := by
    rw [← rk_reindex e]; congr 1; ext; simp [e]
  rw [← v, ← v, ← j.map_reindex e c]; exact h.le p g _ (k.reindex c)

omit h in
theorem of_pi (r : ∀ g, rk (A' g) = rk (A g)) (h : ∀ (n : ℕ) (p : Fin n → Perm Site) (g : Fin n → G) (K), k K →
    rk (.pi (fun a => perm (p a) (A (g a))) ⊓ K) ≤ rk (.pi (fun a => perm (p a) (A' (g a))) ⊓ j K)) : Specialises j A A' := by
  refine ⟨r, fun {α} _ p g (K : Ω.Sub (Σ _ : α, ι)) c => ?_⟩
  obtain ⟨n, i, e, w⟩ := exists_sigma_eq_pi α ι
  have v {L : Lin} [Sited L] (A : G → L.Sub ι) (K) :
      rk (blockOf A p g ⊓ K) = rk (.pi (fun a => perm (p (i a)) (A (g (i a)))) ⊓ reindex e.symm K) := by
    rw [← rk_reindex e, blockOf, w]; congr 1; ext; simp
  rw [v, v, ← j.map_reindex _ c]; exact h _ _ _ _ (k.reindex c)

end Specialises
end Maass
