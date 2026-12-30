import Gln.GaussianModel.Foundations.Galois.Roots.MostDegenerateFamily
import Gln.GaussianModel.Foundations.Galois.Roots.SparseExpectedRank

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Equiv
variable {L N Ω : Lin} {ι κ : Type} [Finite ι] [Finite κ] {R : Set Site} {𝒜 : ∀ {ι : Type} [Finite ι], N.Sub ι → Prop}

section
variable [Sited L] [Sited N] [Sited Ω]

structure IsCommutative (R : Set Site) (𝒜 : ∀ {ι : Type} [Finite ι], N.Sub ι → Prop) : Prop where
  perm_mem {ι : Type} [Finite ι] {A : N.Sub ι} {g : Perm Site} : 𝒜 A → (∀ s ∈ R, g s = s) → 𝒜 (perm g A)
  sparse {ι : Type} [Finite ι] {A : N.Sub ι} : 𝒜 A → Sparse R A
  rk_tens {ι κ : Type} [Finite ι] [Finite κ] {A : N.Sub ι} {B : N.Sub κ} {S} : 𝒜 A → 𝒜 B → On (R ∪ S) A → On (R ∪ Sᶜ) B →
    rk (A.tens B) = rk A * rk B

structure Realises (R : Set Site) (𝒜 : ∀ {ι : Type} [Finite ι], N.Sub ι → Prop) (φ : ∀ {ι : Type} [Finite ι], N.Sub ι → Ω.Sub ι) : Prop where
  map_perm {ι : Type} [Finite ι] {A : N.Sub ι} {g : Perm Site} : 𝒜 A → (∀ s ∈ R, g s = s) → φ (perm g A) = perm g (φ A)
  on {ι : Type} [Finite ι] {A : N.Sub ι} {S} : 𝒜 A → On (R ∪ S) A → On S (φ A)
  rk_eq {ι : Type} [Finite ι] {A : N.Sub ι} : 𝒜 A → rk (φ A) = rk A
  map_sup {ι : Type} [Finite ι] {A B : N.Sub ι} : 𝒜 A → 𝒜 B → 𝒜 (A ⊔ B) → 𝒜 (A ⊓ B) → φ (A ⊔ B) = φ A ⊔ φ B
  le_comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {A : N.Sub ι} {B} : 𝒜 A → 𝒜 B → A ≤ comap f B → φ A ≤ (φ B).comap f

theorem Realises.exists_fEmb {φ : ∀ {ι : Type} [Finite ι], N.Sub ι → Ω.Sub ι} (h : Realises R @𝒜 @φ) (c : R.Countable) (e : PartialRankEmbedding (On Rᶜ : Class L) N)
    (m : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, On Rᶜ X → 𝒜 (e X))
    (hp : ∀ {ι : Type} [Finite ι] {X : L.Sub ι} {g : Perm Site}, On Rᶜ X → (∀ s ∈ R, g s = s) → e (perm g X) = perm g (e X)) :
    ∃ τ : SitedFieldEmbedding L Ω, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, On Rᶜ X → τ X = φ (e X) := by
  obtain ⟨ψ, q⟩ := exists_pEmb_of_sup (P := On Rᶜ) (fun X => φ (e X)) (fun x => (h.rk_eq (m x)).trans (e.rk_eq x))
    (fun x y l => h.le_comap (m x) (m y) ((e.mono x ((On _).comap y) l).trans (e.map_comap _ y).le)) fun x y => (congrArg _ (e.map_sup x y)).trans
      (h.map_sup (m x) (m y) (e.map_sup x y ▸ m ((On _).sup x y)) (e.map_inf x y ▸ m ((On _).inf x y)))
  obtain ⟨τ, r⟩ := exists_fEmb_of_off c ψ (fun x => q x ▸ h.on (m x) (by simp)) fun {ι _ X g} x f => by
    rw [q x, q (by simpa only [g.image_compl, Site.image_of_fix f] using On.image x g), hp x f, h.map_perm (m x) f]
  exact ⟨τ, fun x => (r x).trans (q x)⟩

def Tight (𝒜 : ∀ {ι : Type} [Finite ι], N.Sub ι → Prop) (X : N.Sub κ) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : N.Sub ι⦄, 𝒜 A → Indep A X → rk (A.tens X) = rk A * rk X

namespace IsCommutative
variable (h : IsCommutative ∅ @𝒜) {A : N.Sub ι} {X : N.Sub κ}
include h

theorem le (a : 𝒜 A) : Indep A X → rk (A.tens X) ≤ rk A * rk X := fun ⟨_, x, y⟩ => h.sparse a (On.inr x) (On.inr y)

theorem tight_of (Y : N.Sub ι) (k : ∀ {ι : Type} [Finite ι] {A : N.Sub ι}, 𝒜 A → Indep A Y → rk A * rk X ≤ rk (A.tens X)) : Tight @𝒜 X := by
  refine fun _ _ A a i => (h.le a i).antisymm ?_
  obtain ⟨S, T, s, t, d, o, x⟩ := i.exists_countable
  obtain ⟨U, u, y⟩ := exists_on Y
  obtain ⟨g, f, off⟩ := exists_copy t s u d.symm
  rw [← (perm g).rk_eq (A.tens X), perm_tens, On.fixed x f]
  simpa using k (h.perm_mem a (by simp)) (On.indep (On.image o g) y off.symm)

def tight : Class N where
  Mem := Tight @𝒜
  top := by simp [Tight, mul_comm]
  inf {κ _ X Y} x y := h.tight_of (X.prod Y) fun {ι _ A} a i => by
    have i₁ : Indep A X := by rw [← map_fst_prod X Y]; exact ((Apart A).map i.symm).symm
    have i₂ : Indep A Y := by rw [← map_snd_prod X Y]; exact ((Apart A).map i.symm).symm
    have m := rk_sup_add_inf (A.tens X) (A.tens Y)
    rw [← tens_inf, inf_idem, x a i₁, y a i₂] at m
    have := (rk_mono (sup_le (tens_mono le_rfl le_sup_left) (tens_mono le_rfl le_sup_right))).trans (h.le a (i₁.sup_right i₂))
    linear_combination this - m + rk A * rk_sup_add_inf X Y
  map {κ μ _ _ f X} x := h.tight_of X fun {ι _ A} a i => by
    have k : rk (A.tens X ⊓ ker (f.right ι)) ≤ rk (A.tens (X ⊓ ker f)) := by simp [tens, right_inf, right_comap, inf_assoc]
    have m : rk ((A.tens X).map (f.right ι)) ≤ rk (A.tens (X.map f)) :=
      rk_mono (le_inf (map_le_iff.2 (inf_le_left.trans (left_le_comap A f))) (by rw [right_map]; exact map_mono _ inf_le_right))
    linear_combination k + m + h.le a (X := X ⊓ ker f) (by indep) - rk_exact (f.right ι) (A.tens X) - x a i + rk A * rk_exact f X
  comap {κ μ _ _ f X} x := h.tight_of X fun {ι _ A} a i => by
    have k := excess_comap_le₄ (f.right ι) (A.tens (map f ⊤ ⊔ X)) (A.tens X)
    have e (Y : N.Sub μ) : A.left κ ⊓ (A.tens Y).comap (f.right ι) = A.tens (Y.comap f) := by
      rw [tens, comap_inf, ← inf_assoc, inf_eq_left.2 (left_le_comap A f), ← right_comap, tens]
    have l : A.left κ ≤ (A.tens (map f ⊤ ⊔ X)).comap (f.right ι) := by
      rw [← inf_eq_left, e, top_unique (map_le_iff.1 (le_sup_left (a := map f ⊤) (b := X))), tens_top]
    replace k := (excess_mono₃ l le_rfl).trans k
    rw [excess_eq_rank_sub_rank_inf₂, e, excess_of_ge₂ (tens_mono le_rfl le_sup_right), rk_left, x a i] at k
    rw [rk_comap, exc]
    linear_combination k + h.le a (X := map f ⊤ ⊔ X) (by indep)

theorem specialise {Z : N.Sub Unit} (o : On ∅ Z) (n : Z ≠ ⊤) (z : Tight @𝒜 Z) :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (φ : ∀ {ι : Type} [Finite ι], N.Sub ι → Ω.Sub ι), Realises ∅ @𝒜 @φ ∧
      ∀ {ι : Type} [Finite ι] {A B : N.Sub ι}, 𝒜 A → 𝒜 B → A ≤ B ⊔ Z.pow ι → φ A ≤ φ B := by
  let T : Class N := tight h
  have st {ι : Type} [Finite ι] (g) {X : N.Sub ι} (x : T X) : T (perm g X) := fun _ _ A a i => by
    rw [← (perm g⁻¹).rk_eq, perm_tens]; simpa using x (h.perm_mem (g := g⁻¹) a (by simp)) (by simpa using i.perm g⁻¹)
  let _ := T.stableClassSited st
  have m {ι : Type} [Finite ι] {A : N.Sub ι} (a : 𝒜 A) : T A := fun _ _ _ b ⟨_, x, y⟩ => h.rk_tens b a (On.inr x) (On.inr y)
  have free {ι : Type} [Finite ι] {A : N.Sub ι} (a : 𝒜 A) : Free (T.toLin A (m a)) := fun _ _ X ⟨S, x, y⟩ => by
    rw [← T.rk_incl]; simpa [tens] using T.incl_mem X a ⟨S, (T.on_incl @st).2 x, (T.on_incl @st).2 y⟩
  let S : Subquot T.lin Unit := ⟨T.toLin Z z, ⊤, lt_top_iff_ne_top.2 fun e => n (congrArg (T.incl ·) e)⟩
  have hb : On ∅ S.bot := (T.on_incl @st).1 o
  let _ := subquotSited S hb (Class.top _)
  obtain ⟨Ω, _, _, ψ, good⟩ := exists_good_field S.lin
  replace good := good.comp (good_subquot S hb (Class.top _) (.inr rfl))
  refine ⟨Ω, ‹_›, ‹_›, fun A => ψ.comp S.lax (T.retract A), ⟨fun a _ => ?_, fun a o => ?_, fun a => ?_, fun a b s i => ?_, fun a b l => ?_⟩,
    fun {ι _ A B} a b l => ?_⟩ <;> beta_reduce <;> rw [T.retract_apply (m a)]
  · rw [T.retract_apply (st _ (m a))]; exact good.map_perm _ (T.toLin _ (m a))
  · exact good.on ((T.on_incl @st).1 (by simpa using o))
  · exact good.rk_eq (free a)
  · rw [T.retract_apply (m b), T.retract_apply (m s)]
    have := good.map_sup (free a) (free b) (by exact free s) (by exact free i)
    exact this
  · rw [T.retract_apply (m b)]; exact Lax.le_comap _ l
  · rw [T.retract_apply (m b)]; exact ψ.mono (S.raise_le_iff.1 (T.incl_le_iff.1 (by simpa [S.raise_lax, show S.top = ⊤ from rfl] using! l)))

end IsCommutative

theorem IsCommutative.exists_realises (h : IsCommutative R @𝒜) (c : R.Countable) :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (φ : ∀ {ι : Type} [Finite ι], N.Sub ι → Ω.Sub ι), Realises R @𝒜 @φ := by
  obtain ⟨M, _, i, b, hide⟩ := exists_hides N c
  let ℬ {ι : Type} [Finite ι] (Y : M.Sub ι) := ∃ U : Set Site, U.Countable ∧ ∀ g : Perm Site, Disjoint R (g '' U) → ∃ A, 𝒜 A ∧ b A = perm g Y
  have m {ι : Type} [Finite ι] {A : N.Sub ι} (a : 𝒜 A) : ℬ (b A) := by
    obtain ⟨T, t, d, o⟩ := exists_on_union R A
    refine ⟨T, t, fun g off => ?_⟩
    obtain ⟨k, f, e⟩ := Site.exists_glue₂ c t 1 g d (by simpa using off)
    exact ⟨_, h.perm_mem a f, (hide.map_perm A f).trans (On.congr (hide.on o) e)⟩
  have move {ι κ : Type} [Finite ι] [Finite κ] {A : N.Sub ι} {B : N.Sub κ} {X Y g S} (e : b A = perm g X) (e' : b B = perm g Y)
      (x : On (∅ ∪ S) X) (y : On (∅ ∪ Sᶜ) Y) :
      On (R ∪ g '' S) A ∧ On (R ∪ (g '' S)ᶜ) B ∧ rk (X.tens Y) = rk (A.tens B) ∧ rk X = rk A ∧ rk Y = rk B := by
    rw [← hide.on_iff c, ← hide.on_iff c, ← g.image_compl, ← b.rk_eq, ← b.rk_eq, ← b.rk_eq, ← (perm g).rk_eq (X.tens Y)]
    simpa [tens, e, e'] using And.intro x y
  have k : IsCommutative ∅ @ℬ := by
    refine ⟨fun {_ _ _ g} ⟨U, u, p⟩ _ => ⟨_, u.image g, fun k d => by simpa [perm_mul] using p (k * g) (by rwa [Perm.coe_mul, Set.image_comp])⟩, ?_, ?_⟩
    · rintro ι _ X ⟨U, u, p⟩ κ _ Y S x y
      obtain ⟨V, v, o⟩ := exists_on Y
      obtain ⟨g, d⟩ := Site.exists_disjoint (u.union v) c
      rw [Set.image_union, Set.disjoint_union_right] at d
      obtain ⟨A, a, e⟩ := p g d.1; obtain ⟨B, e'⟩ := hide.onto (On.compl (On.image o g) d.2)
      obtain ⟨x, y, q⟩ := move e e' x y
      simpa only [q] using h.sparse a x y
    · rintro ι κ _ _ X Y S ⟨U, u, p⟩ ⟨V, v, p'⟩ x y
      obtain ⟨g, d⟩ := Site.exists_disjoint (u.union v) c
      rw [Set.image_union, Set.disjoint_union_right] at d
      obtain ⟨A, a, e⟩ := p g d.1; obtain ⟨B, a', e'⟩ := p' g d.2
      obtain ⟨x, y, q⟩ := move e e' x y
      simpa only [q] using h.rk_tens a a' x y
  obtain ⟨Ω, _, _, φ, r, -⟩ := k.specialise (Z := ⊥) (by simp) (ne_of_apply_ne rk (by simp)) (by simp [Tight])
  exact ⟨Ω, _, ‹_›, fun A => φ (b A), fun a f => by rw [hide.map_perm _ f, r.map_perm (m a) (by simp)], fun a o => r.on (m a) (On.inr (hide.on o)),
    fun a => (r.rk_eq (m a)).trans (b.rk_eq _), fun a a' s i => by
      simpa using r.map_sup (m a) (m a') (by simpa using m s) (by simpa using m i),
    fun a a' l => r.le_comap (m a) (m a') (b.le_comap l)⟩

end

theorem IsCommutative.evaluate [Tensor N] (h : IsCommutative R @𝒜) (c : R.Countable) :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (j : SitedFieldEmbedding N Ω) (φ : ∀ {ι : Type} [Finite ι], N.Sub ι → Ω.Sub ι),
      Realises R (fun A => 𝒜 A ∨ On Rᶜ A) @φ ∧ ∀ {ι : Type} [Finite ι] {X : N.Sub ι}, On Rᶜ X → j X = φ X := by
  have ind {ι κ : Type} [Finite ι] [Finite κ] {A : N.Sub ι} {B : N.Sub κ} {S} (a : On Rᶜ A) (x : On (R ∪ S) A) (y : On (R ∪ Sᶜ) B) : Indep A B :=
    On.indep (On.inter a x) y (by grind)
  have k : IsCommutative R fun {ι} _ (A : N.Sub ι) => 𝒜 A ∨ On Rᶜ A :=
    ⟨fun {_ _ _ g} a f => a.imp (h.perm_mem · f) fun x => by simpa only [g.image_compl, Site.image_of_fix f] using On.image x g,
      fun a => a.elim h.sparse fun a _ _ _ _ x y => (GaussianFoundations.rk_tens (ind a x y)).le, fun a b x y => a.elim
        (fun a => b.elim (h.rk_tens a · x y) fun b => GaussianFoundations.rk_tens (ind b y (by simpa)).symm) fun a => GaussianFoundations.rk_tens (ind a x y)⟩
  obtain ⟨Ω, _, _, φ, r⟩ := k.exists_realises c
  obtain ⟨j, e⟩ := r.exists_fEmb c (.id _) .inr fun _ _ => rfl
  exact ⟨Ω, _, ‹_›, j, φ, r, e⟩

theorem specialise {A B : Lin} [Tensor A] [Tensor B] [Sited N] (α : SitedFieldEmbedding A N) (β : SitedFieldEmbedding B N) {Z : N.Sub Unit} (o : On ∅ Z) (n : Z ≠ ⊤)
    (h : ∀ (ι κ : Type) [Finite ι] [Finite κ] (S) (X : A.Sub ι) (Y : B.Sub κ), On S X → On Sᶜ Y → rk ((α X).tens (β Y)) = rk X * rk Y)
    (a : ∀ (ι : Type) [Finite ι] (X : A.Sub ι), rk (α X ⊓ Z.pow ι) = rk X * rk Z)
    (b : ∀ (ι : Type) [Finite ι] (Y : B.Sub ι), rk (β Y ⊓ Z.pow ι) = rk Y * rk Z) :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (α' : SitedFieldEmbedding A Ω) (β' : SitedFieldEmbedding B Ω), ∀ {ι : Type} [Finite ι] (X : A.Sub ι) (Y : B.Sub ι),
      (α X ≤ β Y ⊔ Z.pow ι → α' X ≤ β' Y) ∧ (β Y ≤ α X ⊔ Z.pow ι → β' Y ≤ α' X) := by
  have sp {A : Lin} [Tensor A] (α : SitedFieldEmbedding A N) {ι : Type} [Finite ι] (X : A.Sub ι) : Sparse ∅ (α X) :=
    .of_field (by simp) (α.toPartialRankEmbedding _) (A := X) (by simp) (by simp)
  have self {A : Lin} [Tensor A] (α : SitedFieldEmbedding A N) {ι κ : Type} [Finite ι] [Finite κ] {S} {X : A.Sub ι} {Y : A.Sub κ} (x : On S X) (y : On Sᶜ Y) :
      rk ((α X).tens (α Y)) = rk X * rk Y := by rw [← Tensor.rk_tens x y, ← α.rk_eq]; simp [tens]
  have k : IsCommutative ∅ fun {ι} _ (C : N.Sub ι) => (∃ X, α X = C) ∨ ∃ Y, β Y = C := by
    refine ⟨?_, by rintro ι _ _ (⟨X, rfl⟩ | ⟨X, rfl⟩) <;> apply sp, ?_⟩
    · rintro ι _ _ g (⟨X, rfl⟩ | ⟨X, rfl⟩) -; exacts [.inl ⟨_, α.map_perm ..⟩, .inr ⟨_, β.map_perm ..⟩]
    rintro ι κ _ _ _ _ S (⟨X, rfl⟩ | ⟨X, rfl⟩) (⟨Y, rfl⟩ | ⟨Y, rfl⟩) <;> simp only [Set.empty_union, SitedFieldEmbedding.on_iff, Emb.rk_eq] <;> intro x y
    exacts [self α x y, h _ _ S _ _ x y, by rw [← tens_comm, rk_reindex, h _ _ _ _ _ y (by simpa), mul_comm], self β x y]
  obtain ⟨Ω, _, _, φ, r, le⟩ := k.specialise o n (by
    rintro ι _ _ (⟨X, rfl⟩ | ⟨X, rfl⟩) - <;> rw [← rk_reindex (.prodPUnit ι), tens_unit] <;> simp [a, b])
  obtain ⟨α', e⟩ := r.exists_fEmb (by simp) (α.toPartialRankEmbedding _) (by simp) (by simp)
  obtain ⟨β', e'⟩ := r.exists_fEmb (by simp) (β.toPartialRankEmbedding _) (by simp) (by simp)
  refine ⟨Ω, _, ‹_›, α', β', fun X Y => ?_⟩
  rw [e (by simp), e' (by simp)]; exact ⟨le (by simp) (by simp), le (by simp) (by simp)⟩

end GaussianFoundations.Galois
