import Gln.GaussianModel.TensorProducts.LocalCalculus.NegligibleClasses

noncomputable section
namespace GaussianTensorProducts
open Grand.Limit Finset

structure Polar.Need (P : Type) where
  K : P → ℝ
  δ : ℝ
  F : Set ((P → ℝ) × (P → ℝ))

open Polar
variable {I P ι : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R : ι → ℝ}

instance : Preorder (Need P) where
  le r s := IsConvex (fun p => s.K p - r.K p) ∧ r.δ ≤ s.δ ∧ r.F ⊆ s.F
  le_refl _ := ⟨by simpa using IsConvex.zero, le_rfl, le_rfl⟩
  le_trans _ _ _ a b := ⟨(b.1.add a.1).congr (by simp), a.2.1.trans b.2.1, a.2.2.trans b.2.2⟩

namespace Theory
variable (𝒯 : Theory R P)

structure Needs (r : ι → Need P) : Prop where
  standard : 𝒯.Standard fun i => (r i).K
  small : Negligible R fun i => (r i).δ
  nonneg (i) : 0 ≤ (r i).δ
  flat : (𝒯.full.comp (Sigma.fst (β := fun i => (r i).F))).IsFlat (·.2.1.1) (·.2.1.2)

def Ever (C : ι → Need P → Prop) : Prop := ∃ r, 𝒯.Needs r ∧ ∀ i, ∀ s ≥ r i, C i s

variable {𝒯} {C D : ι → Need P → Prop} {u A Y : ι → P → ℝ}

theorem IsFlat.toFull (h : 𝒯.IsFlat A Y) : 𝒯.full.IsFlat A Y := ⟨h.1.full, h.2, h.3⟩

theorem flat_of_cover {κ : Type} {e : κ → ι} {A Y : κ → P → ℝ} {F : ι → Set ((P → ℝ) × (P → ℝ))} (h : (𝒯.full.comp e).IsFlat A Y)
    (c : ∀ i, ∀ f ∈ F i, ∃ k, e k = i ∧ (A k, Y k) = f) : (𝒯.full.comp (Sigma.fst (β := fun i => F i))).IsFlat (·.2.1.1) (·.2.1.2) := by
  choose k a b using fun x : Σ i, F i => c x.1 _ x.2.2
  simp only [← b]
  exact funext a ▸ (h.comp k : (𝒯.full.comp fun x => e (k x)).IsFlat _ _)

theorem Standard.needs {K δ} (h : 𝒯.Standard K) (e : Negligible R δ) (z : ∀ i, 0 ≤ δ i) : 𝒯.Needs fun i => ⟨K i, δ i, ∅⟩ :=
  ⟨h, e, z, Actual.zero.congr fun x => x.2.2.elim, fun x => x.2.2.elim, _, .zero, fun x => x.2.2.elim⟩

namespace Ever

theorem mono : 𝒯.Ever C → (∀ i r, C i r → D i r) → 𝒯.Ever D | ⟨r, h, c⟩, l => ⟨r, h, fun i s m => l i s (c i s m)⟩
theorem out : 𝒯.Ever C → ∃ r, 𝒯.Needs r ∧ ∀ i, C i (r i) | ⟨r, h, c⟩ => ⟨r, h, fun i => c i _ le_rfl⟩

theorem tolerance {δ : ι → ℝ} (h : Negligible R δ) : 𝒯.Ever fun i r => δ i ≤ r.δ :=
  ⟨_, Standard.zero.needs h.abs fun _ => abs_nonneg _, fun _ _ l => le_of_abs_le l.2.1⟩

theorem of_forall (h : ∀ i r, C i r) : 𝒯.Ever C := (tolerance .zero).mono fun i r _ => h i r

theorem and : 𝒯.Ever C → 𝒯.Ever D → 𝒯.Ever fun i r => C i r ∧ D i r := by
  rintro ⟨r, h, c⟩ ⟨s, k, d⟩
  refine ⟨fun i => ⟨fun p => (r i).K p + (s i).K p, (r i).δ + (s i).δ, (r i).F ∪ (s i).F⟩, ⟨h.1.add k.1, h.2.add k.2, fun i => add_nonneg (h.3 i) (k.3 i), ?_⟩,
    fun i t l => ⟨c i t (le_trans ⟨by simpa using k.1.1 i, by simpa using k.3 i, by simp⟩ l), d i t (le_trans ⟨by simpa using h.1.1 i, by simpa using h.3 i, by simp⟩ l)⟩⟩
  obtain ⟨⟨Q, b, x⟩, Q', b', x'⟩ := And.intro h.4.1.normed k.4.1.normed
  obtain ⟨⟨M, b, -, l⟩, M', b', -, l'⟩ := And.intro (b.exists_uniform Sigma.fst) (b'.exists_uniform Sigma.fst)
  obtain ⟨⟨δ, e, y⟩, δ', e', y'⟩ := And.intro h.4.3 k.4.3
  obtain ⟨⟨ε, e, -, m⟩, ε', e', -, m'⟩ := And.intro (e.exists_uniform Sigma.fst) (e'.exists_uniform Sigma.fst)
  have dom {u : P → ℝ} {a b} (h : DominatedSizeLE u a) (l : a ≤ b) : DominatedSizeLE u b := ⟨h.1.mono l, h.2.imp fun _ => .imp_left (·.mono l)⟩
  refine ⟨Normed.actual ⟨_, (b.max b').comp Sigma.fst, ?_⟩ (𝒯.comp Sigma.fst), ?_, _, (e.max e').comp Sigma.fst, ?_⟩ <;> rintro ⟨i, f, u | u⟩
  · exact dom (x ⟨i, f, u⟩) (le_max_of_le_left (le_of_abs_le (l ⟨i, f, u⟩)))
  · exact dom (x' ⟨i, f, u⟩) (le_max_of_le_right (le_of_abs_le (l' ⟨i, f, u⟩)))
  · exact h.4.2 ⟨i, f, u⟩
  · exact k.4.2 ⟨i, f, u⟩
  · exact fun Z k H a b c d e g => (y ⟨i, f, u⟩ Z k H a b c d e g).trans (le_max_of_le_left (le_of_abs_le (m ⟨i, f, u⟩)))
  · exact fun Z k H a b c d e g => (y' ⟨i, f, u⟩ Z k H a b c d e g).trans (le_max_of_le_right (le_of_abs_le (m' ⟨i, f, u⟩)))

theorem all {J : Type} [Fintype J] {C : J → ι → Need P → Prop} (h : ∀ j, 𝒯.Ever (C j)) : 𝒯.Ever fun i r => ∀ j, C j i r := by
  suffices ∀ s : Finset J, 𝒯.Ever fun i r => ∀ j ∈ s, C j i r by simpa using this univ
  intro s
  induction s using cons_induction with
  | empty => exact of_forall (by simp)
  | cons j s _ ih => simpa only [forall_mem_cons] using (h j).and ih

theorem terms {A : ι → Type} {s : ∀ i, Finset (A i)} {C} (b : Bounded R fun i => (#(s i) : ℝ)) :
    (𝒯.terms s).Ever C → 𝒯.Ever fun i r => ∀ a : s i, C ⟨i, a⟩ r := by
  classical
  rintro ⟨r, h, c⟩
  obtain ⟨δ, e, z, l⟩ := h.2.exists_uniform Sigma.fst
  refine ⟨fun i => ⟨fun p => ∑ a : s i, (r ⟨i, a⟩).K p, δ i, ⋃ a, (r ⟨i, a⟩).F⟩,
    ⟨.sum_finset (s := fun i => (univ : Finset (s i))) (by simpa using b) (h.1.comp fun x : Σ i, (univ : Finset (s i)) => ⟨x.1, x.2⟩), e, fun i => (z i).le,
      flat_of_cover (e := fun x : Σ k, (r k).F => x.1.1) h.4 fun i f m => let ⟨a, m⟩ := Set.mem_iUnion.1 m; ⟨⟨⟨i, a⟩, f, m⟩, rfl, rfl⟩⟩,
    fun i t m a => c _ t (le_trans ⟨?_, le_of_abs_le (l ⟨i, a⟩), Set.subset_iUnion (fun a => (r ⟨i, a⟩).F) a⟩ m)⟩
  exact (IsConvex.sum (s := univ.erase a) fun a _ => h.1.1 ⟨i, a⟩).congr fun p => sum_erase_eq_sub (mem_univ a)

end Ever

theorem Actual.ever (h : 𝒯.Actual u) : 𝒯.Ever fun i r => Dominates r.K (u i) :=
  let ⟨_, k, d⟩ := h.2; ⟨_, k.needs .zero fun _ => le_rfl, fun i _ l => (d i).mono l.1⟩

theorem IsFlat.ever (h : 𝒯.IsFlat A Y) : 𝒯.Ever fun i r => (A i, Y i) ∈ r.F :=
  ⟨fun i => ⟨fun _ => 0, 0, {(A i, Y i)}⟩, ⟨.zero, .zero, fun _ => le_rfl, flat_of_cover (e := id) h.toFull fun i _ m => ⟨i, rfl, m.symm⟩⟩, fun _ _ l => l.2.2 rfl⟩

end Theory
end GaussianTensorProducts
