import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
section

namespace ChangeOfWeight.CommutingOperatorCoinvariants

section
variable {R : Type} [CommRing R] {ι : Type} (w : ι → R)

def memAugmentationSpan {V : Type} [AddCommGroup V] [Module R V] (S : Finset ι) (x : V) : Prop :=
  ∃ b : ι → V, x = ∑ k ∈ S, (w k - 1) • b k

def geometricNormElement (M : ℕ) (l : ι) : R := ∑ i ∈ Finset.range M, w l ^ i

def firstHomologyVanishesAt (M : ℕ) {V : Type} [AddCommGroup V] [Module R V] (S : Finset ι) (l : ι) : Prop :=
  ∀ x : V, memAugmentationSpan w S ((w l - 1) • x) → ∃ c : V, memAugmentationSpan w S (x - geometricNormElement w M l • c)

def firstHomologyVanishesAll (M : ℕ) (V : Type) [AddCommGroup V] [Module R V] : Prop :=
  ∀ (S : Finset ι) (l : ι), l ∉ S → firstHomologyVanishesAt w M (V := V) S l

variable {w}
variable {V V' V'' : Type} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
  [AddCommGroup V''] [Module R V'']

theorem memAugmentationSpan_zero (S : Finset ι) : memAugmentationSpan w S (0 : V) := ⟨0, by simp⟩

theorem memAugmentationSpan_add {S : Finset ι} {x y : V} (hx : memAugmentationSpan w S x) (hy : memAugmentationSpan w S y) : memAugmentationSpan w S (x + y) := by
  obtain ⟨b, rfl⟩ := hx
  obtain ⟨c, rfl⟩ := hy
  exact ⟨b + c, by simp [smul_add, Finset.sum_add_distrib]⟩

theorem memAugmentationSpan_neg {S : Finset ι} {x : V} (hx : memAugmentationSpan w S x) : memAugmentationSpan w S (-x) := by
  obtain ⟨b, rfl⟩ := hx
  exact ⟨-b, by simp [smul_neg, Finset.sum_neg_distrib]⟩

theorem memAugmentationSpan_sub {S : Finset ι} {x y : V} (hx : memAugmentationSpan w S x) (hy : memAugmentationSpan w S y) : memAugmentationSpan w S (x - y) := by
  rw [sub_eq_add_neg]
  exact memAugmentationSpan_add hx (memAugmentationSpan_neg hy)

theorem memAugmentationSpan_smul (r : R) {S : Finset ι} {x : V} (hx : memAugmentationSpan w S x) : memAugmentationSpan w S (r • x) := by
  obtain ⟨b, rfl⟩ := hx
  refine ⟨fun k => r • b k, ?_⟩
  exact (map_sum (DistribSMul.toAddMonoidHom V r) _ _).trans
    (Finset.sum_congr rfl fun k _ => smul_comm _ _ _)

theorem memAugmentationSpan_map (g : V →ₗ[R] V') {S : Finset ι} {x : V} (hx : memAugmentationSpan w S x) : memAugmentationSpan w S (g x) := by
  obtain ⟨b, rfl⟩ := hx
  exact ⟨fun k => g (b k), by simp [map_sum, map_smul]⟩

theorem memAugmentationSpan_lift (g : V →ₗ[R] V') (hg : Function.Surjective g) {S : Finset ι} {y : V'}
    (hy : memAugmentationSpan w S y) : ∃ x, memAugmentationSpan w S x ∧ g x = y := by
  obtain ⟨b, rfl⟩ := hy
  choose b' hb' using fun k => hg (b k)
  exact ⟨_, ⟨b', rfl⟩, by simp [map_sum, map_smul, hb']⟩

theorem memAugmentationSpan_insert [DecidableEq ι] {S : Finset ι} {l : ι} (hl : l ∉ S) {x : V} :
    memAugmentationSpan w (insert l S) x ↔ ∃ y j, memAugmentationSpan w S j ∧ x = (w l - 1) • y + j := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b l, _, ⟨b, rfl⟩, Finset.sum_insert hl⟩
  · rintro ⟨y, j, ⟨b, rfl⟩, rfl⟩
    refine ⟨Function.update b l y, ?_⟩
    rw [Finset.sum_insert hl, Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (by rintro rfl; exact hl hk)]

theorem memAugmentationSpan_empty {x : V} (h : memAugmentationSpan w (∅ : Finset ι) x) : x = 0 := by
  obtain ⟨b, rfl⟩ := h
  simp

theorem nrm_kill {M : ℕ} {l : ι} {c : V} (hw : w l ^ M • c = c) : (w l - 1) • (geometricNormElement w M l • c) = 0 := by
  rw [smul_smul, geometricNormElement, mul_geom_sum, sub_smul, hw, one_smul, sub_self]

end
end ChangeOfWeight.CommutingOperatorCoinvariants
end
section

namespace ChangeOfWeight.CommutingOperatorCoinvariants

section
variable {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] {w : ι → R}
variable {V V' V'' : Type} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
  [AddCommGroup V''] [Module R V'']

theorem inj_step (f : V' →ₗ[R] V) (g : V →ₗ[R] V'') (hg : Function.Surjective g)
    (hgf : ∀ a, g (f a) = 0) (hex : ∀ y, g y = 0 → ∃ a, f a = y) {M : ℕ} {S : Finset ι} {l : ι}
    (hw : ∀ v : V, w l ^ M • v = v) (hl : l ∉ S) (hS : ∀ v, memAugmentationSpan w S (f v) → memAugmentationSpan w S v)
    (hG : firstHomologyVanishesAt w M (V := V'') S l) : ∀ v, memAugmentationSpan w (insert l S) (f v) → memAugmentationSpan w (insert l S) v := by
  intro v hv
  obtain ⟨b, j, hj, hbj⟩ := (memAugmentationSpan_insert hl).1 hv
  have h1 : memAugmentationSpan w S ((w l - 1) • g b) := by
    have e : (w l - 1) • g b = - g j := by
      have := congrArg g hbj
      rw [map_add, map_smul, hgf] at this
      exact eq_neg_of_add_eq_zero_left this.symm
    rw [e]
    exact memAugmentationSpan_neg (memAugmentationSpan_map g hj)
  obtain ⟨c'', hc''⟩ := hG _ h1
  obtain ⟨c, rfl⟩ := hg c''
  rw [← map_smul, ← map_sub] at hc''
  obtain ⟨j', hj', hgj'⟩ := memAugmentationSpan_lift g hg hc''
  obtain ⟨a', ha'⟩ := hex (b - geometricNormElement w M l • c - j') (by rw [map_sub, hgj', sub_self])
  have key : f (v - (w l - 1) • a') = (w l - 1) • j' + j := by
    rw [map_sub, map_smul, ha', hbj, smul_sub, smul_sub, nrm_kill (hw c)]
    abel
  have h2 := hS _ (key ▸ memAugmentationSpan_add (memAugmentationSpan_smul _ hj') hj)
  refine (memAugmentationSpan_insert hl).2 ⟨a', _, h2, ?_⟩
  abel

theorem inj_all (f : V' →ₗ[R] V) (g : V →ₗ[R] V'') (hf : Function.Injective f) (hg : Function.Surjective g)
    (hgf : ∀ a, g (f a) = 0) (hex : ∀ y, g y = 0 → ∃ a, f a = y) {M : ℕ} (hw : ∀ i (v : V), w i ^ M • v = v)
    (hG : firstHomologyVanishesAll w M V'') (S : Finset ι) : ∀ v, memAugmentationSpan w S (f v) → memAugmentationSpan w S v := by
  induction S using Finset.induction_on with
  | empty =>
    intro v hv
    have : v = 0 := hf (by rw [memAugmentationSpan_empty hv, map_zero])
    rw [this]
    exact memAugmentationSpan_zero _
  | insert l S hl ih => exact inj_step f g hg hgf hex (hw l) hl ih (hG S l hl)

theorem good_ext (f : V' →ₗ[R] V) (g : V →ₗ[R] V'') (hf : Function.Injective f) (hg : Function.Surjective g)
    (hgf : ∀ a, g (f a) = 0) (hex : ∀ y, g y = 0 → ∃ a, f a = y) {M : ℕ} (hw : ∀ i (v : V), w i ^ M • v = v)
    (h' : firstHomologyVanishesAll w M V') (h'' : firstHomologyVanishesAll w M V'') : firstHomologyVanishesAll w M V := by
  intro S l hl x hx
  have hS := inj_all f g hf hg hgf hex hw h'' S
  have hx'' : memAugmentationSpan w S ((w l - 1) • g x) := by rw [← map_smul]; exact memAugmentationSpan_map g hx
  obtain ⟨c'', hc''⟩ := h'' S l hl _ hx''
  obtain ⟨c, rfl⟩ := hg c''
  rw [← map_smul, ← map_sub] at hc''
  obtain ⟨j, hj, hgj⟩ := memAugmentationSpan_lift g hg hc''
  obtain ⟨a, ha⟩ := hex (x - geometricNormElement w M l • c - j) (by rw [map_sub, hgj, sub_self])
  have e : f ((w l - 1) • a) = (w l - 1) • x - (w l - 1) • j := by
    rw [map_smul, ha, smul_sub, smul_sub, nrm_kill (hw l c)]
    abel
  have ha2 := hS _ (e ▸ memAugmentationSpan_sub hx (memAugmentationSpan_smul _ hj))
  obtain ⟨c', hc'⟩ := h' S l hl a ha2
  refine ⟨f c' + c, ?_⟩
  have e2 : x - geometricNormElement w M l • (f c' + c) = f (a - geometricNormElement w M l • c') + j := by
    rw [map_sub, map_smul, ha, smul_add]
    abel
  rw [e2]
  exact memAugmentationSpan_add (memAugmentationSpan_map f hc') hj

end
end ChangeOfWeight.CommutingOperatorCoinvariants
end
