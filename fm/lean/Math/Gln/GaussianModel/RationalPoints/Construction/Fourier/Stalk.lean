import Gln.GaussianModel.RationalPoints.Elliptic.Subbundles
import Gln.GaussianModel.RationalPoints.Elliptic.Algebra.Irreducibility

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Variety
variable {k : Type} [Field k] {ι κ X Y : Type} [Variety k X] [Variety k Y] {p : X} {f g a b : X → k} {d : Idx X →₀ ℕ}

def zariski (p : X) : Filter X where
  sets := {S | ∃ d b, IsForm d b ∧ b p ≠ 0 ∧ ∀ q, b q ≠ 0 → q ∈ S}
  univ_sets := ⟨_, _, .const 1, by simp⟩
  sets_of_superset := fun ⟨d, b, h, n, e⟩ l => ⟨d, b, h, n, fun q m => l (e q m)⟩
  inter_sets := fun ⟨_, _, h, n, e⟩ ⟨_, _, h', n', e'⟩ =>
    ⟨_, _, h.mul h', mul_ne_zero n n', fun q m => ⟨e q (left_ne_zero_of_mul m), e' q (right_ne_zero_of_mul m)⟩⟩

theorem _root_.GaussianFoundations.Points.IsForm.zariski (h : IsForm d b) (n : b p ≠ 0) : ∀ᶠ q in zariski p, b q ≠ 0 := ⟨d, b, h, n, fun _ => id⟩
theorem zariski_self {P : X → Prop} (h : ∀ᶠ q in zariski p, P q) : P p := let ⟨_, _, _, n, e⟩ := h; e p n

def stalk (p : X) : Subalgebra k (X → k) where
  carrier := {f | ∃ d b, IsForm d b ∧ b p ≠ 0 ∧ IsForm d fun q => b q * f q}
  mul_mem' := fun ⟨_, _, h, n, e⟩ ⟨_, _, h', n', e'⟩ => ⟨_, _, h.mul h', mul_ne_zero n n', (e.mul e').congr fun q => by simp; ring⟩
  add_mem' := fun ⟨_, _, h, n, e⟩ ⟨_, _, h', n', e'⟩ => ⟨_, _, h.mul h', mul_ne_zero n n', ((e.mul h').add (h.mul e')).congr fun q => by simp; ring⟩
  algebraMap_mem' c := ⟨_, _, .const 1, by simp, (IsForm.const c).congr (by simp)⟩

theorem stalk_congr (h : f ∈ stalk p) (e : ∀ᶠ q in zariski p, f q = g q) : g ∈ stalk p := by
  obtain ⟨_, b, h, n, s⟩ := h; obtain ⟨_, c, h', n', e⟩ := e
  refine ⟨_, _, h.mul h', mul_ne_zero n n', (s.mul h').congr fun q => ?_⟩
  have : c q ≠ 0 → f q = g q := e q
  grind

theorem div_mem_stalk (h : IsForm d a) (h' : IsForm d b) (n : b p ≠ 0) : (fun q => a q / b q) ∈ stalk p :=
  ⟨_, _, h'.mul h', mul_ne_zero n n, (h.mul h').congr fun q => by grind⟩

theorem near_of_mem_stalk (h : f ∈ stalk p) (n : f p ≠ 0) : ∀ᶠ q in zariski p, f q ≠ 0 :=
  let ⟨_, _, _, m, s⟩ := h; (s.zariski (mul_ne_zero m n)).mono fun _ => right_ne_zero_of_mul

theorem inv_mem_stalk (h : f ∈ stalk p) (n : f p ≠ 0) : f⁻¹ ∈ stalk p := by
  obtain ⟨_, b, h, m, s⟩ := h
  exact stalk_congr (div_mem_stalk h s (mul_ne_zero m n)) ((h.zariski m).mono fun q m => by simp [m, div_mul_cancel_left₀])

structure IsFrame [Finite ι] (u : X → ι → k) : Prop where
  ne (q : X) : u q ≠ 0
  bundle : Subbundle fun p => k ∙ u p

variable [Ground k] [Finite ι] [Finite κ] {u : X → ι → k} {φ : Y → X}

theorem _root_.GaussianFoundations.Points.Homog.isFrame (h : Homog u) (n : ∀ p, u p ≠ 0) : IsFrame u := ⟨n, .span h n⟩

namespace IsFrame

theorem comp (h : IsFrame u) (m : Morphism φ) : IsFrame fun p => u (φ p) := ⟨fun _ => h.ne _, m.pull h.bundle⟩
omit [Ground k] in
theorem exists_ne (h : IsFrame u) (p) : ∃ i, u p i ≠ 0 := Function.ne_iff.1 (h.ne p)

theorem exists_homog (h : IsFrame u) (p) : ∃ m : X → k, m p ≠ 0 ∧ Homog fun q i => m q * u q i := by
  obtain ⟨N, n, v, f, e⟩ := h.bundle.exists_span.exists
  obtain ⟨b, hb⟩ : ∃ b, v b p ≠ 0 := by
    by_contra! z
    exact h.ne p (Submodule.span_singleton_eq_bot.1 ((e p).trans (Submodule.span_eq_bot.2 (by simp [z]))))
  choose m hm using fun q => Submodule.mem_span_singleton.1 ((e q).ge (Submodule.subset_span ⟨b, rfl⟩))
  exact ⟨m, fun z => hb ((hm p).symm.trans (by simp [z])), _, fun i => (f b i).congr fun q => (congrFun (hm q) i).symm⟩

theorem div_mem (h : IsFrame u) {j} (n : u p j ≠ 0) (i) : (fun q => u q i / u q j) ∈ stalk p := by
  obtain ⟨m, z, d, f⟩ := h.exists_homog p
  exact stalk_congr (div_mem_stalk (f i) (f j) (mul_ne_zero z n)) (((f j).zariski (mul_ne_zero z n)).mono fun q z => by grind)

theorem of_stalk (n : ∀ p, u p ≠ 0) (h : ∀ p, ∃ m : X → k, m p ≠ 0 ∧ ∀ i, (fun q => m q * u q i) ∈ stalk p) : IsFrame u := by
  classical
  have := Fintype.ofFinite ι
  have (p : X) : ∃ m : X → k, m p ≠ 0 ∧ Homog fun q => m q • u q := by
    obtain ⟨m, z, s⟩ := h p
    choose d b f n e using s
    refine ⟨fun q => (∏ i, b i q) * m q, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n i) z, ∑ i, d i, fun i => ?_⟩
    refine (((e i).mul (.prod (s := Finset.univ.erase i) fun j _ => f j)).cast (Finset.add_sum_erase _ _ (by simp))).congr fun q => ?_
    simp only [← Finset.mul_prod_erase _ (b · q) (Finset.mem_univ i), Pi.smul_apply, smul_eq_mul]; ring
  choose m z f using this
  refine ⟨n, .of_span f (fun p => le_antisymm ?_ ?_) fun p q => by rw [finrank_span_singleton (n p), finrank_span_singleton (n q)]⟩
  · rw [← Submodule.span_singleton_smul_eq (z p).isUnit]; exact Submodule.span_mono (by simp)
  · exact Submodule.span_le.2 (Set.range_subset_iff.2 fun q => Submodule.mem_span_singleton.2 ⟨_, rfl⟩)

end IsFrame

private theorem div_comp (h : IsForm d a) (h' : IsForm d b) (m : Morphism φ) {p} (n : b (φ p) ≠ 0) :
    (fun q => a (φ q) / b (φ q)) ∈ stalk p := by
  classical
  have := Fintype.ofFinite (Idx X)
  let u (q : X) : Bool ⊕ (Idx X → Fin 2) → k := Sum.elim (fun i => if i then a q else b q) fun c => ∏ j, pen (proj q j) (c j) ^ d j
  have f : IsFrame u := Homog.isFrame ⟨d, by
    rintro ((_ | _) | c)
    exacts [h', h, (IsForm.prod fun j _ => (IsForm.pen j (c j)).pow (d j)).cast (by simp)]⟩ fun q z => by
      choose c e using fun j => exists_pencil_eq_one (proj q j)
      simpa [u, e] using congrFun z (.inr c)
  exact (f.comp m).div_mem (j := .inl false) n (.inl true)

theorem _root_.GaussianFoundations.Points.Morphism.tendsto (m : Morphism φ) (p) : Tendsto φ (zariski p) (zariski (φ p)) := fun _ ⟨_, _, h, n, e⟩ =>
  (near_of_mem_stalk (div_comp h h m n) (div_ne_zero n n)).mono fun _ z => e _ (div_ne_zero_iff.1 z).1

theorem comp_mem_stalk (m : Morphism φ) {p} (h : f ∈ stalk (φ p)) : (fun q => f (φ q)) ∈ stalk p :=
  let ⟨_, _, h, n, s⟩ := h; stalk_congr (div_comp s h m n) (((m.tendsto p).eventually (h.zariski n)).mono fun q z => by simp [z])

end GaussianFoundations.Points.Construction
