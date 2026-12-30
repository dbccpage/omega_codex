import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HullAtDepth

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Finite ι] {w : Weight P} {M J : K.Mod ι} {A : P → K.Sub ι} {θ Λ : ℝ}

namespace Weight
namespace IsLenMinimiser

theorem span_eq {B : P → K.Mod ι} (h : w.IsLenMinimiser Λ M B J) : span J = span M := (span.mono h.le).antisymm h.within.span_le

variable (h : w.IsLenMinimiser Λ M (vanish M A fun _ => θ) J)
include h

theorem lengthDeficit_add_le (s : ℝ) (q : 0 ≤ s := by positivity) (p : 0 ≤ θ := by positivity) (l : 0 ≤ Λ := by positivity) :
    w.lengthDeficit Λ M (vanish M A fun _ => θ) + w.lengthDeficit Λ J (vanish J A fun _ => s) ≤ w.lengthDeficit Λ M (vanish M A fun _ => θ + s) := by
  have x := w.isLenMinimiser Λ J (vanish J A fun _ => s)
  rw [← h.gain_eq, ← x.gain_eq, w.gain_add Λ A x.le h.le (h.within.trans x.within)]
  exact w.gain_le Λ A (by rw [add_comm, ← twist_twist]; exact ((twist s).mono h.twist_le).trans x.twist_le)

theorem le_hullAt (s : ℝ) (q : 0 < s := by positivity) (p : 0 < θ := by positivity) (b : M ≲ ball 0 := by within) (l : 0 ≤ Λ := by positivity) :
    w.hullAt θ Λ M A ≤ w.hullAt s Λ J A := by
  have a := h.lengthDeficit_add_le s
  grw [← w.mul_deficitAt θ Λ M A, ← w.mul_deficitAt s Λ J A, ← w.mul_deficitAt (θ + s) Λ M A, w.deficitAt_anti (le_add_of_nonneg_right q.le) Λ M A p,
    w.deficitAt_eq θ Λ M A, w.deficitAt_eq s Λ J A q (h.le.trans_within b), h.span_eq] at a
  exact le_of_mul_le_mul_left (by linarith) q

theorem lengthDeficit_le (s Λ' : ℝ) (q : 0 ≤ s := by positivity) (l' : 0 ≤ Λ' := by positivity) (p : 0 ≤ θ := by positivity) (l : 0 ≤ Λ := by positivity) :
    w.lengthDeficit Λ' J (vanish J A fun _ => s) ≤ w.lengthDeficit Λ' M (vanish M A fun _ => s) := by
  obtain ⟨X, (x : w.IsLenMinimiser ..), -⟩ := w.exists_isLenMinimiser Λ' J (vanish J A fun _ => s)
  have := h.le; have := x.le; have i := h.twist_le; have j := x.twist_le
  obtain k | k := le_total Λ' Λ
  · have e := w.gain_twist Λ' A θ M (M ⊓ twist (-θ) X)
    rw [Hom.map_inf, twist_twist, add_neg_cancel, twist_zero] at e
    have c : twist s M ≤ twist (-θ) X := by rw [← twist_le_iff, twist_comm]; exact ((twist s).mono i).trans j
    linarith [h.gain_eq, x.gain_eq, w.gain_sup_le Λ' A (twist θ M) X, w.gain_add Λ' A le_sup_right (sup_le i x.le), w.gain_mono k A J (twist θ M ⊔ X),
      w.gain_add Λ A (sup_le i x.le) h.le, w.gain_le Λ A (le_sup_left (a := twist θ M) (b := X)), w.gain_le Λ' A (le_inf (ValuedField.twist_le M q) c)]
  · have e := w.gain_twist Λ A s M (M ⊓ twist (-s) X)
    have e' := w.gain_twist Λ' A s M (M ⊓ twist (-s) X)
    rw [Hom.map_inf, twist_twist, add_neg_cancel, twist_zero] at e e'
    have c := le_inf h.le (twist_le_iff.1 j)
    linarith [h.gain_eq, x.gain_eq, w.gain_sup_le Λ' A (twist s M) X, w.gain_add Λ' A le_sup_right (sup_le (ValuedField.twist_le M q) (x.le.trans h.le)),
      w.gain_add Λ' A x.le h.le, w.gain_le Λ' A (le_sup_left (a := twist s M) (b := X)), w.gain_le Λ A (i.trans c), w.gain_add Λ A c inf_le_left,
      w.gain_add Λ' A c inf_le_left, w.gain_mono k A (M ⊓ twist (-s) X) J]

theorem hullAt_le_hullAt (s Λ' : ℝ) (q : 0 < s := by positivity) (l' : 0 ≤ Λ' := by positivity) (p : 0 ≤ θ := by positivity)
    (b : M ≲ ball 0 := by within) (l : 0 ≤ Λ := by positivity) : w.hullAt s Λ' M A ≤ w.hullAt s Λ' J A := by
  have a : w.deficitAt s Λ' J A ≤ w.deficitAt s Λ' M A := div_le_div_of_nonneg_right (h.lengthDeficit_le s Λ') q.le
  rw [w.deficitAt_eq s Λ' M A, w.deficitAt_eq s Λ' J A q (h.le.trans_within b), h.span_eq] at a; linarith

end IsLenMinimiser

variable (w)

theorem exists_flat_finset {α : Type*} (F : Finset α) (θ Λ : α → ℝ) (M : K.Mod ι) (A : P → K.Sub ι) (p : ∀ a ∈ F, 0 < θ a) (l : ∀ a ∈ F, 0 ≤ Λ a)
    (b : M ≲ ball 0 := by within) : ∃ J ≤ M, twist (∑ a ∈ F, θ a) M ≤ J ∧ (∀ a ∈ F, ∀ s > 0, w.hullAt (θ a) (Λ a) M A ≤ w.hullAt s (Λ a) J A) ∧
      (∀ s > 0, ∀ Λ ≥ 0, w.hullAt s Λ M A ≤ w.hullAt s Λ J A) ∧ ∀ S : Set Site, S.Countable → Lies S M → (∀ z, On S (A z)) → Lies S J := by
  induction F using Finset.cons_induction with
  | empty => exact ⟨M, by simp +contextual⟩
  | cons a F n ih =>
    simp only [Finset.forall_mem_cons, Finset.sum_cons, ← twist_twist] at p l ⊢
    obtain ⟨J, i, j, f, m, o⟩ := ih p.2 l.2
    have p := p.1; have l := l.1
    have h := w.isLenMinimiser (Λ a) J (vanish J A fun _ => θ a)
    exact ⟨_, h.le.trans i, ((twist _).mono j).trans h.twist_le, ⟨fun s q => (m _ p _ l).trans (h.le_hullAt s),
      fun c d s q => (f c d s q).trans (h.hullAt_le_hullAt s _ q (by grind))⟩, fun s q Λ k => (m s q Λ k).trans (h.hullAt_le_hullAt s Λ),
      fun S c u v => w.lies_lenMinimiser _ c (o S c u v) fun z => Lies.vanish (o S c u v) (v z)⟩

theorem exists_flat (θ Λ : ℝ) (M : K.Mod ι) (A : P → K.Sub ι) (p : 0 < θ := by positivity) (l : 0 ≤ Λ := by positivity) (b : M ≲ ball 0 := by within) :
    ∃ J ≤ M, twist θ M ≤ J ∧ (∀ s > 0, w.hullAt θ Λ M A ≤ w.hullAt s Λ J A) ∧ ∀ S : Set Site, S.Countable → Lies S M → (∀ z, On S (A z)) → Lies S J :=
  have h := w.isLenMinimiser Λ M (vanish M A fun _ => θ)
  ⟨_, h.le, h.twist_le, fun s _ => h.le_hullAt s, fun _ c u v => w.lies_lenMinimiser _ c u fun z => Lies.vanish u (v z)⟩

end Weight
end RankTwoForms
