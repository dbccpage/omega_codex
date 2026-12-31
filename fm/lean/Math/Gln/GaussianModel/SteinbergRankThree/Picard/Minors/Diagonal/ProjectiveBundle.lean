import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.Currents.TropicalClasses
import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.Norms.Basic

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Vertex Function
open Bundles (rpow_logb ell_rpow_strictMono)
open scoped NNReal

namespace Germ

variable [Datum] {ι : Type} [Fintype ι] {o : Germ ι} {E E₁ E₂ F₁ F₂ : Lines ι} {ρ τ ρ' τ' : (ι → Hs) → ℝ≥0} {c d c' d' : o.R} {f f' : (ι → Hs) → Cl}

def Unit (o : Germ ι) (c : o.R) (A : (ι → Hs) → Prop) : Prop := ∃ E E' ρ τ a b f, o.Has E ρ a ∧ o.Has E' τ b ∧ c = a - b ∧ IsFn ⊥ f ∧
  (E' = 0 ∨ f = 1 ∧ Under E' E) ∧ ∀ z ∈ o.v.star, ‖(f z : Cl)‖₊ * τ z ≤ ρ z ∧ (A z → ρ z ≤ ‖f z‖₊ * τ z)

theorem Has.unit (h : o.Has E ρ c) (k : o.Has 0 τ d) (fn : IsFn ⊥ f) {A} (e : ∀ z, ‖f z‖₊ * τ z ≤ ρ z ∧ (A z → ρ z ≤ ‖f z‖₊ * τ z)) : o.Unit (c - d) A :=
  ⟨_, _, _, _, _, _, f, h, k, rfl, fn, .inl rfl, fun z _ => e z⟩

theorem Has.unit_one (h : o.Has E₁ ρ c) (k : o.Has E₂ τ d) (u : Under E₂ E₁) {A} (e : ∀ z, τ z ≤ ρ z ∧ (A z → ρ z ≤ τ z)) : o.Unit (c - d) A :=
  ⟨_, _, _, _, _, _, fun _ => 1, h, k, rfl, by is_fn, .inr ⟨rfl, u⟩, fun z _ => by simpa using e z⟩

theorem Unit.mul_eq_zero {A B} (h : o.Unit c A) (k : o.Unit d B) (e : ∀ z, A z ∨ B z) : c * d = 0 := by
  obtain ⟨E₁, F₁, ρ, τ, a, b, f, h₁, h₂, rfl, h₃, h₄, h⟩ := h
  obtain ⟨E₂, F₂, ρ', τ', c, d, f', k₁, k₂, rfl, k₃, k₄, k⟩ := k
  simpa using prod_eq_zero (E := ![E₁, E₂]) (E' := ![F₁, F₂]) (ρ := ![ρ, ρ']) (τ := ![τ, τ']) (c := ![a, c]) (d := ![b, d]) (f := ![f, f'])
    (Fin.forall_fin_two.2 ⟨h₁, k₁⟩) (Fin.forall_fin_two.2 ⟨h₂, k₂⟩) (Fin.forall_fin_two.2 ⟨h₃, k₃⟩) (Fin.forall_fin_two.2 ⟨h₄, k₄⟩) fun z m =>
    ⟨Fin.forall_fin_two.2 ⟨(h z m).1, (k z m).1⟩,
      Fin.exists_fin_two.2 ((e z).imp ((h z m).1.antisymm ∘ (h z m).2) ((k z m).1.antisymm ∘ (k z m).2))⟩

theorem has_logb (h : Trop fun z => Real.logb ℓ (ρ z)) (p : ∀ z, 0 < ρ z) : o.Has 0 ρ (o.cl fun z => Real.logb ℓ (ρ z)) :=
  (o.has_cl h).congr fun z _ => rpow_logb (p z)

theorem len_pos_of_ne {ξ} (h : ξ ≠ 0) (z) : 0 < len z ξ := pos_of_mul_pos_right ((nnnorm_pos.2 h).trans_le (le_len z ξ)) zero_le

theorem bundle {x y : (ι → Hs) → Cl} (j : ι) (fx : IsFn ⊥ x) (fy : IsFn ⊥ y) (h : o.Has E (fun z => len (z j) ![x z, y z, 0]) c)
    (ex : ∀ n, Trop n → ∃ c, o.Has E (fun z => len (z j) ![x z, y z, 0] ⊔ ‖y z‖₊ * (ℓ : ℝ≥0) ^ n z) c) :
    letI a := o.cl fun z => Real.logb ℓ (len (z j) ![1, 0, 0])
    (c - a) * (c + a - o.cl fun z => Real.logb ℓ (canon (z j))) = 0 := by
  let Λ (z : ι → Hs) := len (z j) ![x z, y z, 0]
  let N (d : ℚ_[ℓ]) (z : ι → Hs) := len (z j) ![algebraMap _ _ d, 1, 0]
  let n (d z) := Real.logb ℓ (N d z)
  have tn (d) : Trop (n d) := trop_len _ (by simp) j
  have en (d z) : (ℓ : ℝ≥0) ^ n d z = N d z := rpow_logb (len_pos_of_ne (by simp) _)
  have ta := trop_len (ι := ι) ![1, 0, 0] (by simp) j
  have pa (z) : 0 < len z ![1, 0, 0] := len_pos_of_ne (by simp) z
  have A := has_logb (o := o) ta fun _ => pa _
  set a := o.cl fun z => Real.logb ℓ (len (z j) ![1, 0, 0])
  have key (d) {b} (u : o.Unit b fun z => Λ z ≤ ‖y z‖₊ * N d z) : (c - a) * b = 0 := by
    obtain ⟨e, k⟩ := ex _ (tn d)
    simp only [en] at k
    have l (z : ι → Hs) : Λ z ≤ ‖x z - algebraMap _ _ d * y z‖₊ * len (z j) ![1, 0, 0] ⊔ ‖y z‖₊ * N d z ∧
        ‖x z - algebraMap _ _ d * y z‖₊ * len (z j) ![1, 0, 0] ≤ Λ z ⊔ ‖-y z‖₊ * N d z := by
      simp only [N, Λ, ← len_smul]
      constructor <;> refine le_of_eq_of_le (congrArg _ ?_) (len_add_le ..) <;> simp <;> ring
    simp only [nnnorm_neg] at l
    have p := (k.unit_one h .rfl (A := fun z => ‖y z‖₊ * N d z < Λ z) fun z => ⟨le_sup_left, fun l => sup_le le_rfl l.le⟩).mul_eq_zero u fun _ => lt_or_ge ..
    have q := (k.unit A (f := fun z => x z - algebraMap _ _ d * y z) (by is_fn) (A := fun z => ‖y z‖₊ * N d z < Λ z) fun z =>
      ⟨(l z).2, fun s => (sup_le le_rfl s.le).trans ((le_sup_iff.1 (l z).1).resolve_right s.not_ge)⟩).mul_eq_zero u fun _ => lt_or_ge ..
    linear_combination q - p
  obtain ⟨R, r⟩ := o.v.exists_region
  obtain ⟨S, s⟩ := exists_slopes R
  obtain ⟨m, t, l, w, e⟩ : ∃ m, Trop m ∧ (∀ d ∈ S, ∀ z, m z ≤ n d z) ∧ (∀ z, ∃ d, m z = n d z) ∧
      ∀ e, o.Has E (fun z => Λ z ⊔ ‖y z‖₊ * (ℓ : ℝ≥0) ^ m z) e → (c - a) * (e - o.cl m) = 0 := by
    clear s
    induction S using Finset.cons_induction with
    | empty => exact ⟨n 0, tn 0, by simp, fun _ => ⟨0, rfl⟩, fun e k => key 0 (k.unit (o.has_cl (tn 0)) fy fun z => by simp [en])⟩
    | cons d S _ ih =>
      obtain ⟨m, t, l, w, e⟩ := ih
      obtain ⟨b, k⟩ := ex m t
      have t' := t.inf (tn d)
      refine ⟨_, t', by simp +contextual [l], fun z => (min_choice (m z) (n d z)).elim (fun e => (w z).imp fun _ => e.trans) (⟨d, ·⟩), fun b' k' => ?_⟩
      have := key d <| (k'.mul (o.has_cl t)).unit_one (k.mul (o.has_cl t')) .rfl fun z => by
        obtain l | l := le_total (m z) (n d z)
        · simp [min_eq_left l, Λ]
        have := ell_rpow_strictMono.monotone l
        simp only [min_eq_right l, en, max_mul] at this ⊢
        exact ⟨sup_le_sup (by gcongr) (mul_right_comm ..).le, fun l => le_sup_of_le_right (by grw [l, sup_idem, mul_right_comm])⟩
      linear_combination this + e b k
  have v (z) (i : z ∈ o.v.star) : len (z j) ![1, 0, 0] * (ℓ : ℝ≥0) ^ m z = canon (z j) := by
    obtain ⟨d, i, e⟩ := s (z j) (mem_region_pi.1 (r i) j)
    obtain ⟨d', w⟩ := w z
    exact le_antisymm (e ▸ mul_le_mul_right ((ell_rpow_strictMono.monotone (l d i z)).trans (en d z).le) _)
      (by simpa [w, en] using mul_canon_le (z j) ![algebraMap _ _ d', 1, 0] rfl)
  have := e c <| h.congr fun z i => (sup_eq_left.2 <| le_of_mul_le_mul_left
    (by rw [mul_left_comm, v z i]; exact mul_canon_le _ ![x z, y z, 0] rfl) (pa (z j))).symm
  rw [o.cl_eq (f := fun z => Real.logb ℓ (canon (z j))) ((A.mul (o.has_cl t)).congr fun z i => (v z i).trans (rpow_logb (by simp)).symm)]
  linear_combination this

end Germ

end SteinbergRankThree.Picard.Minors
