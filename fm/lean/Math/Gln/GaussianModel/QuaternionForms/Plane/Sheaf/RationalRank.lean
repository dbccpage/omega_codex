import Gln.GaussianModel.QuaternionForms.Length.Theorems
import Gln.GaussianModel.QuaternionForms.ValuedField.GenericMaps.Results
import Gln.GaussianModel.QuaternionForms.Rings.IndependentCopies

noncomputable section
namespace QuaternionForms.Sheaf
open GaussianFoundations.Laurent Set Function Filter
variable {E : Type} [CField E] {Z : Type*} {R : Subring (Z → E)} {l : Filter Z} {a b : Z → E}

def form {κ : Type} [Fintype κ] (c : κ → R) (z : Z) (u : κ → E) : E := ∑ j, (c j).1 z * u j

variable (R l) in
def Described (a : Z → E) : Prop := ∃ (κ μ : Type) (_ : Fintype κ) (_ : Fintype μ) (G : μ → κ → R) (p q : κ → R),
  ∀ᶠ z in l, ∀ x y, y = a z * x ↔ ∃ u, (∀ i, form (G i) z u = 0) ∧ form p z u = x ∧ form q z u = y

section
variable {κ κ' : Type} [Fintype κ] [Fintype κ'] {c : κ → R} {c' : κ' → R} {z : Z} {u : κ → E} {u' : κ' → E}

@[simp] theorem form_elim : form (Sum.elim c c') z (Sum.elim u u') = form c z u + form c' z u' := by simp [form]
@[simp] theorem form_zero : form (0 : κ → R) z u = 0 := by simp [form]
@[simp] theorem form_neg : form (-c) z u = -form c z u := by simp [form]

theorem exists_elim {p : (κ ⊕ κ' → E) → Prop} : (∃ u, p u) ↔ ∃ u u', p (Sum.elim u u') :=
  ⟨fun ⟨u, h⟩ => ⟨u ∘ .inl, u ∘ .inr, by simpa⟩, fun ⟨_, _, h⟩ => ⟨_, h⟩⟩

end

namespace Described

theorem of_mem (m : a ∈ R) : Described R l a := ⟨Unit, Empty, inferInstance, inferInstance, 0, 1, fun _ => ⟨a, m⟩,
  .of_forall fun z x y => ⟨fun e => ⟨fun _ => x, by simp [form, e]⟩, by simp +contextual [form]⟩⟩

theorem add : Described R l a → Described R l b → Described R l (a + b) := by
  rintro ⟨κ, μ, _, _, G, p, q, h⟩ ⟨κ', μ', _, _, G', p', q', k⟩
  refine ⟨κ ⊕ κ', Unit ⊕ μ ⊕ μ', inferInstance, inferInstance, Sum.elim (fun _ => Sum.elim p (-p'))
    (Sum.elim (fun i => Sum.elim (G i) 0) fun i => Sum.elim 0 (G' i)), Sum.elim p 0, Sum.elim q q', ?_⟩
  filter_upwards [h, k] with z h k x y
  simp only [exists_elim]; simp [add_neg_eq_zero]
  constructor
  · obtain ⟨u, h⟩ := (h x _).1 rfl; obtain ⟨u', k⟩ := (k x _).1 rfl
    exact fun e => ⟨u, u', by simp [h, k, e, add_mul]⟩
  · rintro ⟨u, u', ⟨e, g, g'⟩, rfl, rfl⟩
    rw [add_mul, (h _ _).2 ⟨u, g, rfl, rfl⟩, (k _ _).2 ⟨u', g', rfl, rfl⟩, e]

theorem mul : Described R l a → Described R l b → Described R l (a * b) := by
  rintro ⟨κ, μ, _, _, G, p, q, h⟩ ⟨κ', μ', _, _, G', p', q', k⟩
  refine ⟨κ ⊕ κ', Unit ⊕ μ ⊕ μ', inferInstance, inferInstance, Sum.elim (fun _ => Sum.elim p (-q'))
    (Sum.elim (fun i => Sum.elim (G i) 0) fun i => Sum.elim 0 (G' i)), Sum.elim 0 p', Sum.elim q 0, ?_⟩
  filter_upwards [h, k] with z h k x y
  simp only [exists_elim]; simp [add_neg_eq_zero]
  constructor
  · obtain ⟨u, h⟩ := (h (b z * x) _).1 rfl; obtain ⟨u', k⟩ := (k x _).1 rfl
    exact fun e => ⟨u, u', by simp [h, k, e, mul_assoc]⟩
  · rintro ⟨u, u', ⟨e, g, g'⟩, rfl, rfl⟩
    rw [mul_assoc, (h _ _).2 ⟨u, g, rfl, rfl⟩, e, (k _ _).2 ⟨u', g', rfl, rfl⟩]

theorem inverse (u : ∀ᶠ z in l, IsUnit (a z)) : Described R l a → Described R l fun z => Ring.inverse (a z) := by
  rintro ⟨κ, μ, _, _, G, p, q, h⟩
  refine ⟨κ, μ, ‹_›, ‹_›, G, q, p, ?_⟩
  filter_upwards [h, u] with z h u x y
  rw [eq_comm, Ring.inverse_mul_eq_iff_eq_mul _ _ _ u, h]; grind

theorem of_closure {S : Set (Z → E)} (h : ∀ a ∈ S, Described R l a) (m : a ∈ Subring.closure S) : Described R l a := by
  induction m using Subring.closure_induction with
  | mem a m => exact h a m
  | zero => exact of_mem R.zero_mem
  | one => exact of_mem R.one_mem
  | add _ _ _ _ h k => exact h.add k
  | mul _ _ _ _ h k => exact h.mul k
  | neg _ _ h => simpa using (of_mem (R.neg_mem R.one_mem)).mul h

theorem exists_rank (h : Described R l a) (c : ∀ c ∈ consts E, (fun _ => c) ∈ R)
    (k : ∀ b ∈ R, ∃ S : Set Site, S.Countable ∧ ∀ᶠ z in l, Lies S (b z)) :
    ∃ n : ℕ, ∃ b ∈ R, ∃ b' ∈ R, ∀ᶠ z in l, ‖a z‖ = n * (‖b z‖ - ‖b' z‖) := by
  obtain ⟨κ, μ, _, _, G, p, q, h⟩ := h
  have pack (H : Option μ → κ → R) : ∃ b ∈ R, ∀ᶠ z in l, Mx.rk (.of fun i j => (H i j).1 z) = Fintype.card (Option μ ⊕ κ) * ‖b z‖ := by
    choose S n L using fun i : Option μ × κ => k _ (H i.1 i.2).2
    obtain ⟨f, -, F⟩ : ∃ f : Frame, True ∧ ⋃ i, S i ⊆ range f := by
      have d := (countable_iUnion n).union (countable_range (default : Frame))
      have := d.to_subtype
      have := ((infinite_range_of_injective (default : Frame).injective).mono (subset_union_right (s := ⋃ i, S i))).to_subtype
      obtain ⟨e⟩ : Nonempty (ℕ ≃ ↥((⋃ i, S i) ∪ range (default : Frame))) := nonempty_equiv_of_countable
      exact ⟨⟨_, Subtype.val_injective.comp e.injective⟩, trivial, fun s m => ⟨e.symm ⟨s, .inl m⟩, by simp⟩⟩
    obtain ⟨e, P, -, r, -, A, -⟩ := Mx.exists_full (Const E) (Option μ ⊕ κ) f
    let Q := P.map (Const.incl E)
    refine ⟨∑ i, ∑ j, (fun _ => Q.inj (.inl i)) * (H i j).1 * fun _ => Q.proj (.inr j), sum_mem fun i _ => sum_mem fun j _ =>
      mul_mem (mul_mem (c _ (Const.mem _)) (H i j).2) (c _ (Const.mem _)), (eventually_all.2 L).mono fun z L => ?_⟩
    have := Mx.rk_pack (a := .of fun i j => (H i j).1 z) (Q.comp .inl) (Q.comp .inr)
      (Lies.of_frame (Mx.lies_iff.2 fun i j => (L (i, j)).mono ((subset_iUnion S _).trans F)) ((Const.incl E).apart A))
    rw [rkOf_field, rkOf_field, OpHom.rank_map, r, eq_inv_mul_iff_mul_eq₀ (by positivity)] at this
    rw [← this]; congr 2; simp only [Finset.sum_apply]; rfl
  obtain ⟨b, m, B⟩ := pack (·.elim q G)
  obtain ⟨b', m', B'⟩ := pack (·.elim 0 G)
  refine ⟨Fintype.card (Option μ ⊕ κ), b, m, b', m', ?_⟩
  filter_upwards [h, B, B'] with z h B B'
  rw [mul_sub, ← B, ← B']
  let M (q : κ → R) : Matrix (Option μ) κ E := .of fun i j => (i.elim q G j).1 z
  have K q u : u ∈ Mx.ker (M q) ↔ form q z u = 0 ∧ ∀ i, form (G i) z u = 0 := funext_iff.trans Option.forall
  let f := (LinearMap.proj none).comp (Mx.lin (M q))
  have F u : f u = form q z u := rfl
  have := Rk.map_add_ker f (Mx.ker (M 0))
  rw [show Mx.ker (M 0) ⊓ f.ker = Mx.ker (M q) by ext; simp only [Submodule.mem_inf, K]; simp [F, and_comm],
    show (Mx.ker (M 0)).map f = img (a z) by ext; simp only [Submodule.mem_map, K]; simp [F, mem_img, dvd_def, h],
    Rk_img, Mx.Rk_ker, Mx.Rk_ker, rkOf_field, ← ENNReal.ofReal_add (by simp) (sub_nonneg.2 (Mx.rk_le_cols _)),
    ENNReal.ofReal_eq_ofReal_iff (add_nonneg (by simp) (sub_nonneg.2 (Mx.rk_le_cols _))) (sub_nonneg.2 (Mx.rk_le_cols _))] at this
  change _ = Mx.rk (M q) - Mx.rk (M 0); linarith

end Described

theorem generic_complement {a e : E} {γ : Const E} (g : IsGeneric (Const.incl E).toNHom {a, e} γ) (r : ‖e‖ = 1 - ‖a‖) :
    IsUnit (a + γ * e * γ) ∧ a * Ring.inverse (a + γ * e * γ) * a = a := by
  obtain ⟨b, q⟩ := OpField.regular a
  have r₁ : ‖1 - a * b‖ = ‖e‖ := by rw [rank_one_sub (by rw [← mul_assoc, q]), rank_mul_quasi q, r]
  have r₂ : ‖1 - b * a‖ = ‖e‖ := by rw [rank_one_sub (by rw [mul_assoc, ← mul_assoc a, q]), rank_quasi_mul q, r]
  have z₁ : (1 - a * b) * a = 0 := by simp [sub_mul, q]
  have z₂ : a * (1 - b * a) = 0 := by simp [mul_sub, ← mul_assoc, q]
  have S p (m : p ∈ swapsOf (Const.incl E).toNHom {a, e}) :
      ∃ θ : Eˣ, (Const.incl E).toNHom p.2 = θ ∧ p.1 • a = θ * a * θ⁻¹ ∧ p.1 • e = θ * e * θ⁻¹ := by
    obtain ⟨θ, t⟩ := m.1.map (Const.incl E).toNHom
    exact ⟨θ, t.symm, by simp only [Units.eq_mul_inv_iff_mul_eq, t, m.2 a (by simp), m.2 e (by simp), and_self]⟩
  have A : ‖(1 - a * b) * γ * e‖ = _ := g.rank_mul_of_swaps (Const.incl E).toNHom fun p m => by
    obtain ⟨θ, t, x, y⟩ := S p m
    have := congrArg (p.1 • ·) z₁
    simp only [smul_mul', x, ← mul_assoc, smul_zero, Units.mul_left_eq_zero] at this
    exact t ▸ ⟨⟨p.1 • (1 - a * b) * θ, by rw [mul_one_sub, ← mul_assoc, this]; simp⟩, _, y⟩
  have B : ‖e * γ * (1 - b * a)‖ = _ := g.rank_mul_of_swaps (Const.incl E).toNHom fun p m => by
    obtain ⟨θ, t, x, y⟩ := S p m
    have := congrArg (p.1 • ·) z₂
    simp only [smul_mul', x, mul_assoc, smul_zero, Units.mul_right_eq_zero] at this
    exact t ▸ ⟨⟨θ, by simp [y]⟩, θ⁻¹ * p.1 • (1 - b * a), by rw [mul_assoc, one_sub_mul, mul_assoc, this]; simp⟩
  simp only [r₁, r₂, min_self] at A B
  have key {y w} (h : (a + γ * e * γ) * y = a * w) : e * (γ * y) = 0 ∧ a * y = a * w := by
    have k := congrArg ((1 - a * b) * ·) h
    have := rank_frobenius ((1 - a * b) * γ) e (γ * y)
    simp only [← mul_assoc, mul_add, z₁, zero_add, zero_mul] at k
    have : e * (γ * y) = 0 := by simpa [← mul_assoc, k, A] using this
    exact ⟨this, by simpa [add_mul, mul_assoc, this] using h⟩
  have u : IsUnit (a + γ * e * γ) := by
    obtain ⟨c, h⟩ := OpField.regular (a + γ * e * γ)
    obtain ⟨k, k'⟩ := key (y := 1 - c * (a + γ * e * γ)) (w := 0) (by simp [mul_one_sub, ← mul_assoc, h])
    suffices 1 - c * (a + γ * e * γ) = 0 by rw [isUnit_iff_rank, ← rank_quasi_mul h, ← sub_eq_zero.1 this, norm_one]
    generalize 1 - c * (a + γ * e * γ) = y at k k'
    have := rank_frobenius (e * γ) (1 - b * a) y
    rw [B, r₂] at this; simpa [mul_assoc, one_sub_mul, k, k'] using this
  exact ⟨u, by simpa [mul_assoc] using (key (w := 1) (Ring.mul_inverse_cancel_left _ _ u)).2⟩

end QuaternionForms.Sheaf
