import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Triangulation.Basic
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.DomainImages

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Vertex Function

variable [Datum] {ι ι' : Type} [Fintype ι] [Fintype ι'] {f g F : (ι → Hs) → ℝ} {v : Corner ι}

def Corner.star (v : Corner ι) : Set (ι → Hs) := {z | v.Sees (pos ∘ z)}

@[fun_prop] def Trop (f : (ι → Hs) → ℝ) : Prop := ∀ R, ∃ F, IsPiecewiseLinear F ∧ ∀ z ∈ region (ι → Hs) R, f z = F (pos ∘ z)

omit [Fintype ι] [Fintype ι'] in
theorem IsPiecewiseLinear.exists_moved {F : Pt ι → ℝ} (h : IsPiecewiseLinear F) (γ : ι → GL (Fin 3) ℚ_[ℓ]) (e : ι → ι') :
    ∃ F', IsPiecewiseLinear F' ∧ ∀ z : ι' → Hs, F (pos ∘ (γ • (z ∘ e))) = F' (pos ∘ z) := by
  induction h with
  | one => exact ⟨_, .one, fun _ => rfl⟩
  | coord i u => exact ⟨_, .coord (e i) ((γ i)⁻¹ • u), fun z => by simpa using hat_smul (γ i) ((γ i)⁻¹ • u) (z (e i))⟩
  | smul c _ h => exact let ⟨_, a, d⟩ := h; ⟨_, a.smul c, by simp [d]⟩
  | add _ _ h k => exact let ⟨_, a, c⟩ := h; let ⟨_, b, d⟩ := k; ⟨_, a.add b, by simp [c, d]⟩
  | sup _ _ h k => exact let ⟨_, a, c⟩ := h; let ⟨_, b, d⟩ := k; ⟨_, a.sup b, by simp [c, d]⟩

namespace Trop

@[fun_prop] protected theorem const (c : ℚ) : Trop fun _ : ι → Hs => c := fun _ => ⟨_, .smul c .one, by simp⟩

@[fun_prop] protected theorem zero : Trop fun _ : ι → Hs => 0 := by simpa using Trop.const (ι := ι) 0

@[fun_prop] protected theorem smul (h : Trop f) (c : ℚ) : Trop fun z => c * f z := fun R =>
  let ⟨_, a, e⟩ := h R; ⟨_, a.smul c, by simp +contextual [e]⟩

@[fun_prop] protected theorem add (h : Trop f) (k : Trop g) : Trop fun z => f z + g z := fun R =>
  let ⟨_, a, d⟩ := h R; let ⟨_, b, e⟩ := k R; ⟨_, a.add b, by simp +contextual [d, e]⟩

@[fun_prop] protected theorem sup (h : Trop f) (k : Trop g) : Trop fun z => f z ⊔ g z := fun R =>
  let ⟨_, a, d⟩ := h R; let ⟨_, b, e⟩ := k R; ⟨_, a.sup b, by simp +contextual [d, e]⟩

@[fun_prop] protected theorem neg (h : Trop f) : Trop fun z => -f z := by simpa using h.smul (-1)

@[fun_prop] protected theorem sub (h : Trop f) (k : Trop g) : Trop fun z => f z - g z := h.add k.neg

@[fun_prop] protected theorem inf (h : Trop f) (k : Trop g) : Trop fun z => f z ⊓ g z := by simpa [max_neg_neg] using (h.neg.sup k.neg).neg

theorem comp (h : Trop f) (γ : ι → GL (Fin 3) ℚ_[ℓ]) (e : ι → ι') : Trop fun z => f (γ • (z ∘ e)) := fun R => by
  obtain ⟨S, s⟩ := IsFn.exists_mapsTo (𝕜 := ⊥) (φ := fun (z : ι' → Hs) i => γ i • z (e i)) (by fun_prop) R
  obtain ⟨F, a, b⟩ := h S
  obtain ⟨F', c, d⟩ := a.exists_moved γ e
  exact ⟨F', c, fun z m => (b _ (s m)).trans (d z)⟩

end Trop

theorem IsPiecewiseLinear.trop {F : Pt ι → ℝ} (h : IsPiecewiseLinear F) : Trop fun z => F (pos ∘ z) := fun _ => ⟨F, h, fun _ _ => rfl⟩

theorem Corner.exists_region (v : Corner ι) : ∃ R, v.star ⊆ region (ι → Hs) R := by
  obtain ⟨R, r⟩ := Half.exists_region fun i => (v i).pt
  refine ⟨R + 1, fun z m => mem_region_pi.2 fun i => mem_region_iff_height.2 ?_⟩
  grw [height_le_spread (v i).pt, hat_pos_iff.1 (m i), mem_region_iff_height.1 (mem_region_pi.1 r i), pow_succ']

def Corner.nulls (v : Corner ι) : Submodule ℝ ((ι → Hs) → ℝ) :=
  .span ℝ {F | ∃ a ∈ affines ι, ∃ f, IsPiecewiseLinear f ∧ ∀ z ∈ v.star, F z = a (pos ∘ z) * f (pos ∘ z)}

omit [Fintype ι] [Fintype ι'] in
theorem comp_mem_nulls {v : Corner ι'} {γ : ι → GL (Fin 3) ℚ_[ℓ]} {e : ι → ι'} (h : F ∈ Corner.nulls (γ • (v ∘ e))) :
    (fun z => F (γ • (z ∘ e))) ∈ v.nulls := by
  refine (Submodule.span_le (p := v.nulls.comap (LinearMap.funLeft ℝ ℝ fun z : ι' → Hs => γ • (z ∘ e)))).2 ?_ h
  rintro F ⟨a, m, f, p, k⟩
  obtain ⟨f', p, d⟩ := p.exists_moved γ e
  suffices ∃ a' ∈ affines ι', ∀ z : ι' → Hs, a (pos ∘ (γ • (z ∘ e))) = a' (pos ∘ z) by
    obtain ⟨a', m, c⟩ := this
    exact Submodule.subset_span ⟨a', m, f', p, fun z s => by rw [← c, ← d]; exact k _ fun i => by simpa using s (e i)⟩
  clear k
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨i, a, n, rfl⟩ := m
    refine ⟨_, sub_mem (log_mem_affines (e i) (Matrix.vecMul a (γ i))) (log_mem_affines (e i) (γ i 2)), fun z => ?_⟩
    have := mt (γ i • z (e i)).form_eq_zero.1 n
    simp only [comp_apply, Pi.smul_apply', Pi.sub_apply, Pos.log_pos]
    rw [Hs.form_smul] at this ⊢
    rw [inv_mul_eq_div, norm_div, Real.logb_div (norm_ne_zero_iff.2 (right_ne_zero_of_mul this)) (by simp)]; rfl
  | zero => exact ⟨0, zero_mem _, fun _ => rfl⟩
  | add _ _ _ _ h k => exact let ⟨_, a, c⟩ := h; let ⟨_, b, d⟩ := k; ⟨_, add_mem a b, by simp [c, d]⟩
  | smul c _ _ h => exact let ⟨_, a, d⟩ := h; ⟨_, Submodule.smul_mem _ c a, by simp [d]⟩

end SteinbergRankThree.Picard.Minors
