import Gln.GaussianModel.QuaternionForms.GlobalCurve.PolynomialRules.Defs

noncomputable section
namespace QuaternionForms.Global
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory MulOpposite
open GaussianFoundations (Flow)
open scoped ENNReal Pointwise
variable {L M : Type} [CField L] [AddCommGroup M] [Module Lᵐᵒᵖ M] {Z : Flow} {α : Translations L Z}

namespace Polys
variable {B : Type} [Ring B]

theorem width_mono : Monotone (width B) := fun _ _ l _ m => mem_width.2 fun n h => mem_width.1 m n (l.trans h)

theorem eventually_width (v : Poly B) : ∀ᶠ w in atTop, v ∈ width B w := by
  obtain ⟨w, h⟩ := v.support.exists_nat_subset_range
  refine (eventually_ge_atTop w).mono fun _ l => width_mono l (mem_width.2 fun n k => by_contra fun z => ?_)
  simpa [k.not_gt] using h (Finsupp.mem_support_iff.2 z)

theorem sum_single {w} {v : Poly B} (m : v ∈ width B w) : ∑ n ∈ .range w, op (v n) • Finsupp.single n (1 : B) = v := by
  ext n; simpa [Finsupp.single_apply, eq_comm] using mem_width.1 m n

theorem single_mem {n w} (l : n < w) (a : B) : Finsupp.single n a ∈ width B w := Finsupp.single_mem_supported _ _ l

theorem width_eq (w) : width B w = (Finset.range w).sup fun n => Bᵐᵒᵖ ∙ Finsupp.single n (1 : B) :=
  le_antisymm (fun _ m => sum_single m ▸ sum_mem fun n k => Finset.le_sup (f := fun n => Bᵐᵒᵖ ∙ Finsupp.single n (1 : B)) k
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))) (Finset.sup_le fun _ k => by simpa using single_mem (by simpa using k) _)

theorem fg_width (w) : (width B w).FG := width_eq (B := B) w ▸ Submodule.fg_finset_sup _ _ fun _ _ => Submodule.fg_span_singleton _
theorem iSup_width : ⨆ w, width B w = ⊤ := top_unique fun v _ => (eventually_width v).exists.elim fun w => Submodule.mem_iSup_of_mem w

theorem rk_width_le (w) : Rk (width L w) ⊥ ≤ w := by
  rw [width_eq]; exact (Rk.finsetSup_le ..).trans ((Finset.sum_le_sum fun _ _ => Rk_span_le ..).trans (by simp))

theorem rk_span_le {x y : M} {X Y : Submodule Lᵐᵒᵖ M} (h : ∀ a : L, op a • x ∈ X → ∃ b : L, op b • y ∈ Y ∧ ‖b‖ = ‖a‖) :
    Rk (Lᵐᵒᵖ ∙ y) Y ≤ Rk (Lᵐᵒᵖ ∙ x) X := by
  simp only [Rk_span]
  exact le_iInf₂ fun a m => let ⟨b, n, e⟩ := h a m; iInf₂_le_of_le b n (by simp [e])

theorem exists_of_rk {E M : Type} [OpField E] [AddCommGroup M] [Module Eᵐᵒᵖ M] {x : M} {X : Submodule Eᵐᵒᵖ M} {ε : ℝ}
    (h : Rk (Eᵐᵒᵖ ∙ x) X < .ofReal ε) : ∃ a : E, op a • x ∈ X ∧ 1 - ‖a‖ < ε := by
  simp only [Rk_span, iInf_lt_iff] at h
  exact let ⟨a, m, l⟩ := h; ⟨a, m, (ENNReal.ofReal_lt_ofReal_iff'.1 l).1⟩

end Polys
open Polys

namespace Kernels
variable (T : Kernels α) {v u : Poly L} {a : L}

theorem anti : Antitone T.K := fun P Q l => by rw [← inf_eq_right, ← T.sup, sup_eq_right.2 l]

theorem rk_top (P) : Rk ⊤ (T.K P) = .ofReal P.mass := by
  rw [← iSup_width, Rk.iSup_left width_mono.directed_le]
  simp only [T.corank]
  exact le_antisymm (iSup_le fun _ => by simp) (le_iSup_of_le ⌈P.mass⌉₊ (by rw [min_eq_right (Nat.le_ceil _)]))

@[simp] theorem K_zero : T.K 0 = ⊤ := top_unique (T.saturated 0 (by simp [rk_top]))

theorem rk_K (P Q) : Rk (T.K P) (T.K Q) = .ofReal (Q - P).mass := by
  have := Rk.inf_right ⊤ (T.K P) (T.K Q)
  rw [← T.sup, top_inf_eq, rk_top, rk_top] at this
  rw [Profile.mass_sub, ENNReal.ofReal_sub _ (by simp), sup_comm, this]; simp

def vanishing : Submodule Lᵐᵒᵖ (Poly L) where
  carrier := {v | T.Vanishes v}
  zero_mem' _ _ := by simp
  add_mem' {u v} h k ε p := by
    filter_upwards [h (ε / 2) (by simpa), k (ε / 2) (by simpa)] with β h k
    refine (Rk.mono_left (X' := Lᵐᵒᵖ ∙ u ⊔ Lᵐᵒᵖ ∙ v) ?_).trans ((Rk.sup_le_add ..).trans ((add_le_add h k).trans ?_))
    · simpa using Submodule.add_mem_sup (Submodule.mem_span_singleton_self u) (Submodule.mem_span_singleton_self (R := Lᵐᵒᵖ) v)
    · have := β.mass_nonneg
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul, add_halves]
  smul_mem' a v h ε p := (h ε p).mono fun _ => (Rk.mono_left (Submodule.span_singleton_smul_le ..)).trans

theorem mem_vanishing : v ∈ T.vanishing ↔ T.Vanishes v := .rfl

variable {T}

theorem Vanishes.mul (h : T.Vanishes v) (p : a ⫫ T.frame) : T.Vanishes (a • v) := fun ε o => (h ε o).mono fun _ =>
  (rk_span_le fun b m => ⟨b, by simpa only [smul_comm a] using T.mul_mem p m, rfl⟩).trans

theorem Vanishes.copy (h : T.Vanishes v) {g : 𝔖} (e : g • T.frame = T.frame) : T.Vanishes (g • v) := fun ε o => (h ε o).mono fun _ =>
  (rk_span_le fun b m => ⟨g • b, by convert T.smul_mem e m using 1; ext; simp, by simp⟩).trans

theorem Vanishes.eq_zero {φ} (h : T.Vanishes (toField φ)) : φ = 0 := by
  obtain ⟨w, m⟩ := (eventually_width (toField φ)).exists
  set X := Lᵐᵒᵖ ∙ toField φ
  have far (β : Profile Z) (n : ℕ) : ∃ P : Profile Z, P.mass = n * β.mass ∧ Rk X (T.K P) ≤ n * Rk X (T.K β) := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n i =>
      obtain ⟨P, e, l⟩ := i
      obtain ⟨r, b⟩ := ((β.compact.isCompact.inv.mul P.compact.isCompact).image continuous_pos).bddAbove
      obtain ⟨τ, t⟩ := exists_lt_pos (D := Z) r
      have z : P ⊓ β.shift τ = 0 := by
        ext σ; by_contra k
        refine t.not_ge (b ⟨τ, ⟨(σ * τ⁻¹)⁻¹, inv_mem_inv.2 (subset_tsupport _ fun z => ?_), σ, subset_tsupport _ fun z => ?_, by simp⟩, rfl⟩) <;>
          simp [z] at k
      refine ⟨P ⊔ β.shift τ, by simpa [z, e, add_mul] using P.mass_sup_add_inf (β.shift τ), ?_⟩
      rw [T.sup, Nat.cast_succ, add_one_mul]
      exact (Rk.inf_le_add ..).trans (add_le_add l (rk_span_le fun a k => ⟨α τ a, by convert T.shift_mem τ k using 1; ext; simp, by simp⟩))
  refine Finsupp.ext fun i => norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε p => ?_)
  obtain ⟨β, l, o, u⟩ := ((h (ε / (w + 1)) (by positivity)).and ((Profile.tendsto_mass_thin 1).eventually (Ioo_mem_nhdsGT one_pos))).exists
  obtain ⟨P, e, k⟩ := far β ⌈w / β.mass⌉₊
  have z : Rk (width L w ⊓ T.K P) ⊥ = 0 := by
    have := (Rk.inf_right (width L w) (T.K P) ⊥).symm.trans_le (by simpa using rk_width_le (L := L) w)
    rw [T.corank, e, min_eq_left ((div_le_iff₀ o).1 (Nat.le_ceil _)), ENNReal.ofReal_natCast] at this
    exact nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_left (a := w) (by simp) (by rwa [add_zero]))
  have a : .ofReal ‖φ i‖ ≤ Rk X ⊥ := by
    have := Rk.map_le (Finsupp.lapply i) X ⊥
    rwa [Submodule.map_span, image_singleton, Submodule.map_bot, ← img, Rk_img] at this
  have b : Rk X ⊥ = Rk X (T.K P) := by
    simpa [nonpos_iff_eq_zero.1 (z ▸ Rk.mono_left (Y := ⊥) (inf_le_inf_right (T.K P) (show X ≤ width L w by simpa [X])))] using Rk.inf_right X (T.K P) ⊥
  have c := (a.trans (b ▸ k)).trans (mul_le_mul_right l _)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by simp), ENNReal.ofReal_le_ofReal_iff (by positivity)] at c
  calc _ ≤ (w / β.mass + 1) * (ε / (w + 1) * β.mass) := c.trans (by gcongr; exact (Nat.ceil_lt_add_one (by positivity)).le)
    _ = ε / (w + 1) * (w + β.mass) := by field_simp
    _ ≤ ε / (w + 1) * (w + 1) := by gcongr
    _ = _ := by field_simp; simp

end Kernels
end QuaternionForms.Global
