import Gln.Reciprocity.FontaineMazur.DeRham.SmallLoss.Defs
import Gln.Reciprocity.FontaineMazur.Fibres.IntersectionOfConditions

noncomputable section

open Real Set MetricLattice RealFiltration
open scoped BigOperators NNReal

namespace FontaineMazurTheory.DeRham.NoLoss

open Cover

variable {Λ : DepthSpace} {E W B : Bundle Λ}

theorem jointContact_inf_le {ι : Type*} [Fintype ι] [Nonempty ι] {δ : Λ} (h : 0 ≤ δ) (A N : ι → B.Sub) :
    jointContact δ (A ⊓ N) ≤
      jointContact δ A + jointContact δ N + contact δ (Finset.univ.inf A) (Finset.univ.inf N) := by
  set f : (ι → B.Sub) → B.Lat := fun U => Finset.univ.inf' Finset.univ_nonempty fun i => (U i).red δ with hf
  have le (U : ι → B.Sub) : (Finset.univ.inf U).red δ ≤ f U :=
    Finset.le_inf' _ _ fun i hi => Bundle.Sub.red_mono (Finset.inf_le hi) δ
  have mono : Monotone f := fun U U' le =>
    Finset.le_inf' _ _ fun i hi => (Finset.inf'_le _ hi).trans (Bundle.Sub.red_mono (le i) δ)
  have h1 := val_mono (mono.map_inf_le A N)
  have h2 := relVal_inf_add_relVal_sup_le (f A) ((Finset.univ.inf A).red δ) (f N) ((Finset.univ.inf N).red δ)
  rw [relVal_of_ge (le A), relVal_of_ge (le N), relVal_of_ge (inf_le_inf (le A) (le N))] at h2
  have h3 := relVal_nonneg (f A ⊔ f N) ((Finset.univ.inf A).red δ ⊔ (Finset.univ.inf N).red δ)
  have e (U : ι → B.Sub) : jointContact δ U = val (f U) - val ((Finset.univ.inf U).red δ) := rfl
  rw [contact_eq_inf h, e, e, e, Finset.inf_inf]
  linarith

theorem contact_le_of_fills {δ : Λ} (h : 0 ≤ δ) (A U N : B.Sub) :
    contact δ A N ≤ contact δ U N + size δ * (relVal A N - relVal U N + relVal U A) := by
  linarith [lengthMod_triangle δ U A N, lengthMod_le h U A, lengthMod_eq δ U N, lengthMod_eq δ A N]

section Filtrations

variable {y : RealFiltration W.Sub} {a s θ : ℝ}

theorem const_le_const {a b : ℝ} (h : a ≤ b) : (const a : RealFiltration W.Sub) ≤ const b :=
  translate_le_translate le_rfl h

theorem translate_const (a b : ℝ) : (const a : RealFiltration W.Sub).translate b = const (a + b) :=
  translate_translate ..

theorem translate_inf (x y : RealFiltration W.Sub) (c : ℝ) : (x ⊓ y).translate c = x.translate c ⊓ y.translate c := rfl

theorem isBounded_of_mem (h : y ∈ Icc (const (-a)) (const 0)) (ha : 0 ≤ a) : y.IsBounded a :=
  ⟨h.1, h.2.trans (const_le_const ha)⟩

def raise (y : RealFiltration W.Sub) (s : ℝ) : RealFiltration W.Sub := y.translate s ⊓ const 0

theorem raise_mem (h : const (-a) ≤ y) (ha : 0 ≤ a) (hs : 0 ≤ s) : raise y s ∈ Icc (const (-a)) (const 0) :=
  ⟨le_inf (h.trans (le_translate_of_nonneg _ hs)) (const_le_const (by linarith)), inf_le_right⟩

theorem raise_inf (hθ : 0 ≤ θ) : raise y s ⊓ const (-θ) = (raise y (s + θ)).translate (-θ) := by
  rw [raise, raise, translate_inf, translate_const, RealFiltration.translate_translate, inf_assoc,
    inf_eq_right.2 (const_le_const (neg_nonpos.2 hθ))]
  simp

theorem mean_raise_sub_le (dim : W.dim = 1) (hθ : 0 ≤ θ) :
    (raise y s).mean - (raise y s ⊓ const (-θ)).mean ≤ θ * val (y.step (-(s + θ))) := by
  have := Fibres.mean_inf_const_sub_le (y.translate s) (neg_nonpos.2 hθ)
  rw [raise, inf_assoc, inf_eq_right.2 (const_le_const (neg_nonpos.2 hθ))]
  refine this.trans_eq ?_
  rw [step_translate]; ring_nf

theorem norm_le_norm_inf (h : y ≤ const 0) (x : RealFiltration W.Sub) : ‖y‖ ≤ ‖y ⊓ x‖ := by
  rw [const_zero] at h
  have := IsSortingLattice.dist_le_of_mem_Icc (m := y ⊓ x) ⟨inf_le_left, h⟩ ⟨inf_le_left.trans h, le_rfl⟩
  first | exact this | (rw [dist_comm y, dist_comm (y ⊓ x)] at this; exact this)

end Filtrations

variable {K : Type} [Fintype K] [Nonempty K] {t : Tensor E W B} {S : (Pt K → ℝ) → E.Sub} {d 𝔡 C a u r δ θ e : ℝ} {ϖ : Λ}
  {loss : (K → RealFiltration W.Sub) → ℝ} {y : K → RealFiltration W.Sub}

variable (t S d 𝔡 C a u r δ ϖ loss) in
structure Count : Prop where
  dim : W.dim = 1
  isLoss : IsLoss t S d ϖ 𝔡 loss
  regular : IsRegularLoss C loss
  unit_pos : 0 < ϖ
  different_nonneg : 0 ≤ 𝔡
  nonneg : 0 ≤ a
  pos : 0 < r
  short : r ≤ 1 / 2
  room : a * r < d
  deep : 2 * 𝔡 * a * exp (u + r) < δ
  condition_inf : ∀ {y y' : RealFiltration W.Sub} (κ : K), y ∈ Icc (const (-a)) (const 0) →
    y' ∈ Icc (const (-a)) (const 0) → condition t S (cell (Ico u (u + r)) κ) (y ⊓ y') =
      condition t S (cell (Ico u (u + r)) κ) y ⊓ condition t S (cell (Ico u (u + r)) κ) y'
  val_sections : ∀ {y : K → RealFiltration W.Sub}, (∀ κ, y κ ∈ Icc (const (-a)) (const 0)) →
    d * val (sections t S (Ico u (u + r)) y) = d + r * 𝔼 κ, (y κ).mean

variable (t S d u r δ θ e ϖ y) in
structure Fills (s : ℝ) (U : B.Sub) : Prop where
  passes : d * relVal U (sections t S (Ico u (u + r)) fun κ => raise (y κ) s) ≤ e
  contact : d * contact (δ • ϖ) U (sections t S (Ico u (u + r)) fun _ => const (-θ)) ≤ δ * size ϖ * e
  rank : r * θ * 𝔼 κ, val ((y κ).step (θ - s)) - e ≤
    d * relVal U (sections t S (Ico u (u + r)) fun _ => const (-θ))

namespace Count

variable (h : Count t S d 𝔡 C a u r δ ϖ loss)
include h

theorem degree_pos : 0 < d := (mul_nonneg h.nonneg h.pos.le).trans_lt h.room

theorem depth_pos : 0 < δ := lt_of_le_of_lt (by have := h.nonneg; have := h.different_nonneg; positivity) h.deep

theorem contact_eq (mem : ∀ κ, y κ ∈ Icc (const (-a)) (const 0)) :
    d * sheetContact t S (δ • ϖ) (Ico u (u + r)) y =
      size ϖ * (𝔡 / 2 * (exp (u + r) - exp u) * 𝔼 κ, ‖y κ‖ ^ 2 - lossOver loss u r y) := by
  rw [h.isLoss h.nonneg mem h.pos h.short h.room h.deep, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    ((h.regular.continuous h.dim h.nonneg fun κ => isBounded_of_mem (mem κ) h.nonneg).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_exp]
  rfl

theorem step (low : ∀ κ, const (-a) ≤ y κ) {s : ℝ} (hs : 0 ≤ s) (hθ : θ ∈ Icc 0 a) {U : B.Sub}
    (fills : Fills t S d u r δ θ e ϖ y s U) :
    lossOver loss u r (fun κ => raise (y κ) s) - lossOver loss u r (fun κ => raise (y κ) (s + θ)) ≤
      3 * δ * e + 𝔡 * θ ^ 2 * r * exp u +
        δ * r * θ * (𝔼 κ, val ((y κ).step (-(s + θ))) - 𝔼 κ, val ((y κ).step (θ - s))) := by
  have hd := h.degree_pos
  have hδ := h.depth_pos
  have hϖ := size_pos h.unit_pos
  have h𝔡 := h.different_nonneg
  have hr := h.pos
  have depth : 0 ≤ δ • ϖ := smul_nonneg hδ.le h.unit_pos.le
  have m1 (κ) := raise_mem (low κ) h.nonneg hs
  have m2 : (const (-θ) : RealFiltration W.Sub) ∈ Icc (const (-a)) (const 0) :=
    ⟨const_le_const (neg_le_neg hθ.2), const_le_const (neg_nonpos.2 hθ.1)⟩
  have m3 (κ) : raise (y κ) s ⊓ const (-θ) ∈ Icc (const (-a)) (const 0) :=
    ⟨le_inf (m1 κ).1 m2.1, inf_le_right.trans m2.2⟩
  have inf : (fun κ => condition t S (cell (Ico u (u + r)) κ) (raise (y κ) s ⊓ const (-θ))) =
      (fun κ => condition t S (cell (Ico u (u + r)) κ) (raise (y κ) s)) ⊓
        fun κ => condition t S (cell (Ico u (u + r)) κ) (const (-θ)) :=
    funext fun κ => h.condition_inf κ (m1 κ) m2
  obtain ⟨passes, con, rank⟩ := fills
  set A := sections t S (Ico u (u + r)) fun κ => raise (y κ) s with hA
  set N := sections t S (Ico u (u + r)) fun _ => (const (-θ) : RealFiltration W.Sub) with hN
  have joint : sheetContact t S (δ • ϖ) (Ico u (u + r)) (fun κ => raise (y κ) s ⊓ const (-θ)) ≤
      sheetContact t S (δ • ϖ) (Ico u (u + r)) (fun κ => raise (y κ) s) +
        sheetContact t S (δ • ϖ) (Ico u (u + r)) (fun _ => const (-θ)) + contact (δ • ϖ) A N := by
    rw [sheetContact, inf]; exact jointContact_inf_le depth _ _
  have generic : d * relVal A N ≤ r * (θ * 𝔼 κ, val ((y κ).step (-(s + θ)))) := by
    have e : A ⊓ N = sections t S (Ico u (u + r)) fun κ => raise (y κ) s ⊓ const (-θ) := by
      rw [sections, inf, Finset.inf_inf]; rfl
    rw [relVal, mul_sub, e, h.val_sections m1, h.val_sections m3, add_sub_add_left_eq_sub, ← mul_sub,
      ← Finset.expect_sub_distrib, Finset.mul_expect _ _ θ]
    gcongr with κ
    exact mean_raise_sub_le h.dim hθ.1
  have far : d * contact (δ • ϖ) A N ≤ size ϖ * (3 * δ * e +
      δ * r * θ * (𝔼 κ, val ((y κ).step (-(s + θ))) - 𝔼 κ, val ((y κ).step (θ - s)))) := by
    have h1 := mul_le_mul_of_nonneg_left (contact_le_of_fills depth A U N) hd.le
    rw [size_smul] at h1
    have h2 := mul_le_mul_of_nonneg_left (add_le_add (sub_le_sub generic rank) passes) (mul_pos hδ hϖ).le
    linarith
  have c1 := h.contact_eq m1
  have c2 := h.contact_eq (y := fun _ => const (-θ)) fun _ => m2
  have c3 := h.contact_eq m3
  have shift : lossOver loss u r (fun κ => raise (y κ) s ⊓ const (-θ)) =
      lossOver loss u r fun κ => raise (y κ) (s + θ) := by
    simp only [raise_inf hθ.1]
    exact h.regular.lossOver_translate (fun κ =>
      isBounded_of_mem (raise_mem (low κ) h.nonneg (add_nonneg hs hθ.1)) h.nonneg) ..
  have mass : CompleteMetricLattice.mass W.Sub = 1 := h.dim
  rw [shift] at c3
  rw [h.regular.lossOver_const, Fintype.expect_const, norm_const, mass, sqrt_one, mul_one, sq_abs] at c2
  have width : 0 ≤ exp (u + r) - exp u := sub_nonneg.2 (exp_le_exp.2 (by linarith))
  have norms : 𝔡 / 2 * (exp (u + r) - exp u) * 𝔼 κ, ‖raise (y κ) s‖ ^ 2 ≤
      𝔡 / 2 * (exp (u + r) - exp u) * 𝔼 κ, ‖raise (y κ) s ⊓ const (-θ)‖ ^ 2 := by
    gcongr with κ
    exacts [EuclideanCone.norm_nonneg _, norm_le_norm_inf (m1 κ).2 _]
  have thin : 𝔡 / 2 * (exp (u + r) - exp u) * (-θ) ^ 2 ≤ 𝔡 / 2 * (2 * r * exp u) * (-θ) ^ 2 := by
    gcongr; exact exp_sub_le ⟨by linarith, le_rfl⟩ h.short
  refine le_of_mul_le_mul_left ?_ hϖ
  linarith [mul_le_mul_of_nonneg_left joint hd.le, mul_le_mul_of_nonneg_left (add_le_add norms thin) hϖ.le]

theorem lossOver_le (mem : ∀ κ, y κ ∈ Icc (const (-a)) (const 0)) {n : ℕ} (hθ : 0 < θ) (hn : n * θ = a)
    (fills : ∀ j < n, ∃ U, Fills t S d u r δ θ e ϖ y (j * θ) U) :
    lossOver loss u r y ≤ n * (3 * δ * e + 𝔡 * θ ^ 2 * r * exp u) + 2 * δ * r * θ := by
  set τ : ℝ → ℝ := fun c => 𝔼 κ, val ((y κ).step c) with hτ
  have hc : 0 < δ * r * θ := mul_pos (mul_pos h.depth_pos h.pos) hθ
  have key : ∀ j ≤ n, lossOver loss u r y ≤ lossOver loss u r (fun κ => raise (y κ) (j * θ)) +
      j * (3 * δ * e + 𝔡 * θ ^ 2 * r * exp u) + δ * r * θ * (τ (-(j * θ)) + τ (θ - j * θ)) := by
    intro j hj
    induction j with
    | zero =>
      have pos (c) : 0 ≤ τ c := Finset.expect_nonneg fun _ _ => CompleteMetricLattice.val_nonneg _
      have e (κ) : raise (y κ) 0 = y κ := by rw [raise, RealFiltration.translate_zero, inf_eq_left.2 (mem κ).2]
      simp only [Nat.cast_zero, zero_mul, e, add_zero, le_add_iff_nonneg_right]
      exact mul_nonneg hc.le (add_nonneg (pos _) (pos _))
    | succ j ih =>
      obtain ⟨U, hU⟩ := fills j hj
      have one : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have := h.step (fun κ => (mem κ).1) (by positivity) ⟨hθ.le, by nlinarith⟩ hU
      have ih := ih (by omega)
      rw [Nat.cast_succ, add_one_mul (j : ℝ) θ, show θ - (j * θ + θ) = -(j * θ) by ring]
      simp only [hτ] at ih ⊢
      linarith
  have le (c) : τ c ≤ 1 :=
    Finset.expect_le Finset.univ_nonempty fun _ _ => (CompleteMetricLattice.val_le_mass _).trans_eq h.dim
  have last (κ) : raise (y κ) a = const 0 := inf_eq_right.2 <| by
    simpa [translate_const] using translate_le_translate (mem κ).1 (le_refl a)
  have := key n le_rfl
  simp only [hn, last, h.regular.lossOver_const] at this
  linarith [mul_le_mul_of_nonneg_left (add_le_add (le (-a)) (le (θ - a))) hc.le]

end Count

end FontaineMazurTheory.DeRham.NoLoss
