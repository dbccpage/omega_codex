import Mathlib

noncomputable section
namespace Maass.Automorphic.Series
open Filter Topology Set Real
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def Second (u : ℝ → E) (x : ℝ) (c : E) : Prop := ∃ v : ℝ → E, (∀ᶠ t in 𝓝 x, HasDerivAt u (v t) t) ∧ HasDerivAt v c x

namespace Second
variable {u v : ℝ → E} {x : ℝ} {a b : E}

theorem sub : Second u x a → Second v x b → Second (fun t => u t - v t) x (a - b)
  | ⟨_, p, q⟩, ⟨_, r, s⟩ => ⟨_, (p.and r).mono fun _ h => h.1.sub h.2, q.sub s⟩

theorem map (L : E →L[ℝ] F) : Second u x a → Second (fun t => L (u t)) x (L a)
  | ⟨_, p, q⟩ => ⟨_, p.mono fun t h => L.hasFDerivAt.comp_hasDerivAt t h, L.hasFDerivAt.comp_hasDerivAt x q⟩

theorem const_add {c : ℝ} : Second u (c + x) a → Second (fun t => u (c + t)) x a
  | ⟨_, p, q⟩ => ⟨_, (((continuous_const_add c).tendsto x).eventually p).mono fun t h => h.comp_const_add c t, q.comp_const_add c x⟩

theorem const_sub {c : ℝ} : Second u (c - x) a → Second (fun t => u (c - t)) x a
  | ⟨_, p, q⟩ => ⟨_, (((continuous_sub_left c).tendsto x).eventually p).mono fun t h => h.comp_const_sub c t,
    by simpa using (q.comp_const_sub c x).fun_neg⟩

theorem nonpos {u : ℝ → ℝ} {a : ℝ} (h : Second u x a) (m : IsLocalMax u x) : a ≤ 0 := by
  obtain ⟨v, p, q⟩ := h
  obtain rfl : deriv (deriv u) x = a := (q.congr_of_eventuallyEq (p.mono fun t h => h.deriv)).deriv
  by_contra! k
  have e := eventuallyEq_of_isMinFilter_of_isMaxFilter (isLocalMin_of_deriv_deriv_pos k m.deriv_eq_zero p.self_of_nhds.continuousAt) m
  simp [e.deriv.deriv_eq] at k

end Second

theorem second_cos (κ c x : ℝ) : Second (fun x => cos (κ * x) * c) x (-κ ^ 2 * (cos (κ * x) * c)) :=
  ⟨_, .of_forall fun _ => (hasDerivAt_const_mul κ).cos.mul_const c, (((hasDerivAt_const_mul κ).sin.fun_neg.mul_const κ).mul_const c).congr_deriv (by ring)⟩

theorem second_exp (κ c A δ y : ℝ) :
    Second (fun y => c * (A * exp (-κ * y) + δ * exp (κ * y))) y (κ ^ 2 * (c * (A * exp (-κ * y) + δ * exp (κ * y)))) := by
  have k (A δ y : ℝ) : HasDerivAt (fun y => c * (A * exp (-κ * y) + δ * exp (κ * y))) (c * (-κ * A * exp (-κ * y) + κ * δ * exp (κ * y))) y :=
    ((((hasDerivAt_const_mul _).exp.const_mul A).add ((hasDerivAt_const_mul _).exp.const_mul δ)).const_mul c).congr_deriv (by ring)
  exact ⟨_, .of_forall (k A δ), (k _ _ y).congr_deriv (by ring)⟩

structure Strip (g : ℝ → ℝ → ℂ) (κ W Y : ℝ) : Prop where
  pos : 0 < κ
  width : 2 * κ * W = 1
  continuous : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) {p | Y ≤ p.2}
  left (y : ℝ) : g 0 y = 0
  right (y : ℝ) : g W y = 0
  laplace (x : ℝ) : ∀ y ≥ Y, ∃ a b, Second (g · y) x a ∧ Second (g x) y b ∧ ‖a + b‖ ≤ κ ^ 2 * ‖g x y‖

namespace Strip
variable {g : ℝ → ℝ → ℂ} {κ W Y : ℝ} (h : Strip g κ W Y)
include h

theorem cos_ge {x : ℝ} (i : x ∈ Icc 0 W) : cos 1 ≤ cos (2 * κ * x) :=
  cos_le_cos_of_nonneg_of_le_pi (by nlinarith [h.pos, i.1]) (by linarith [two_le_pi]) (by nlinarith [h.pos, h.width, i.2])

theorem rectangle {A δ T : ℝ} (a : 0 ≤ A) (d : 0 < δ)
    (k : ∀ x y, y = Y ∨ y = T → ‖g x y‖ ≤ cos 1 * (A * exp (-κ * y) + δ * exp (κ * y))) :
    ∀ x ∈ Icc 0 W, ∀ y ∈ Icc Y T, ‖g x y‖ ≤ A * exp (-κ * y) + δ * exp (κ * y) := by
  intro x' i' y' j'
  let B (x y : ℝ) := cos (2 * κ * x) * (A * exp (-κ * y) + δ * exp (κ * y))
  have b {x} (i : x ∈ Icc 0 W) (y) : 0 < B x y := mul_pos (cos_one_pos.trans_le (h.cos_ge i)) (by positivity)
  obtain ⟨⟨x, y⟩, ⟨i, j⟩, m⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn (f := fun p : ℝ × ℝ => ‖g p.1 p.2‖ / B p.1 p.2)
    ⟨(x', y'), i', j'⟩ ((h.continuous.mono fun p i => i.2.1).norm.div (by fun_prop) fun p i => (b i.1 _).ne')
  dsimp only at i j
  set M := ‖g x y‖ / B x y
  have e : ‖g x y‖ = M * B x y := (div_mul_cancel₀ _ (b i y).ne').symm
  replace m {s t} (i : s ∈ Icc 0 W) (j : t ∈ Icc Y T) : ‖g s t‖ ≤ M * B s t := (div_le_iff₀ (b i t)).1 (m (mk_mem_prod i j))
  clear_value M
  suffices M ≤ 1 from (m i' j').trans ((mul_le_of_le_one_left (b i' _).le this).trans (mul_le_of_le_one_left (by positivity) (cos_le_one _)))
  by_contra! l
  have l : B x y < ‖g x y‖ := by nlinarith [b i y]
  have n := (b i y).trans l
  have u : Icc 0 W ∈ 𝓝 x := Icc_mem_nhds (i.1.lt_of_ne (by rintro rfl; simp [h.left] at n)) (i.2.lt_of_ne (by rintro rfl; simp [h.right] at n))
  have w : ¬(y = Y ∨ y = T) := fun w => l.not_ge ((k x y w).trans (mul_le_mul_of_nonneg_right (h.cos_ge i) (by positivity)))
  have v : Icc Y T ∈ 𝓝 y := Icc_mem_nhds (j.1.lt_of_ne' (not_or.1 w).1) (j.2.lt_of_ne (not_or.1 w).2)
  obtain ⟨L, o, r⟩ := exists_dual_vector ℝ (g x y) n.ne'
  replace r : L (g x y) = M * B x y := r.trans e
  replace o (z : ℂ) : |L z| ≤ ‖z‖ := by simpa [o] using L.le_opNorm z
  replace m {s t} (i : s ∈ Icc 0 W) (j : t ∈ Icc Y T) : L (g s t) - M * B s t ≤ L (g x y) - M * B x y := by
    linarith [m i j, (abs_le.1 (o (g s t))).2]
  obtain ⟨p, q, P, Q, z⟩ := h.laplace x y j.1
  have P : L p - M * (-(2 * κ) ^ 2 * B x y) ≤ 0 :=
    ((P.map L).sub ((second_cos ..).map (.mul ℝ ℝ M))).nonpos (mem_of_superset u fun s i => m i j)
  have Q : L q - M * (κ ^ 2 * B x y) ≤ 0 :=
    ((Q.map L).sub ((second_exp ..).map (.mul ℝ ℝ M))).nonpos (mem_of_superset v fun t j => m i j)
  have o := (abs_le.1 (o (p + q))).1
  have n := mul_pos (pow_pos h.pos 2) n
  rw [map_add] at o
  rw [e] at z n
  linarith

theorem decay {C : ℝ} {n : ℕ} (k : ∀ x, ∀ y ≥ Y, ‖g x y‖ ≤ C * y ^ n) {x y : ℝ} (i : x ∈ Icc 0 W) (j : Y ≤ y) :
    ‖g x y‖ ≤ C * Y ^ n / cos 1 / exp (-κ * Y) * exp (-κ * y) := by
  have c := cos_one_pos
  have p := (norm_nonneg _).trans (k 0 Y le_rfl)
  set A := C * Y ^ n / cos 1 / exp (-κ * Y) with e
  have a : 0 ≤ A := by positivity
  refine le_of_forall_pos_le_add fun ε d => ?_
  obtain ⟨δ, d', rfl⟩ : ∃ δ > 0, δ * exp (κ * y) = ε := ⟨ε / exp (κ * y), by positivity, by field_simp⟩
  obtain ⟨T, t, u⟩ := ((eventually_ge_atTop y).and (((isLittleO_pow_exp_pos_mul_atTop n h.pos).const_mul_left C).def (mul_pos c d'))).exists
  refine h.rectangle a d' ?_ x i y ⟨j, t⟩
  rintro x y (rfl | rfl)
  · refine (k x y le_rfl).trans ?_
    rw [mul_add]
    exact le_add_of_le_of_nonneg (le_of_eq (by rw [e]; field_simp)) (by positivity)
  · refine (k x y (j.trans t)).trans ((le_abs_self _).trans (u.trans ?_))
    rw [mul_add]
    exact le_add_of_nonneg_of_le (by positivity) (by simp [mul_assoc])

end Strip
end Maass.Automorphic.Series
