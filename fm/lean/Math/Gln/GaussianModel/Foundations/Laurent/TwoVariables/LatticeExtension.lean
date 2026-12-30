import Gln.GaussianModel.Foundations.Laurent.TwoVariables.DoubleSeries

noncomputable section
namespace GaussianFoundations.Laurent.Ser

variable {F : Type} [OpField F] {X X' Θ Θ' : Ser (Ser F)} {a b : ℝ} {γ : Type*} [MulAction Sym γ] {z : γ}

structure Outer (Θ Θ' : Ser (Ser F)) : Prop where
  mul_inv : Θ * Θ' = 1
  inv_mul : Θ' * Θ = 1
  mem : ∃ a, Θ ∈ Val₂ 0 a
  inv_mem : ∃ a, Θ' ∈ Val₂ 0 a

namespace Outer

theorem symm (h : Outer Θ Θ') : Outer Θ' Θ := ⟨h.2, h.1, h.4, h.3⟩
theorem val (h : Outer Θ Θ') (v : Θ ∈ Val a) : Θ ∈ Val₂ 0 a := ⟨v, h.mem.choose_spec.2⟩
protected theorem plane (h : Outer Θ Θ') : Θ ∈ plane F := Val₂.plane h.mem.choose_spec

theorem mul (h : Outer Θ Θ') (k : Outer X X') : Outer (Θ * X) (X' * Θ') :=
  ⟨by rw [mul_assoc, ← mul_assoc X, k.1, one_mul, h.1], by rw [mul_assoc, ← mul_assoc Θ', h.2, one_mul, k.2],
    ⟨_, Val₂.mono (Val₂.mul h.3.choose_spec k.3.choose_spec) (by simp) le_rfl⟩, _, Val₂.mono (Val₂.mul k.4.choose_spec h.4.choose_spec) (by simp) le_rfl⟩

theorem copy (h : Outer Θ Θ') (g : Sym) : Outer (g • Θ) (g • Θ') :=
  ⟨by rw [← smul_mul', h.1, smul_one], by rw [← smul_mul', h.2, smul_one], h.3.imp fun _ => Val₂.copy, h.4.imp fun _ => Val₂.copy⟩

theorem zpow (n : ℤ) : Outer (t (Ser F) ^ n • 1) (t (Ser F) ^ (-n) • (1 : Ser (Ser F))) :=
  ⟨by simp [zpow_ne_zero], by simp [zpow_ne_zero], ⟨_, Val₂.zpow_smul Val₂.one⟩, _, Val₂.zpow_smul Val₂.one⟩

theorem one : Outer (1 : Ser (Ser F)) 1 := by simpa using zpow (F := F) 0

theorem step {e : Ser F} (i : e * e = e) (v : e ∈ Val 0) (n : ℤ) : Outer (C e + t (Ser F) ^ n • C (1 - e)) (C e + t (Ser F) ^ (-n) • C (1 - e)) := by
  have m (n : ℤ) : (C e + t (Ser F) ^ n • C (1 - e)) * (C e + t (Ser F) ^ (-n) • C (1 - e)) = 1 := by
    have : C e * C e = C e := by rw [← map_mul, i]
    simp [mul_add, add_mul, mul_sub, sub_mul, this, zpow_ne_zero]
  have w (n : ℤ) : ∃ a, C e + t (Ser F) ^ n • C (1 - e) ∈ Val₂ 0 a :=
    ⟨min 0 n, add_mem (Val₂.mono (Val₂.C v) le_rfl (by simp)) (Val₂.mono (Val₂.zpow_smul (Val₂.C (sub_mem Val.one v))) le_rfl (by simp))⟩
  exact ⟨m n, by simpa only [neg_neg] using m (-n), w _, w _⟩

end Outer

theorem exists_outer_of_integral (n : ℕ) (h : X ∈ Val 0) (k : X' ∈ Val (-n)) (e : X' * X = 1) :
    ∃ Θ Θ', Outer Θ Θ' ∧ Θ' * X ∈ Val 0 ∧ X' * Θ ∈ Val 0 := by
  induction n generalizing X X' with
  | zero => exact ⟨1, 1, .one, by simpa, by simpa using k⟩
  | succ n ih =>
    obtain ⟨y, r, v⟩ := exists_image (coeff 0 X)
    have o := Outer.step (by rw [← mul_assoc, r]) v 1
    have d := Val.sub_C h
    have p : C (1 - coeff 0 X * y) * X ∈ Val 1 := mem_val_one.2 ⟨by val, by rw [coeff_C_mul (Val.series h)]; simp [sub_mul, r]⟩
    have q : X' * C (coeff 0 X * y) = C y - X' * (X - C (coeff 0 X)) * C y := by simp [mul_sub, sub_mul, e, mul_assoc]
    obtain ⟨Θ, Θ', w, a, b⟩ := ih (X := (C (coeff 0 X * y) + t (Ser F) ^ (-1 : ℤ) • C (1 - coeff 0 X * y)) * X)
      (X' := X' * (C (coeff 0 X * y) + t (Ser F) ^ (1 : ℤ) • C (1 - coeff 0 X * y))) (by rw [add_mul, smul_mul_assoc]; val)
      (by rw [mul_add, q]; exact add_mem (sub_mem (by val) (by val)) (by val)) (by rw [mul_assoc, ← mul_assoc _ _ X, o.1, one_mul, e])
    exact ⟨_, _, o.mul w, by rwa [mul_assoc], by rwa [← mul_assoc]⟩

theorem exists_outer (h : X ∈ Val a) (k : X' ∈ Val b) (e : X * X' = 1) (f : X' * X = 1) (p : X ⫫ z) :
    ∃ Θ Θ', Outer Θ Θ' ∧ Θ' * X ∈ Val 0 ∧ X' * Θ ∈ Val 0 ∧ Θ ∈ Val₂ 0 a ∧ Θ' ∈ Val₂ 0 b ∧ Θ ⫫ z ∧ Θ' ⫫ z := by
  obtain ⟨Θ, Θ', o, u, v⟩ : ∃ Θ Θ', Outer Θ Θ' ∧ Θ' * X ∈ Val 0 ∧ X' * Θ ∈ Val 0 := by
    obtain ⟨m, l⟩ := exists_int_le a
    obtain ⟨n, j⟩ := exists_nat_ge (-b - m)
    obtain ⟨Θ, Θ', o, u, v⟩ := exists_outer_of_integral (X := t (Ser F) ^ (-m) • X) (X' := t (Ser F) ^ m • X') n (by val) (by val) (by simp [f, zpow_ne_zero])
    exact ⟨_, _, (Outer.zpow m).mul o, by rwa [mul_assoc, smul_one_mul], by rwa [← mul_assoc, mul_smul_one]⟩
  obtain ⟨g, x, q⟩ := p.exists_copy (Θ, Θ')
  have x' : g • X' = X' := left_inv_eq_right_inv (by rw [← x, ← smul_mul', f, smul_one]) e
  replace u : g • Θ' * X ∈ Val 0 := by rw [← x, ← smul_mul']; exact Val.copy u
  replace v : X' * g • Θ ∈ Val 0 := by rw [← x', ← smul_mul']; exact Val.copy v
  exact ⟨_, _, o.copy g, u, v, (o.copy g).val (by simpa only [← mul_assoc, e, one_mul] using Val.mul_right h v),
    (o.copy g).symm.val (by simpa only [mul_assoc, e, mul_one] using Val.mul_left u k), prod_apart.1 q⟩

end GaussianFoundations.Laurent.Ser
