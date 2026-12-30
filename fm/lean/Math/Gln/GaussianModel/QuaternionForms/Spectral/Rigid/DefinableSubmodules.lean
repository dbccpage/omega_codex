import Gln.GaussianModel.QuaternionForms.Rings.Subring
import Gln.GaussianModel.QuaternionForms.Rings.TensorPowers

noncomputable section
namespace QuaternionForms.Rigid
open GaussianFoundations.Laurent Set Function Matrix

structure Formula (R : Type) where
  κ : Type
  [finite : Fintype κ]
  [nonempty : Nonempty κ]
  g : κ → κ → R
  src : κ → R
  tgt : κ → R

attribute [instance] Formula.finite Formula.nonempty

namespace Formula
variable {R B B' H : Type} [Ring B] [Ring B'] (Φ Ψ : Formula R) {u w : B}

def Holds (σ : R → B) (u w : B) : Prop :=
  ∃ y : Φ.κ → B, (∀ i, ∑ k, σ (Φ.g i k) * y k = 0) ∧ ∑ k, σ (Φ.src k) * y k = u ∧ ∑ k, σ (Φ.tgt k) * y k = w

def Mem (σ : R → B) (w : B) : Prop := ∃ u, Φ.Holds σ u w

def coeffs : Set R := range (uncurry Φ.g) ∪ range Φ.src ∪ range Φ.tgt

instance : Finite Φ.coeffs := by unfold coeffs; infer_instance

@[reducible] def conv : Formula R := ⟨Φ.κ, Φ.g, Φ.tgt, Φ.src⟩

section
variable {Φ} {σ : R → B} {τ : R → B'}

theorem mem_iff : Φ.Mem σ w ↔ ∃ y : Φ.κ → B, (∀ i, ∑ k, σ (Φ.g i k) * y k = 0) ∧ ∑ k, σ (Φ.tgt k) * y k = w :=
  ⟨fun ⟨_, y, z, _, e⟩ => ⟨y, z, e⟩, fun ⟨y, z, e⟩ => ⟨_, y, z, rfl, e⟩⟩

theorem Mem.zero : Φ.Mem σ 0 := mem_iff.2 ⟨0, by simp⟩

theorem Mem.add (h : Φ.Mem σ u) (k : Φ.Mem σ w) : Φ.Mem σ (u + w) :=
  let ⟨x, p⟩ := mem_iff.1 h; let ⟨y, q⟩ := mem_iff.1 k; mem_iff.2 ⟨x + y, by simp [mul_add, Finset.sum_add_distrib, p, q]⟩

@[simp] theorem holds_conv : Φ.conv.Holds σ u w ↔ Φ.Holds σ w u := exists_congr fun _ => and_congr_right' and_comm

theorem Holds.map (h : Φ.Holds σ u w) (φ : B →+ B') (e : ∀ r ∈ Φ.coeffs, ∀ y, τ r * φ y = φ (σ r * y)) : Φ.Holds τ (φ u) (φ w) := by
  obtain ⟨y, z, rfl, rfl⟩ := h
  have k (f : Φ.κ → R) (m : ∀ k, f k ∈ Φ.coeffs) : ∑ k, τ (f k) * φ (y k) = φ (∑ k, σ (f k) * y k) := by simp [e _ (m _)]
  exact ⟨fun k => φ (y k), fun i => by rw [k (Φ.g i) fun k => .inl (.inl ⟨(i, k), rfl⟩), z, map_zero], k _ (by simp [coeffs]), k _ (by simp [coeffs])⟩

theorem Holds.mul (h : Φ.Holds σ u w) (e : B) : Φ.Holds σ (u * e) (w * e) := h.map (.mulRight e) (by simp [mul_assoc])

theorem Holds.left {τ : R → B} {n : B} (h : Φ.Holds σ u w) (e : ∀ r ∈ Φ.coeffs, τ r * n = n * σ r) : Φ.Holds τ (n * u) (n * w) :=
  h.map (.mulLeft n) (by simp +contextual [← mul_assoc, e])

theorem Holds.ringHom (h : Φ.Holds σ u w) (φ : B →+* B') : Φ.Holds (fun r => φ (σ r)) (φ u) (φ w) := h.map φ.toAddMonoidHom (by simp)
theorem Mem.mul (h : Φ.Mem σ w) (e : B) : Φ.Mem σ (w * e) := let ⟨_, h⟩ := h; ⟨_, h.mul e⟩

theorem Mem.left {τ : R → B} {n : B} (h : Φ.Mem σ w) (e : ∀ r ∈ Φ.coeffs, τ r * n = n * σ r) : Φ.Mem τ (n * w) :=
  let ⟨_, h⟩ := h; ⟨_, h.left e⟩

end

variable [Ring R]

@[reducible] def one (g c f : R) : Formula R := ⟨Unit, fun _ _ => g, fun _ => c, fun _ => f⟩

@[reducible] def join (g c f : Φ.κ → R) (g' c' f' : Ψ.κ → R) : Formula R :=
  let row (x : Φ.κ → R) (y : Ψ.κ → R) : (Φ.κ ⊕ Ψ.κ) ⊕ Unit → R := Sum.elim (Sum.elim x y) 0
  ⟨_, Sum.elim (Sum.elim (fun i => row (Φ.g i) 0) fun i => row 0 (Ψ.g i)) fun _ => row g (-g'), row c c', row f f'⟩

def comp : Formula R := Φ.join Ψ Φ.tgt Φ.src 0 Ψ.src 0 Ψ.tgt

def add : Formula R := Φ.join Ψ Φ.src Φ.src Φ.tgt Ψ.src 0 Ψ.tgt

variable {Φ Ψ} [FunLike H R B] [NonUnitalRingHomClass H R B] {σ : H}

omit [Ring R] in
theorem holds_one {σ : R → B} {g c f : R} : (one g c f).Holds σ u w ↔ ∃ y, σ g * y = 0 ∧ σ c * y = u ∧ σ f * y = w :=
  ⟨fun ⟨y, h⟩ => ⟨y (), by simpa using h⟩, fun ⟨y, h⟩ => ⟨fun _ => y, by simpa using h⟩⟩

theorem holds_join {g c f g' c' f'} : (Φ.join Ψ g c f g' c' f').Holds σ u w ↔ ∃ (x : Φ.κ → B) (y : Ψ.κ → B),
    (∀ i, ∑ k, σ (Φ.g i k) * x k = 0) ∧ (∀ i, ∑ k, σ (Ψ.g i k) * y k = 0) ∧ ∑ k, σ (g k) * x k = ∑ k, σ (g' k) * y k ∧
      ∑ k, σ (c k) * x k + ∑ k, σ (c' k) * y k = u ∧ ∑ k, σ (f k) * x k + ∑ k, σ (f' k) * y k = w :=
  ⟨fun ⟨y, h⟩ => ⟨fun k => y (.inl (.inl k)), fun k => y (.inl (.inr k)), by simpa [and_assoc, add_neg_eq_zero] using h⟩,
    fun ⟨x, y, h⟩ => ⟨Sum.elim (Sum.elim x y) 0, by simpa [and_assoc, add_neg_eq_zero] using h⟩⟩

theorem holds_comp : (Φ.comp Ψ).Holds σ u w ↔ ∃ x, Φ.Holds σ u x ∧ Ψ.Holds σ x w := by
  rw [comp, holds_join]; simp only [Holds, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  exact ⟨fun ⟨x, y, a, b, c, d, e⟩ => ⟨_, ⟨x, a, d, c⟩, y, b, rfl, e⟩, fun ⟨_, ⟨x, a, d, c⟩, y, b, f, e⟩ => ⟨x, y, a, b, c.trans f.symm, d, e⟩⟩

theorem holds_add : (Φ.add Ψ).Holds σ u w ↔ ∃ x y, Φ.Holds σ u x ∧ Ψ.Holds σ u y ∧ x + y = w := by
  rw [add, holds_join]; simp only [Holds, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
  exact ⟨fun ⟨x, y, a, b, c, d, e⟩ => ⟨_, _, ⟨x, a, d, rfl⟩, ⟨y, b, c ▸ d, rfl⟩, e⟩,
    fun ⟨_, _, ⟨x, a, d, p⟩, ⟨y, b, c, q⟩, e⟩ => ⟨x, y, a, b, d.trans c.symm, d, by rw [p, q, e]⟩⟩

theorem Mem.unit (h : Φ.Mem σ w) : σ 1 * w = w := by
  obtain ⟨y, -, rfl⟩ := mem_iff.1 h
  simp [Finset.mul_sum, ← mul_assoc, ← map_mul]

theorem mem_comp_one {g c f : R} : (Φ.comp (one g c f)).Mem σ w ↔ ∃ y, σ g * y = 0 ∧ Φ.Mem σ (σ c * y) ∧ σ f * y = w := by
  simp only [Mem, holds_comp, holds_one]; grind

end Formula

variable {R B H κ : Type} [NRing R] [Ring B] [Fintype κ] [DecidableEq κ]

theorem exists_units (k κ : Type) [OpField k] [Fintype κ] [DecidableEq κ] [Nonempty κ] {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] (z : γ) :
    ∃ u : κ → κ → k, (∀ i j k l, u i j * u k l = if j = k then u i l else 0) ∧ ∑ i, u i i = 1 ∧
      (∀ i j, ‖u i j‖ = (Fintype.card κ : ℝ)⁻¹) ∧ u ⫫ z := by
  obtain ⟨u, m, s, r⟩ := exists_matrix_units k κ
  obtain ⟨g, p⟩ := exists_apart_copy u z
  exact ⟨g • u, by simp [← smul_mul', m], by simp [← Finset.smul_sum, s], by simpa, p⟩

theorem exists_conj_scalar [h : HasConst R] [Nonempty κ] (X Y : Matrix κ κ R) :
    ∃ (U : Matrix κ κ R) (x y : R), U * U = 1 ∧ X = U * scalar κ x * U ∧ Y = U * scalar κ y * U := by
  obtain ⟨k, _, c, -⟩ := h.out
  obtain ⟨u, m, s, -, p⟩ := exists_units k κ (fun i j => X i j, fun i j => Y i j)
  have m i j k l : c (u i j) * c (u k l) = if j = k then c (u i l) else 0 := by rw [← map_mul, m]; split <;> simp
  have s : ∑ i, c (u i i) = 1 := by rw [← map_sum, s, map_one]
  let U : Matrix κ κ R := of fun i j => c (u j i)
  have o : U * U = 1 := by ext i j; simp [U, Matrix.mul_apply, m, s, Matrix.one_apply]
  have e (X : Matrix κ κ R) (p : u ⫫ fun i j => X i j) : X = U * scalar κ (∑ i, ∑ j, c (u i j) * X i j) * U := by
    have : X * U = U * scalar κ (∑ i, ∑ j, c (u i j) * X i j) := by
      ext i l
      rw [scalar_apply, mul_diagonal]
      simp [U, Matrix.mul_apply, Finset.mul_sum, ← mul_assoc, m, fun j => (c.apart ((((p.symm.apply i).apply j).symm.apply l).apply j)).comm.eq]
    rw [← this, mul_assoc, o, mul_one]
  exact ⟨U, _, _, o, e X (apart_prod.1 p).1, e Y (apart_prod.1 p).2⟩

def act (σ : R → B) (X : Matrix κ κ R) (y : κ → B) (i : κ) : B := ∑ k, σ (X i k) * y k

variable [FunLike H R B] [NonUnitalRingHomClass H R B] {σ : H}

omit [DecidableEq κ] in
theorem sum_act (f : κ → R) (X : Matrix κ κ R) (y) : ∑ k, σ (f k) * act σ X y k = ∑ l, σ (∑ k, f k * X k l) * y l := by
  simpa [act, Finset.mul_sum, Finset.sum_mul, mul_assoc] using Finset.sum_comm

omit [DecidableEq κ] in
theorem act_mul (X Y : Matrix κ κ R) (y) : act σ (X * Y) y = act σ X (act σ Y y) := funext fun _ => (sum_act ..).symm

theorem act_scalar (x : R) (y) : act σ (scalar κ x) y = fun i => σ x * y i := by ext; simp [act, diagonal_apply, apply_ite σ]

variable [HasConst R]

theorem Formula.exists_kernel (Φ : Formula R) : ∃ (g : R) (f : Φ.κ → R), ∀ {B : Type} [Ring B] (σ : R →ₙ+* B) w,
    Φ.Mem σ w ↔ ∃ y : Φ.κ → B, (∀ k, σ g * y k = 0) ∧ ∑ k, σ (f k) * y k = w := by
  classical
  obtain ⟨U, g, -, o, e, -⟩ := exists_conj_scalar (of Φ.g) 0
  have l : scalar _ g * U = U * of Φ.g := by simp only [e, ← mul_assoc, o, one_mul]
  have r : of Φ.g * U = U * scalar _ g := by simp only [e, mul_assoc, o, mul_one]
  refine ⟨g, Φ.tgt ᵥ* U, fun σ w => Formula.mem_iff.trans ⟨?_, ?_⟩⟩ <;> rintro ⟨y, z, rfl⟩ <;> refine ⟨act σ U y, fun i => ?_, ?_⟩
  · have := congrArg (act σ · y i) l
    simp only [act_mul, act_scalar] at this
    rw [this]; simp [act, z]
  · rw [sum_act]; change ∑ l, σ ((Φ.tgt ᵥ* U ᵥ* U) l) * _ = _; simp [o]
  · have := congrArg (act σ · y i) r
    simp only [act_mul, act_scalar] at this
    exact this.trans (by simp [act, z])
  · exact sum_act ..

theorem Formula.exists_dvd (Φ : Formula R) : ∃ a b : R, ∀ {B : Type} [Ring B] (σ : R →ₙ+* B), Φ.Mem σ (σ 1) ↔ σ (a * b) ∣ σ a := by
  classical
  let X : Matrix (Φ.κ ⊕ Unit) (Φ.κ ⊕ Unit) R := fromBlocks (of Φ.g) 0 (of fun _ => Φ.tgt) 1
  let Y : Matrix (Φ.κ ⊕ Unit) (Φ.κ ⊕ Unit) R := fromBlocks 1 0 0 0
  obtain ⟨U, a, b, o, p, q⟩ := exists_conj_scalar X Y
  have o' (Z) : U * (U * Z) = (Z : Matrix _ (Φ.κ ⊕ Unit) R) := by rw [← mul_assoc, o, one_mul]
  have pq : X * Y = U * scalar _ (a * b) * U := by simp only [p, q, mul_assoc, o', map_mul]
  refine ⟨a, b, fun σ => ?_⟩
  have c {X Y} (h : ∀ y, ∃ x, act σ X x = act σ Y y) (y) : ∃ x, act σ (U * X * U) x = act σ (U * Y * U) y :=
    let ⟨x, e⟩ := h (act σ U y); ⟨act σ U x, by rw [← act_mul, mul_assoc _ U U, o, mul_one]; simp only [act_mul, e]⟩
  trans ∀ y, ∃ x, act σ (X * Y) x = act σ X y
  · rw [Formula.mem_iff]; simp only [X, Y, fromBlocks_multiply]
    refine ⟨fun ⟨x, z, e⟩ y => ⟨Sum.elim (fun k => y (.inl k) + x k * y (.inr ())) 0, ?_⟩, fun h => ?_⟩
    · ext (i | i) <;> simp [act, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, z, e]
    · obtain ⟨x, e⟩ := h (Sum.elim 0 1)
      exact ⟨fun k => x (.inl k), by simpa [funext_iff, act] using e⟩
  refine ⟨fun h => ?_, fun ⟨z, e⟩ => ?_⟩
  · obtain ⟨x, e⟩ := c h 1
    rw [pq, p] at e
    simp only [mul_assoc, o, o', mul_one, act_scalar] at e
    exact ⟨x (.inr ()), by simpa using (congrFun e (.inr ())).symm⟩
  · rw [pq, p]; exact c fun y => ⟨fun i => z * y i, by simp only [act_scalar, ← mul_assoc, ← e]⟩

end QuaternionForms.Rigid
