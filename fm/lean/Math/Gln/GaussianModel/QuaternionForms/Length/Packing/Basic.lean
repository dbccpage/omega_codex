import Gln.GaussianModel.QuaternionForms.Length.Defs

noncomputable section
namespace QuaternionForms.Mx
open GaussianFoundations.Laurent Function Matrix

variable {A B k ι κ μ : Type} [Ring A] [Ring B] [OpField k] {e : A} {γ : Type*} [MulAction 𝔖 γ] {z : γ}

section
variable [MulSemiringAction 𝔖 A] {a : Matrix ι κ A}

instance nominal [Finite ι] [Finite κ] [Nominal A] : Nominal (Matrix ι κ A) := inferInstanceAs (Nominal (ι → κ → A))

theorem entry_apart {i j} (h : a ⫫ z) : a i j ⫫ z := h.of fun _ e => congrFun₂ e i j

theorem apart_iff [Finite ι] [Finite κ] [Nominal γ] : a ⫫ z ↔ ∀ i j, a i j ⫫ z :=
  (pi_apart (x := fun i j => a i j)).trans (forall_congr' fun _ => pi_apart)

theorem lies_iff [Finite ι] [Finite κ] {S} : Lies S a ↔ ∀ i j, Lies S (a i j) := (lies_pi (x := fun i j => a i j)).trans (forall_congr' fun _ => lies_pi)

theorem copy_mul [Fintype κ] (g : 𝔖) (a : Matrix ι κ A) (b : Matrix κ μ A) : g • (a * b) = g • a * g • b := by
  ext; simp [mul_apply, Finset.smul_sum]

theorem mul_apart [Fintype κ] {b : Matrix κ μ A} (h : a ⫫ z) (l : b ⫫ z) : a * b ⫫ z := h.of₂ l fun g p q => by rw [copy_mul, p, q]

instance copies [Fintype ι] [DecidableEq ι] : MulSemiringAction 𝔖 (Matrix ι ι A) where
  smul_one g := by ext; simp [one_apply]
  smul_mul := copy_mul

end

namespace Packing

attribute [simp] proj_inj inj_mul mul_proj

variable (P : Packing e ι)

theorem proj_mul_inj [DecidableEq ι] (i j) : P.proj i * P.inj j = if i = j then e else 0 := by
  split_ifs with h <;> simp [h, P.proj_inj_of_ne]

@[simps] def map {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B] (φ : F) : Packing (φ e) ι :=
  ⟨fun i => φ (P.inj i), fun i => φ (P.proj i), fun _ => by rw [← map_mul, P.proj_inj], fun h => by rw [← map_mul, P.proj_inj_of_ne h, map_zero],
    fun _ => by rw [← map_mul, P.inj_mul], fun _ => by rw [← map_mul, P.mul_proj]⟩

@[simps] def comp (f : κ ↪ ι) : Packing e κ := ⟨fun i => P.inj (f i), fun i => P.proj (f i), by simp, fun h => P.proj_inj_of_ne (f.injective.ne h), by simp, by simp⟩

def Full [Fintype ι] : Prop := ∑ i, P.inj i * P.proj i = 1

theorem Full.map [Fintype ι] {P : Packing e ι} (h : P.Full) {F : Type*} [FunLike F A B] [RingHomClass F A B] (φ : F) : (P.map φ).Full := by
  simpa [Full] using congrArg φ h

end Packing

variable [Fintype ι] [Fintype κ] [Fintype μ]

variable (ι) in
theorem exists_packing {e : k} (i : e * e = e) (l : Fintype.card ι * ‖e‖ ≤ 1) : ∃ P : Packing e ι, Fintype.card ι * ‖e‖ = 1 → P.Full := by
  obtain ⟨f, o, r, s⟩ := exists_orthogonal k _ (norm_nonneg e) l
  choose a b ab ba fa ae eb bf using fun n => exists_equivalent (o.idem n) i (r n)
  refine ⟨.comp ⟨a, b, ba, fun {m n} h => ?_, ae, eb⟩ (Fintype.equivFin ι).toEmbedding, fun h => ?_⟩
  · rw [← bf, ← fa, mul_assoc, ← mul_assoc (f m), o.ortho h]; simp
  · simp only [Packing.Full, Packing.comp_inj, Packing.comp_proj, ab, Equiv.coe_toEmbedding, Equiv.sum_comp]
    exact (isUnit_iff_rank.2 (s.trans h)).mul_left_cancel (by rw [mul_one]; exact o.isIdempotentElem_sum)

variable (k ι) in
theorem exists_full [Nonempty ι] [Nominal γ] (z : γ) :
    ∃ (e : k) (P : Packing e ι), e * e = e ∧ ‖e‖ = (Fintype.card ι : ℝ)⁻¹ ∧ P.Full ∧ e ⫫ z ∧ ∀ i, P.inj i ⫫ z ∧ P.proj i ⫫ z := by
  obtain ⟨e, i, r⟩ := exists_idempotent k (r := (Fintype.card ι : ℝ)⁻¹) (by positivity) (Nat.cast_inv_le_one _)
  obtain ⟨P, f⟩ := exists_packing ι i (by simp [r])
  obtain ⟨g, h⟩ := exists_apart_copy (e, P.inj, P.proj) z
  simp only [Prod.smul_mk, prod_apart] at h
  exact ⟨_, P.map (MulSemiringAction.toRingHom 𝔖 k g), by rw [← map_mul, i], by simp [r], (f (by simp [r])).map _, h.1, fun i => ⟨h.2.1.apply i, h.2.2.apply i⟩⟩

variable (P : Packing e ι) (Q : Packing e κ) (R : Packing e μ) (a a' : Matrix ι κ A)

@[simp] theorem pack_zero : pack P Q 0 = 0 := by simp [pack]
@[simp] theorem pack_add : pack P Q (a + a') = pack P Q a + pack P Q a' := by simp [pack, mul_add, add_mul, Finset.sum_add_distrib]
@[simp] theorem pack_neg : pack P Q (-a) = -pack P Q a := by simp [pack]
@[simp] theorem pack_sub : pack P Q (a - a') = pack P Q a - pack P Q a' := by simp [sub_eq_add_neg]
theorem pack_one [DecidableEq ι] : pack P P 1 = ∑ i, P.inj i * P.proj i := by simp [pack, one_apply]

theorem map_pack {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B] (φ : F) : φ (pack P Q a) = pack (P.map φ) (Q.map φ) (a.map φ) := by
  simp [pack]

theorem proj_mul_pack (i) : P.proj i * pack P Q a = ∑ j, e * a i j * Q.proj j := by
  classical simp [pack, Finset.mul_sum, ← mul_assoc, P.proj_mul_inj]

theorem pack_mul_inj (j) : pack P Q a * Q.inj j = ∑ i, P.inj i * (a i j * e) := by
  classical simp [pack, Finset.sum_mul, mul_assoc, Q.proj_mul_inj]

theorem proj_pack_inj (i j) : P.proj i * pack P Q a * Q.inj j = e * a i j * e := by
  classical simp [proj_mul_pack, Finset.sum_mul, mul_assoc, Q.proj_mul_inj]

theorem pack_mul {b : Matrix κ μ A} (c : ∀ i j, Commute e (b i j)) : pack P R (a * b) = pack P Q a * pack Q R b := by
  rw [pack.eq_1 P, pack.eq_1 P]
  simp only [Finset.sum_mul, mul_assoc, proj_mul_pack, (c _ _).left_comm, R.mul_proj, mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

def Packing.swap : Matrix ι ι A := .of fun i j => P.inj j * P.proj i

variable [DecidableEq ι]

theorem Packing.swap_conj {a : Matrix ι ι A} (c : ∀ i j l, Commute (P.inj l) (a i j) ∧ Commute (P.proj l) (a i j)) :
    P.swap * a * P.swap = diagonal fun _ => pack P P a := by
  ext i l
  have h j m : P.inj j * P.proj i * a j m * (P.inj l * P.proj m) = P.inj j * (P.proj i * P.inj l) * a j m * P.proj m := by
    simp only [mul_assoc, (c j m l).1.symm.left_comm]
  simp only [mul_apply, swap, of_apply, Finset.sum_mul, h, P.proj_mul_inj, diagonal_apply, pack]
  split_ifs
  · simpa using Finset.sum_comm
  · simp

theorem Packing.Full.swap_swap {P : Packing e ι} (h : P.Full) : P.swap * P.swap = 1 := by
  simpa [pack_one, show _ = _ from h] using P.swap_conj (a := 1) fun i j l => by rw [one_apply]; split <;> simp

theorem exists_scalar {A : Type} [NRing A] {α : Type*} [Countable α] (c : k →ᵣ A) (a : α → Matrix ι ι A) :
    ∃ (S : Matrix ι ι k) (b : α → A), S * S = 1 ∧ ∀ n, S.map c * a n * S.map c = diagonal fun _ => b n := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, 1, by simp, fun _ => Subsingleton.elim ..⟩
  obtain ⟨e, P, -, -, f, -, h⟩ := exists_full k ι a
  have s : P.swap.map c = (P.map c).swap := by ext; simp [Packing.swap]
  have p {x} (h : x ⫫ a) (n i j) : Commute (c x) (a n i j) := NRing.commute (c.apart (entry_apart (h.symm.apply n)).symm)
  exact ⟨P.swap, _, f.swap_swap, fun n => s ▸ Packing.swap_conj _ fun i j l => ⟨p (h l).1 .., p (h l).2 ..⟩⟩

end QuaternionForms.Mx
