import Mathlib

noncomputable section
namespace GaussianFoundations.Lines
variable {G α : Type*} [Group G] [MulAction G α]

variable (G α) in
structure IsSharp : Prop where
  two {a b c d : α} : a ≠ b → c ≠ d → ∃ g : G, g • a = c ∧ g • b = d
  ext {a b : α} {g h : G} : a ≠ b → g • a = h • a → g • b = h • b → g = h
  comm {a : α} {g h : G} : g • a = a → h • a = a → g * h = h * g

namespace IsSharp

variable (α) in
def Translates (g : G) : Prop := ∀ z : α, g • z = z → g = 1

theorem Translates.conj {g : G} (h : Translates α g) (k : G) : Translates α (k * g * k⁻¹) := fun z e => by
  rw [h (k⁻¹ • z) (by rwa [eq_inv_smul_iff, ← mul_smul, ← mul_smul])]; simp

theorem Translates.inv {g : G} (h : Translates α g) : Translates α g⁻¹ := fun z e => by
  rw [h z (inv_smul_eq_iff.1 e).symm, inv_one]

variable (H : IsSharp G α) {a b c z : α} {g h : G}
include H

theorem involutive (ne : a ≠ b) (ha : g • a = b) (hb : g • b = a) (z : α) : g • g • z = z := by
  rw [← mul_smul, H.ext (g := g * g) (h := 1) ne (by simp [mul_smul, ha, hb]) (by simp [mul_smul, ha, hb]), one_smul]

theorem conj (hg : ∀ z : α, g • g • z = z) (hh : ∀ z : α, h • h • z = z) (ne : a ≠ g • a) {k : G} (e : k • g • a = h • k • a) :
    k * g = h * k :=
  H.ext ne (by simp [mul_smul, e]) (by simp [mul_smul, e, hg, hh])

theorem involution_unique (hg : ∀ z : α, g • g • z = z) (hh : ∀ z : α, h • h • z = z) (ha : a ≠ g • a) (hb : b ≠ h • b)
    (gz : g • z = z) (hz : h • z = z) : g = h := by
  obtain ⟨k, k₁, k₂⟩ := H.two ha hb
  have e := H.conj hg hh ha (k := k) (by rw [k₁, k₂])
  have : k • z = z := by
    by_contra n
    have : h = 1 := H.ext n (by rw [← mul_smul, ← e, mul_smul, gz, one_smul]) (by rw [hz, one_smul])
    simp [this] at hb
  rw [H.comm this gz] at e
  exact mul_right_cancel e

theorem existsUnique (a b : α) : ∃! g : G, Translates α g ∧ g • a = b := by
  obtain rfl | ne := eq_or_ne a b
  · exact ⟨1, ⟨fun _ _ => rfl, one_smul _ _⟩, fun g h => h.1 _ h.2⟩
  obtain ⟨ι, ιa, ιb⟩ := H.two ne ne.symm
  have hι := H.involutive ne ιa ιb
  have nι : a ≠ ι • a := ιa ▸ ne
  have key (g : G) (hg : Translates α g) (ga : g • a = b) (z : α) : (ι * g) • (ι * g) • z = z := by
    set e := ι * g with he
    have ea : e • a = a := by rw [he, mul_smul, ga, ιb]
    by_cases eb : b = e • b
    · simp [H.ext (g := e) (h := 1) ne (by simpa) (by simp [← eb])]
    obtain ⟨j, j₁, j₂⟩ := H.two eb (Ne.symm eb)
    have hj := H.involutive eb j₁ j₂
    by_cases ja : a = j • a
    · rw [H.ext (g := e) (h := j) ne (ea.trans ja) j₁.symm, hj]
    obtain ⟨k, k₁, k₂⟩ := H.two ja ne
    have c := congrArg (· • b) (H.conj hj hι ja (k := k) (by rw [k₁, k₂, ιa]))
    simp only [mul_smul, j₁] at c
    rw [← mul_smul k, H.comm k₁ ea, he, mul_smul, mul_smul, smul_left_cancel_iff] at c
    simp [hg _ c, ne] at ga
  by_cases fixed : ∃ z : α, ι • z = z
  · obtain ⟨z, hz⟩ := fixed
    have za : z ≠ a := by rintro rfl; exact nι hz.symm
    obtain ⟨k, k₁, k₂⟩ := H.two za ne
    obtain ⟨e, he, ea, eb⟩ : ∃ e : G, (∀ z : α, e • e • z = z) ∧ e • a = a ∧ b ≠ e • b :=
      ⟨k * ι * k⁻¹, by simp [mul_smul, hι], by simp [mul_smul, ← k₁, hz], by simpa [mul_smul, ← k₂] using nι⟩
    refine ⟨ι * e, ⟨fun y hy => ?_, by rw [mul_smul, ea, ιa]⟩, fun g ⟨hg, ga⟩ => ?_⟩
    · have hy : ι • y = e • y := by nth_rw 1 [← hy]; rw [mul_smul, hι]
      suffices ι = e from (nι (this ▸ ea.symm)).elim
      by_cases n : y = ι • y
      · exact H.involution_unique hι he nι eb n.symm (hy ▸ n.symm)
      · exact H.ext n hy (by rw [hι, hy, he])
    · have ιι : ι * ι = 1 := H.ext ne (by simp [mul_smul, hι]) (by simp [mul_smul, hι])
      rw [← H.involution_unique (a := z) (key g hg ga) he (fun n => ?_) eb (by rw [mul_smul, ga, ιb]) ea, ← mul_assoc, ιι, one_mul]
      rw [mul_smul] at n
      simp [hg z (smul_left_cancel ι (hz.trans n)).symm, ne] at ga
  · refine ⟨ι, ⟨fun z hz => (fixed ⟨z, hz⟩).elim, ιa⟩, fun g ⟨hg, ga⟩ => H.ext ne (ga.trans ιa.symm) ?_⟩
    by_contra n
    have eb : b ≠ (ι * g) • b := fun e => n (by nth_rw 2 [e]; rw [mul_smul, hι])
    obtain ⟨k, k₁, k₂⟩ := H.two eb nι
    refine fixed ⟨k • a, ?_⟩
    rw [← mul_smul, ← H.conj (key g hg ga) hι eb (k := k) (by rw [k₁, k₂]), mul_smul, mul_smul, ga, ιb]

theorem Translates.mul (hg : Translates α g) (hh : Translates α h) : Translates α (g * h) := fun z e => by
  rw [(H.existsUnique z (h • z)).unique ⟨hh, rfl⟩ ⟨hg.inv, by rw [inv_smul_eq_iff, ← mul_smul, e]⟩, mul_inv_cancel]

variable [Zero α]

def plus (a : α) : G := (H.existsUnique 0 a).choose

theorem translates_plus (a : α) : Translates α (H.plus a) := (H.existsUnique 0 a).choose_spec.1.1
@[simp] theorem plus_zero (a : α) : H.plus a • (0 : α) = a := (H.existsUnique 0 a).choose_spec.1.2
theorem plus_eq (hg : Translates α g) (e : g • 0 = a) : H.plus a = g := ((H.existsUnique 0 a).choose_spec.2 g ⟨hg, e⟩).symm

variable [One α] [NeZero (1 : α)]

def times (ne : a ≠ 0) : G := (H.two zero_ne_one ne.symm).choose

@[simp] theorem times_zero (ne : a ≠ 0) : H.times ne • (0 : α) = 0 := (H.two zero_ne_one ne.symm).choose_spec.1
@[simp] theorem times_one (ne : a ≠ 0) : H.times ne • (1 : α) = a := (H.two zero_ne_one ne.symm).choose_spec.2

open Classical in
@[irreducible] def mul (a b : α) : α := if ne : a = 0 then 0 else H.times ne • b
open Classical in
@[irreducible] def inv (a : α) : α := if ne : a = 0 then 0 else (H.times ne)⁻¹ • 1
@[irreducible] def add (a b : α) : α := H.plus a • b
@[irreducible] def neg (a : α) : α := (H.plus a)⁻¹ • 0

@[simp] theorem zero_mul (a : α) : H.mul 0 a = 0 := by simp [mul]
@[simp] theorem mul_zero (a : α) : H.mul a 0 = 0 := by simp [mul]

theorem mul_eq (g₀ : g • (0 : α) = 0) (g₁ : g • 1 = a) (b : α) : H.mul a b = g • b := by
  have ne : a ≠ 0 := by rw [← g₀, ← g₁]; simp
  rw [mul, dite_eq_right ne, H.ext (zero_ne_one (α := α)) (g := H.times ne) (h := g)] <;> simp [*]

theorem mul_eq_times (ne : a ≠ 0) (b : α) : H.mul a b = H.times ne • b := H.mul_eq (by simp) (by simp) b

abbrev field : Field α :=
  letI : Add α := ⟨H.add⟩
  letI : Neg α := ⟨H.neg⟩
  letI : Mul α := ⟨H.mul⟩
  letI : Inv α := ⟨H.inv⟩
  Field.ofMinimalAxioms α
    (fun a b c => by
      change H.add (H.add a b) c = H.add a (H.add b c)
      simp only [add]
      rw [H.plus_eq ((H.translates_plus a).mul H (H.translates_plus b)) (by simp [mul_smul]), mul_smul])
    (fun a => by
      change H.add 0 a = a
      rw [add, H.plus_eq (g := 1) (fun _ _ => rfl) (one_smul _ _), one_smul])
    (fun a => by
      change H.add (H.neg a) a = 0
      rw [add, neg, H.plus_eq (H.translates_plus a).inv rfl, inv_smul_eq_iff, plus_zero])
    (fun a b c => by
      change H.mul (H.mul a b) c = H.mul a (H.mul b c)
      by_cases ha : a = 0; · simp [ha]
      by_cases hb : b = 0; · simp [hb]
      simp only [H.mul_eq_times ha, H.mul_eq_times hb]
      rw [H.mul_eq (g := H.times ha * H.times hb)] <;> simp [mul_smul])
    (fun a b => by
      change H.mul a b = H.mul b a
      by_cases ha : a = 0; · simp [ha]
      by_cases hb : b = 0; · simp [hb]
      simpa [H.mul_eq_times ha, H.mul_eq_times hb, mul_smul] using congrArg (· • (1 : α)) (H.comm (H.times_zero ha) (H.times_zero hb)))
    (fun a => (H.mul_eq (one_smul _ _) (one_smul _ _) a).trans (one_smul _ _))
    (fun a ha => by
      change H.mul a (H.inv a) = 1
      simp [H.mul_eq_times ha, inv, ha])
    (by change H.inv 0 = 0; simp [inv])
    (fun a b c => by
      change H.mul a (H.add b c) = H.add (H.mul a b) (H.mul a c)
      by_cases ha : a = 0; · simp [ha, add]
      have : (H.times ha)⁻¹ • (0 : α) = 0 := by simp [inv_smul_eq_iff]
      simp only [H.mul_eq_times ha, add]
      rw [H.plus_eq (a := H.times ha • b) ((H.translates_plus b).conj (H.times ha))] <;> simp [mul_smul, this])
    ⟨0, 1, zero_ne_one⟩

theorem smul_eq (g : G) (z : α) : letI := H.field; g • z = (g • 1 - g • 0) * z + g • 0 := by
  let _ := H.field
  set k := (H.plus (g • 0))⁻¹ * g with hk
  have (z : α) : g • z = k • 1 * z + g • 0 := by
    change _ = H.add (H.mul _ _) _ |> id
    rw [show H.add (H.mul (k • 1) z) (g • 0) = H.add (g • 0) (H.mul (k • 1) z) from add_comm (k • 1 * z) (g • 0),
      H.mul_eq (g := k) (by simp [hk, mul_smul, inv_smul_eq_iff]) rfl]
    simp [add, hk, mul_smul]
  rw [this z, this 1]; ring

end IsSharp
end GaussianFoundations.Lines
