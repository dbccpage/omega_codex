import Gln.GaussianModel.RankTwo.Lift.Basic.ProductDimension

noncomputable section

namespace RankTwoForms.Lift.Kit

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} (𝒦 : Kit K P) {F T N : Amb K P} {m : ℝ}

structure Scale (m : ℝ) : Prop where
  large : 99 ≤ m
  pow_le : m ^ 99 ≤ 𝒦.H
  η_le : 𝒦.η * 𝒦.H ^ 99 ≤ 1

structure Outer (F : Amb K P) : Prop where
  plain : 𝒦.Plain F
  cases : F.gen = 0 ∨ 𝒦.Late F ∧ 3 ≤ F.gen ∧ F.gen ≤ 4

def Narrow (Θ t a δ m : ℝ) (κ : Bool → Bool) (B : Amb K P) (U : Set Site) (X : K.Mod Unit) : Prop :=
  ∀ F θ Y, 𝒦.Outer F → Disjoint F.sites U → F.size ≤ m → θ ∈ Set.Icc 0 Θ → Y ≤ F.source * X →
    𝒦.dim (F * B) θ Y ≤ ∑ j, (a + F.deg (!κ j)) * (t + F.deg (κ j)) * (F * B).share (𝒦.page j) θ Y + δ * (a + F.tot)

structure Block (Θ ε a : ℝ) (B : Amb K P) (U : Set Site) (W : K.Mod Unit) : Prop where
  scale : 𝒦.Scale a
  two_le : 2 ≤ Θ
  ε_pos : 0 < ε
  ε_le : 999 * Θ ^ 4 * ε ≤ 1
  le_a : 1 ≤ ε ^ 10 * a
  late : 𝒦.Late B
  gen : B.gen = 2
  deg_le (i) : B.deg i ≤ a
  size : B.size ≤ 3 * a
  countable : U.Countable
  subset : B.sites ⊆ U
  lies : Lies U W
  le : W ≤ B.source
  narrow : 𝒦.Narrow Θ ε a (ε ^ 10) (2 * a ^ 2) not B U W
  large : (Θ * ε - ε ^ 10) * a ≤ 𝒦.dim B Θ W

variable {𝒦}

namespace Scale

variable (h : 𝒦.Scale m)
include h

theorem pow_le_H (k : ℕ) (l : k ≤ 99 := by norm_num) : m ^ k ≤ 𝒦.H := (pow_le_pow_right₀ (by linarith [h.large]) l).trans h.pow_le

theorem le_H : m ≤ 𝒦.H := by simpa using h.pow_le_H 1

theorem mul_pow_le (k l : ℕ) (e : l = k + 1 := by rfl) : 99 * m ^ k ≤ m ^ l := by
  have := h.large
  rw [e, pow_succ']; gcongr

theorem mono {a} (l : 99 ≤ a) (l' : a ≤ m) : 𝒦.Scale a := ⟨l, le_trans (by gcongr) h.pow_le, h.η_le⟩

theorem error_le_one (k : ℕ) (l : k ≤ 99 := by norm_num) : 𝒦.H ^ k * 𝒦.η ≤ 1 := (𝒦.error_mono l).trans (by rw [mul_comm]; exact h.η_le)

theorem error_le (k : ℕ) (l : k ≤ 98 := by norm_num) : 𝒦.H ^ k * 𝒦.η ≤ m⁻¹ := by
  have := 𝒦.H_pos
  refine le_trans ?_ (inv_anti₀ (by linarith [h.large]) h.le_H)
  rw [← one_div, le_div_iff₀ this]
  exact le_of_eq_of_le (by ring) (h.error_le_one (k + 1) (by omega))

theorem inv_le : m⁻¹ ≤ 99⁻¹ := inv_anti₀ (by norm_num) h.large

theorem tiny (k : ℕ) (l : k ≤ 98 := by norm_num) : 𝒦.H ^ k * 𝒦.η ≤ 99⁻¹ := (h.error_le k l).trans h.inv_le

end Scale

namespace Outer

theorem of_gen (f : 𝒦.Plain F := by amb) (g : F.gen = 0 := by degs) : 𝒦.Outer F := ⟨f, .inl g⟩

protected theorem one : 𝒦.Outer 1 := of_gen

variable (f : 𝒦.Outer F)
include f

theorem gen_le : F.gen ≤ 4 := by rcases f.cases with h | ⟨-, h⟩ <;> omega

theorem mul (t : 𝒦.Plain T := by amb) (g : T.gen = 0 := by degs) (d : Disjoint F.sites T.sites := by sites) : 𝒦.Outer (F * T) :=
  ⟨f.plain.mul t d, f.cases.imp (fun _ => by degs) fun ⟨_, _⟩ => by amb⟩

theorem late (n : 𝒦.Late N := by amb) (g : N.gen = 2 := by degs) (d : Disjoint F.sites N.sites := by sites) : 𝒦.Late (F * N) := by
  obtain ⟨_, _ | ⟨_, _⟩⟩ := f <;> amb

end Outer

end RankTwoForms.Lift.Kit
