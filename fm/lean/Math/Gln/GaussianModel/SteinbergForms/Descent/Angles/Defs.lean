import Gln.GaussianModel.SteinbergForms.Descent.Weights

noncomputable section

namespace SteinbergForms.Descent.Angle
open SteinbergRankThree.Picard.Slices Filter Real Finset

variable {I : Type} [DecidableEq I] {C : Type*} [Triangles C]

@[simps] def rot (c : ℂ) (σ : Angles C) : Angles C where
  Z E := c.exp * σ.Z E
  χ θ E := exp c.re * σ.χ (θ - c.im) E
  Z_add T := by rw [σ.Z_add T]; ring
  χ_le T θ := by grw [σ.χ_le T, mul_add]
  χ_zero θ := by simp [σ.χ_zero]
  χ_shift θ E := by rw [σ.χ_shift, add_sub_right_comm]
  convex E x y z p q r := by
    have := σ.convex E (a := x - c.im) (b := y - c.im) (c := z - c.im) (by linarith) (by linarith) (by linarith)
    simp only [sub_sub_sub_cancel_right] at this
    linear_combination exp c.re * this
  χ_atBot E := by
    filter_upwards [(tendsto_atBot_add_const_right _ (-c.im) tendsto_id).eventually (σ.χ_atBot E)] with θ p
    exact mul_eq_zero_of_right _ p
  χ_atTop E := by
    filter_upwards [(tendsto_atTop_add_const_right _ (-c.im) tendsto_id).eventually (σ.χ_atTop E)] with θ p
    rw [id, ← sub_eq_add_neg] at p
    rw [p, sin_sub, cos_sub, Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im]; ring

theorem angles_ext {σ ρ : Angles C} (p : ∀ E, σ.Z E = ρ.Z E) (q : ∀ θ E, σ.χ θ E = ρ.χ θ E) : σ = ρ := by
  have := funext p
  have := funext₂ q
  cases σ; cases ρ; congr

scoped instance instZeroAngles : Zero (Angles C) := ⟨⟨0, 0, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩⟩

scoped instance instAddCommMonoidAngles : AddCommMonoid (Angles C) where
  add_assoc _ _ _ := angles_ext (fun _ => add_assoc ..) fun _ _ => add_assoc ..
  add_comm _ _ := angles_ext (fun _ => add_comm ..) fun _ _ => add_comm ..
  zero_add _ := angles_ext (fun _ => zero_add _) fun _ _ => zero_add _
  add_zero _ := angles_ext (fun _ => add_zero _) fun _ _ => add_zero _
  nsmul := nsmulRec

variable (I) in
@[ext] structure Form where
  coins : Finset I
  log : Finset I → ℂ
  congr {S T} : (∀ k ∈ coins, k ∈ S ↔ k ∈ T) → log S = log T

namespace Form
variable (F G : Form I) (S : Finset I)

@[simps] def const (c : ℂ) : Form I := ⟨∅, fun _ => c, fun _ => rfl⟩

instance instZero : Zero (Form I) := ⟨const 0⟩
instance instAdd : Add (Form I) := ⟨fun F G => ⟨F.coins ∪ G.coins, fun S => F.log S + G.log S, fun {S T} h => by
  rw [F.congr (S := S) (T := T) (by grind), G.congr (S := S) (T := T) (by grind)]⟩⟩

@[simp] theorem zero_coins : (0 : Form I).coins = ∅ := rfl
@[simp] theorem zero_log : (0 : Form I).log S = 0 := rfl
@[simp] theorem add_coins : (F + G).coins = F.coins ∪ G.coins := rfl
@[simp] theorem add_log : (F + G).log S = F.log S + G.log S := rfl

instance instAddCommMonoid : AddCommMonoid (Form I) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  add_comm _ _ := by ext <;> simp [add_comm, or_comm]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec

@[simp] theorem sum_coins {β} (s : Finset β) (f : β → Form I) : (∑ b ∈ s, f b).coins = s.biUnion fun b => (f b).coins := by
  classical induction s using Finset.induction <;> simp [*]

@[simp] theorem sum_log {β} (s : Finset β) (f : β → Form I) : (∑ b ∈ s, f b).log S = ∑ b ∈ s, (f b).log S := by
  classical induction s using Finset.induction <;> simp [*]

def weight : Weight I := fun T => (if T ⊆ F.coins then exp (F.log T).re else 0, (F.log T).im)

def on : Weight I := fun T => (if T \ F.coins = S \ F.coins then exp (F.log T).re else 0, (F.log T).im)

@[simps] def stretch (ν : ℂ) : Form I where
  coins := F.coins
  log S := F.log S + Complex.log ((cos (F.log S).im + ν * sin (F.log S).im) * Complex.exp (-(F.log S).im * Complex.I))
  congr h := by rw [F.congr h]

@[simp] theorem on_empty : F.on ∅ = F.weight := by funext T; simp [on, weight]

@[simp] theorem on_zero : (0 : Form I).on S = .single S := by funext T; simp [on, Weight.single]

theorem on_congr {S T} (h : ∀ k ∉ F.coins, k ∈ S ↔ k ∈ T) : F.on S = F.on T := by
  unfold on; rw [show S \ F.coins = T \ F.coins by grind]

variable {F G} in
theorem on_add (d : Disjoint F.coins G.coins) : (F + G).on S = F.weight.mul (G.on (S \ F.coins)) F.coins := by
  funext T
  rw [disjoint_left] at d
  simp [on, weight, Weight.mul, F.congr (S := T ∩ F.coins) (T := T) (by grind), G.congr (S := T \ F.coins) (T := T) (by grind), exp_add,
    sdiff_sdiff_left]

theorem on_eq : F.on S = F.weight.mul (.single (S \ F.coins)) F.coins := by simpa using on_add (F := F) (G := 0) S (by simp)

variable {F G} in
theorem weight_add (d : Disjoint F.coins G.coins) : (F + G).weight = F.weight.mul G.weight F.coins := by simpa using on_add ∅ d

theorem on_add_const (c : ℂ) : (F + const c).on S = (F.on S).turn (exp c.re) c.im := by
  funext T; simp [on, Weight.turn, exp_add, mul_comm]

theorem weight_add_const (c : ℂ) : (F + const c).weight = F.weight.turn (exp c.re) c.im := by simpa using F.on_add_const ∅ c

@[simps] def delta (R : Finset I) : Form I :=
  ⟨R, fun S => ∑ k ∈ R, if k ∈ S then 0 else -(π * Complex.I), fun h => sum_congr rfl fun k m => by simp only [h k m]⟩

@[simps] def plain (J : Finset I) (τ : I → ℂ) : Form I :=
  ⟨J, fun S => ∑ k ∈ J, Complex.log (if k ∈ S then τ k else 1 - τ k), fun h => sum_congr rfl fun k m => by simp only [h k m]⟩

@[simps] def heavy (J : Finset I) (τ : I → ℂ) (a : I → ℝ) (κ : ℂ) : Form I where
  coins := J
  log S := (plain J τ).log S + Complex.log (-Complex.I * (κ - ∑ k ∈ J, a k / if k ∈ S then τ k else τ k - 1))
  congr h := by rw [(plain J τ).congr h]; congr 4; exact sum_congr rfl fun k m => by simp only [h k m]

inductive IsBlockProduct : Form I → Prop
  | const (c : ℂ) : IsBlockProduct (const c)
  | heavy {J τ a κ} : (∀ k ∈ J, 0 < (τ k).im ∧ 0 ≤ a k) → 0 < κ.im → IsBlockProduct (heavy J τ a κ)
  | add {F G : Form I} : IsBlockProduct F → IsBlockProduct G → Disjoint F.coins G.coins → IsBlockProduct (F + G)

end Form

def _root_.SteinbergForms.Descent.Conditions.at [Fintype I] (K : Conditions I C) (F : Form I) (S : Finset I) : Angles C := K.σ (F.on S)

open Form
variable {h s n : ℕ} (c : (Fin h × Fin s) × Fin n ↪ I) (e : Fin h ↪ I) (γ : ℝ) (P : Finset ((Fin h × Fin s) × Fin n)) (T : Finset (Fin h))

def bias : ℂ := ⟨1 / 2, γ⟩

def unselectedIndices (pick : Fin h → Fin n) : Finset ((Fin h × Fin s) × Fin n) := {k | k.2 ≠ pick k.1.1}

def vertex : Form I := ∑ b, heavy ({k ∈ P | k.1.1 = b}.map c) (fun _ => bias γ) (fun _ => γ) (if b ∈ T then Complex.I else Complex.I - γ)

abbrev factor : Form I := vertex c γ univ univ

@[simps] def wide : Form I where
  coins := P.map c ∪ univ.map e
  log S := (vertex c γ P {b | e b ∈ S}).log S + (delta (univ.map e)).log S
  congr {S T} H := by
    have (b : Fin h) : e b ∈ S ↔ e b ∈ T := H _ (by simp)
    simp only [this]
    rw [(delta _).congr (S := S) (T := T) (by simpa), (vertex ..).congr (S := S) (T := T) fun k m => H k ?_]
    simp [vertex] at m ⊢; grind

def coef (R : Finset ((Fin h × Fin s) × Fin n)) : ℂ :=
  #R * (bias γ).log + ∑ b, Complex.log (1 + Complex.I * γ * ((if b ∈ T then 0 else 1) + #{k ∈ R | k.1.1 = b} / bias γ))

end SteinbergForms.Descent.Angle
