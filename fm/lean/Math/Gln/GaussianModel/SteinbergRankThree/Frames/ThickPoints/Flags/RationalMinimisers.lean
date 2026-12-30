import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Flags.KernelWeightsCost
import Gln.GaussianModel.MaassForms.Factor.Basic

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Flags Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {ι : Type} [Finite ι]
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] {A B C N Q X Y Y' Z : Ω.Sub Unit} {U : Set Site} {σ τ : ℝ} {ψ : Profile G} {v : S.Var}

theorem isWeight_acts (v : S.Var) (e : S.IsCell ψ) {A : Ω.Sub ι} (a : v.field A) (F : SubField Ω) : IsWeight F (v.acts ψ · A) :=
  ⟨v.acts_bot e a, fun {Y Z} _ _ => by simpa [add_comm] using v.acts_le_add e a a Y Z, fun {Y Z} _ _ => by simpa using v.acts_sup_add_inf e a a Y Z⟩

namespace Symmetries

structure Cells (R : v.Symmetries Φ) (s : Finset Φ) (ψ : Profile G) : Prop where
  nonempty : s.Nonempty
  cell : ∀ φ ∈ s, S.IsCell ((R.scaling φ).app ψ)

theorem shade_eq (R : v.Symmetries Φ) (s ψ τ A) : R.shade s ψ τ A = flag R.field (R.weight s ψ · A) ⊤ τ := by simp [shade, flag]

theorem weight_nonneg (R : v.Symmetries Φ) (s ψ Y A) : 0 ≤ R.weight s ψ Y A := div_nonneg (sum_nonneg fun _ _ => v.acts_nonneg ..) (by simp)

namespace Cells
variable {R : v.Symmetries Φ} {s : Finset Φ} {φ : Φ} (e : R.Cells s ψ)

def cost : Cost R.const R.field R.field where
  toFun Y A := s.expect fun φ => v.acts ((R.scaling φ).app ψ) (R.act φ Y) (R.act φ A)
  source := R.le
  kernel := R.le
  le_add {_ _ A B Y Z} a b y z := by
    rw [← expect_const e.1 (exc Y Z), ← expect_const e.1 (exc B A), ← expect_add_distrib, ← expect_add_distrib]
    refine expect_le_expect fun φ m => ?_
    rw [← (R.act φ).exc_apply_apply y z, ← (R.act φ).exc_apply_apply b a]
    exact v.acts_le_add (e.2 φ m) (R.field_le (R.act.mem φ a)) (R.field_le (R.act.mem φ b)) ..
  sup_add_inf a b y z := by
    simp only [← expect_add_distrib, PHom.map_sup _ a b, PHom.map_inf _ a b, PHom.map_sup _ y z, PHom.map_inf _ y z]
    exact expect_le_expect fun φ m => v.acts_sup_add_inf (e.2 φ m) (R.field_le (R.act.mem φ a)) (R.field_le (R.act.mem φ b)) ..
  const_left a y := (expect_congr rfl fun φ m => (v.acts_const_left (e.2 φ m) (R.field_le (R.act.mem φ a)) (R.const_le (R.act_const φ y))).trans
    ((R.act φ).exc_apply_apply (R.le y) a)).trans (expect_const e.1 _)
  const_right a y := (expect_congr rfl fun φ m => (v.acts_const_right (e.2 φ m) (R.const_le (R.act_const φ a)) _).trans
    ((R.act φ).exc_apply_apply y (R.le a))).trans (expect_const e.1 _)
  perm_eq a y g := expect_congr rfl fun φ m => by rw [(R.act φ).map_perm g a, (R.act φ).map_perm g y, v.acts_perm (e.2 φ m) (R.field_le (R.act.mem φ a))]
  relImage_le c a y := expect_le_expect fun φ m => by
    rw [(R.act φ).map_relImage (R.le c) a, (R.act φ).map_relImage (R.le c) y]
    exact v.acts_relImage_le (e.2 φ m) (R.field_le (R.act.mem φ a)) (R.const_le (R.act_const φ c)) _

theorem weight_eq : R.weight s ψ = e.cost.toFun := funext₂ fun _ _ => (expect_eq_sum_div_card ..).symm

theorem shade_eq : R.shade s ψ = e.cost.shade := funext₂ fun _ _ => by rw [R.shade_eq, e.weight_eq, Cost.shade]

include e

theorem weight_le {c} (h : ∀ φ ∈ s, v.acts ((R.scaling φ).app ψ) (R.act φ Y) (R.act φ A) ≤ c) : R.weight s ψ Y A ≤ c := e.weight_eq ▸ expect_le e.1 h

theorem acts_le_weight (m : φ ∈ s) (Y A) : v.acts ((R.scaling φ).app ψ) (R.act φ Y) (R.act φ A) ≤ s.card * R.weight s ψ Y A := by
  rw [weight, mul_div_cancel₀ _ (by simpa using e.1.ne_empty)]
  exact single_le_sum (f := fun φ => v.acts _ (R.act φ Y) (R.act φ A)) (fun φ _ => v.acts_nonneg ((R.scaling φ).app ψ) ..) m

theorem weight_const_right (c : R.const A) (y : R.field Y) : R.weight s ψ Y A = exc Y A := e.weight_eq ▸ e.cost.const_right c y

variable (a : R.field A)
include a

theorem isWeight : IsWeight R.field (R.weight s ψ · A) := e.weight_eq ▸ e.cost.isWeight a

theorem weight_le_add (b : R.field B) (y : R.field Y) (z : R.field Z) : R.weight s ψ Y A ≤ exc Y Z + R.weight s ψ Z B + exc B A :=
  e.weight_eq ▸ e.cost.le_add a b y z

theorem weight_mono (b : R.field B) (y : R.field Y) (z : R.field Z) (l : Y ≤ Z) (k : B ≤ A) : R.weight s ψ Y A ≤ R.weight s ψ Z B :=
  e.weight_eq ▸ e.cost.mono a b y z l k

theorem weight_sup_add_inf (b : R.field B) (y : R.field Y) (z : R.field Z) :
    R.weight s ψ (Y ⊔ Z) (A ⊔ B) + R.weight s ψ (Y ⊓ Z) (A ⊓ B) ≤ R.weight s ψ Y A + R.weight s ψ Z B := e.weight_eq ▸ e.cost.sup_add_inf a b y z

theorem weight_const_left (c : R.const Y) : R.weight s ψ Y A = exc Y A := e.weight_eq ▸ e.cost.const_left a c

theorem weight_perm (y : R.field Y) (g) : R.weight s ψ (perm g Y) (perm g A) = R.weight s ψ Y A := e.weight_eq ▸ e.cost.perm_eq a y g

theorem weight_mul (y : R.field Y) (n : R.const N) (c : R.field C) (oY : On U Y) (oA : On U A) (oN : On Uᶜ N) (oC : On Uᶜ C) :
    R.weight s ψ (Y ⊓ N) (A ⊔ C) = R.weight s ψ Y A * exc N C := by
  rw [weight, weight, div_mul_eq_mul_div, sum_mul, sum_congr rfl fun φ m => ?_]
  simpa [a, y, c, R.le n] using v.acts_mul (e.2 φ m) (R.field_le (R.act.mem φ a)) (R.const_le (R.act_const φ n)) (R.field_le (R.act.mem φ c))
    ((R.act φ).on y oY) ((R.act φ).on a oA) ((R.act φ).on (R.le n) oN) ((R.act φ).on c oC)

theorem weight_mul_const (y : R.field Y) (n : R.field N) (c : R.const C) (oY : On U Y) (oA : On U A) (oN : On Uᶜ N) (oC : On Uᶜ C) :
    R.weight s ψ (Y ⊓ N) (A ⊔ C) = R.weight s ψ Y A * exc N C := by
  rw [weight, weight, div_mul_eq_mul_div, sum_mul, sum_congr rfl fun φ m => ?_]
  simpa [a, y, n, R.le c] using v.acts_mul_const (e.2 φ m) (R.field_le (R.act.mem φ a)) (R.const_le (R.act_const φ c))
    ((R.act φ).on y oY) ((R.act φ).on a oA) ((R.act φ).on n oN) ((R.act φ).on (R.le c) oC)

theorem weight_relImage_le {Θ : Ω.Sub (Unit ⊕ Unit)} (c : R.const Θ) (y : R.field Y) :
    R.weight s ψ (Θ.relImage Y) (Θ.relImage A) ≤ R.weight s ψ Y A := e.weight_eq ▸ e.cost.relImage_le c a y

theorem field_shade (τ) : R.field (R.shade s ψ τ A) := e.shade_eq ▸ e.cost.mem a τ
theorem on_shade (o : On U A) (τ) : On U (R.shade s ψ τ A) := e.shade_eq ▸ e.cost.on a o τ

theorem shade_max (y : R.field Y) (τ) : τ * rk Y - R.weight s ψ Y A ≤ τ * rk (R.shade s ψ τ A) - R.weight s ψ (R.shade s ψ τ A) A :=
  R.shade_eq .. ▸ (e.isWeight a).max y le_top τ

theorem shade_mono (b : R.field B) (l : A ≤ B) (t : σ ≤ τ) : R.shade s ψ σ A ≤ R.shade s ψ τ B := e.shade_eq ▸ e.cost.shade_mono a b l t
theorem monotone_shade : Monotone (R.shade s ψ · A) := e.shade_eq ▸ e.cost.monotone a
theorem shade_of_one_le (t : 1 ≤ τ) : R.shade s ψ τ A = ⊤ := e.shade_eq ▸ e.cost.of_one_le a t

theorem mul_excess_shade_le₂ (y : R.field Y) (τ) : τ * exc Y (R.shade s ψ τ A) ≤ R.weight s ψ Y A := R.shade_eq .. ▸ (e.isWeight a).mul_excess_flag_le y le_top τ

theorem sub_le_mul_excess (y : R.field Y) (τ) : R.weight s ψ (R.shade s ψ τ A ⊔ Y) A - R.weight s ψ Y A ≤ τ * exc (R.shade s ψ τ A) Y :=
  R.shade_eq .. ▸ (e.isWeight a).sub_le_mul_excess y ⊤ τ

theorem const_le_shade (c : R.const X) (l : X ≤ A) (t : 0 ≤ τ) : X ≤ R.shade s ψ τ A := e.shade_eq ▸ e.cost.const_le_shade a c l t
theorem shade_le_const (c : R.const X) (l : A ≤ X) (t : τ < 1) : R.shade s ψ τ A ≤ X := e.shade_eq ▸ e.cost.shade_le_const a c l t
theorem integral_rk_shade : ∫ τ in 0..1, rk (R.shade s ψ τ A) = rk A := e.shade_eq ▸ e.cost.integral_rk a
theorem integral_excess_top_shade₂ : ∫ τ in 0..1, exc ⊤ (R.shade s ψ τ A) = exc ⊤ A := e.shade_eq ▸ e.cost.integral_excess_top_weightShade a

theorem integral_excess_shade_le (y : R.field Y) : ∫ τ in 0..1, exc Y (R.shade s ψ τ A) ≤ R.weight s ψ Y A :=
  e.shade_eq ▸ e.weight_eq ▸ e.cost.integral_excess_le a y

theorem integral_excess_shade_shade_le (b : R.field B) : ∫ τ in 0..1, exc (R.shade s ψ τ A) (R.shade s ψ τ B) ≤ exc A B :=
  e.shade_eq ▸ e.cost.integral_excess_weightShade_le a b

theorem shade_perm (g τ) : R.shade s ψ τ (perm g A) = perm g (R.shade s ψ τ A) := e.shade_eq ▸ e.cost.shade_perm a g τ

theorem shade_relImage {Θ : Ω.Sub (Unit ⊕ Unit)} {X' Z'} (c : R.const Θ) (i : GraphIso Θ X Z X' Z') (lo : X ≤ A) (hi : A ≤ Z) (t : τ ∈ Set.Ico 0 1) :
    R.shade s ψ τ (Θ.relImage A) = Θ.relImage (R.shade s ψ τ A) := e.shade_eq ▸ e.cost.shade_relImage a c i lo hi t

theorem shade_inf (c : R.const Q) (i : Indep A Q) (t : τ < 1) : R.shade s ψ τ (A ⊓ Q) = R.shade s ψ τ A ⊓ Q := by
  simpa [e.shade_eq] using e.cost.shade_inf_pow a c i t

theorem shade_sup (c : R.const Q) (i : Indep A Q) (t : 0 ≤ τ) : R.shade s ψ τ (A ⊔ Q) = R.shade s ψ τ A ⊔ Q := by
  simpa [e.shade_eq] using e.cost.shade_sup_pow a c i t

theorem monotone_act_shade (φ) : Monotone fun τ => R.act φ (R.shade s ψ τ A) :=
  fun _ _ l => (R.act φ).mono (e.field_shade a _) (e.field_shade a _) (e.monotone_shade a l)

theorem integral_excess_act_shade (φ) : ∫ τ in 0..1, exc ⊤ (R.act φ (R.shade s ψ τ A)) = exc ⊤ A := by
  simpa only [← fun τ => (R.act φ).exc_apply_apply (Class.top _) (e.field_shade a τ), PHom.map_top] using e.integral_excess_top_shade₂ a

theorem isShade (m : φ ∈ s) : R.IsShade ((R.scaling φ).app ψ) (1 / s.card) (R.act φ A) fun τ => R.act φ (R.shade s ψ τ A) where
  mem τ := R.act.mem φ (e.field_shade a τ)
  on o τ := (R.act φ).on (e.field_shade a τ) <| e.on_shade a (by
    simpa only [← R.act.mul_apply _ _ a, mul_inv_cancel, R.act.one_apply a] using (R.act φ⁻¹).on (R.act.mem φ a) o) τ
  mono := e.monotone_act_shade a φ
  top := by simp [e.shade_of_one_le a]
  integral := by rw [e.integral_excess_act_shade a, ← (R.act φ).exc_apply_apply (Class.top _) a, PHom.map_top]
  stable {τ Y} _ x := by
    obtain ⟨Y, y, rfl⟩ : ∃ Z, R.field Z ∧ R.act φ Z = Y :=
      ⟨_, R.act.mem φ⁻¹ x, by rw [← R.act.mul_apply _ _ x, inv_mul_cancel, R.act.one_apply x]⟩
    have z := e.field_shade a τ
    grw [(R.act φ).exc_apply_apply z y, ← e.sub_le_mul_excess a y, weight, weight, ← sub_div, ← sum_sub_distrib, one_div_mul_eq_div, ← (R.act φ).map_sup z y]
    refine div_le_div_of_nonneg_right (le_trans' (single_le_sum (fun φ m => ?_) m) le_rfl) (by simp)
    have b := R.field_le (R.act.mem φ a)
    exact sub_nonneg.2 (v.acts_mono (e.2 φ m) b b ((R.act φ).mono y (Class.sup _ z y) le_sup_right) le_rfl)

theorem integral_excess_act_shade_le (y : R.field Y) (c : R.field C) (oY : On U Y) (oY' : On U Y') (oA : On U A) (oC : On Uᶜ C) (φ) :
    ∫ τ in 0..1, exc Y' (R.act φ (R.shade s ψ τ (A ⊔ C))) ≤ (R.weight s ψ Y A + exc Y' (R.act φ Y)) * exc ⊤ C := by
  have b := Class.sup _ a c
  have i := Flags.integrable (monotone_const (c := Y)) (e.monotone_shade b) 0 1
  have j := (Flags.integrable (monotone_const (c := ⊤)) (e.monotone_act_shade c φ) 0 1).const_mul (exc Y' (R.act φ Y))
  refine (intervalIntegral.integral_mono zero_le_one (Flags.integrable monotone_const (e.monotone_act_shade b φ) 0 1) (i.add j) fun τ => ?_).trans ?_
  · have p := (R.act φ).on y oY
    have q := (R.act φ).on (e.field_shade c τ) (e.on_shade c oC τ)
    have l := (R.act φ).mono (e.field_shade c τ) (e.field_shade b τ) (e.shade_mono c b le_sup_right le_rfl)
    dsimp only
    rw [← (R.act φ).exc_apply_apply y (e.field_shade b τ), ← Factor.excess_inf_sup_eq_mul₃ (by refine ⟨?_, ?_, ?_, ?_⟩ <;> sites), inf_top_eq]
    generalize R.act φ (R.shade s ψ τ (A ⊔ C)) = Z at l
    grw [← excess_mono₃ le_rfl (sup_le_sup_left l (R.act φ Y))]
    simp only [exc]; linarith [rk_mono (sup_le_sup_left (le_sup_right (a := R.act φ Y) (b := Z)) Y')]
  · grw [intervalIntegral.integral_add i j, intervalIntegral.integral_const_mul, e.integral_excess_act_shade c, e.integral_excess_shade_le b y, add_mul,
      ← e.weight_mul a y (Class.top _) c oY oA (Class.top _) oC, inf_top_eq]

end Cells
end SteinbergRankThree.Surface.Var.Symmetries
