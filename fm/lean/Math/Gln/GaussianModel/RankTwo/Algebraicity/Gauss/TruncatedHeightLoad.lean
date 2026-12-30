import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.TruncatedHeightBound
import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.HeightsBoundCosts

noncomputable section
namespace RankTwoForms.Algebraicity₂.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf

variable {F A : Ground} {α β : F.S.SystemClass₂} {s u u' ε : ℝ}

@[simp] theorem norm_cl (f : F.Hom A) (α) : ‖f.cl α‖ = ‖α‖ := by simp [Prod.norm_def]

theorem dot_one_mem (a : Nef α) : dot (1, 0) α ∈ Set.Icc ‖α‖ (2 * ‖α‖) := by
  have h i : α.1 i ≤ ‖α‖ := (le_abs_self _).trans ((norm_le_pi_norm α.1 i).trans (norm_fst_le α))
  simp only [dot_rulings_left, Pi.one_apply]
  constructor <;> linarith [a.norm_le, h 0, h 1]

@[simp] theorem cl_rulings (f : F.Hom A) (a) : f.cl (a, 0) = (a, 0) := Prod.ext rfl (map_zero f.prim)

theorem margin (f : F.Hom A) (h : ‖β - (α + (5 * s) • (1, 0))‖ ≤ s) {γ} (n : Nef γ) : dot (f.cl β) γ - dot (f.cl α) γ ∈ Set.Icc (s * ‖γ‖) (14 * s * ‖γ‖) := by
  have a := abs_dot_le (f.cl (β - (α + (5 * s) • (1, 0)))) γ
  have := (norm_nonneg _).trans h
  grw [norm_cl, h, map_sub, map_add, map_smul, cl_rulings, dot_sub_left, dot_add_left, dot_smul_left, abs_le] at a
  exact ⟨by linear_combination a.1 + 5 * s * (dot_one_mem n).1, by linear_combination a.2 + 5 * s * (dot_one_mem n).2⟩

theorem trunc_le_add (a : Nef α) (p : 0 ≤ u) (Y Y') : F.S.trunc α u Y ≤ F.S.trunc α u Y' + u * dist Y Y' :=
  sub_le_iff_le_add.1 (le_ciInf fun X => by linear_combination trunc_le a p X.2 Y + u * dist_triangle_right X.1 Y Y')

structure TruncatedHeightData (F : Ground) where
  X : Sys (Fun F.k)
  a : Fin 2 → ℝ
  (Λ c c' : ℝ)
  isOver : X.Over F.S.V.const F.S.V.field
  a_pos (i) : 0 < a i
  Λ_pos : 0 < Λ
  c_nonneg : 0 ≤ c
  c'_nonneg : 0 ≤ c'

namespace TruncatedHeightData
variable (m : TruncatedHeightData F) (f : F.Hom A)

def val (Y : (Fun A.k).Sub Unit) : ℝ := m.c * stable f m.X m.a m.Λ Y - m.c' * (1 - rk Y)

def norm : ℝ := m.c * m.Λ + m.c'

theorem val_le {Y Y'} (y : A.S.V.field Y) (y' : A.S.V.field Y') : m.val f Y ≤ m.val f Y' + m.norm * dist Y Y' := by
  have := m.c_nonneg; have := m.c'_nonneg
  unfold val norm
  linear_combination m.c * stable_le_add f m.isOver m.a_pos m.Λ_pos.le y y' + m.c' * le_of_abs_le (abs_rk_sub_le Y Y')

end TruncatedHeightData

theorem exists_meter (a : Nef α) (e : 0 < ε) : ∃ C ≥ 0, ∀ η > 0, ∀ᶠ u in atTop, ∃ m : TruncatedHeightData F, m.norm ≤ C * u ∧ ∀ {A : Ground} (f : F.Hom A) (Y),
    (A.S.V.field Y → A.S.trunc (f.cl α) u Y ≤ m.val f Y + η * u) ∧ (A.S.V.Subsheaf Y → m.val f Y ≤ dot (f.cl α) (A.S.poles Y) + ε * ‖A.S.poles Y‖ + η * u) := by
  obtain ⟨s, s0, s1, small⟩ : ∃ s > 0, s ≤ 1 ∧ s * (8 * ‖α‖ + 48) ≤ ε :=
    ⟨min 1 (ε / (8 * ‖α‖ + 48)), by positivity, min_le_left .., (le_div_iff₀ (by positivity)).1 (min_le_right ..)⟩
  have one : Nef ((1, 0) : F.S.SystemClass₂) := F.S.nef_rulings zero_le_one
  obtain ⟨X, x, near⟩ := (a.add (one.smul (t := 5 * s) (by positivity))).exists_near s0
  have self (β) : F.id.cl β = β := Prod.ext rfl (IsChange.prim_id ..)
  obtain ⟨v, v0, vol⟩ : ∃ v > 0, dot (F.S.cls X) (F.S.cls X) = 2 * v := by
    have h {γ} (n : Nef γ) (z : γ ≠ 0) : 0 < dot (F.S.cls X) γ := by
      have := (margin F.id near.le n).1
      rw [self, self] at this
      linarith [a.dot_nonneg n, mul_pos s0 (norm_pos_iff.2 z)]
    exact ⟨_, half_pos (h (nef_cls X) fun z => (h one (by simp)).ne' (by rw [z, dot_zero_left])), by ring⟩
  have s2 : 0 < 1 - s / 2 := by linarith
  refine ⟨10 / s, by positivity, fun η e => ?_⟩
  have e' : 0 < η * s * v / 2 := by positivity
  obtain ⟨w, hi, w0, w1⟩ := ((eventually_stable_le x vol v0 s0.le e').and (Ioc_mem_nhdsGT s0)).exists
  have p : 0 < 2 * s * v := by positivity
  filter_upwards [(tendsto_nat_ceil_atTop.comp (tendsto_id.atTop_div_const p)).eventually ((hi.and (eventually_trunc_le x vol s0.le s1 w0 e')).and (eventually_gt_atTop 0)),
    eventually_ge_atTop (2 * s * v)] with u h big
  have u0 := p.trans_le big
  have m1 := (div_le_iff₀' p).1 (Nat.le_ceil (u / (2 * s * v)))
  have m2 := (le_div_iff₀' p).1 ((Nat.ceil_le_two_mul (le_trans (by norm_num) ((one_le_div p).2 big))).trans (mul_div_assoc ..).ge)
  simp only [Function.comp_apply, id] at h
  generalize ⌈u / (2 * s * v)⌉₊ = m at *
  obtain ⟨⟨hi, lo⟩, m0⟩ := h
  let M : TruncatedHeightData F := ⟨X ^ m, fun _ => w * m, (1 + s) ^ 2 * v * m ^ 2, 1 / (m * (1 - s / 2)), v * m / (1 - s / 2), (x.pow m).isOver, fun _ => by positivity, by positivity, by positivity, by positivity⟩
  have val {A : Ground} (f : F.Hom A) (Y) : stable f (X ^ m) (fun _ => w * m) ((1 + s) ^ 2 * v * m ^ 2) Y / m ^ 2 - v * (1 - rk Y) = (1 - s / 2) * M.val f Y / m := by
    simp only [TruncatedHeightData.val, M]; generalize 1 - s / 2 = r at s2; field
  have err : η * s * v / 2 * m ≤ (1 - s / 2) * (η * u) := by linear_combination η / 4 * m2 + η * u / 2 * s1
  replace m0 : (0 : ℝ) < m := mod_cast m0
  refine ⟨M, ?_, fun {A} f Y => ⟨fun y => ?_, fun y => ?_⟩⟩
  · rw [show M.norm = ((1 + s) ^ 2 + 1) * (2 * s * v * m) / (2 * s * (1 - s / 2)) by simp only [TruncatedHeightData.norm, M]; generalize 1 - s / 2 = r at s2; field]
    calc _ ≤ ((1 + 1) ^ 2 + 1) * (2 * u) / (2 * s * (1 - 1 / 2)) := by gcongr
      _ = _ := by field
  · have h := lo A f Y y
    rw [val, ← mul_div_assoc, div_add' _ _ _ m0.ne', div_le_div_iff_of_pos_right m0] at h
    refine le_trans (b := A.S.trunc (f.cl (F.S.cls X)) (2 * s * v * m) Y) (le_ciInf fun Z => ?_) (le_of_mul_le_mul_left (by linarith) s2)
    linear_combination trunc_le (f.change.nef a) u0.le Z.2 Y + dist Z.1 Y * m1 + (margin f near.le (nef_poles Z.1)).1 + s * norm_nonneg (A.S.poles Z.1)
  · have h := hi A f Y y
    have n := nef_poles (S := A.S) Y
    rw [val, div_add' _ _ _ m0.ne', div_le_div_iff_of_pos_right m0, show ((fun _ => w, 0) : F.S.SystemClass₂) = w • (1, 0) by ext <;> simp, map_add, map_smul, cl_rulings, dot_add_left, dot_smul_left] at h
    generalize A.S.poles Y = γ at *
    have b := le_of_abs_le (abs_dot_le (f.cl α) γ)
    rw [norm_cl] at b
    refine le_of_mul_le_mul_left ?_ s2
    linear_combination h + err + (1 + s / 2) * ((margin f near.le n).2 + w * (dot_one_mem n).2 + 2 * ‖γ‖ * w1) + s * b + ‖γ‖ / 2 * small + (8 * s + ε / 2) * ‖γ‖ * s1

end RankTwoForms.Algebraicity₂.Gauss
