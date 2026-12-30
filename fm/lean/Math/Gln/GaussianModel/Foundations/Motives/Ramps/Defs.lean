import Gln.GaussianModel.Foundations.Motives.Ramps.DistancePairing

noncomputable section
namespace GaussianFoundations.Motives
open GaussianFoundations.Flag MeasureTheory Set Places
open Integers (locDist placesOver)
variable (L : Lin) [World L] [Sheaves L] [Places L]

class RampLaws.Distances : Prop where
  measurable_rampDist (y z : L.SubspaceFlag) : Measurable fun x : L.Place × ℝ => rampDist x.1 x.2 y z
  rampDist_nonneg (v a) (y z : L.SubspaceFlag) : 0 ≤ rampDist v a y z
  rampDist_comm (v a) (y z : L.SubspaceFlag) : rampDist v a y z = rampDist v a z y
  rampDist_triangle (v a) (x y z : L.SubspaceFlag) : rampDist v a x z ≤ rampDist v a x y + rampDist v a y z
  rampDist_four_point (v a) (x x' y y' : L.SubspaceFlag) : rampDist v a x y' ^ 2 + rampDist v a x' y ^ 2 ≤
    rampDist v a x y ^ 2 + rampDist v a x' y' ^ 2 + 2 * rampDist v a x x' * rampDist v a y y'
  rampDist_le_l2Dist (v a) (y z : L.SubspaceFlag) : rampDist v a y z ≤ d2 y z
  rampDist_mono (v) {a b : ℝ} (y z : L.SubspaceFlag) : 0 < a → a ≤ b → rampDist v a y z ≤ rampDist v b y z
  rampDist_neutral (v a) {y z : L.SubspaceFlag} : y.In (Neutral ·) → z.In (Neutral ·) → rampDist v a y z = d2 y z
  rampDist_zero (v a) (y : L.SubspaceFlag) : rampDist v a y 0 = ‖y‖
  rampDist_smul (v) {a c : ℝ} (y z : L.SubspaceFlag) : 0 < a → 0 < c → rampDist v a (c • y) (c • z) = c * rampDist v (c * a) y z
  rampDist_aut (v a) (τ : Aut L) (y z : L.SubspaceFlag) : rampDist v a (τ • y) (τ • z) = rampDist v a y z
  rampDist_perm (v a g) (y z : L.SubspaceFlag) : rampDist v a (y.map (.ofEmb (perm g))) (z.map (.ofEmb (perm g))) = rampDist v a y z
  rampDist_add_apart (v a) {S} {y z w : L.SubspaceFlag} : y.In (On S ·) → z.In (On S ·) → w.In (On Sᶜ ·) →
    rampDist v a (y + w) (z + w) = rampDist v a y z
  measurable_rampDist₁ (y z : L.SubspaceFlag) : Measurable fun x : L.Place × ℝ => rampDist₁ x.1 x.2 y z
  rampDist₁_nonneg (v a) (y z : L.SubspaceFlag) : 0 ≤ rampDist₁ v a y z
  rampDist₁_comm (v a) (y z : L.SubspaceFlag) : rampDist₁ v a y z = rampDist₁ v a z y
  rampDist₁_triangle (v a) (x y z : L.SubspaceFlag) : rampDist₁ v a x z ≤ rampDist₁ v a x y + rampDist₁ v a y z
  rampDist₁_le_dist (v a) (y z : L.SubspaceFlag) : rampDist₁ v a y z ≤ dist y z
  rampDist₁_mono (v) {a b : ℝ} (y z : L.SubspaceFlag) : 0 < a → a ≤ b → rampDist₁ v a y z ≤ rampDist₁ v b y z
  rampDist₁_aut (v a) (τ : Aut L) (y z : L.SubspaceFlag) : rampDist₁ v a (τ • y) (τ • z) = rampDist₁ v a y z
  rampDist₁_le (v a) (y z : L.SubspaceFlag) : rampDist₁ v a y z ≤ rampDist v a y z
  rampDist_sq_le (v a) {s t : ℝ} {y z : L.SubspaceFlag} : y.LawSupportedIn (Icc s t) → z.LawSupportedIn (Icc s t) → rampDist v a y z ^ 2 ≤ (t - s) * rampDist₁ v a y z
  rampDist₁_le_reduced {v : L.Place} (r : RegularPlace v) {a b s t : ℝ} {y z : L.SubspaceFlag} : y.LawSupportedIn (Icc s t) → z.LawSupportedIn (Icc s t) → 0 < a → 0 < b → 2 * (t - s) * a ≤ b →
    rampDist₁ v a y z ≤ 2 * ∫ τ, locDist v b (y τ) (z τ)
  rampDist_le_reduced {v : L.Place} (r : RegularPlace v) {a b R : ℝ} (y z : L.SubspaceFlag) : 0 < a → 0 < R → 4 * R * a ≤ b →
    rampDist v a y z ≤ √(y.sqTail (R ^ 2)) + √(z.sqTail (R ^ 2)) + √(4 * R * ∫ τ, locDist v b (y τ) (z τ))
  reduced_le_rampDist₁ {v : L.Place} (r : RegularPlace v) {a b : ℝ} (y z : L.SubspaceFlag) : 0 < a → 0 < b →
    ∫ τ, locDist v b (y τ) (z τ) ≤ b / a + rampDist₁ v a y z

class RampLaws.Responses : Prop where
  measurable_rampPairing (y z : L.SubspaceFlag) : Measurable fun x : L.Place × ℝ => response x.1 x.2 y z
  pair_le_rampPairing (v a) (y z : L.SubspaceFlag) : pair y z ≤ response v a y z
  rampPairing_anti (v) {a b : ℝ} (y z : L.SubspaceFlag) : 0 < a → a ≤ b → response v b y z ≤ response v a y z
  rampPairing_neutral (v a) {y z : L.SubspaceFlag} : y.In (Neutral ·) → z.In (Neutral ·) → response v a y z = pair y z
  abs_rampPairing_le (v a) (y z : L.SubspaceFlag) : |response v a y z| ≤ ‖y‖ * ‖z‖
  abs_rampPairing_sub_left (v a) (y y' z : L.SubspaceFlag) : |response v a y z - response v a y' z| ≤ rampDist v a y y' * ‖z‖
  abs_rampPairing_sub_right (v a) (y z z' : L.SubspaceFlag) : |response v a y z - response v a y z'| ≤ ‖y‖ * d2 z z'
  response_four_point (v a) (y y' z z' : L.SubspaceFlag) :
    |response v a y z - response v a y' z - response v a y z' + response v a y' z'| ≤ rampDist v a y y' * d2 z z'
  le_rampPairing_add (v a) (y : L.SubspaceFlag) {z z' : L.SubspaceFlag} : z.In (Neutral ·) → z'.In (Neutral ·) →
    response v a y z + response v a y z' ≤ response v a y (z + z')
  rampPairing_smul_right (v a) {c : ℝ} (y z : L.SubspaceFlag) : 0 ≤ c → response v a y (c • z) = c * response v a y z
  rampPairing_smul_left (v) {a c : ℝ} (y z : L.SubspaceFlag) : 0 < a → 0 ≤ c → response v a (c • y) z = c * response v (c * a) y z
  rampPairing_shift_left (v a) (y z : L.SubspaceFlag) (c : ℝ) : response v a (y.shift c) z = response v a y z + c * z.mean
  rampPairing_shift_right (v a) (y z : L.SubspaceFlag) (c : ℝ) : response v a y (z.shift c) = response v a y z + c * y.mean
  integrates_rampPairing (v a) (y z : L.SubspaceFlag) : Integrates (fun t => response v a y (ind (z t)) - if t ≤ 0 then y.mean else 0) (response v a y z)
  rampPairing_aut (v a) (τ : Aut L) (y z : L.SubspaceFlag) : response v a (τ • y) (τ • z) = response v a y z
  rampPairing_perm (v a g) (y z : L.SubspaceFlag) : response v a (y.map (.ofEmb (perm g))) (z.map (.ofEmb (perm g))) = response v a y z
  rampPairing_add_disjoint_left (v a) {S} {y z w : L.SubspaceFlag} : y.In (On S ·) → z.In (On S ·) → w.In (On Sᶜ ·) →
    response v a (y + w) z = response v a y z + w.mean * z.mean
  rampPairing_add_disjoint_right (v a) {S} {y z w : L.SubspaceFlag} : y.In (On S ·) → z.In (On S ·) → w.In (On Sᶜ ·) →
    response v a y (z + w) = response v a y z + y.mean * w.mean
  rampPairing_exchange (v) {a ε : ℝ} (y z : L.SubspaceFlag) : 0 < a → 0 < ε → response v a y z ≤ response v (ε * a) z y + ε / 2 * ‖z‖ ^ 2
  rampDist_add_le (v a) (y y' R : L.SubspaceFlag) : rampDist v a (y + R) (y' + R) ≤
    rampDist v a y y' + √(2 * (response v a y R - pair y R)) + √(2 * (response v a y' R - pair y' R))

class RampLaws.Midpoints : Prop where
  measurable_midRampPairing (y y' z : L.SubspaceFlag) : Measurable fun x : L.Place × ℝ => midRampPairing x.1 x.2 y y' z
  midRampPairing_self (v a) (y z : L.SubspaceFlag) : midRampPairing v a y y z = response v a y z
  midRampPairing_comm (v a) (y y' z : L.SubspaceFlag) : midRampPairing v a y y' z = midRampPairing v a y' y z
  le_midRampPairing (v a) (y y' z : L.SubspaceFlag) : response v a y z + response v a y' z ≤ 2 * midRampPairing v a y y' z
  abs_midRampPairing_le (v a) (y y' z : L.SubspaceFlag) : |midRampPairing v a y y' z| ≤ (‖y‖ + ‖y'‖) / 2 * ‖z‖
  abs_midRampPairing_sub_left (v a) (y y' w w' z : L.SubspaceFlag) :
    |midRampPairing v a y y' z - midRampPairing v a w w' z| ≤ (rampDist v a y w + rampDist v a y' w') / 2 * ‖z‖
  abs_midRampPairing_sub_right (v a) (y y' z z' : L.SubspaceFlag) : |midRampPairing v a y y' z - midRampPairing v a y y' z'| ≤ (‖y‖ + ‖y'‖) / 2 * d2 z z'
  midResponse_four_point (v a) (y y' w w' z z' : L.SubspaceFlag) :
    |midRampPairing v a y y' z - midRampPairing v a w w' z - midRampPairing v a y y' z' + midRampPairing v a w w' z'| ≤
      (rampDist v a y w + rampDist v a y' w') / 2 * d2 z z'
  le_midRampPairing_add (v a) (y y' : L.SubspaceFlag) {z z' : L.SubspaceFlag} : z.In (Neutral ·) → z'.In (Neutral ·) →
    midRampPairing v a y y' z + midRampPairing v a y y' z' ≤ midRampPairing v a y y' (z + z')
  midRampPairing_smul_right (v a) {c : ℝ} (y y' z : L.SubspaceFlag) : 0 ≤ c → midRampPairing v a y y' (c • z) = c * midRampPairing v a y y' z
  midRampPairing_shift_right (v a) (y y' z : L.SubspaceFlag) (c : ℝ) : midRampPairing v a y y' (z.shift c) = midRampPairing v a y y' z + c * ((y.mean + y'.mean) / 2)
  midRampPairing_aut (v a) (τ : Aut L) (y y' z : L.SubspaceFlag) : midRampPairing v a (τ • y) (τ • y') (τ • z) = midRampPairing v a y y' z
  midRampPairing_add_disjoint_right (v a) {S} {y y' z w : L.SubspaceFlag} : y.In (On S ·) → y'.In (On S ·) → z.In (On S ·) → w.In (On Sᶜ ·) →
    midRampPairing v a y y' (z + w) = midRampPairing v a y y' z + (y.mean + y'.mean) / 2 * w.mean
  sq_rampDist_sub_le (v a) {y y' R : L.SubspaceFlag} : 0 ≤ pair y R → 0 ≤ pair y' R →
    (rampDist v a y y' - rampDist v a (y + R) (y' + R)) ^ 2 ≤ 8 * midRampPairing v a y y' R

class RampLaws : Prop extends RampLaws.Distances L, RampLaws.Responses L, RampLaws.Midpoints L where
  midRampPairing_add_disjoint_left (D : PrimeDivisors L Nat.Primes) (p) : ∀ᵐ v ∂placesOver D p, ∀ (a S) (y y' z w w' : L.SubspaceFlag),
    y.In (On S ·) → y'.In (On S ·) → z.In (On S ·) → w.In (On Sᶜ ·) → w'.In (On Sᶜ ·) →
      midRampPairing v a (y + w) (y' + w') z = midRampPairing v a y y' z + (w.mean + w'.mean) / 2 * z.mean

export RampLaws.Distances (measurable_rampDist rampDist_nonneg rampDist_comm rampDist_triangle rampDist_four_point rampDist_le_l2Dist rampDist_mono
  rampDist_neutral rampDist_zero rampDist_smul rampDist_aut rampDist_perm rampDist_add_apart measurable_rampDist₁ rampDist₁_nonneg rampDist₁_comm
  rampDist₁_triangle rampDist₁_le_dist rampDist₁_mono rampDist₁_aut rampDist₁_le rampDist_sq_le rampDist₁_le_reduced rampDist_le_reduced
  reduced_le_rampDist₁)
export RampLaws.Responses (measurable_rampPairing pair_le_rampPairing rampPairing_anti rampPairing_neutral abs_rampPairing_le abs_rampPairing_sub_left
  abs_rampPairing_sub_right response_four_point le_rampPairing_add rampPairing_smul_right rampPairing_smul_left rampPairing_shift_left rampPairing_shift_right
  integrates_rampPairing rampPairing_aut rampPairing_perm rampPairing_add_disjoint_left rampPairing_add_disjoint_right rampPairing_exchange rampDist_add_le)
export RampLaws.Midpoints (measurable_midRampPairing midRampPairing_self midRampPairing_comm le_midRampPairing abs_midRampPairing_le abs_midRampPairing_sub_left
  abs_midRampPairing_sub_right midResponse_four_point le_midRampPairing_add midRampPairing_smul_right midRampPairing_shift_right midRampPairing_aut
  midRampPairing_add_disjoint_right sq_rampDist_sub_le)
export RampLaws (midRampPairing_add_disjoint_left)

attribute [simp] rampDist_nonneg rampDist₁_nonneg rampDist_zero rampDist_aut rampDist₁_aut rampPairing_aut midRampPairing_aut midRampPairing_self

variable {L} {α : Type*} [MeasurableSpace α] {v : α → L.Place} {a : α → ℝ} {y y' z : L.SubspaceFlag}

@[fun_prop] theorem _root_.Measurable.rampDist [RampLaws.Distances L] (h : Measurable v) (h' : Measurable a) :
    Measurable fun x => rampDist (v x) (a x) y z := (measurable_rampDist y z).comp (h.prodMk h')
@[fun_prop] theorem _root_.Measurable.rampDist₁ [RampLaws.Distances L] (h : Measurable v) (h' : Measurable a) :
    Measurable fun x => rampDist₁ (v x) (a x) y z := (measurable_rampDist₁ y z).comp (h.prodMk h')
@[fun_prop] theorem _root_.Measurable.response [RampLaws.Responses L] (h : Measurable v) (h' : Measurable a) :
    Measurable fun x => response (v x) (a x) y z := (measurable_rampPairing y z).comp (h.prodMk h')
@[fun_prop] theorem _root_.Measurable.midRampPairing [RampLaws.Midpoints L] (h : Measurable v) (h' : Measurable a) :
    Measurable fun x => midRampPairing (v x) (a x) y y' z := (measurable_midRampPairing y y' z).comp (h.prodMk h')

@[simp] theorem rampDist_self [RampLaws.Distances L] (v a) (y : L.SubspaceFlag) : rampDist v a y y = 0 :=
  le_antisymm (by simpa using rampDist_le_l2Dist v a y y) (by simp)
@[simp] theorem rampPairing_zero_left [RampLaws.Responses L] (v a) (y : L.SubspaceFlag) : response v a 0 y = 0 := by simpa using abs_rampPairing_le v a 0 y
@[simp] theorem rampPairing_zero_right [RampLaws.Responses L] (v a) (y : L.SubspaceFlag) : response v a y 0 = 0 := by simpa using abs_rampPairing_le v a y 0
@[simp] theorem response_self_eq_norm_sq [RampLaws.Responses L] (v a) (y : L.SubspaceFlag) : response v a y y = ‖y‖ ^ 2 :=
  le_antisymm (sq ‖y‖ ▸ le_of_abs_le (abs_rampPairing_le v a y y)) (by simpa using pair_le_rampPairing v a y y)

end GaussianFoundations.Motives
