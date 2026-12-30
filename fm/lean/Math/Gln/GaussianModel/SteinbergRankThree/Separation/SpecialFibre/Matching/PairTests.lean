import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.AdditionLaw.Defs
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.DigitsBlockCount
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Matching.ExcessCombination

noncomputable section
namespace SteinbergRankThree.Separation.Matching
open GaussianFoundations Lin.Sub Filter Topology Coords
open scoped Pointwise

variable [Datum] {K : Lin} [Tensor K] {𝒞 : Coords K} {good : Val K → CMPoint → Prop} {ε δ : ℝ}

theorem eventually_reRight {T : Type*} {F : Filter T} {h : T → Addr} (t : Tendsto h F (𝓝 1)) (ρ : ℝ) (p : 0 < ε) :
    ∀ᶠ n in F, ∀ v, ‖v‖ ≤ ρ → ‖reRight (h n) v - v‖ ≤ ε := by
  have : ∀ᶠ μ in 𝓝 1, 3 * size (μ - 1) * ρ < ε := ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)
  filter_upwards [t.eventually this] with n a v b
  have := size_nonneg (h n - 1)
  grw [← a, ← b, ← norm_reRight_le]; simp [reRight_apply, mul_sub]

variable (𝒞 good) in
structure Laws : Prop where
  algebraic : 𝒞.IsAlgebraic
  windows : 𝒞.Windows good
  translation : 𝒞.Translation good

def Plain (a : 𝒞.A) : Prop := ↑(Addr.lattice 1) ⊆ 𝒞.periods a

theorem plain_ruler : Plain 𝒞.ruler := 𝒞.ruler_add

section
variable {ι : Type} [Fintype ι] {ch : 𝒞.Charts ι} {P : Val K} {y : ι → CMPoint} {κ κ' : ℝ} {r r' : (ι → Addr) → (ι → Addr) → Prop}

variable (ch P y κ r) in
def Splits : Prop := ∀ᶠ s in 𝓝 0, ch.Apart P y (levelCell 1 s) κ r

theorem Splits.mono (h : Splits ch P y κ r) (l : κ ≤ κ') (k : ∀ u u', r' u u' → r u u') : Splits ch P y κ' r' := Eventually.mono h fun _ h => h.mono le_rfl l k

theorem Splits.or (h : Splits ch P y κ r) (h' : Splits ch P y κ' r') : Splits ch P y (κ + κ') fun u u' => r u u' ∨ r' u u' :=
  (Eventually.and h h').mono fun _ h => h.1.or h.2

theorem Splits.sum {α : Type*} (s : Finset α) {κ : α → ℝ} {r : α → (ι → Addr) → (ι → Addr) → Prop} (h : ∀ a ∈ s, Splits ch P y (κ a) (r a)) :
    Splits ch P y (∑ a ∈ s, κ a) fun u u' => ∃ a ∈ s, r a u u' := (s.eventually_all.2 h).mono fun _ => .sum s

end

variable (𝒞) in
def Mimics (P : Val K) (a : 𝒞.A) (y : CMPoint) (s : ℝ) (h : Addr) (ρ η : ℝ) : Prop :=
  ∀ u v, ‖v‖ ≤ ρ → dist (P.red (𝒞.val a y s (u + re v))) (P.red (𝒞.val a y 0 (u * h + re v))) ≤ η

theorem mimics_one {P a y ρ} (p : 0 < ε) : Mimics 𝒞 P a y 0 1 ρ ε := fun _ _ _ => by simpa using p.le

namespace Laws
variable (H : Laws 𝒞 good)
include H

theorem even (a) (p : 0 < ε) : ∀ᶠ R in atTop, ∀ y s, ∃ α, ∀ u, |mean R (fun t => rk (𝒞.val a y s (u + t))) - α| ≤ ε := by
  filter_upwards [H.algebraic.even a p] with R h y s
  have k u u' := mean_le (R := R) (f := fun t => rk (𝒞.val a y s (u' + t))) fun _ _ => h y s u _
  exact ⟨mean R fun t => rk (𝒞.val a y s (0 + t)), fun u => abs_le.2 ⟨by linarith [k u 0], by linarith [k 0 u]⟩⟩

theorem uniform_dist (a) (n : ℕ) (p : 0 < ε) : ∃ R₀, ∀ P y, good P y → ∀ v (w : Fin n → Addr) (X : P.L.Res.Sub (Fin n × Unit ⊕ Unit)), ∃ r, ∀ R ≥ R₀, ∀ u,
    |mean R (fun t => dist (P.red (𝒞.val a y 0 (u + t + v))) (X.relImage (pi fun j => P.red (𝒞.val a y 0 (u + t + w j))))) - r| ≤ 7 * ε := by
  obtain ⟨R₁, h₁⟩ := H.windows.uniform (fun _ : Option (Fin n) => a) p
  obtain ⟨R₂, h₂⟩ := H.windows.uniform (fun _ : Fin n => a) p
  obtain ⟨R₃, h₃⟩ := H.windows.uniform (fun _ : Unit => a) p
  refine ⟨R₁ ⊔ R₂ ⊔ R₃, fun P y g v w X => ?_⟩
  obtain ⟨Y, Z, Z₁, Z₂, c, e⟩ := exists_dist_eq_excess_combination X
  obtain ⟨r₁, h₁⟩ := h₁ P y g (·.elim v w) Y
  choose r₂ h₂ using h₂ P y g w
  obtain ⟨r₃, h₃⟩ := h₃ P y g (fun _ => v) ⊥
  refine ⟨2 * r₁ - 2 * r₂ Z - r₂ Z₁ + r₂ Z₂ - r₃ + c, fun R l u => ?_⟩
  simp only [ge_iff_le, sup_le_iff] at l
  have o t (j : Option (Fin n)) : j.elim (P.red (𝒞.val a y 0 (u + t + v))) (fun j => P.red (𝒞.val a y 0 (u + t + w j))) = P.red (𝒞.val a y 0 (u + t + j.elim v w)) := by
    cases j <;> rfl
  replace h₁ := abs_le.1 (h₁ R l.1.1 u); replace h₂ Z := abs_le.1 (h₂ Z R l.1.2 u); replace h₃ := abs_le.1 (h₃ R l.2 u)
  simp only [excess_bot₂, rk_pi, Fintype.sum_unique] at h₃
  simp only [e, o]; rw [mean_add, mean_sub, mean_add, mean_sub, mean_sub, mean_const_mul, mean_const_mul, mean_const, abs_le]
  constructor <;> linarith [h₂ Z, h₂ Z₁, h₂ Z₂]

theorem exists_test (a) (p : 0 < ε) : ∃ (n : ℕ) (w : Fin n → RealAddress), ∀ᶠ R in atTop, ∀ P y y', good P y' → ∀ v, ∃ Y c, ∀ u u',
    |2 * mean R (fun t => exc (pi fun j : Option (Fin n) => P.red (𝒞.val a (j.elim y fun _ => y') 0 (j.elim u (fun j => u' + re (w j)) + t))) Y) -
      𝒞.meanGap P R a y y' u (u' + v) - c| ≤ 6 * ε := by
  obtain ⟨n, w, R₁, h₁⟩ := H.translation a ε p
  obtain ⟨R₂, h₂⟩ := H.windows.uniform (fun _ : Fin n => a) p
  use n, w
  filter_upwards [H.even a p, eventually_ge_atTop R₁, eventually_ge_atTop R₂] with R h₃ l₁ l₂ P y y' g v
  obtain ⟨X, h₁⟩ := h₁ P y' g v
  obtain ⟨Y, Z, c, e⟩ := exists_eq_exc_sub_exc_add X
  obtain ⟨r, h₂⟩ := h₂ P y' g (re <| w ·) Z
  choose α h₃ using fun y => h₃ y 0
  refine ⟨Y, 2 * r - 2 * c + α y + α y', fun u u' => ?_⟩
  let A t := P.red (𝒞.val a y 0 (u + t)); let A' t := P.red (𝒞.val a y' 0 (u' + t + v)); let B t j := P.red (𝒞.val a y' 0 (u' + t + re (w j)))
  have k := (abs_mean_le_mean R fun t => 2 * exc (pi fun j : Option (Fin n) => P.red (𝒞.val a (j.elim y fun _ => y') 0 (j.elim u (fun j => u' + re (w j)) + t))) Y -
      𝒞.gap P a y y' (u + t) (u' + v + t) - 2 * exc (pi (B t)) Z - rk (𝒞.val a y 0 (u + t)) - rk (𝒞.val a y' 0 (u' + v + t)) + 2 * c).trans <|
    mean_mono (g := fun t => 2 * dist (A' t) (X.relImage (pi (B t)))) fun t _ => by
      generalize re t = t
      have o (j : Option (Fin n)) : P.red (𝒞.val a (j.elim y fun _ => y') 0 (j.elim u (fun j => u' + re (w j)) + t)) = j.elim (A t) (B t) := by
        cases j; rfl; simp only [Option.elim, B, add_right_comm u' t]
      have d := abs_le.1 <| (abs_rk_sub_le _ _).trans (dist_sup_sup (A t) (A' t) (A t) (X.relImage (pi (B t))))
      simp only [o, add_right_comm u' v, gap, ← P.rk_red]; rw [abs_le]
      constructor <;> linarith [e (B t) (A t), dist_eq_rk_sup (A t) (A' t), dist_self (A t)]
  rw [mean_add, mean_sub, mean_sub, mean_sub, mean_sub, mean_const] at k; simp only [mean_const_mul, abs_le, meanGap] at k h₂ h₃ ⊢
  constructor <;> linarith [h₁ R l₁ u', h₂ R l₂ u', h₃ y u, h₃ y' (u' + v)]

theorem splits_meanGap (ch : 𝒞.Charts (Fin 2)) {a : 𝒞.A} (l : Plain a) (p : 0 < δ) : ∃ C > 0, ∃ η > 0, ∀ᶠ R in atTop, ∃ ρ, ∀ P y y', good P y' →
    ∀ s h h', Mimics 𝒞 P a y s h ρ η → Mimics 𝒞 P a y' s h' ρ η → ∀ (i : ℤ) (z : Addr) (v : (Fin 2 → Addr) → Addr),
      Splits ch P ![y, y'] (C * dilRatio ^ i) fun u u' =>
        𝒞.meanGap P R a y y' ((u' 0 * (dil ^ i).1.1 + z) * h) (u' 1 * (dil ^ i).1.1 * h' + v u) + δ ≤
          𝒞.meanGap P R a y y' ((u 0 * (dil ^ i).1.1 + z) * h) (u 1 * (dil ^ i).1.1 * h' + v u) := by
  obtain ⟨n, w, h₁⟩ := H.exists_test a (ε := δ / 18) (by positivity)
  obtain ⟨η, q, C, c, V, m, test⟩ := ch.test (fun _ : Option (Fin n) => a) (δ := δ / 18) (by positivity)
  obtain ⟨r, r0, -, sub⟩ := exists_levelCell_subset_add m
  refine ⟨C, c, δ / 18 / (n + 1), by positivity, ?_⟩
  filter_upwards [h₁, H.even a q] with R h₁ h₂
  refine ⟨‖w‖ + |R|, fun P y y' g s h h' k k' i z v => ?_⟩
  let Γ : 𝒞.Gauge (Fin 2) (Option (Fin n)) := ⟨fun j => ⟨j.elim 0 fun _ => 1, a, dil ^ i, s, j.elim z (re <| w ·)⟩, R, 0⟩
  have small : ∀ᶠ t in 𝓝 (0 : ℝ), ‖dilRe i‖ * t < r := (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const (by simpa)
  filter_upwards [small] with t small
  refine .of_sep (test P _ _ (dilRatio ^ i) Γ (fun j => ?_) (zpow_pos dilRatio_pos i).le (fun j => ⟨rfl, fun x b => ?_⟩) fun _ _ => ?_) fun u => ?_
  · obtain ⟨α, h₂⟩ := h₂ ((dil ^ i)⁻¹ • ![y, y'] (Γ.letter j).side) s
    exact ⟨α, fun u => by rw [mean_zero]; exact h₂ _⟩
  · refine Set.add_subset_add_left l (sub 1 ⟨mul_dil_mem_multiples.2 b.1, lt_of_le_of_lt ?_ small⟩)
    rw [size_eq, realPart₂_mul_dil]; exact (dilRe i).le_opNorm_of_le b.2.le
  · simp only [Letter.degree, Γ, modulus_dil_zpow, div_inv_eq_mul, mul_comm, le_rfl]
  obtain ⟨Y, c, h₁⟩ := h₁ P y y' g (v u)
  have e (x : Fin 2 → Addr) : |2 * Γ.result P ![y, y'] (fun _ => Y) x -
      𝒞.meanGap P R a y y' ((x 0 * (dil ^ i).1.1 + z) * h) (x 1 * (dil ^ i).1.1 * h' + v u) - c| ≤ 8 * (δ / 18) := by
    have f {A B D : ℝ} (a : |2 * B - D - c| ≤ 6 * (δ / 18)) (b : |A - B| ≤ δ / 18) : |2 * A - D - c| ≤ 8 * (δ / 18) := by
      rw [abs_le] at a b ⊢; constructor <;> linarith
    refine f (h₁ _ _) ?_
    rw [Gauge.result, mean_zero]
    refine abs_mean_sub_le fun t b => (abs_excess_sub_excess_left_le ..).trans ?_
    rw [dist_pi]
    refine (Finset.sum_le_sum (g := fun _ => δ / 18 / (n + 1)) fun j _ => ?_).trans_eq (by simp; field_simp)
    obtain _ | j := j
    · simpa only [Letter.val, Γ, dil_zpow_inv_smul, add_zero] using! k (x 0 * (dil ^ i).1.1 + z) t (by linarith [norm_nonneg w])
    · simpa only [Letter.val, Γ, dil_zpow_inv_smul, add_zero, map_add, ← add_assoc] using! k' (x 1 * (dil ^ i).1.1) (w j + t) (norm_add_le_of_le (norm_le_pi_norm w j) b)
  exact ⟨fun _ => Y, continuous_const, fun u' b => by linarith [b.out, abs_le.1 (e u), abs_le.1 (e u')]⟩

end Laws
end SteinbergRankThree.Separation.Matching
