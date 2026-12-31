import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Walls.Polarisations

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Summit.Transport Filter Real Finset
open Grand.Limit (Divisors IsConvex majorant)

variable {P : Type} [Divisors P] {d r : ℕ} {X : Summit.Model P d} {U f V W : P → ℝ} {s : Fin r → P → ℝ} {i : Fin r} {K K' L δ : ℝ}

def sides (i : Fin r) (L : ℝ) : Fin r → ℝ := Function.update (fun _ => 1) i (exp (L / 9))

theorem sides_pos (i : Fin r) (L j) : 0 < sides i L j := by rw [sides, Function.update_apply]; split_ifs <;> positivity

variable (X f s i) in
def IsBroad (K L : ℝ) (W : P → ℝ) : Prop := ∃ c : Fin r → ℝ, (∀ j, c j ∈ Set.Icc 0 (K * sides i L j)) ∧
  X.IsWall (K • (exp (-(L / 2)) • f + s i + exp (-(L / 9)) • ∑ j, s j)) (∑ j, c j • s j) W

namespace IsBroad

theorem zero : IsBroad X f s i 0 L 0 := ⟨0, by simp, by simpa using Model.IsWall.of_le (X := X) (b := 0) (W := 0) .zero le_rfl (.of_nonneg (by simp))⟩

theorem isConvex : IsBroad X f s i K L W → IsConvex W := fun ⟨_, _, h⟩ => h.convex

theorem nonneg : IsBroad X f s i K L W → 0 ≤ W := fun ⟨_, _, h⟩ => h.nonneg

theorem add : IsBroad X f s i K L V → IsBroad X f s i K' L W → IsBroad X f s i (K + K') L (V + W)
  | ⟨a, m, x⟩, ⟨b, n, y⟩ => ⟨fun j => a j + b j, fun j => ⟨add_nonneg (m j).1 (n j).1, by linarith [(m j).2, (n j).2]⟩, by simpa only [add_smul, sum_add_distrib] using x.add y⟩

theorem smul {t : ℝ} (z : 0 ≤ t) : IsBroad X f s i K L W → IsBroad X f s i (t * K) L (t • W)
  | ⟨a, m, x⟩ => ⟨(t * a ·), fun j => ⟨mul_nonneg z (m j).1, by nlinarith [(m j).2]⟩, by simpa only [mul_smul, ← smul_sum] using x.smul z⟩

theorem sum {J : Type} {S : Finset J} {K : J → ℝ} {W : J → P → ℝ} : (∀ j ∈ S, IsBroad X f s i (K j) L (W j)) → IsBroad X f s i (∑ j ∈ S, K j) L (∑ j ∈ S, W j) :=
  S.cons_induction (fun _ => zero) fun _ _ _ k => by simpa only [sum_cons, forall_mem_cons] using fun h => add h.1 (k h.2)

variable (G : X.IsGrid f s)
include G

theorem mono (le : K ≤ K') : IsBroad X f s i K L W → IsBroad X f s i K' L W :=
  .imp fun _ h => ⟨fun j => ⟨(h.1 j).1, (h.1 j).2.trans (mul_le_mul_of_nonneg_right le (sides_pos ..).le)⟩, h.2.mono (smul_le_smul_of_nonneg_right le (add_nonneg
    (add_nonneg (smul_nonneg (exp_pos _).le G.first.1) (G.segment i).1) (smul_nonneg (exp_pos _).le (sum_nonneg fun j _ => (G.segment j).1))))⟩

theorem pseudo (pK : 0 ≤ K) (pL : 0 ≤ L) : IsBroad X f s i K L W → X.Pseudo ((2 * K) • (f + ∑ j, s j + exp (L / 9) • s i) - W)
  | ⟨c, m, h⟩ => h.le.mono fun p => by
    have z (j) : 0 ≤ s j p := (G.segment j).1 p
    have : 0 ≤ f p := G.first.1 p
    have total := sum_nonneg (s := univ) fun j _ => z j
    have one {x : ℝ} (h : 0 ≤ x) : exp (-x) ≤ 1 := by simpa
    have box : ∑ j, c j * s j p ≤ K * ∑ j, (s j p + if j = i then exp (L / 9) * s i p else 0) := (sum_le_sum fun j _ =>
      (mul_le_mul_of_nonneg_right (m j).2 (z j)).trans (by by_cases e : j = i <;> simp [sides, e]; nlinarith [z i])).trans (mul_sum ..).ge
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte] at box
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    grw [box, one (by positivity), one (by positivity)]
    nlinarith [mul_nonneg pK this, mul_nonneg pK (z i), one_le_exp (x := L / 9) (by positivity)]

end IsBroad

theorem exists_polar_broad (G : X.IsGrid f s) (big : X.IsBig U) (maj : majorant ∈ Deg ⟨U, big.convex⟩) (pos : 0 < δ) : ∃ n e, ∀ᶠ M : ℕ in atTop, ∀ᶠ L : ℝ in atTop,
    ∃ Z, 0 ≤ Z ∧ Grand.Limit.Dominates (δ • U) Z ∧ ∀ᶠ N : ℝ in atTop, ∀ ⦃H i K W⦄ ⦃h F : Deg H⦄ ⦃g : ℕ⦄ ⦃t : Fin r → ℝ⦄ ⦃E⦄, IsBroad X f s i K L W → 1 ≤ K →
      K * (N * exp (-(L / 2))) ≤ g → (∀ j, K * sides i L j ≤ t j) → IsConvex E → E ∈ Set.Icc 0 (exp (-(L / 9)) • majorant) →
      h.1 = U + (N * exp (-(L / 2))) • f + N • (∑ j, t j • s j + W) + E → F.1 = (M * g : ℝ) • f → ∃ m : Z ∈ Deg H, Nonempty (Polar X n e (exp (-(10⁻¹ * L))) h F ⟨Z, m⟩) := by
  obtain ⟨n, e, γ, γ0, main⟩ := G.exists_polar_wall big maj pos 1
  refine ⟨n, e, main.mono fun M main => ?_⟩
  have lim := tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (r := (90 : ℝ)) (by simp))
  filter_upwards [eventually_ge_atTop 0, lim.eventually_ge_atTop 2, lim.eventually_ge_atTop γ⁻¹] with L L0 (x : 2 ≤ exp (L / 90)) (y : γ⁻¹ ≤ exp (L / 90))
  obtain ⟨Z, Z0, dom, N₀, main⟩ := main _ (exp_pos (-(10⁻¹ * L)))
  refine ⟨Z, Z0, dom, ?_⟩
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop N₀, (tendsto_id.atTop_mul_const (exp_pos (-(L / 2)))).eventually_ge_atTop N₀]
    with N N0 a b H i K W h F g t E ⟨c, mc, wall⟩ pK fast long cE mE eq eF
  have one (j) : 1 ≤ t j := (one_le_mul_of_one_le_of_one_le pK (by rw [sides, Function.update_apply]; split_ifs; exacts [one_le_exp (by positivity), le_rfl])).trans (long j)
  have less : N * exp (-(L / 2)) ≤ g := (le_mul_of_one_le_left (by positivity) pK).trans fast
  have out (t : Fin r → ℝ) : ∑ j, (N • t) j • s j = N • ∑ j, t j • s j := by simp [smul_sum, mul_smul]
  refine main (t := N • t) (c := N • c) (W := N • W) (B := N * exp (-(L / 2))) (b.trans less) ⟨by positivity, by rwa [one_mul]⟩ (fun j => a.trans (le_mul_of_one_le_right N0 (one j)))
    ⟨smul_nonneg N0 (mc · |>.1), smul_le_smul_of_nonneg_left (fun j => (mc j).2.trans (long j)) N0⟩ ?_ cE
    ⟨mE.1, mE.2.trans (smul_le_smul_of_nonneg_right ?_ fun p => (Grand.Limit.majorant_pos p).le)⟩ (by rw [eq, out]; module) eF
  · rw [out, out]
    refine (wall.smul N0).mono fun p => ?_
    have each (j) : K * ((if j = i then 1 else 0) + exp (-(L / 9))) ≤ exp (-(10⁻¹ * L)) * t j := by
      grw [← long, mul_left_comm, sides, Function.update_apply]
      gcongr K * ?_
      split_ifs
      · rw [← exp_add, show -(10⁻¹ * L) + L / 9 = L / 90 by ring]; linarith [exp_le_one_iff.2 (show -(L / 9) ≤ 0 by linarith)]
      · simp; linarith
    have := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_right (each j) (show 0 ≤ s j p from (G.segment j).1 p)) N0
    simp only [mul_assoc, ← mul_sum, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte] at this
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]; linarith [mul_le_mul_of_nonneg_right fast (G.first.1 p)]
  grw [← inv_mul_le_iff₀ γ0, y, ← exp_add]; gcongr; linarith

end FormsAsCovers.Summit.Fibres
