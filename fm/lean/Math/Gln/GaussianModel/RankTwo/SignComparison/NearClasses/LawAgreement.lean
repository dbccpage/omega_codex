import Gln.GaussianModel.RankTwo.SignComparison.NearClasses.HighPowers

noncomputable section
namespace RankTwoForms.Same.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Finset Points Points.Stable ValuedField

variable {Ω L K : Lin} [Tensor Ω] [Ranked L] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {P α : Type} [Fintype α] {w v : Weight P} {γ δ ε : ℝ}

theorem exists_common (A : α → P → L.Sub Unit) (J : α → L.Sub Unit) (T : Set P) {n : ℕ} (l : ∑ u, exc ⊤ (J u) < n * γ) :
    ∃ i ≤ n, ∃ z : Fin i → P, (∀ a, z a ∈ T) ∧ ∀ y ∈ T, ∑ u, exc (common (A u) z) (A u y) ≤ γ + ∑ u, exc (J u) (A u y) := by
  by_contra! h
  have (i) (l : i ≤ n) : ∃ z : Fin i → P, (∀ a, z a ∈ T) ∧ ∑ u, exc (common (A u) z) (J u) + i * γ ≤ ∑ u, exc ⊤ (J u) := by
    induction i with
    | zero => exact ⟨Fin.elim0, by simp [common]⟩
    | succ i k =>
      obtain ⟨z, m, k⟩ := k (by omega)
      obtain ⟨y, t, h⟩ := h i (by omega) z m
      have (C J A : L.Sub Unit) : exc (C ⊓ A) J + exc C A ≤ exc C J + exc J A := by
        grw [← excess_mono₃ (inf_le_right : C ⊓ J ≤ J) (le_refl A)]; simp only [excess_eq_rank_sub_rank_inf₂, inf_right_comm C A J]; linarith
      have := sum_le_sum fun u (_ : u ∈ univ) => this (common (A u) z) (J u) (A u y)
      simp only [sum_add_distrib, ← common_cons] at this
      exact ⟨Fin.cons y z, Fin.cases t m, by push_cast; linarith⟩
  obtain ⟨z, -, k⟩ := this n le_rfl
  linarith [sum_nonneg fun u (_ : u ∈ univ) => exc_nonneg (common (A u) z) (J u)]

theorem le_of_layers {P' : Type} {w : Weight P'} {s : P → ℝ} {r : P' → ℝ} {n : ℕ} (e : 0 ≤ ε) (b : ∀ y, s y ∈ Set.Icc 0 1) (c : ∀ y, r y ∈ Set.Icc 0 1) (m : v.mass ≤ 1)
    (big : 1 ≤ n * ε) (h : ∀ i < n, v.prob {y | i * ε + ε + ε < s y} ≤ w.prob {y | i * ε + ε < r y} + δ) : v s ≤ w r + 2 * ε + n * ε * δ := by
  have B : Bdd s := .of_mem b; have C : Bdd r := .of_mem c
  have (i : ℕ) (l : i ≤ n) : (v fun y => s y ⊓ (i * ε + ε + ε)) ≤ (w fun y => r y ⊓ (i * ε)) + 2 * ε + i * ε * δ := by
    induction i with
    | zero => grw [v.le_mass_mul fun _ => inf_le_right, m]; simp [(c _).1, two_mul]
    | succ i k =>
      have x := v.le_add_prob {y | i * ε + ε + ε < s y} (f := fun y => s y ⊓ ((i + 1) * ε + ε + ε)) (g := fun y => s y ⊓ (i * ε + ε + ε)) (c := ε) (by grind) (by grind)
      have y := w.le_add_prob {y | i * ε + ε < r y} (f := fun y => r y ⊓ (i * ε)) (g := fun y => r y ⊓ ((i + 1) * ε)) (c := -ε) (by grind) (by grind)
      grw [h i l] at x; push_cast; linarith [k (by omega)]
  grw [v.mono fun y => le_inf le_rfl (show s y ≤ n * ε + ε + ε by linarith [(b y).2]), this n le_rfl, w.mono fun _ => inf_le_left]

namespace Word
variable {n i : ℕ} (w : Word n) (θ : ℝ) (z : Fin i → Pt K S) (y : Pt K S)

def gain : ℝ := (∑ a, exc (common (fun x => redMod θ (x.ker (w.u a))) z) (redMod θ (y.ker (w.u a)))) / w.rank

theorem gain_eq (p) : w.gain θ z y = w.share p (common (redMod θ <| w.ker p ·) z) y := by
  have (A : Fin i → w.α → (K.Red θ).Sub Unit) : (univ.inf fun b => Lin.Sub.sigma (A b)) = .sigma fun a => univ.inf (A · a) := by ext; simpa using forall_comm
  simp only [share, gain, common, ker, Lax.map_sigma, this, excess_sigma, Galois.Point.map_perm, ← Hom.map_finsetInf, Emb.excess_hom_eq]

theorem gain_nonneg : 0 ≤ w.gain θ z y := w.gain_eq θ z y 1 ▸ (w.share_mem ..).1

@[fun_prop] theorem bdd_gain : Bdd (w.gain θ z) := funext (w.gain_eq θ z · 1) ▸ w.bdd_share ..

variable (S) in
theorem exists_layer (w : Word 1) {θ t} (o : 0 < θ) (e : 0 < ε) (d : 0 < δ) (t0 : 0 ≤ t) (t1 : t + ε < 1) : ∃ (k n : ℕ) (w' : Word k), ∃ Θ > 0, ∃ η > 0,
    ∀ {K : Lin} [Tensor K] [ValuedField K] {P P' : Type} (x : P → Pt K S) (x' : P' → Pt K S) (ν : Weight P) (ν' : Weight P'), ν.mass ≤ 1 →
    (∀ a, ν.hull n ⊤ (fun y => redMod Θ ((x y).ker (w'.u a))) ≤ rawHull S.const n ⊤ (prodKer S (w'.u a) S.member) + η) →
    (∀ i (z : Fin i → P), (ν' fun y => w'.gain Θ (x ∘ z) (x' y) ⊓ ε / 4) ≤ (ν fun y => w'.gain Θ (x ∘ z) (x y) ⊓ ε / 4) + δ) →
    ∀ p (X : (K.Red θ).Sub _), ν'.prob {y | t + ε < w.share p X (x' y)} * (ε / 4) ≤ ν.prob {y | t < w.share p X (x y)} * (ε / 4) + 5 * δ := by
  obtain ⟨N, h⟩ := exists_entropy S fun c : _ × _ => w.u c.1 c.2
  have lim : Tendsto (fun k : ℕ => k ^ N * Real.exp (-(2 * (ε / 2) ^ 2) * k) + (√k)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero N (2 * (ε / 2) ^ 2) (by positivity)).add
      Real.tendsto_sqrt_atTop.inv_tendsto_atTop).comp tendsto_natCast_atTop_atTop
  obtain ⟨k, raw, pos, small, lt⟩ := (h.and <| (eventually_gt_atTop 0).and <| (lim.eventually_le_const (div_pos e four_pos)).and <|
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).eventually_le_const d).exists
  have τ : 0 < 1 - t - ε / 2 := by linarith
  have power {K : Lin} [Tensor K] [ValuedField K] (p X) := w.exists_share (K := K) (S := S) p X o pos τ
  have mem := w.pow_mem k
  generalize w.pow k = w' at power mem
  revert w'; rw [one_mul]; intro w' power mem
  choose u mem using mem
  refine ⟨k, k ^ N, w', k * θ * (1 - t - ε / 2), by positivity, δ * (1 / 2) ^ k, by positivity, fun {K} _ _ P P' x x' ν ν' mass hull same p X => ?_⟩
  obtain ⟨q, Z, power⟩ := power p X
  generalize k * θ * (1 - t - ε / 2) = Θ at *
  let A a y := redMod Θ ((x y).ker (w'.u a))
  have H0 := w'.rank_pos
  have n0 : (0 : ℝ) < k ^ N := by positivity
  choose J _ hJ using fun a => ν.exists_lt_of_hull_lt (Λ := k ^ N) (N := ⊤) (A := A a) (c := k ^ N * (3 * δ * (1 / 2) ^ k)) (by
    have := hull a; have raw := raw (u a); simp only [Function.comp_def, mem] at raw
    push_cast at this; grw [raw, lt] at this
    nlinarith [show (1 : ℝ) ≤ k ^ N from one_le_pow₀ (mod_cast pos), show 0 < δ * (1 / 2) ^ k by positivity])
  replace hJ : (∑ a, exc ⊤ (J a)) / k ^ N + ∑ a, ν.share (A a) (J a) ≤ 3 * δ * w'.rank := by
    grw [div_add' _ _ _ n0.ne', div_le_iff₀ n0, mul_comm, mul_sum, ← sum_add_distrib, sum_le_sum fun u _ => (hJ u).le]
    simp [rank]; linarith
  obtain ⟨i, l, z, low, near⟩ := exists_common A J {y | w.share p X (x y) ≤ t} (n := k ^ N) (γ := (∑ a, exc ⊤ (J a)) / k ^ N + δ * w'.rank) (by
    push_cast; rw [mul_add, mul_div_cancel₀ _ n0.ne', lt_add_iff_pos_right]; positivity)
  have z0 y := sum_nonneg fun u (_ : u ∈ univ) => exc_nonneg (J u) (A u y)
  have γ0 : 0 ≤ (∑ u, exc ⊤ (J u)) / k ^ N + δ * w'.rank := by have := sum_nonneg fun u (_ : u ∈ univ) => exc_nonneg ⊤ (J u); positivity
  grw [ν'.markov (s := {y | t + ε < w.share p X (x' y)}) (c := ε / 4) (f := fun y => w'.gain Θ (x ∘ z) (x' y) ⊓ ε / 4) (fun _ => le_inf (gain_nonneg ..) (by positivity)) fun y (hy : t + ε < w.share p X (x' y)) => le_inf ?_ le_rfl,
    same, ν.le_add_prob {y | t < w.share p X (x y)} (c := ε / 4) (g := fun y => w'.rank⁻¹ * ((∑ u, exc ⊤ (J u)) / k ^ N + δ * w'.rank + ∑ u, exc (J u) (A u y)))
      (fun y n => inf_le_of_left_le (by grw [← near y (not_lt.1 n : _ ≤ t)]; exact (div_eq_inv_mul ..).le))
      fun y _ => le_add_of_nonneg_of_le (by have := z0 y; positivity) inf_le_right]
  · rw [Weight.const_mul, Weight.map_add, Weight.const, Weight.map_sum]
    grw [mass, show 1 * _ + _ ≤ w'.rank * (4 * δ) by simp only [Weight.share] at hJ; linarith, inv_mul_cancel_left₀ H0.ne']; linarith
  have up : w'.share q Z (x' y) ≤ ∑ b, w'.share q Z (x (z b)) + w'.gain Θ (x ∘ z) (x' y) := by
    simp only [w'.gain_eq _ _ _ q, share, ← sum_div, ← add_div]; gcongr
    exact (excess_triangle₄ ..).trans (add_le_add_left ((excess_mono₃ (Finset.le_inf fun _ _ => le_rfl) le_rfl).trans (exc_finsetInf_le_sum₂ _ (fun _ => Z) _)) _)
  replace up := mul_le_mul_of_nonneg_left up τ.le
  grw [mul_add, mul_sum, sum_le_sum fun b _ => (power (x (z b))).2 _ (half_pos e).le (by linarith [show _ ≤ t from low b]), sum_const, card_fin, nsmul_eq_mul, l,
    mul_le_of_le_one_left (gain_nonneg ..) (show 1 - t - ε / 2 ≤ 1 by linarith)] at up
  push_cast at up; linarith [(abs_le.1 (power (x' y)).1).1, le_posPart (1 - t - ε / 2 - (1 - w.share p X (x' y)))]

end Word
end RankTwoForms.Same.Near
