import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Lamination.StarWidth

noncomputable section

namespace SteinbergForms.Scalar

open GaussianFoundations Maass RankTwoForms Filter Topology Function Finset
open SteinbergRankThree (AdicField)

theorem loss_le (G : DimGroup) (ν) {δ θ : ℝ} (a : 0 ≤ θ) (b : θ ≤ 1) (c : 0 ≤ δ) (l : θ ≤ 3 * δ) : G.gens ν * (2 * δ * 7 ^ (2 * G.m) +
    (2 * G.m + 1) * ((2 * G.m + 3 + θ) ^ (2 * G.m) - (2 * G.m + 3) ^ (2 * G.m))) ≤ G.loss ν * δ := by
  have m : (0 : ℝ) ≤ G.m := by simp
  have k := (le_abs_self _).trans (abs_pow_sub_pow_le (2 * G.m + 3 + θ : ℝ) (2 * G.m + 3) (2 * G.m))
  rw [add_sub_cancel_left, abs_of_nonneg a, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), max_eq_left (by simpa)] at k
  have r : (2 * G.m + 3 + θ) ^ (2 * G.m - 1) ≤ (100 * (G.m + 1)) ^ (2 * G.m) :=
    (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.sub_le ..))
  rw [DimGroup.loss, mul_assoc (G.gens ν : ℝ), pow_add]
  grw [k, r, l, show (7 : ℝ) ≤ 100 * (G.m + 1) by linarith]
  gcongr _ * ?_; push_cast
  have p : 0 ≤ δ * (100 * (G.m + 1 : ℝ)) ^ (2 * G.m) := by positivity
  linarith [mul_nonneg p m, mul_nonneg p (mul_nonneg m m)]

variable [SteinbergForms.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E]
  [LinearOrder I] [Fintype I] {S : Variety K 𝔾 Lam.Point} {R : Minors.Roots K V} {g : V → 𝔾} {F : Forest 𝔾 V E} {X : Star V S} {w : V → Width} {t : Width}

theorem Star.In.positive (k : X.In F) (h : IsLam S) (all : ∀ e, F.tip e ∈ X.leaves) (m : w ∈ (mod S R g F).dom) {N} (good : (cox R).Good N) {a : I → V}
    (mem : ∀ i, a i ∈ X.all) {P : I → Submonoid (cox R).R} (free : ∀ i (t : Width), t.Pos → (cox R).Free (P i) (Pi.single (a i) t)) {ω : I → Width}
    (pos : ∀ i, (ω i).Pos) (t₀ : t.Pos) {b : Finset I} (one : #b ≤ 1) {ν : ℕ} (ν₀ : 0 < ν) {δ θ : ℝ} (δ₀ : 0 ≤ δ) (θ₁ : θ ≤ 1) (θ₂ : θ ≤ 3 * δ)
    (narrow : ∀ i ∉ b, ω i ≤ δ • t) (thin : (θ • t - 2 • X.slack).Pos) (hi : X.total w + ∑ i, ω i ≤ t)
    (lo : (X.total w - ∑ i ∈ bᶜ, ω i - (4 * ν : ℝ)⁻¹ • t - 2 • X.slack).Pos) {p : Finset ℤ} (p₀ : 0 ∉ p) : letI v i : V → Width := Pi.single (a i) (ω i)
    ∃ x : I → ℕ → (cox R).R, (∀ i c, x i c ∈ P i ∧ (cox R).Reg N (v i) (x i c)) ∧
      ∑ k ∈ p, (cox R).coh (mod S R g F) (fun i => if i ∈ b then 𝔾.gens ν else 2) v x w k ≤ .ofReal (𝔾.loss ν * δ * (X.mass R w * 𝔾.vol t)) := by
  let v (i) : V → Width := Pi.single (a i) (ω i)
  let ρ (i) := if i ∈ b then 𝔾.gens ν else 2
  let n := 4 * ν * (2 * 𝔾.m + 1)
  let y (i) : V → Width := Pi.single (a i) ((n : ℝ)⁻¹ • ω i)
  have G := h.good (R := R) (g := g) k.small
  have n₀ : (0 : ℝ) < n := by positivity
  have r₀ : 1 ≤ 𝔾.gens ν := Nat.one_le_pow _ _ (by simp)
  have fv (i) : (cox R).Free (⊤ : Submonoid (cox R).R) (v i) := (free i _ (pos i)).mono (by simp)
  have fy (i) : (cox R).Free (P i) (y i) := free i _ ((pos i).smul (inv_pos.2 n₀))
  have off {u} (o : u ∉ X.all) (i t) : (Pi.single (a i) t : V → Width) u = 0 := Pi.single_eq_of_ne (ne_of_mem_of_not_mem (mem i) o).symm _
  have tv (s) : X.total (∑ i ∈ s, v i) = ∑ i ∈ s, ω i := by simp [v, X.total_single (mem _)]
  have w₀ := X.total_nonneg (nonneg_of_dom m)
  have sum (s) : ∑ i ∈ s, ω i ≤ t := (sum_le_univ_sum_of_nonneg fun i => (pos i).le).trans ((le_add_of_nonneg_left w₀).trans hi)
  have w₁ : X.total w ≤ t := (le_add_of_nonneg_right (sum_nonneg fun i _ => (pos i).le)).trans hi
  let z := ∑ i ∈ b, (2 * 𝔾.m + 1) • y i
  have z₀ : 0 ≤ z := sum_nonneg fun i _ => nsmul_nonneg (fy i).nonneg _
  have tz : X.total z ≤ (4 * ν : ℝ)⁻¹ • t := le_trans (by
    simp only [z, y, map_sum, map_nsmul, X.total_single (mem _), smul_sum, n]
    exact (sum_congr rfl fun i _ => by match_scalars; field_simp).le) (smul_le_smul_of_nonneg_left (sum b) (by positivity))
  obtain ⟨u, d, out, e, move⟩ := k.exists_moves h all m (add_nonneg z₀ (Cox.free_sum fv bᶜ).nonneg) (fun u o => by simp [z, y, v, off o])
    (fun j => by have a := lo j; have b := tz j; simp only [map_add, tv, Pi.sub_apply, Pi.add_apply] at a ⊢; linarith) thin
  rw [← map_add] at e; rw [← add_assoc] at e move
  have d' := G.add_mem d z₀
  choose q reg spans using fun i => (fy i).exists_onto G good (k.grows h (fy i).nonneg fun _ o => off o ..) n
  simp only [show ∀ i, n • y i = v i from fun i => by rw [← Pi.single_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ n₀.ne']] at reg spans
  have two : ∀ i ∉ b, ρ i = 2 := by simp +contextual [ρ]
  have ρ₀ : 1 ≤ ρ := fun i => by simp only [ρ]; split <;> simp [r₀]
  let μ (i) := ω i 0 / t 0 ⊔ ω i 1 / t 1
  have μ₀ (i) : 0 < μ i := lt_sup_of_lt_left (div_pos (pos i 0) (t₀ 0))
  obtain ⟨x, ⟨l₁, l₂⟩, same, r⟩ := Cox.exists_of_eventually ((k.coh_le h all (c := 2 * 𝔾.m + 3) (θ := θ) (t := t) m (G.add_mem d' (Cox.free_sum fv bᶜ).nonneg) move
    (fun u o => by simp [z, y, v, off o, out u o]) fv one two ρ₀ (e ▸ le_add_of_nonneg_right thin.le)
    (by grw [tv, sum, w₁]; exact le_of_eq (by module)) (by rw [e]; exact le_of_eq (by abel))).and (G.higher_le fv one two ρ₀ d' fun i => ⌊(μ i)⁻¹⌋₊))
    (fun i => free i _ (pos i)) good (x := q) fun i _ => reg i
  have o : (cox R).Onto (mod S R g F) ρ v x b (u + z) := fun i m w l => by
    simpa only [same i m, ρ, m, ite_true] using! spans i w (upper_dom (le_sub_iff_add_le.2 <|
      (add_le_add_right (single_le_sum (fun i _ => nsmul_nonneg (fy i).nonneg (2 * 𝔾.m + 1)) m) u).trans l) d)
  have r₁ : ∏ i ∈ b, ρ i ≤ 𝔾.gens ν := (prod_le_pow_card _ _ (𝔾.gens ν) (by simp +contextual [ρ])).trans (by simpa using pow_le_pow_right₀ r₀ one)
  have U := mul_nonneg (X.mass_nonneg (R := R) (nonneg_of_dom m)) (𝔾.vol_pos t₀).le
  have θ₀ : 0 ≤ θ := nonneg_of_mul_nonneg_left ((nsmul_nonneg X.slack_nonneg 2).trans (sub_nonneg.1 thin.le) 0) (t₀ 0)
  have big (i) : (mod S R g F).size (u + z + 2 • ∑ i ∈ bᶜ, v i + ⌊(μ i)⁻¹⌋₊ • v i + ⌊(μ i)⁻¹⌋₊ • v i) ≤ 7 ^ (2 * 𝔾.m) * (X.mass R w * 𝔾.vol t) := by
    have c := nsmul_nonneg (fv i).nonneg ⌊(μ i)⁻¹⌋₊
    refine k.size_le h (G.add_mem (G.add_mem (G.add_mem d' (nsmul_nonneg (Cox.free_sum fv _).nonneg 2)) c) c) (fun u o => by simp [z, y, v, off o, out u o]) fun j => ?_
    have f : ⌊(μ i)⁻¹⌋₊ • ω i j ≤ t j := by
      have := pos i j
      grw [nsmul_eq_mul, Nat.floor_le (inv_pos.2 (μ₀ i)).le, inv_mul_le_iff₀ (μ₀ i), ← div_le_iff₀ (t₀ j)]; fin_cases j; exacts [le_sup_left, le_sup_right]
    rw [two_nsmul, ← add_assoc, map_add, map_add, map_add, e, tv, map_nsmul, X.total_single (mem i)]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, two_nsmul, smul_eq_mul]
    linarith [sum bᶜ j, w₁ j, show 0 ≤ X.slack j from X.slack_nonneg j, mul_le_mul_of_nonneg_right θ₁ (t₀ j).le, t₀ j]
  have small : ∑ i ∈ bᶜ, ((⌊(μ i)⁻¹⌋₊ + 1 : ℝ) ^ 2)⁻¹ ≤ 2 * δ := by
    have s (j) : ∑ i ∈ bᶜ, ω i j / t j ≤ 1 := by simpa [← sum_div, div_le_one (t₀ j)] using sum bᶜ j
    refine (sum_le_sum (g := fun i => (ω i 0 / t 0 + ω i 1 / t 1) * δ) fun i m => ?_).trans (by grw [← sum_mul, sum_add_distrib, s, s, one_add_one_eq_two])
    have f (j) := (div_pos (pos i j) (t₀ j)).le; have l (j) := (div_le_iff₀ (t₀ j)).2 (narrow i (mem_compl.1 m) j)
    grw [← inv_pow, inv_le_of_inv_le₀ (μ₀ i) (Nat.lt_floor_add_one _).le, sq]
    exact mul_le_mul (max_le_add_of_nonneg (f 0) (f 1)) (sup_le (l 0) (l 1)) (μ₀ i).le (add_nonneg (f 0) (f 1))
  refine ⟨x, r, (l₁ (o.mono rfl le_rfl (le_add_of_nonneg_right (Cox.free_sum fv _).nonneg)) p).trans ?_⟩
  have : 0 ≤ (2 * 𝔾.m + 3 + θ) ^ (2 * 𝔾.m) - (2 * 𝔾.m + 3) ^ (2 * 𝔾.m) := sub_nonneg.2 (by gcongr ?_ ^ _; simpa)
  grw [l₂ o p p₀, sum_le_sum fun i _ => div_le_div_of_nonneg_right (big i) (sq_nonneg _)]
  simp only [div_eq_mul_inv, ← mul_sum]
  generalize X.mass R w * 𝔾.vol t = U at *
  grw [small, r₁, ← ENNReal.ofReal_add (by positivity) (by positivity), ← loss_le 𝔾 ν θ₀ θ₁ δ₀ θ₂]
  exact le_of_eq (congrArg _ (by ring))

end SteinbergForms.Scalar
