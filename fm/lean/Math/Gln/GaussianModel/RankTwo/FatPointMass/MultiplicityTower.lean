import Gln.GaussianModel.RankTwo.FatPointMass.Statements
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.EvenPowers
import Gln.GaussianModel.MaassForms.Variety.Yomdin.Layers

noncomputable section
namespace RankTwoForms.Mass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Yomdin Filter

variable {Ω : Lin} [Tensor Ω] [Complete Ω]

namespace Tower
variable {k F : SubField Ω} {h : Height k F} {G : Sys Ω → ℝ} {Y V : Sys Ω} {ν μ β ε η L D u q Λ R T : ℝ}

theorem two_layers (g : IsSuperadditive k F G) (le : k ≤ F) (ν0 : 0 < ν) (μ0 : 0 < μ) (ε0 : 0 < ε) (β0 : 0 ≤ β) (lo : Low k F G ν β)
    (hi : Low k F G μ (β + 1)) (y : In k F Y) : β * (Y.raw k ν / ν) + Y.raw k (μ / ε) / (μ / ε) ≤ G Y + ε * Y.rank := by
  obtain ⟨N, A, rfl⟩ := Y.exists_rep
  obtain ⟨n, a⟩ := in_sys.1 y
  obtain ⟨C, c⟩ : ∃ C, IsMinimiser k μ N A C := ⟨_, isMinimiser n μ0.le A⟩
  replace lo := lo (in_sys.2 ⟨n, Class.sup _ a (le c.mem)⟩)
  replace hi := hi (in_sys.2 ⟨c.mem, a⟩)
  simp only [Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys] at lo hi ⊢
  rw [c.unnormalisedHull_self μ0.le le_rfl le_rfl, mul_div_cancel_left₀ _ μ0.ne'] at hi
  have e₁ : rawHull k ν N A / ν ≤ rawHull k ν N (A ⊔ C) / ν + exc C A := by
    field_simp; exact unnormalisedHull_le_quot_add ν0.le ..
  have e₂ : rawHull k (μ / ε) N A / (μ / ε) ≤ ε * exc N A + exc C A := by
    rw [div_le_iff₀ (by positivity)]
    linear_combination c.tangent (div_pos μ0 ε0).le + unnormalisedHull_le_mul (A := A) n μ0.le + μ * exc_nonneg C A - μ * exc N A * mul_inv_cancel₀ ε0.ne'
  linear_combination lo + hi + β * e₁ + e₂ + g.2 c.mem n a c.le

theorem yomdin (r : k.Rich) (f : Yomdin.Fine 1 ε η L) (v : V.Over k F) (e : h.Even V D (η * u) η) (u0 : 0 < u) (D0 : 0 < D) (ν0 : 0 < ν) (μ0 : 0 < μ)
    (le : μ ≤ ν * ((1 - ε) * D / u)) : Low k F (fun X => (X * V).raw k μ / μ / V.rank + X.rank * h.tilt X (L * u) / u + 4 * ε * X.rank) ν 1 := by
  have g : IsSuperadditive k F fun X => X.raw k μ / μ := by simpa using (IsSuperadditive.raw 1 μ0.le).div μ0.le
  have p := μ0.trans_le le
  refine g.step r f v e u0 D0 ν0 le_rfl fun z z0 => ?_
  obtain a | a := le_total 0 (1 - z)
  · exact Low.mono (α := 1) (fun X _ => (one_mul _).le) μ0 (le.trans (le_mul_of_one_le_right p.le (Real.one_le_exp a))) a (by linarith)
  have p := (mul_pos p (Real.exp_pos (1 - z))).le
  exact fun X x => (mul_nonpos_of_nonpos_of_nonneg a (div_nonneg (Sys.unnormalised_nonneg p) p)).trans (g.1 x)

theorem step (g : IsSuperadditive k F G) (r : k.Rich) (f : Yomdin.Fine 1 ε η L) (v : V.Over k F) (e : h.Even V (R * u) (η * (u / ε)) η) (u0 : 0 < u)
    (R0 : 0 < R) (ν0 : 0 < ν) (q0 : 0 < q) (β0 : 0 ≤ β) (le : q ≤ (1 - ε) * ε ^ 2 * R) (large : L * (u / ε) ≤ Λ) (lo : Low k F G ν β)
    (hi : Low k F G (ν * q) (β + 1)) : Low k F (fun X => G (X * V) / V.rank + X.rank * (ε / u * h.tilt X Λ + 5 * ε)) ν (β + 1) := fun X x => by
  have ε0 := f.ε0; have L0 := f.L0; have v0 := v.pos; have r0 := X.rank_nonneg
  have a := two_layers g h.le ν0 (mul_pos ν0 q0) ε0 β0 lo hi (x.mul (in_of_over v))
  have b := yomdin (μ := ν * q / ε) r f v e (by positivity) (by positivity) ν0 (by positivity) (by field_simp; linarith) x
  have c := (le_div_iff₀ v0).2 (Sys.unnormalizedHull_le_mul r x.1 v.1 ν0.le)
  simp only [Sys.rank_mul, div_div_eq_mul_div] at a b
  linear_combination a / V.rank + b + β / ν * c + X.rank * ε / u * h.tilt_mono X (by positivity) large + ε * X.rank * mul_inv_cancel₀ v0.ne'

theorem blocks (S : Presurface Ω) {n : ℕ} (B : ℕ) (f : Yomdin.Fine 1 ε η L) (n0 : 0 < n) (D0 : 0 < D) (T0 : 0 < T) (R2 : 2 ≤ R) (q1 : 1 ≤ q)
    (le : q ≤ (1 - ε) * ε ^ 2 * R) (e : ∀ u > 0, (S.height 1).Even (S.sys (.of D (R * u / n)) ^ n) (R * u) (η * (u / ε)) η) (l : ℕ) (u0 : 0 < u) :
    ∃ N : Multiset Member, N.card = n * l ∧ (∀ m ∈ N, m.g = 1 ∧ m.scale 0 = D ∧ m.scale 1 ∈ Set.Icc (u / n) (u * R ^ l)) ∧
      ∀ᶠ Λ in atTop, ∀ b ≤ B, ∀ ν > 0, T * q ^ b ≤ ν * q ^ (l + 1) →
        Low S.const ⊤ (fun X => B / T * ((X * S.prod N).raw S.const T / (S.prod N).rank) + 2 * ε / u * (X.rank * (S.height 1).tilt X Λ) +
          9 * ε * l * X.rank) ν b := by
  have ε0 := f.ε0
  have g (N) (l : ℕ) {u Λ : ℝ} (u0 : 0 < u) (Λ0 : 0 ≤ Λ) :=
    ((((IsSuperadditive.raw (S.prod N) T0.le).div (S.prod N).rank_nonneg).mul (c := B / T) (by positivity)).add
      ((IsSuperadditive.tilt (S.height 1) Λ0).mul (c := 2 * ε / u) (by positivity))).add (IsSuperadditive.rank.mul (c := 9 * ε * l) (by positivity))
  induction l generalizing u with
  | zero =>
    refine ⟨0, rfl, by simp, (eventually_ge_atTop 0).mono fun Λ Λ0 b lb ν ν0 t X x => ?_⟩
    obtain _ | b := b
    · simpa using (g 0 0 u0 Λ0).1 x
    replace t : T ≤ ν := le_of_mul_le_mul_right (le_trans (by gcongr; simp) t) (show 0 < q ^ (0 + 1) by positivity)
    have := X.rank_nonneg; have := (S.height 1).tilt_nonneg X Λ0; have := X.unnormalised_nonneg (k := S.const) ν0.le
    have p : 0 ≤ 2 * ε / u * (X.rank * (S.height 1).tilt X Λ) := by positivity
    simp only [S.prod_zero, mul_one, Sys.rank_one, Nat.cast_zero]
    linear_combination X.raw S.const ν / ν * (Nat.cast_le (α := ℝ)).2 lb + (B : ℝ) * raw_div_anti (X := X) (k := S.const) T0 t + p
  | succ l ih =>
    have u1 : 0 < R * u := by positivity
    have u2 : 0 < R * u / n := by positivity
    have up : u / n ≤ R * u / n := by gcongr; nlinarith
    obtain ⟨N, card, mem, H⟩ := ih u1
    refine ⟨.replicate n (.of D (R * u / n)) + N, by simp [card]; ring, fun m i => ?_, ?_⟩
    · rw [show u * R ^ (l + 1) = R * u * R ^ l by ring]
      obtain i | i := Multiset.mem_add.1 i
      · rw [Multiset.eq_of_mem_replicate i, Member.of_one u2]
        exact ⟨rfl, Member.of_zero D0, up, (div_le_self u1.le (Nat.one_le_cast.2 n0)).trans (le_mul_of_one_le_right u1.le (one_le_pow₀ (by linarith)))⟩
      exact (mem m i).imp_right (.imp_right (.imp_left up.trans))
    filter_upwards [H, eventually_ge_atTop 0, eventually_ge_atTop (L * (u / ε))] with Λ H Λ0 large b lb ν ν0 t X x
    obtain _ | b := b
    · exact le_trans (by simp) ((g _ _ u0 Λ0).1 x)
    have v := (S.over_sys (.of D (R * u / n))).pow n
    have d : (S.height 1).tilt (S.sys (.of D (R * u / n)) ^ n) Λ ≤ R * u := by
      simpa [u2, mul_div_cancel₀, n0.ne'] using S.tilt_prod (.replicate n (.of D (R * u / n))) 1 Λ0
    have hi := H (b + 1) lb (ν * q) (by positivity) (by linear_combination t)
    have lo := H b (by omega) ν ν0 (le_of_mul_le_mul_right (by linear_combination t) (zero_lt_one.trans_le q1))
    rw [Nat.cast_succ] at hi ⊢
    have st := step (g N l u1 Λ0) S.rich f v (e u u0) u0 (by positivity) ν0 (by positivity) b.cast_nonneg le large lo hi x
    simp only [S.prod_add, S.prod_replicate, Nat.cast_succ]
    generalize S.sys (.of D (R * u / n)) ^ n = V at v d st ⊢
    refine st.trans ?_
    have v0 := v.pos
    have c : X.rank * (S.height 1).tilt (X * V) Λ ≤ X.rank * (R / 2 * (S.height 1).tilt X Λ + 2 * (R * u)) := by
      obtain z | p := X.rank_nonneg.eq_or_lt
      · simp [← z]
      gcongr; nlinarith [(S.height 1).tilt_mul_le_two ⟨x.1, x.2, p⟩ v Λ0, (S.height 1).tilt_nonneg X Λ0]
    simp only [Sys.rank_mul, mul_assoc X, mul_right_comm X.rank V.rank]
    grw [c]
    have := (S.over_prod N).pos
    apply le_of_eq; field_simp; ring

theorem markov (S : Presurface Ω) (M : ℕ) : ∃ r ≥ (2 : ℝ), ∃ n > 0, ∀ (B : ℕ) (s) (D ν T : ℝ), 0 < D → Member.degree s 1 ≤ D → 0 < ν → 0 < T →
    T ≤ ν * (r ^ M) ^ (M * B) → ∃ N : Multiset Member, N.card = n * ((M + 1) * B) ∧
      (∀ m ∈ N, m.g = 1 ∧ m.scale 0 = D ∧ m.scale 1 ∈ Set.Icc (D / n) (D * (r ^ (M + 1)) ^ ((M + 1) * B))) ∧
      (S.prod s).hull S.const ν / ν ≤ (S.prod (s + N)).hull S.const T / T + 1 / 10 := by
  obtain ⟨ε, ε0, small⟩ : ∃ ε : ℝ, 0 < ε ∧ 90 * (M + 1) * ε = 1 := ⟨_, by positivity, mul_inv_cancel₀ (by positivity)⟩
  have ε1 : ε ≤ 1 / 90 := by nlinarith [M.cast_nonneg (α := ℝ)]
  have f : Yomdin.Fine 1 ε (ε ^ 3 / 3) (1 / ε + ε) := ⟨zero_le_one, ε0, by linarith, by positivity, by field_simp; nlinarith, le_rfl⟩
  generalize ε ^ 3 / 3 = η at f
  have η0 := f.η0
  obtain ⟨r, r2, er⟩ : ∃ r : ℝ, 2 ≤ r ∧ 1 ≤ (1 - ε) * ε ^ 2 * r :=
    ((eventually_ge_atTop 2).and ((tendsto_id.const_mul_atTop (mul_pos f.ε1 (pow_pos ε0 2))).eventually_ge_atTop 1)).exists
  have r1 : 1 ≤ r := by linarith
  have R2 : 2 ≤ r ^ (M + 1) := r2.trans (le_self_pow₀ r1 M.succ_ne_zero)
  obtain ⟨n, e, n0⟩ := ((S.even_member (ε := η / r ^ (M + 1)) (by positivity)).and (eventually_gt_atTop 0)).exists
  refine ⟨r, r2, n, n0, fun B s D ν T D0 d ν0 T0 t => ?_⟩
  obtain ⟨N, card, mem, H⟩ := blocks (q := r ^ M) S (B + 1) f n0 D0 T0 R2 (one_le_pow₀ r1) (by linear_combination r ^ M * er) (fun u u0 => by
    have e := e 1 (.of D (r ^ (M + 1) * u / n))
    rw [Member.of_one (by positivity), mul_div_cancel₀ _ (by positivity)] at e
    exact e.mono (by field_simp; linarith) (div_le_self η0.le (by linarith))) ((M + 1) * B) D0
  obtain ⟨Λ, H, Λ0⟩ := (H.and (eventually_ge_atTop 0)).exists
  have x := S.over_prod s
  have x0 := x.pos
  replace H := H _ le_rfl ν ν0 (by linear_combination (r ^ M) ^ (B + 1) * t) (in_of_over x)
  beta_reduce at H
  rw [← Sys.rank_mul_hull x.1 ν0.le, ← Sys.rank_mul_hull_mul x.1 (S.over_prod N) T0.le, ← S.prod_add] at H
  push_cast at H
  refine ⟨N, card, mem, le_of_mul_le_mul_left ?_ (show 0 < (S.prod s).rank * (B + 1) by positivity)⟩
  linear_combination H + (S.prod s).rank * (2 * ε / D * (S.tilt_prod s 1 Λ0).trans d + 2 * ε * mul_inv_cancel₀ D0.ne' + B / 10 * small + 9 * ε1 + 7 * ε0.le)

end Tower

theorem hasTower (S : GenericSurface Ω) : HasTower S := fun j => by
  obtain ⟨r, r2, n, n0, H⟩ := Tower.markov S.toPresurface (4 * j + 3)
  generalize eM : 4 * j + 3 = M at H
  have r1 : 1 < r := by linarith
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (n : ℝ), eventually_ge_atTop ((n : ℝ) ^ 2), eventually_ge_atTop ((r ^ (M + 1) ^ 2) ^ 2)]
    with K K1 nK nK' rK s D t ν D0 d ⟨t1, tK⟩ ν0
  obtain ⟨B, lo, hi⟩ := exists_nat_pow_near t1 (one_lt_pow₀ r1 (n := (M + 1) ^ 2) (by positivity))
  have small : (r ^ (2 * (M + 1) * B)) ^ 2 ≤ K := le_of_pow_le_pow_left₀ j.succ_ne_zero (by positivity) <|
    le_trans (le_of_eq (by subst eM; simp only [← pow_mul, Nat.succ_eq_add_one]; congr 1; ring)) (lo.trans (tK.trans (pow_le_pow_right₀ K1 j.le_succ)))
  obtain ⟨N, card, mem, h⟩ := H B s D ν (ν * t / K) D0 d ν0 (by positivity) (by
    rw [mul_div_assoc]; gcongr
    have : r ^ (M + 1) ^ 2 * r ^ (2 * (M + 1) * B) ≤ K := by linarith [two_mul_le_add_sq (r ^ (M + 1) ^ 2) (r ^ (2 * (M + 1) * B))]
    grw [div_le_iff₀ (by positivity), ← this, hi.le]
    simp only [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ r1.le (by nlinarith))
  refine ⟨N, ?_, fun m i => (mem m i).imp_right (.imp_right fun a => ⟨le_trans (by gcongr) a.1, a.2.trans ?_⟩), h⟩
  · have : (((M + 1) * B : ℕ) : ℝ) ≤ r ^ (2 * (M + 1) * B) := by
      grw [← r2.le]; exact_mod_cast le_trans (by nlinarith) Nat.lt_two_pow_self.le
    grw [card, Nat.cast_mul, this]
    linarith [two_mul_le_add_sq (n : ℝ) (r ^ (2 * (M + 1) * B))]
  · gcongr; linear_combination lo

end RankTwoForms.Mass
