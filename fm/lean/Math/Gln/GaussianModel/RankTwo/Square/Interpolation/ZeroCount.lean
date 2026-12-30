import Gln.GaussianModel.RankTwo.Square.Interpolation.Congruences
import Gln.GaussianModel.RankTwo.Square.Kernels.ZerosAndPoles

namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs GaussianFoundations.Crossings Lin.Sub Filter Topology MeasureTheory Set Real Interpolation

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} {Q : Square Θ} {P : SubField L}
  {A : Posn → L.Sub ι} {φ ψ : Posn → ℝ} {η ε w τ : ℝ} {U B B' : L.Sub ι}

namespace Interpolation

theorem sup_K_inf_T (F : Q.Factor) (o : On F.sitesᶜ B) (φ w) :
    (B ⊔ (F.K φ).pow ι) ⊓ (F.T w).pow ι = (B ⊔ (F.K φ ⊓ F.T w).pow ι) ⊓ (F.T w).pow ι := by
  have k := F.indep_K o φ; have t := F.indep_T o w
  have r := rk_sup_add_inf (B ⊔ (F.K φ).pow ι) (B ⊔ (F.T w).pow ι)
  rw [← sup_sup_distrib_left, ← Lin.Sub.pow_sup, rk_sup_pow k, rk_sup_pow t, rk_sup_pow (k.sup_right t)] at r
  rw [eq_of_le_of_rk_le (a := B ⊔ (F.K φ ⊓ F.T w).pow ι) (b := (B ⊔ (F.K φ).pow ι) ⊓ (B ⊔ (F.T w).pow ι)) (by rw [Lin.Sub.pow_inf]; exact sup_inf_le)
    (by rw [rk_sup_pow (k.inf_right t)]; linear_combination r - (Nat.card ι - rk B : ℝ) * rk_sup_add_inf (F.K φ) (F.T w))]
  simp [inf_assoc]

theorem excess_sup_kernel_inf_pow (F : Q.Factor) (o : On F.sitesᶜ B) (l : U ≤ (F.T w).pow ι) (φ) :
    exc U (B ⊔ (F.K φ ⊓ F.T w).pow ι) = exc U (B ⊔ (F.K φ).pow ι) := by
  have := congrArg (· ⊓ U) (sup_K_inf_T F o φ w)
  simp only [inf_assoc, inf_eq_right.2 l] at this; simp only [excess_eq_rank_sub_rank_inf₂, inf_comm U, this]

private theorem light {δ ℓ h : ℝ} (d : δ ∈ Ioc 0 1) (l : ℓ ∈ Ioc 0 δ) (p : 0 < w) (k : h ≤ δ * ℓ * w) : ℓ * h ≤ w := by
  obtain ⟨a, b⟩ := d; obtain ⟨c, d⟩ := l; have := d.trans b
  calc _ ≤ ℓ * (δ * ℓ * w) := by gcongr
    _ ≤ 1 * (1 * 1 * w) := by gcongr
    _ = w := by simp

variable (Q) in
theorem poles_le (e : 0 < η) : ∃ δ ∈ Ioc 0 1, ∀ (ι : Type) [Finite ι] (F : Q.Factor) (w : ℝ) (t : Posn) (ℓ h : ℝ) (U B : L.Sub ι), w ∈ Ioc 0 F.width → ℓ ∈ Ioc 0 δ →
    h ∈ Ioc 0 (δ * ℓ * w) → Bdl U → U ≤ (F.T w).pow ι → Bdl B → On F.sitesᶜ B →
    F.width * (ht (B ⊔ (F.K (strip t ℓ h) ⊓ F.T w).pow ι) - ht (U ⊔ (B ⊔ (F.K (strip t ℓ h) ⊓ F.T w).pow ι))) ≤
      ℓ * h * (ht B + w * exp t.1 * (F.jets (strip t ℓ h) U B + η * Nat.card ι)) := by
  obtain ⟨δ', p', slopes⟩ := Q.exists_slopesGe (half_pos e)
  obtain ⟨C, c, energy⟩ := Q.exists_E_strip
  obtain ⟨δ, p, δ₁, δ₂, δ₃⟩ := ((eventually_lt_nhds one_pos).and ((eventually_le_nhds p').and
    ((show Continuous fun δ => exp (sideOf δ) + C * δ by fun_prop).continuousAt (x := 0).eventually_lt_const (u := 1 + η / 2) (by simpa)))).exists_gt
  refine ⟨δ, ⟨p, δ₁.le⟩, fun ι _ F w t ℓ h U B ⟨w₀, w₁⟩ ⟨ℓ₀, ℓ₁⟩ ⟨h₀, h₁⟩ u le b o => ?_⟩
  have f : Q.Tame (strip t ℓ h) := Q.tame_strip h₀.le
  have E := energy t ℓ h ℓ₀.le (by linarith) h₀.le
  have v := F.width_pos; have k := F.bundle_kernel_inf_truncation f w; have T := F.bundle_T w
  have m : mass (strip t ℓ h) = ℓ * h := mass_strip ℓ₀.le
  have room : mass (strip t ℓ h) ≤ w := m ▸ light ⟨p, δ₁.le⟩ ⟨ℓ₀, ℓ₁⟩ w₀ h₁
  have i := (F.indep_K o (strip t ℓ h)).inf_right (F.indep_T o w)
  have high : F.width * ht (F.K (strip t ℓ h) ⊓ F.T w) ≤ (1 + η / 2) * (w * ℓ * h * exp t.1) := by
    grw [F.ht_K_T_le f w₁, comass_strip_le ℓ₀.le h₀.le, E, ← δ₃, max_le (sub_le_self _ f.profile.mass_nonneg) w₀.le]
    calc _ ≤ w * (exp (t.1 + sideOf δ) * (ℓ * h)) + C * exp t.1 * (h * (δ * ℓ * w)) := by rw [sq]; gcongr
      _ = _ := by rw [exp_add]; ring
  have jets := F.mass_mul_jets (φ := strip t ℓ h) (by rw [m]; positivity) U B
  have rK := F.rk_K_T f.profile room w₁; have rT := F.rk_T w₀.le w₁
  rw [← excess_sup_kernel_inf_pow F o le, exc, rk_sup_pow i] at jets; rw [m] at rK jets
  have z : Bdl (U ⊔ (B ⊔ (F.K (strip t ℓ h) ⊓ F.T w).pow ι)) := Bdl.sup u (Bdl.sup b (Bdl.pow k))
  have sub : (F.K (strip t ℓ h) ⊓ F.T w).pow ι ≤ (F.T w).pow ι := Lin.Sub.pow_mono inf_le_right
  have low := le_ht_of_pow (K' := F.K (strip t ℓ h) ⊓ F.T w) (K := F.T w) (c := -((1 - η / 2) * w * exp t.1)) (d := (1 - η / 2) * w * exp t.1 * rk (F.T w))
    (fun X x l l' => by
      have := slopes F w t ℓ h w₀ w₁ ℓ₀ (ℓ₁.trans δ₂) h₀ (h₁.trans (by gcongr; nlinarith only [p, δ₁, δ₂, ℓ₁])) X x l l'
      simp at this; linarith) ι _ (Bdl.inf z (Bdl.pow T)) (le_inf (by order) sub) inf_le_right
  have r := rk_sup_add_inf (U ⊔ (B ⊔ (F.K (strip t ℓ h) ⊓ F.T w).pow ι)) ((F.T w).pow ι)
  have s := ht_sup_add_inf z (Bdl.pow T)
  rw [show U ⊔ (B ⊔ (F.K (strip t ℓ h) ⊓ F.T w).pow ι) ⊔ (F.T w).pow ι = B ⊔ (F.T w).pow ι by clear * - le sub; order] at r s
  rw [rk_sup_pow (F.indep_T o w), rk_pow] at r; rw [ht_sup_pow b T (F.indep_T o w), ht_pow T, F.ht_T] at s
  have n := sub_nonneg.2 (rk_le_card B)
  have := F.jets_nonneg f.profile U B; have := rk_nonneg B
  rw [ht_sup_pow b k i]
  linear_combination F.width * (s + low) + (Nat.card ι - rk B : ℝ) * high + ht B * (rT - rK) +
    (1 - η / 2) * w * exp t.1 * (F.width * r - jets - (Nat.card ι - rk B : ℝ) * (rT - rK)) +
    (by positivity : 0 ≤ ℓ * h * w * exp t.1 * η * (rk B + F.jets (strip t ℓ h) U B / 2))

variable [Q.Crossings]

theorem zeros (F : Q.Factor) {x : PrimePlace L} (p : Profile ψ) (q : Profile φ) (m : mass φ ≤ w) (l : w ≤ F.width) (le : U ≤ (F.T w).pow ι)
    (o : On F.sitesᶜ B) (o' : On F.sitesᶜ B') (n : 0 ≤ τ) (t : Thicker x.1.frob τ ψ φ) (u : 0 < Q.unit x) :
    excessUpToDepth U (B' ⊔ (F.K φ ⊓ F.T w).pow ι) x.2 (τ * Q.unit x) ≤
      τ * Q.unit x * exc U (B ⊔ (F.K ψ).pow ι) + mass φ / F.width * excessUpToDepth B B' x.2 (τ * Q.unit x) := by
  have a := mul_nonneg n u.le
  have van := Crossings.vanishes F (τ := τ) 1 u .zero p q l (by simpa)
  simp only [zero_add] at van
  have e : exc U ((F.K ψ ⊓ F.T w).pow ι ⊔ B ⊓ (F.T w).pow ι) = exc U (B ⊔ (F.K ψ).pow ι) := by
    have := RankLattice.isModular (α := L.Sub ι)
    rw [← sup_inf_assoc_of_le _ (Lin.Sub.pow_mono inf_le_right), sup_comm, ← sup_K_inf_T F o, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_right_comm, inf_eq_left.2 le]
  have c : τ * Q.unit x * exc ((F.K ψ ⊓ F.T w).pow ι) (B ⊓ (F.T w).pow ι) - excessUpToDepth ((F.K ψ ⊓ F.T w).pow ι) (B ⊓ (F.T w).pow ι) x.2 (τ * Q.unit x) ≤ 0 := by
    grw [← excTo_mono le_rfl inf_le_left, (clean_pow o ((On _).inf (F.on_K ψ) (F.on_T w)) _).symm.excessUpToDepth_eq_of_clean a, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_right_comm,
      ← Lin.Sub.pow_inf, inf_right_idem, sub_self]
  have k : excessUpToDepth (B ⊓ (F.T w).pow ι) (B' ⊔ (F.K φ ⊓ F.T w).pow ι) x.2 (τ * Q.unit x) ≤ mass φ / F.width * excessUpToDepth B B' x.2 (τ * Q.unit x) := by
    rw [show mass φ / F.width = rk (F.T w) - rk (F.K φ ⊓ F.T w) from
      div_eq_of_eq_mul (by simp) (by linarith [F.rk_K_T q m l, F.rk_T (q.mass_nonneg.trans m) l]),
      ← Far.excTo_layer _ o o' (by simp) ((On _).inf (by simp) (by simp)) inf_le_right]
    exact excTo_mono le_sup_right (by order)
  grw [excTo_triangle _ ((F.K ψ ⊓ F.T w).pow ι ⊔ B ⊓ (F.T w).pow ι), excTo_le_mul_excess U _ _ a, e, excTo_sup_le _ _ _ _ a, c, k,
    excTo_mono le_rfl le_sup_right, Far.excTo_pow, van]; simp

variable (Q) in
theorem count (e : 0 < η) : ∃ δ > 0, ∀ (ι : Type) [Finite ι] (F : Q.Factor) (w : ℝ) (t : Posn) (ℓ h : ℝ) (U B' : L.Sub ι), w ∈ Ioc 0 F.width → ℓ ∈ Ioc 0 δ →
    h ∈ Ioc 0 (δ * ℓ * w) → Bdl U → U ≤ (F.T w).pow ι → Bdl B' → On F.sitesᶜ B' →
    ∀ {α : Type} (s : Finset α) (p : α → RayPrime) (τ : α → ℝ) (ψ : α → Posn → ℝ) (B : α → L.Sub ι) (ρ : ℝ), InjOn p s →
      (∀ a ∈ s, 0 ≤ τ a ∧ Profile (ψ a) ∧ On F.sitesᶜ (B a) ∧ Thicker (p a).frob (τ a) (ψ a) (strip t ℓ h) ∧
        exc U (B a ⊔ (F.K (ψ a)).pow ι) ≤ ℓ * h / F.width * ρ) →
      (F.jets (strip t ℓ h) U B' - ρ) * ∑ a ∈ s, τ a * (∫ v, Q.unit (p a, v)) ≤ ∑ a ∈ s, (∫ v, excessUpToDepth (B a) B' v (τ a * Q.unit (p a, v))) +
        ht B' + w * exp t.1 * (F.jets (strip t ℓ h) U B' + η * Nat.card ι) + F.width * ht U / (ℓ * h) := by
  obtain ⟨δ, ⟨δ₀, δ₁⟩, poles⟩ := poles_le Q e
  refine ⟨δ, δ₀, fun ι _ F w t ℓ h U B' hw hℓ hh u le b o α s p τ ψ B ρ inj marks => ?_⟩
  specialize poles ι F w t ℓ h U B' hw hℓ hh u le b o
  obtain ⟨w₀, w₁⟩ := hw; obtain ⟨ℓ₀, ℓ₁⟩ := hℓ; obtain ⟨h₀, h₁⟩ := hh
  have v := F.width_pos
  have m : mass (strip t ℓ h) = ℓ * h := mass_strip ℓ₀.le
  set Y := B' ⊔ (F.K (strip t ℓ h) ⊓ F.T w).pow ι
  have y : Bdl Y := Bdl.sup b (Bdl.pow (F.bundle_kernel_inf_truncation (Q.tame_strip h₀.le) w))
  have c : 0 < ℓ * h / F.width := by positivity
  have jets : exc U Y = ℓ * h / F.width * F.jets (strip t ℓ h) U B' := by rw [excess_sup_kernel_inf_pow F o le, Factor.jets, m]; field_simp
  have i a : Integrable fun v => τ a * Q.unit (p a, v) := (Crossings.integrable_unit _).const_mul _
  have := sum_integral_le Q (f := fun a v => (F.jets (strip t ℓ h) U B' - ρ) * (τ a * Q.unit (p a, v)) - excessUpToDepth (B a) B' v (τ a * Q.unit (p a, v))) inj
    (fun a => ((i a).const_mul _).sub (integrable_excessUpToDepth _ _ (i a))) (fun v => div_nonneg (colength_nonneg U Y v) c.le)
    ((integrable_colength ..).div_const _) (by simp +contextual) fun a k => (ae_le_excTo u y).mono fun x loss pos => by
      obtain ⟨n, q, o', thick, near⟩ := marks a k
      have z := zeros F (x := (p a, x)) q (profile_strip h₀.le) (m ▸ light ⟨δ₀, δ₁⟩ ⟨ℓ₀, ℓ₁⟩ w₀ h₁) w₁ le o' o n thick pos
      grw [m, near] at z
      rw [le_div_iff₀ c]; linarith [jets ▸ loss _ (mul_nonneg n pos.le)]
  simp only [integral_sub ((i _).const_mul _) (integrable_excessUpToDepth _ _ (i _))] at this
  simp only [integral_const_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, integral_div] at this
  generalize ∑ a ∈ s, τ a * ∫ v, Q.unit (p a, v) = D at this ⊢
  grw [integral_colength_le u y, ← ht_nonneg (Bdl.inf u y), sub_zero, add_sub_assoc, div_div_eq_mul_div, add_mul, mul_comm (_ - _) F.width, poles, add_div,
    mul_div_cancel_left₀ _ (by positivity)] at this
  linear_combination this

end Interpolation

theorem IsFn.count [Q.Crossings] (f : Q.IsFn P A) (e : 0 < ε) : ∃ δ > 0, ∀ ℓ ∈ Ioc 0 δ, ∀ h ∈ Ioc 0 δ, ∀ n : ℕ, ∀ᶠ s in cocompact Posn,
    ∀ (F : Q.Factor) (B : ℕ → L.Sub ι), (∀ j < n, On F.sitesᶜ (B j) ∧ exc (B j) (A (s + rowAt ℓ j)) ≤ ε) → ∀ w ∈ Ioc 0 F.width,
    ∀ᶠ ℓ' in 𝓝[>] 0, ∀ᶠ h' in 𝓝[>] 0, ∀ᶠ t in Posn.atTop, ∀ B', Bdl B' → On F.sitesᶜ B' →
      (n * ℓ * h - w) * F.jets (strip t ℓ' h') (F.marked (.range n) (fun j => strip (s + rowAt ℓ j) ℓ h) B w) B' ≤
        n * ℓ * h * (exc (A t) B' + 3 * ε) + ht B' / exp t.1 := by
  obtain ⟨δ', d', con⟩ := f.exists_congruent e
  obtain ⟨δ, d, d₁, d₂⟩ := (((continuous_sideOf.tendsto' 0 0 sideOf_zero).eventually_le_const d').and
    ((show Continuous fun δ => δ * exp (sideOf δ) by fun_prop).continuousAt (x := 0) |>.eventually_lt_const (u := δ') (by simpa))).exists_gt
  refine ⟨δ, d, fun ℓ ⟨ℓ₀, ℓ₁⟩ h ⟨h₀, h₁⟩ n => ?_⟩
  filter_upwards [eventually_all.2 fun j : Fin n => (Posn.tendsto_add_cocompact (rowAt ℓ j)).eventually con] with s con F B marks w hw
  choose loss nonneg int con using con
  set U := F.marked (.range n) (fun j => strip (s + rowAt ℓ j) ℓ h) B w
  have v := F.width_pos; have w₀ := hw.1
  obtain few | many := le_or_gt (n * ℓ * h) w
  · refine .of_forall fun _ => eventually_mem_nhdsWithin.mono fun h' (p : 0 < h') => .of_forall fun t B' b _ => ?_
    have := ht_nonneg b; have := exc_nonneg (A t) B'
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (F.jets_nonneg (profile_strip p.le) ..)).trans (by positivity)
  obtain ⟨κ, k, small⟩ := ((show Continuous fun κ : ℝ => κ * (Nat.card ι * (w + 2) + 2 * ε + 2 * (n * ℓ * h) + κ + 1) by fun_prop).continuousAt (x := 0)
    |>.eventually_lt_const (u := n * ℓ * h * ε) (by simpa using mul_pos (w₀.trans many) e)).exists_gt
  obtain ⟨γ, g, count⟩ := Interpolation.count Q k
  have full : ∀ᶠ x : ℝ × ℝ in 𝓝 (0, 0), |n * ((h - x.2) * roomOf ℓ x.1) - n * ℓ * h| < κ :=
    (show Continuous fun x : ℝ × ℝ => |n * ((h - x.2) * roomOf ℓ x.1) - n * ℓ * h| by fun_prop).continuousAt.eventually_lt_const (by simpa [roomOf_zero ℓ₀.le, mul_comm h, mul_assoc])
  filter_upwards [Ioc_mem_nhdsGT g, Ioc_mem_nhdsGT ℓ₀, full.curry_nhds.filter_mono nhdsWithin_le_nhds] with ℓ' hℓ ⟨ℓ₂, ℓ₃⟩ full
  filter_upwards [Ioc_mem_nhdsGT (show 0 < γ * ℓ' * w by positivity), Ioc_mem_nhdsGT h₀, full.filter_mono nhdsWithin_le_nhds] with h' hh ⟨h₂, h₃⟩ full
  obtain ⟨V, b, le, near⟩ : ∃ V, Bdl V ∧ V ≤ (F.T w).pow ι ∧ dist U V ≤ ℓ' * h' / F.width * κ := by
    obtain ⟨V, b, near⟩ := Degrees.dense.exists_dist_lt U (show 0 < ℓ' * h' / F.width * κ by positivity)
    refine ⟨_, Bdl.inf b (Bdl.pow (F.bundle_T w)), inf_le_right, ?_⟩
    exact le_trans (by simpa [show U ≤ (F.T w).pow ι from inf_le_left] using dist_inf_inf U ((F.T w).pow ι) V ((F.T w).pow ι)) near.le
  let S t (j : Fin n) := crossingPrimes (s + rowAt ℓ j) ℓ ℓ' t
  have depth := tendsto_finsetSum .univ fun (j : Fin n) _ => (tendsto_crossingPrimes (s + rowAt ℓ j) ℓ₃).const_mul (h - h')
  filter_upwards [(depth.sub_const (n * ℓ * h)).abs.eventually_lt_const (u := κ) (by simpa using full), (eventually_all.2 con).filter_mono Posn.atTop_le_cocompact,
    ((tendsto_exp_atTop.const_mul_atTop k).comp Posn.tendsto_fst_atTop).eventually_ge_atTop (∑ j, (∫ v, loss j v) + F.width * ht V / (ℓ' * h')),
    eventually_all.2 fun j : Fin n => eventually_crossingPrimes (Crossings.integral_unit (Q := Q)) (s + rowAt ℓ j) ℓ ℓ'] with t depth con (big : _ ≤ κ * exp t.1) large B' b' o'
  let τ (p : RayPrime) := (h - h') * exp (t.1 - log p)
  have τ₀ p : 0 ≤ τ p := mul_nonneg (sub_nonneg.2 h₃) (exp_pos _).le
  have i p : Integrable fun v => τ p * Q.unit (p, v) := (Crossings.integrable_unit _).const_mul _
  have x := exc_nonneg (A t) B'
  have mean (j : Fin n) : ∑ p ∈ S t j, ∫ v, excessUpToDepth (B j) B' v (τ p * Q.unit (p, v)) ≤ (exc (A t) B' + 2 * ε) * ∑ p ∈ S t j, τ p * (∫ v, Q.unit (p, v)) + ∫ v, loss j v := by
    have := sum_integral_le Q (s := S t j) (f := fun p v => excessUpToDepth (B j) B' v (τ p * Q.unit (p, v)) - (exc (A t) B' + 2 * ε) * (τ p * Q.unit (p, v)))
      (injOn_id _) (fun p => (integrable_excessUpToDepth _ _ (i p)).sub ((i p).const_mul _)) (nonneg j) (int j) (by simp +contextual) fun p m => (con j).mono fun v c u => by
        have hi := (crossingPrimes_lt m).2; have side := sideOf_mono ℓ₁
        have a := mul_nonneg (τ₀ p) (Crossings.unit_nonneg (Q := Q) (p, v))
        have := c p u (by linarith [crossingPrimes_norm m]) (τ p) ⟨τ₀ p, by grw [← d₂, mul_assoc, ← exp_add]; simp only [τ]; gcongr <;> linarith⟩
        grw [excessUpToDepth_le _ _ (A (s + rowAt ℓ j)) (A t) _ a, this, (marks j j.2).2]; linarith
    simp only [integral_sub (integrable_excessUpToDepth _ _ (i _)) ((i _).const_mul _)] at this
    simp only [integral_const_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at this; linarith
  have main := count ι F w t ℓ' h' V B' hw hℓ hh b le b' o' (Finset.univ.sigma (S t)) (·.2) (τ ·.2) (fun a => strip (s + rowAt ℓ a.1) ℓ h) (B ·.1) κ
    (by
      rintro ⟨j, p⟩ m ⟨j', _⟩ m' (rfl : p = _)
      rw [show j = j' from Fin.ext (crossingPrimes_inj (Finset.mem_sigma.1 m).2 (Finset.mem_sigma.1 m').2)])
    fun ⟨j, p⟩ m => by
      refine ⟨τ₀ p, profile_strip h₀.le, (marks j j.2).1, enlargedScale_crossingPrimes (Finset.mem_sigma.1 m).2 h₃, ?_⟩
      grw [← near, dist_comm, ← excess_le_dist₂]; exact excess_mono₃ le_rfl (F.marked_le (φ := fun j : ℕ => strip (s + rowAt ℓ j) ℓ h) (Finset.mem_range.2 j.2))
  simp only [Finset.sum_sigma] at main
  grw [Finset.sum_le_sum fun j _ => mean j, Finset.sum_add_distrib, ← Finset.mul_sum] at main
  obtain ⟨D, ⟨lo, hi⟩, sum⟩ : ∃ D, (-κ < D - n * ℓ * h ∧ D - n * ℓ * h < κ) ∧ ∑ j, ∑ p ∈ S t j, τ p * (∫ v, Q.unit (p, v)) = exp t.1 * D := ⟨_, abs_lt.1 depth, by
    simp only [Finset.mul_sum, τ, exp_sub, exp_log (prime_pos _), S]; congr! 2 with j _ p m; rw [large j p m]; ring⟩
  have first : F.jets (strip t ℓ' h') U B' ≤ κ + F.jets (strip t ℓ' h') V B' := by
    grw [F.jets_triangle (profile_strip h₂.le) U V, F.jets_le_excess (profile_strip h₂.le) U V, mass_strip ℓ₂.le, excess_le_dist₂, near]
    apply le_of_eq; field_simp
  have j₀ := F.jets_nonneg (profile_strip (ξ := t) (ℓ := ℓ') h₂.le) V B'
  have j₁ := F.jets_le_card (profile_strip (ξ := t) (ℓ := ℓ') h₂.le) V B'
  generalize F.jets (strip t ℓ' h') V B' = J at main first j₀ j₁
  have last : (J - κ - exc (A t) B' - 2 * ε) * D - w * (J + κ * Nat.card ι) - κ ≤ ht B' / exp t.1 := by
    rw [le_div_iff₀ (exp_pos _)]; rw [sum] at main; linear_combination main + big
  have := sub_pos.2 many
  linear_combination last + small.le + (n * ℓ * h - w : ℝ) * first + J * lo.le + (κ + exc (A t) B' + 2 * ε) * hi.le + κ * (j₁ + w₀.le +
    excess_le_rk₂ (A t) B' + rk_le_card (A t))

end RankTwoForms.Square
