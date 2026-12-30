import Gln.Reciprocity.FontaineMazur.DeRham.TatePeriod.CongruenceLiftLoss
import Gln.Reciprocity.FontaineMazur.DeRham.TatePeriod.SmallHeightComb
import Gln.Reciprocity.FontaineMazur.Boxes.Ground.TamePoints

noncomputable section

open Finset Filter Real FontaineMazurTheory.Registers FontaineMazurTheory.Registers.Point FontaineMazurTheory.Fibres
open FontaineMazurTheory.Traces (weight)
open scoped NNReal

namespace FontaineMazurTheory.DeRham.Tate

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {ℓ w K T J : ℕ} {A : Finset ℕ} {β x C : ℝ}
  {loss : ∀ k : ℕ, ((ZMod k)ˣ → RealFiltration G.Sub) → ℝ} {ι : Type} [Fintype ι]

variable (G P) in
theorem exists_near_comb : ∃ B ≥ (1 : ℝ), ∀ {V : Type} [AddCommGroup V] [Finite V] {u : Point G V} {w J A β x} {a b : ℝ} {c : ℝ≥0},
    G.points.IsMark u → 0 < a → ‖u‖ ≤ a → c * (weight (teeth J A x) * (B * a)) ≤ b → Near (c • comb P w u J A β x).filt 0 b := by
  obtain ⟨B, pos, h⟩ := Boxes.exists_isBounded_near_point
  refine ⟨B + 1, by linarith, fun {V} _ _ u w J A β x a b c mark ha norm le R hR => ?_⟩
  obtain ⟨z, e⟩ := exists_eq_point_of_isMark mark
  obtain ⟨y, bounded, near⟩ := near_pool P (β + x) (s := teeth J A x) prime_teeth (z := fun p => (times (p ^ w) u).filt)
    (a := (B + 1) * a) (fun p R hR => by
      obtain ⟨y, bounded, near⟩ := h (G := G) z (div_pos ha hR)
      rw [← e] at bounded near
      refine ⟨(Placement.std V 0).perm (scale V (p ^ w)) • y, (G.perm _).isBounded_filt (bounded.mono ?_), ?_⟩
      · grw [norm_filt, pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) norm 2]
        field_simp
        linarith
      · grw [times, filt_relabel_perm, dist_smul, near]
        gcongr
        nlinarith) R hR
  refine ⟨c • y, (RealFiltration.IsBounded.smul bounded c).mono (by rw [mul_left_comm]; gcongr), ?_⟩
  grw [filt_smul, EuclideanCone.dist_smul_smul, comb, filt_pointPool, near, ← mul_div_assoc, le]

section

variable [NeZero K] [NeZero T]

theorem dependsOnVar_comb (c : ℝ≥0) :
    ModP.DependsOnVar (c • comb P w (top ι G K T) J A β x).filt (Placement.std (ι → ZMod (K * T)) 0).get := fun g hg => by
  rw [filt_smul, smul_comm, comb, filt_pointPool, perm_pool]
  refine congrArg _ (pool_congr P _ fun p _ => ?_)
  have (Z : (ι → ZMod (K * T)) → ι → Fin K) : g • (Point.info G Z).filt = (Point.info G Z).filt :=
    (ModP.dependsOnVar_info ((Placement.std _ 0).uniform.isLocal.comp Z)).mono (fun _ _ h => congrArg Z h) g hg
  rw [times, top, relabel_info, this]

theorem dist_slide_comb_le : dist (relabel (slide id) (.sum (comb P w (top ι G K T) J A β x) (comb P w (top ι G K T) J A β x)))
    (.sum (comb P w (top ι G K T) J A β x) (comb P w (top ι G K T) J A β x)) ≤
      weight (teeth J A x) * √(8 * Fintype.card ι * log (2 : ℕ)) := by
  rw [comb, sum_pointPool, relabel_pointPool]
  refine dist_pointPool_le P _ prime_teeth fun p _ => le_trans (le_of_eq ?_) (le_sqrt_of_sq_le (dist_slide_top_sq_le (G := G) K T))
  let e := scale (ι → ZMod (K * T)) (p ^ w)
  have add (a b : ι → ZMod (K * T)) : e a + e b = e (a + b) := by
    unfold e scale
    split_ifs
    exacts [(smul_add (p ^ w) a b).symm, rfl]
  have comm : (e.prodCongr e).trans (slide id) = (slide id).trans (e.prodCongr e) := Equiv.ext fun _ => Prod.ext (add ..) rfl
  have both : Point.sum (times (p ^ w) (top ι G K T)) (times (p ^ w) (top ι G K T)) =
    relabel (e.prodCongr e) (.sum (top ι G K T) (top ι G K T)) := (G.points.relabel_prodCongr ..).symm
  rw [both, relabel_relabel, comm, ← relabel_relabel, dist_relabel]

end

omit [Registers G] in
theorem defect_inv_smul {s : ℝ≥0} (pos : 0 < (s : ℝ)) {δ : Λ} (hδ : 0 ≤ δ) (y y' : RealFiltration G.Sub) :
    defect ((s : ℝ) • δ) (s⁻¹ • y) (s⁻¹ • y') = defect δ y y' / s := by
  simp only [defect, ← pairing_smul_right hδ, smul_inv_smul₀ (NNReal.coe_pos.1 pos).ne', pairing_smul_left hδ, size_smul,
    EuclideanCone.norm_smul, NNReal.coe_inv]
  field_simp

theorem exists_side (hℓ : ℓ.Prime) {t : ℝ} (ht : 0 ≤ t) :
    ∃ K : ℕ, NeZero K ∧ ℓ.Coprime K ∧ (∀ p : ℕ, p.Prime → p ∣ K → p ≤ 3) ∧ t ≤ log K ∧ log K ≤ t + 2 := by
  obtain ⟨q, hq, ne, le⟩ : ∃ q : ℕ, q.Prime ∧ ℓ ≠ q ∧ q ≤ 3 := by
    by_cases h : ℓ = 2
    exacts [⟨3, Nat.prime_three, by omega, le_rfl⟩, ⟨2, Nat.prime_two, h, by omega⟩]
  have pos := Primes.log_prime_pos hq
  refine ⟨q ^ ⌈t / log q⌉₊, ⟨pow_ne_zero _ hq.ne_zero⟩, ((Nat.coprime_primes hℓ hq).2 ne).pow_right _,
    fun p hp d => (Nat.le_of_dvd hq.pos (hp.dvd_of_dvd_pow d)).trans le, ?_⟩
  rw [Nat.cast_pow, log_pow]
  refine ⟨(div_le_iff₀ pos).1 (Nat.le_ceil _), ?_⟩
  grw [(Nat.ceil_lt_add_one (div_nonneg ht pos.le)).le, add_mul, div_mul_cancel₀ _ pos.ne']
  linarith [log_le_sub_one_of_pos (x := q) (mod_cast hq.pos), show (q : ℝ) ≤ 3 from mod_cast le]

theorem eventually_mul_le_exp (a : ℝ) : ∀ᶠ n in atTop, a * n ≤ exp n := by
  filter_upwards [(tendsto_exp_div_pow_atTop 1).eventually_ge_atTop a, eventually_gt_atTop 0] with n h pos
  rwa [pow_one, le_div_iff₀ pos] at h

variable [hℓ : Fact ℓ.Prime] (hC : 21 ≤ C) (h : ∀ᶠ l in atTop, HasCombs P ℓ loss C l) (ι w)

include hC h

theorem exists_setup : ∃ c ≥ (1 : ℝ), ∃ H ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ D, n ≤ D → D ≤ exp n →
    ∃ (K T J : ℕ) (_ : NeZero K) (_ : NeZero T), ℓ.Coprime (K * T) ∧ (∀ p : ℕ, p.Prime → p ∣ K * T → p ≤ 3) ∧
      D ≤ log (K * T : ℕ) ∧ log (K * T : ℕ) ≤ D + c * n ∧ log K ≤ c * n ∧ J ≤ c * D ∧ ∀ β, ∃ A s,
        Setup P ℓ loss ι w C n K T J A s ∧
          ∀ x ≥ start C n, HtLE (comb P w (top ι G K T) J A β x).filt (exp (β + x) * (H * (s : ℝ) ^ 2)) := by
  obtain ⟨H, H₀, cut⟩ := eventually_exists_teeth hC h ι w
  obtain ⟨J₀, cut⟩ := eventually_atTop.1 cut
  obtain ⟨c, c₀, hc⟩ : ∃ c ≥ (0 : ℝ), c = w * ((C + 1) * (C * (4 * C + 4) + 3) + 1) + 4 * (4 * C + 4) :=
    ⟨_, by positivity, rfl⟩
  refine ⟨2 * c + 3, by linarith, H, H₀, ?_⟩
  filter_upwards [eventually_forall_ge_atTop.2 h, eventually_forall_ge_atTop.2 eventually_spread_exp, eventually_ge_atTop 100,
    eventually_ge_atTop (J₀ : ℝ), eventually_ge_atTop (Fintype.card ι * (2 * c + 3)), eventually_mul_le_exp (Fintype.card ι * (2 * c + 3)),
    tendsto_exp_atTop.eventually_ge_atTop (2 * c + 3), tendsto_exp_atTop.eventually_ge_atTop (4 * √(12 * Fintype.card ι))]
    with n combs spread large hJ₀ h₁ h₂ h₃ h₄ D low up
  have cn : 0 ≤ c * n := by positivity
  have Cn : 21 * n ≤ C * n := by gcongr
  obtain ⟨K, _, K₁, K₂, K₃, K₄⟩ := exists_side hℓ.out cn
  obtain ⟨T, _, T₁, T₂, T₃, T₄⟩ := exists_side hℓ.out (t := D) (by linarith)
  have both : log (K * T : ℕ) = log K + log T := by rw [Nat.cast_mul, log_mul (NeZero.ne _) (NeZero.ne _)]
  have primes (p : ℕ) (hp : p.Prime) (d : p ∣ K * T) : p ≤ 3 := (hp.dvd_mul.1 d).elim (K₂ p hp) (T₂ p hp)
  obtain ⟨J, J₁, J₂⟩ : ∃ J : ℕ, 2 * log (K * T : ℕ) ≤ J ∧ J < 2 * log (K * T : ℕ) + 1 :=
    ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (mul_nonneg zero_le_two (log_natCast_nonneg _))⟩
  have JD : J ≤ (2 * c + 3) * D := by linarith [mul_le_mul_of_nonneg_left low c₀]
  have Jn : J ≤ exp (2 * n) := by grw [JD, up, h₃, two_mul, exp_add]
  have nJ : n ≤ J := by linarith
  have logK : log K ≤ (2 * c + 3) * n := by linarith
  have bounds : Bounds (K * T) J :=
    ⟨NeZero.pos _, by linarith, J₁, fun p hp d => (Nat.cast_le.2 (primes p hp d)).trans (by push_cast; linarith)⟩
  refine ⟨K, T, J, ‹_›, ‹_›, K₁.mul_right T₁, primes, by linarith, by linarith, logK, JD, fun β => ?_⟩
  obtain ⟨A, sub, ne, ht⟩ := cut J (mod_cast hJ₀.trans nJ) K T bounds
    (le_trans (le_of_sq_le_sq (by grw [norm_top_sq_le, logK, ← mul_assoc, h₁, sq]) (by linarith)) nJ) β
  refine ⟨A, #A / J, ⟨hC, large, h₄, combs, spread _ (by linarith) _ (by rw [start]; gcongr), bounds, Jn, sub, ne, by simp,
    by grw [logK, ← mul_assoc, h₂], le_trans ?_ K₃⟩, fun x hx => (ht x (le_trans ?_ hx)).mono (by simp)⟩
  · rw [hc, start]
    linarith [mul_le_mul_of_nonneg_left (show 1 ≤ n by linarith) w.cast_nonneg]
  · exact mul_le_mul_of_nonneg_left (by linarith [(log_le_iff_le_exp (by linarith)).2 Jn]) (by linarith)

theorem eventually_hasTate_of_combs : ∀ᶠ C₀ in atTop, HasTate P ℓ loss ι w C₀ := by
  classical
  obtain ⟨c, c₁, H, H₀, setup⟩ := exists_setup w ι hC h
  obtain ⟨B, B₁, tails⟩ := exists_near_comb G P
  obtain ⟨a, a₀, ha⟩ : ∃ a > (0 : ℝ), Fintype.card ι * c ≤ a ^ 2 :=
    ((eventually_gt_atTop 0).and ((tendsto_pow_atTop two_ne_zero).eventually_ge_atTop _)).exists
  have big (b : ℝ) := eventually_forall_ge_atTop.2 (tendsto_exp_atTop.eventually_ge_atTop b)
  filter_upwards [eventually_forall_ge_atTop.2 setup, eventually_ge_atTop c, eventually_ge_atTop (2 * (B * a)),
    eventually_ge_atTop (2 * √(8 * Fintype.card ι * log (2 : ℕ))), eventually_ge_atTop (H * (C * (c + (4 * C + 4)))),
    big (C * (c + (4 * C + 4))), big ℓ, big (Fintype.card ι * log ℓ), big (2 * log ℓ)]
    with C₀ setup h₁ h₂ h₃ h₄ e₁ e₂ e₃ e₄ n D μ₀ hn low up pos
  obtain ⟨K, T, J, _, _, cop, primes, M₁, M₂, logK, JD, choice⟩ := setup n hn D low up
  have n₀ : 0 < n := by linarith
  have D₀ : 0 < D := by linarith
  obtain ⟨Γ, Γ₀, hΓ⟩ : ∃ Γ > (0 : ℝ), C * (J + (4 * C + 4) * n) = Γ := ⟨_, by positivity, rfl⟩
  have ΓD : Γ ≤ C * (c + (4 * C + 4)) * D := by grw [← hΓ, JD, low]; linarith
  obtain ⟨β, hβ⟩ : ∃ β, β = log μ₀ + log Γ - start C n := ⟨_, rfl⟩
  obtain ⟨A, s, S, ht⟩ := choice β
  have s₀ := S.length_pos
  let X (μ : ℝ) := start C n + log μ - log μ₀ - log s
  have at_ {μ : ℝ} (hμ : μ ∈ Set.Icc μ₀ (exp n * μ₀)) :
      0 < μ ∧ start C n ≤ X μ ∧ X μ ≤ start C n + 3 * n ∧ μ / s * Γ = exp (β + X μ) := by
    have p := pos.trans_le hμ.1
    have le := log_le_log p hμ.2
    rw [log_mul (exp_ne_zero _) pos.ne', log_exp] at le
    refine ⟨p, by linarith [log_le_log pos hμ.1, log_nonpos s₀.le S.length_le],
      by linarith [(le_log_iff_exp_le s₀).2 S.le_length], ?_⟩
    rw [show β + X μ = log μ - log s + log Γ by linarith, exp_add, exp_sub, exp_log p, exp_log s₀, exp_log Γ₀]
  have norm : ‖top ι G K T‖ ≤ a * √n :=
    le_of_sq_le_sq (by grw [norm_top_sq_le, logK, mul_pow, sq_sqrt n₀.le, ← ha, mul_assoc]) (by positivity)
  have good (q : ℕ) (hq : q.Prime) (lt : 3 < q) : q.Coprime (K * T) := hq.coprime_iff_not_dvd.2 fun d => lt.not_ge (primes q hq d)
  have twice : exp n ≤ exp (2 * n) := exp_le_exp.2 (by linarith)
  have two : 2 ≤ exp (2 * n) := S.bounds.two_le.trans S.teeth_le
  refine ⟨K * T, inferInstance, fun μ => s⁻¹ • comb P w (top ι G K T) J A β (X μ), cop,
    ⟨M₁, by grw [M₂, h₁], good, fun _ _ => dependsOnVar_comb _, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    intro μ hμ <;> obtain ⟨μ₁, X₁, X₂, depth⟩ := at_ hμ
  · grw [EuclideanCone.norm_smul, norm_comb_le, S.inv_mul_weight_le X₁ (EuclideanCone.norm_nonneg _), norm, ← h₂]
    linarith [mul_le_mul_of_nonneg_right B₁ (show 0 ≤ a * √n by positivity)]
  · exact tails (isMark_top K T) (by positivity) norm ((S.inv_mul_weight_le X₁ (by positivity)).trans (by grw [← h₂]; linarith))
  · refine ((ht _ X₁).smul s⁻¹).mono ?_
    calc _ = H * Γ * μ := by rw [← depth, NNReal.coe_inv]; field_simp
      _ ≤ _ := by grw [ΓD, ← h₄]; linarith
  · grw [← smul_pointSum, relabel_smul, EuclideanCone.dist_smul_smul, dist_slide_comb_le, S.inv_mul_weight_le X₁ (sqrt_nonneg _), h₃]
  · intro q hq lt
    have δ₀ := smul_nonneg (div_pos μ₁ s₀).le (P.nonneg q)
    have le := (le_add_of_nonneg_right (defect_nonneg δ₀ _ _)).trans
      (S.defect_le β X₁ hq (good q hq lt) (div_pos μ₁ s₀).le (by rw [hΓ, depth]))
    have small : exp (-(C * (4 * n))) ≤ (s : ℝ) ^ 2 := (exp_le_exp.2 (by linarith [S.facts])).trans S.le_length_sq
    rw [show X (q * μ) = X μ + log q by simp only [X, log_mul (Nat.cast_ne_zero.2 hq.ne_zero) μ₁.ne']; ring, times,
      relabel_smul, filt_smul, filt_smul, show μ • P q = (s : ℝ) • (μ / s) • P q by rw [smul_smul, mul_div_cancel₀ _ s₀.ne'],
      defect_inv_smul s₀ δ₀, div_le_iff₀ s₀]
    refine le.trans ((mul_le_mul_of_nonneg_left small (size_nonneg δ₀)).trans_eq ?_)
    rw [size_smul, P.size_eq hq]
    field_simp
  · intro V _ _ ξ q card factors small c₁ c₂
    refine S.times_lift β ξ (fun _ => card_nsmul_eq_zero') ⟨Nat.card_pos, two, by linarith [S.mul_exp_le (two_mul n).ge],
      fun p a b => (factors p a b).trans twice⟩ (card.trans twice) X₁ X₂ (c₁.mul_right c₂) ?_
    obtain rfl | q₀ := q.eq_zero_or_pos
    exacts [by simpa using n₀.le, (log_le_iff_le_exp (mod_cast q₀)).2 small]
  · intro e e₀ le
    have main := S.loss_le β (k := ℓ ^ e) (δ := μ / s) (fun i => (Pi.single i 1 : ι → ZMod (ℓ ^ e))) (killed_pi _)
      ⟨NeZero.pos _, two, by grw [Nat.cast_pow, log_pow, mul_left_comm, le, e₄ n hn, two_mul, exp_add],
        fun p hp d => by grw [Nat.le_of_dvd hℓ.out.pos (hp.dvd_of_dvd_pow d), e₂ n hn, twice]⟩
      (by
        rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Nat.cast_pow, Nat.cast_pow, log_pow, log_pow, mul_left_comm]
        grw [le, e₃ n hn, two_mul, exp_add]) (dvd_pow_self _ e₀.ne') X₁ X₂
      (by
        rw [exp_sub, ← depth, div_le_iff₀ (exp_pos _)]
        gcongr
        grw [ΓD, e₁ n hn, up, ← exp_add, exp_le_exp]
        linarith) (by rw [hΓ, depth])
    have basis : seed (fun i => (Pi.single i 1 : ι → ZMod (ℓ ^ e))) = fun (v : ι → ZMod (K * T)) i => ((v i).val : ZMod (ℓ ^ e)) := by
      ext v i
      simp only [seed, Finset.sum_apply, Pi.smul_apply]
      simp [Pi.single_apply]
    rwa [mul_div_cancel₀ _ s₀.ne', basis] at main

end FontaineMazurTheory.DeRham.Tate
