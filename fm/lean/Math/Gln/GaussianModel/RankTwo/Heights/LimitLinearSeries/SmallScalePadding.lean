import Gln.GaussianModel.RankTwo.Heights.Frames.Degrees
import Gln.GaussianModel.RankTwo.Heights.ValuesAtLeg
import Gln.GaussianModel.RankTwo.Heights.Basic
import Gln.GaussianModel.RankTwo.Points.Skew.Defs

noncomputable section
namespace RankTwoForms.Heights.Legs
open GaussianFoundations GaussianFoundations.Galois Maass Points Filter Topology
variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝓛 : Legs S j) {δ κ : ℝ}

structure IsPad (A : Ω.Sub Unit) (s H K ℓ δ : ℝ) (M : (Fun E).Sub Unit) : Prop where
  size (i) : 𝓛.HasSize i H (sys ⊤ M)
  degrees : Degrees S j (fun _ => K * s) (sys ⊤ M)
  rank : (1 - rk A) / 2 ≤ (sys ⊤ M).rank
  kernel {u B B'} : ‖u‖ ≤ ℓ → (𝓛.Q.near s).Values 𝓛.γ (fnOver S (nearEmb S ((𝓛.emb 0).comp j) s) A) B → 𝓛.Values u M B' → (𝓛.γ fun z => dist (B z) (B' z)) ≤ δ

theorem exists_isPad {A : Ω.Sub Unit} (r : rk A < 1) (p : 0 < δ) (κ0 : 0 < κ) :
    ∃ K, ∀ᶠ ℓ in 𝓝[>] 0, ∀ᶠ s : ℝ in atTop, ∃ M, 𝓛.IsPad A s (s ^ (1 + κ)) K ℓ δ M := by
  obtain ⟨M, c₂, fM, dM, -, sM⟩ := 𝓛.dense_formula A _ (lt_min (half_pos p) (half_pos (sub_pos.2 r)))
  rw [le_min_iff] at dM
  have rM : (1 - rk A) / 2 ≤ 1 - rk M := by linarith [abs_le.1 ((abs_rk_sub_le M A).trans dM.2)]
  have r' : 0 < 1 - rk M := by linarith
  have one : ratio 0 = 1 := by ext : 1 <;> simp [ratio, funext_iff, Prod.mk_zero_zero]
  have near {X Y : Ω.Sub Unit} (d : dist Y X ≤ δ / 2) : ∀ᶠ ℓ in 𝓝[>] 0, ∀ u, ‖u‖ ≤ ℓ → ∀ s, dist (S.act (.of 1 s) X) (S.act (ratio u) (S.act (.of 1 s) Y)) ≤ δ := by
    have c : Continuous fun u => dist X (S.act (ratio u) Y) := continuous_const.dist ((S.act.continuous Y).comp (by simpa using continuous_mul_ratio 1))
    obtain ⟨ε, e, h⟩ := Metric.eventually_nhds_iff.1 ((c.tendsto 0).eventually_le_const (u := δ) (by rw [one, S.act.one_apply, dist_comm]; linarith))
    filter_upwards [Ioo_mem_nhdsGT e] with ℓ l u k s
    rw [← S.act.mul_apply, show .of 1 s * ratio u = ratio u * .of 1 s by ext : 1 <;> simp [ratio, funext_iff, mul_comm], S.act.mul_apply, Emb.dist_eq]
    exact h (by simpa using k.trans_lt l.2)
  have size (c : ℝ) : ∀ᶠ s : ℝ in atTop, ∀ i, c * (Member.of 1 s).sizeIn i ≤ s ^ (1 + κ) := by
    have := ((Asymptotics.isLittleO_one_left_iff ℝ).2 (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop κ0))).add (isLittleO_log_rpow_atTop κ0)
    filter_upwards [(this.const_mul_left |c|).eventuallyLE, eventually_ge_atTop 1] with s h s₁ i
    have s0 := one_pos.trans_le s₁; have := Real.log_nonneg s₁
    have k : (Member.of 1 s).sizeIn i ≤ s * (1 + s.log) := by
      rw [Member.sizeIn, show (Member.of 1 s).skew = s.log by simpa [Member.skew, s0]]; gcongr; fin_cases i <;> simp [s0, s₁]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h
    rw [Real.rpow_add s0, Real.rpow_one]
    linarith [mul_le_mul (le_abs_self c) k (Member.sizeIn_pos ..).le (abs_nonneg c), mul_le_mul_of_nonneg_left h s0.le]
  refine ⟨max (S.degree M 0) (S.degree M 1), ?_⟩
  filter_upwards [near dM.1] with ℓ n₂
  filter_upwards [size (c₂ / (1 - rk M)), eventually_ge_atTop 1] with s h₂ s₁
  have s0 := one_pos.trans_le s₁
  have hs (i) : 𝓛.HasSize i (s ^ (1 + κ)) (sys ⊤ (fn S j (S.act (.of 1 s) M))) :=
    .of_sized ((sM i _ rfl).mono (by simpa [div_mul_eq_mul_div, div_le_iff₀' r'] using h₂ i)) (by simpa using r')
  refine ⟨_, hs, ⟨(hs 0).isOver, fun i Λ l => ?_⟩, by simpa [exc] using rM, fun l a b => ?_⟩
  · obtain ⟨e, h⟩ := exists_change S j
    obtain ⟨-, -, b, t⟩ := Height.exactly_sys.1 (S.exactly_formula (S.formula_act (.of 1 s) fM) (by simpa using r') i)
    have : ((surface S j).height i).Exactly (sys ⊤ (e (S.act (.of 1 s) M))) _ :=
      Height.exactly_sys.2 ⟨rfl, e.field trivial, (e.bdl i trivial).2 b, by rw [e.ht i trivial b, h, Emb.rk_eq]; exact t⟩
    rw [h, S.degree_act fM, mul_comm] at this
    exact (this.tilt_le (hs 0).isOver.pos l).trans (mul_le_mul (by fin_cases i <;> simp) (by fin_cases i <;> simp [s0, s₁]) (Member.pos ..).le (le_max_of_le_left (S.degree_nonneg fM 0)))
  · rw [𝓛.generic.mean_dist ((𝓛.generic.values_twist (.act S (.of 1 s))).1 a) (Huge.values_fn_iff.1 b).2.2, ← fnEmb_apply, ← fnEmb_apply, Emb.dist_eq]; exact n₂ _ l s

end RankTwoForms.Heights.Legs
