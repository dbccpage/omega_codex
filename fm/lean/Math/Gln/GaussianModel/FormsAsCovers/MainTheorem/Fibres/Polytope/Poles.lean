import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Polytope.BoundarySplitting
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Rate

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Polytope
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Filter Topology FormsAsCovers.Summit.Transport
open FormsAsCovers.Summit.Robustness.Hodge (factors reach hypersurfaceConstantCost hypersurfaceConstantCost_pos tsum_hrank_le loss_add_le abs_size_sub_le along_le_narrow)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests.Filtration (of_mem)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {q Ω W g : Deg H}

theorem isFaint_of (nef : Ω ∈ (Y.all.rich H).nef) (pos : 0 ≤ Ω.1) (W0 : 0 ≤ W.1) (dom : Dom (Y.all.rich H) ((smallRankExponent d + 1 : ℝ)⁻¹ • q) W) (cg : IsConvex g.1)
    (dg : Dom (Y.all.rich H) q g) (eff : X.Effective (g.1 - ((reach d : ℝ) • Ω.1 - W.1)⁺)) (E : Y.Cx H) :
    IsFaint (q + Ω) ((Y.all.cox H).form W) (cost d (reach d + 2) * (size q E + thin (injective Y H) (q + Ω) g E)) E := by
  obtain ⟨t, unit, broad⟩ := eff Y
  have m : t ∈ Y.all.sec g := one_mul t ▸ broad.mem cg (by simp [posPart_nonneg]) (Y.all.one le_rfl)
  have n := dg.nef; have := cost_twist_constant_pos d (reach d + 2)
  have few : factors d ≤ smallRankExponent d := smallRankExponent_def d ▸ Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨mul_nonneg this.le (add_nonneg (size_nonneg ..) (thin_nonneg ..)), fun k a j b => ?_⟩
  replace a := dom_smul n dom (k + 1).cast_nonneg (by norm_cast; grind)
  replace b : (j : ℝ) ≤ reach d := mod_cast Finset.mem_range_succ_iff.1 b
  refine (tsum_hrank_le (w := (j : ℝ) • Ω) (c := (j : ℝ) • q + ((k + 1 : ℕ) : ℝ) • W + g) (smul_nonneg (by positivity) pos) W0 m
    (broad.mono fun x => ?_) (by rw [Tests.Cox.form_g]; module) E).trans (ENNReal.ofReal_le_ofReal ((add_le_add ?_ ?_).trans (mul_add ..).ge))
  · change g.1 x - max (reach d * Ω.1 x - W.1 x) 0 ≤ g.1 x + W.1 x - j * Ω.1 x
    linarith only [le_max_left (reach d * Ω.1 x - W.1 x) 0, mul_le_mul_of_nonneg_right b (show 0 ≤ Ω.1 x from pos x)]
  · exact row_le n (((Dom.of_abs (x := j) (y := reach d) n (by simpa using b)).add a).add dg).congr E
  have dom := ((Dom.of_abs (x := j) (y := reach d + 1) n (by simp; linarith only [b])).add (.of_abs (x := j) (y := reach d + 2) nef (by simp; linarith only [b]))).add a
  grw [← loss_le_thin (U := injective Y H) ⟨_, _, m, unit, rfl⟩ (of_mem ..), ← loss_tw (add_mem n nef) (dom.congr (by module) rfl), loss_eq, ← IsSize.le_total (isSize_lossAt ..), lossAt_tw]
  refine le_of_eq ?_; rw [Tests.Cox.form_g]; congr 1 <;> module

theorem eventually_small (a : ℝ) {κ ε : ℝ} (p : 0 < κ) (z : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, a * θ ^ κ ≤ ε :=
  nhdsWithin_le_nhds (((continuous_const.mul (Real.continuous_rpow_const p.le)).tendsto' 0 0 (by simp [p.ne'])).eventually_le_const z)

set_option maxHeartbeats 1600000 in
theorem exists_poles (d : ℕ) [NeZero d] {K : ℝ} (K0 : 0 ≤ K) : ∃ C ≥ 0, ∀ K₁ ≥ (0 : ℝ), ∀ B, ∀ κ > 0, ∀ ε > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ K' ≥ (0 : ℝ), ∀ J > (0 : ℕ), ∀ᶠ η in 𝓝[>] 0,
    ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {H} {q Ω W W' : Deg H} {t}, X.IsBig H → IsAmple (X.self.all.rich H) q → IsConvex Ω.1 → 0 ≤ Ω.1 →
      IsConvex (K₁ • q - Ω).1 → IsConvex W.1 → IsConvex (K • q - W).1 → IsConvex W'.1 → IsConvex (K' • q - W').1 → W.1 ⊔ 0 ≤ W'.1 →
      X.Effective (θ • q.1 - ((reach d : ℝ) • Ω.1 - W'.1)⁺) → X.Effective (η • q.1 - (smallRankExponent d + 1 : ℝ) • (W'.1 - W.1)) →
      Tamed X t ∅ (q + Ω) κ B η → Tamed X t {(J : ℝ)⁻¹ • W'.1} (q + Ω) κ 0 η → Tamed X t ∅ q κ (C * B) ε := by
  obtain ⟨C, C0, split⟩ := exists_split_le d
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (smallRankExponent d + 1) * K + 1 := ⟨_, rfl⟩
  have M1 : 1 ≤ M := hM ▸ le_add_of_nonneg_left (by positivity)
  have c₁ := cost_twist_constant_pos d 1; have c₂ := cost_twist_constant_pos d (reach d + 2); have c₃ := cost_twist_constant_pos d M; have c₄ := hypersurfaceConstantCost_pos (r := d)
  refine ⟨C * cost d 1 * cost d (reach d + 2) * cost d M, by positivity, fun K₁ z₁ B κ κ0 ε ε0 => ?_⟩
  have third : 0 < ε / 3 := by positivity
  filter_upwards [eventually_small (C * cost d 1 * B * cost d (reach d + 2) * cost d (M + K₁)) κ0 third, Ioc_mem_nhdsGT one_pos] with θ l₁ mθ K' z' J J0
  obtain ⟨Λ, Λ0, split⟩ := split J
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = M + K₁ + (smallRankExponent d + 1) * (K' + K) := ⟨_, rfl⟩
  have rest : 0 ≤ (smallRankExponent d + 1) * (K' + K) := by positivity
  have c₅ := cost_twist_constant_pos d L; have c₆ := cost_twist_constant_pos d (L + 1); have c₇ := cost_twist_constant_pos d (M + K₁)
  filter_upwards [eventually_small (C * cost d 1 * B * cost d (reach d + 2) * (2 + cost d 1) * hypersurfaceConstantCost d * cost d L * (1 + cost d (L + 1))) κ0 third,
    eventually_small (Λ * dominatedPolarisationConstCost d 1 * dominatedPolarisationConstCost d L) one_pos third, Ioc_mem_nhdsGT one_pos] with η l₂ l₃ mη P _ X H q Ω W W' t big am cΩ pos dΩ cW dW cW' dW' le eff eff' inner edge
  have B0 := inner.nonneg.1
  refine ⟨inner.mem, ⟨by positivity, ε0.le⟩, fun Y E ω fine slim => ?_⟩
  replace am : IsAmple (Y.all.rich H) q := am
  have nef {g : Deg H} (c : IsConvex g.1) : g ∈ (Y.all.rich H).nef := c
  have n := am.nef; have ω0 := slim.nonneg; have G0 : (0 : ℝ) < smallRankExponent d + 1 := by positivity
  obtain ⟨V, hV⟩ : ∃ V, V = (smallRankExponent d + 1 : ℝ) • (W' - W) := ⟨_, rfl⟩
  have more : M • q + V - q ∈ (Y.all.rich H).nef := by convert (Y.all.rich H).nef.smul_mem G0.le (add_mem (nef dW) (nef cW')) using 1; rw [hM, hV]; module
  have am' : IsAmple (Y.all.rich H) (M • q + V) := add_sub_cancel q (M • q + V) ▸ am.add more
  have dV : Dom (Y.all.rich H) (((smallRankExponent d + 1) * (K' + K)) • q) V := hV ▸ (((Dom.of_nef (nef cW') (nef dW')).sub (.of_nef (nef cW) (nef dW))).smul G0.le).congr
  have dM : Dom (Y.all.rich H) (M • q) (M • q) := .refl (am.smul (by positivity)).nef
  have d₁ : Dom (Y.all.rich H) ((M + K₁) • q) (M • q + Ω) := (dM.add (.of_nef (nef cΩ) (nef dΩ))).congr
  have dθ : Dom (Y.all.rich H) ((1 : ℝ) • q) (θ • q) := .of_abs n ((abs_of_pos mθ.1).trans_le mθ.2)
  have small : Dom (Y.all.rich H) ((smallRankExponent d + 1 : ℝ)⁻¹ • (M • q + V)) W' := .of_nef (nef cW') <| by
    convert add_mem (am.smul (inv_pos.2 G0)).nef (nef dW) using 1; rw [hM, hV]; match_scalars <;> field_simp <;> ring
  have W0 : 0 ≤ W'.1 := le_sup_right.trans le
  have J1 : (1 : ℝ) ≤ J := mod_cast J0
  have Z0 : 0 ≤ (Y.all.cox H).ord ((J : ℝ)⁻¹ • W') := smul_nonneg (by positivity) W0
  have up : IsConvex (M • q + V + Ω - (q + Ω)).1 := by rw [add_sub_add_right_eq_sub]; exact more
  have faint := isFaint_of (nef cΩ) pos W0 small (g := θ • q) (by exact (am.smul mθ.1).nef) ((Dom.of_nef n more).trans dθ.congr) eff E
  rw [← smul_inv_smul₀ (a := (J : ℝ)) (by positivity) W', (Y.all.cox H).form_smul Z0] at faint
  have key := split big (am'.add (nef cΩ)) am Z0 (Dom.more (x := (J * (smallRankExponent d + 1) : ℝ)⁻¹) ((small.smul (x := (J : ℝ)⁻¹) (by positivity)).congr (by rw [smul_smul, mul_inv]) rfl) am'.nef
      (by simpa using nef cΩ) (by positivity) (inv_anti₀ (by positivity) (by push_cast; linarith only [J1])))
    (inner.more (by exact add_mem n (nef cΩ)) up) (mul_zero (cost d 1) ▸ edge.more (by exact add_mem n (nef cΩ)) up) fine
    (slim.change (K := L) n (am'.add (nef cΩ)).nef inner.mem (by linarith only [hL, M1, z₁, rest]) (hL ▸ (d₁.add dV).congr)) faint
  replace dV := dV.of_le (y := L) n (by linarith only [hL, M1, z₁])
  have slight : loss (L • q) V (Y.all.of V 1) E ≤ cost d L * ((1 + cost d (L + 1)) * (ω * η ^ κ)) := by
    grw [loss_le n (.refl dV.nef), ← slim.thin mη]
    exact mul_le_mul_of_nonneg_left (along_le_narrow n (hV ▸ smul_nonneg G0.le (sub_nonneg.2 (le_sup_left.trans le))) dV mη.1.le mη.2 (hV ▸ eff') E) c₅.le
  replace slight := mul_le_mul_of_nonneg_left slight c₄.le
  have sizes := sub_le_iff_le_add'.1 ((le_of_abs_le (abs_size_sub_le (e := .of (Y.all.cen V 1) (of_mem V 1)) dV (dM.of_le n (by linarith only [hL, z₁, rest])) E)).trans slight)
  have thins : thin (injective Y H) (M • q + Ω + V) (θ • q) E ≤
      cost d (M + K₁) * (ω * θ ^ κ) + (1 + cost d 1) * (hypersurfaceConstantCost d * (cost d L * ((1 + cost d (L + 1)) * (ω * η ^ κ)))) := by
    have := mθ.1; have := mη.1
    refine thin_le_of (by positivity) fun s u mem => (loss_add_le (y := .of (Y.all.cen V 1) (of_mem V 1)) dV (d₁.of_le n (by linarith only [hL, rest]))
      (dθ.of_le n (by linarith only [hL, M1, z₁, rest])) s E).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left slight (by positivity)))
    grw [loss_le n d₁, loss_le_thin u mem, ← slim.thin mθ]
  change size (M • q + V) E ≤ _ at sizes
  rw [Real.rpow_one] at l₃
  grw [key, sizes, add_right_comm _ V, thins, size_le n dM]
  linarith only [mul_le_mul_of_nonneg_right (add_le_add_three l₁ l₂ l₃) ω0]

end FormsAsCovers.Summit.Fibres.Polytope
