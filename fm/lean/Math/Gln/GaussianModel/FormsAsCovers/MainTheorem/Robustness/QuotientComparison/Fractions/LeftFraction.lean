import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Modules.HallConvexRows

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Link

open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Covers
open GaussianFoundations.Laurent hiding reach
open Summit.Model Summit.Model.Over
open Summit.Transport (IsAmple)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {ω : ℝ → ℝ} {K ε : ℝ}

section

variable {Y : X.Over} {H : (convex P).Convex} {M N : Y.Mod H} {a b c : Deg H} {τ β : Y.Ring}

noncomputable def fractionDefectLeak (R : Submodule Y.Cᵐᵒᵖ (N.obj a)) (S : Submodule Y.Cᵐᵒᵖ (N.obj b)) (c : Deg H) (τ β : Y.Ring) := Rk (R.map (mul N a c β).hom) (S.map (mul N b c τ).hom)

theorem fractionDefectLeak_map_le (u : M ⟶ N) {R S : Submodule _ _} : fractionDefectLeak (R.map (u.app a).hom) (S.map (u.app b).hom) c τ β ≤ fractionDefectLeak R S c τ β := by
  have comm {a} s (R : Submodule _ (M.obj a)) : (R.map (u.app a).hom).map (mul N a c s).hom = (R.map (mul M a c s).hom).map (u.app c).hom := by
    rw [← Submodule.map_comp, ← Submodule.map_comp]; exact congrArg R.map (LinearMap.ext (map_mul_apply u)).symm
  rw [fractionDefectLeak, comm, comm]; exact Rk.map_le ..

theorem fractionDefectLeak_comap_le (u : M ⟶ N) {R S : Submodule _ _} :
    fractionDefectLeak (R.comap (u.app a).hom) (S.comap (u.app b).hom) c τ β ≤ fractionDefectLeak R S c τ β + (Rk ⊤ (mul M b c τ).hom.range + Rk (mul N b c τ).hom.ker ⊥) := by
  let A := (S.map (mul N b c τ).hom).comap (u.app c).hom
  refine (Rk.triangle _ A _).trans (add_le_add (gauge_le Rk (u.app c).hom fun _ ⟨v, m, e⟩ => ⟨⟨_, m, e ▸ (map_mul_apply u v).symm⟩, id⟩)
    ((Rk.triangle _ ((A.comap (mul M b c τ).hom).map (mul M b c τ).hom) _).trans (add_le_add ?_ ((Rk.map_le ..).trans ?_))))
  · rw [Submodule.map_comap_eq, Rk.inf_self]; exact Rk.mono_left le_top
  grw [← Rk.anti_right (bot_le (a := S)), ← Rk.self_sup _ S, ← Submodule.comap_map_eq]
  exact gauge_le Rk (u.app b).hom fun v m => ⟨(congrArg (· ∈ S.map (mul N b c τ).hom) (map_mul_apply u v)).mp m, id⟩

end

variable (X) (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (K0 : 0 ≤ K) (z : 0 < ε)
include lim K0 z

theorem eventually_reach : ∀ᶠ ζ in 𝓝 0, ∀ {Y : X.Over} {H} {p a b : Deg H} {t} {N : Y.Mod H}, X.IsBig H → IsAmple (Y.all.rich H) p → HasModulus N p K ω → (∀ a, Cvx a → IsOver N a) →
    Cvx (a - p) → Cvx (K • p - a) → Cvx (K • p - b) → t ∈ Y.all.sec ↑(b - a) → ‖Y.fn t‖ ≤ ζ → reach N a b t ≤ ε := by
  obtain ⟨θ, small, m⟩ := ((lim.eventually_le_const (div_pos z three_pos)).and (Ioc_mem_nhdsGT one_pos)).exists
  have θ0 := m.1
  filter_upwards [eventually_le_nhds (show 0 < θ ^ d * θ / (K + θ) ^ d by positivity)] with ζ le Y H p a b t N big am h o x x' y i rank
  have c : Cvx p := am.nef
  have pos := vol_pos big am
  obtain ⟨w, j, unit⟩ := Y.exists_central ((x.add c).add y)
  have mem : w.1 * t ∈ Y.all.sec ↑(K • p) := by convert Y.all.mul j i using 2; simp; module
  obtain ⟨τ, mτ, _, -, large, e⟩ := Free.exists_fraction (s := w.1 * t) (g := 0) (c.smul θ0.le) (c.smul θ0.le) (vol_pos big (am.smul θ0)) θ0.le (by
    grw [map_zero, Submodule.map_zero, Free.Rk_map_le (c.smul K0) (c.smul θ0.le) mem, ← Submodule.coe_add, ← add_smul, Submodule.coe_smul, Submodule.coe_smul, X.vol_smul c (by positivity),
      X.vol_smul c θ0.le, map_mul, rank_mul_le_right, rank, le]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp)))
  rw [zero_mul, mul_assoc, unit.mul_right_eq_zero] at e
  obtain ⟨a, rfl⟩ : ∃ a', a' + θ • p = a := ⟨_, sub_add_cancel ..⟩
  have low : Cvx a := (x.add (c.smul (sub_nonneg.2 m.2))).congr
  obtain ⟨ker, near, size⟩ := h low (x'.add (c.smul θ0.le)).congr θ m (c.smul θ0.le) Cvx.zero.congr
  have r := ker.le (o a low) (c.smul θ0.le) mτ
  have fin := (o _ (low.add (c.smul θ0.le))).finite
  have sub : reach N a (a + θ • p) τ ≤ _ := ENNReal.toReal_mono (Rk_row_ne_top fin _ _) (Rk.mono_left (Y := ⊥) (range_le_ker (M := N) (mem_step mτ a) i e))
  rw [ker_eq fin] at sub
  nlinarith [dim_nonneg (M := N) (a := a)]

theorem obeys_of_left : ∀ᶠ θ in 𝓝[>] 0, ∀ {Y : X.Over} {H} {p a b e : Deg H} {τ β f δ} {N : Y.Mod H} {R : ∀ a, Submodule Y.Cᵐᵒᵖ (N.obj a)}, X.IsBig H → IsAmple (Y.all.rich H) p →
    HasModulus N p K ω → (∀ a, Cvx a → IsOver N a) → Cvx (a - p - p) ∧ Cvx (K • p - a) → Cvx b ∧ Cvx (K • p - (b + e)) → Cvx e → Cvx (θ • p - e) → τ ∈ Y.all.sec e →
    β ∈ Y.all.sec ↑(b + e - a) → 1 - θ ≤ ‖Y.fn τ‖ → ‖Y.fn τ * f - Y.fn β‖ ≤ θ → 0 ≤ δ → fractionDefectLeak (R a) (R b) (b + e) τ β ≤ .ofReal δ → Obeys p R θ (δ + ε) a b f := by
  have t := tendsto_id.mono_left (nhdsWithin_le_nhds (s := .Ioi 0) (a := (0 : ℝ)))
  filter_upwards [lim.eventually_le_const (div_pos z four_pos), Ioc_mem_nhdsGT one_pos, (add_zero (0 : ℝ) ▸ t.add t).eventually (eventually_reach X lim K0 (half_pos z))]
    with θ small m tiny Y H p a b e τ β f δ N R big am h o x y cv narrow mτ mβ rank near δ0 le e' σ q r
  have c : Cvx p := am.nef
  have mσ : σ ∈ Y.all.sec ↑(a - (a - e')) := by rw [sub_sub_cancel]; exact r.den
  have mq : q ∈ Y.all.sec ↑(b - (a - e')) := by rw [← sub_add]; exact r.num
  have mem := sub_mem (Y.all.mul_mem_sub mq (mem_step mτ b)) (Y.all.mul_mem_sub mσ mβ)
  have low : Cvx (a - e' - p) := ((x.1.add (.of r.narrow)).add (c.smul (sub_nonneg.2 m.2))).congr
  replace tiny := tiny big am h o low (x.2.add (.of r.convex)).congr y.2 mem (by
    rw [show Y.fn (τ * q - β * σ) = (Y.fn τ * f - Y.fn β) * Y.fn σ - Y.fn τ * (f * Y.fn σ - Y.fn q) by rw [map_sub, map_mul, map_mul]; noncomm_ring]
    exact (norm_sub_le ..).trans (add_le_add ((rank_mul_le_left ..).trans near) ((rank_mul_le_right ..).trans r.near)))
  have ker : Rk (mul N b (b + e) τ).hom.ker ⊥ ≤ .ofReal (ε / 2) := by
    rw [ENNReal.le_ofReal_iff_toReal_le (Rk_row_ne_top (o b y.1).finite _ _) (half_pos z).le, ker_eq (o b y.1).finite]
    obtain ⟨k, -, size⟩ := h y.1 (y.2.add cv).congr θ m cv narrow
    nlinarith [k.le (o b y.1) cv mτ, dim_nonneg (M := N) (a := b)]
  replace tiny := (ENNReal.le_ofReal_iff_toReal_le (Rk_range_ne_top (o (a - e') (low.add c).congr).finite _) (half_pos z).le).2 tiny
  rw [← add_halves ε, ← add_assoc, ENNReal.ofReal_add (by positivity) (half_pos z).le, ENNReal.ofReal_add δ0 (half_pos z).le]
  refine (Exact.gauge_le_map Rk (mul N b (b + e) τ).hom le_top le_top).trans (add_le_add (le_trans (Rk.mono ?_ (sup_bot_eq _).le) ((Rk.sup_sup ..).trans (add_le_add le tiny))) (by simpa using ker))
  rintro _ ⟨_, ⟨u, i, rfl⟩, rfl⟩
  refine Submodule.mem_sup.2 ⟨_, ⟨_, i, rfl⟩, _, ⟨u, rfl⟩, ?_⟩
  have := congr($(mul_add_hom (M := N) (Y.all.mul_mem_sub mσ mβ) mem) u)
  rw [add_sub_cancel] at this
  exact (congrArg (· + _) (mul_mul mσ mβ u)).trans (this.symm.trans (mul_mul mq (mem_step mτ b) u).symm)

end FormsAsCovers.Summit.Robustness.Link
