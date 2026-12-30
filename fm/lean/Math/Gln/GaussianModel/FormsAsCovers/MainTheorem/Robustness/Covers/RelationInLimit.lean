import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.DeepModules

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {N : Y.Mod H} {a b c p : Deg H} {K s θ θ' δ δ' ε : ℝ} {ω : ℝ → ℝ}
local notation "𝐡" => Tests.Space.polar H

theorem ratio_mono {D e f σ q} (h : IsRatio (Y := Y) p θ' D e f σ q) (c : Cvx p) (l : θ' ≤ θ) : IsRatio p θ D e f σ q :=
  ⟨h.convex, show Cvx _ from ((Cvx.of h.narrow).add (c.smul (sub_nonneg.2 l))).congr, h.den, h.num, by linarith [h.rank], h.near.trans l⟩

theorem Respects.mono {R f} (h : Respects (N := N) p R θ δ a b f) (c : Cvx p) (l : θ' ≤ θ) (k : δ ≤ δ') : Respects p R θ' δ' a b f :=
  fun _ _ _ r => (h (ratio_mono r c l)).trans (ENNReal.ofReal_le_ofReal k)

theorem exists_seq_eq_mem_sec {D β} (big : X.IsBig H) (z : 0 < θ) (h : Y.NearSection₂ H D β) : ∃ γ, Y.seq γ = Y.seq β ∧ ∀ q, γ q ∈ Y.all.sec (D + θ • H.1) := by
  obtain ⟨δ, k⟩ := Eventually.exists h
  refine ⟨fun q => if δ.1 q ≤ θ then β q else 0, mk₃_eq_iff.2 (tendsto_nhds_of_eventually_eq ((δ.2.2.eventually_le_const z).mono fun _ l => by simp [l])), fun q => ?_⟩
  dsimp only; split
  exacts [Y.sec_le (add_le_add le_rfl (smul_le_smul_of_nonneg_right ‹_› big.nonneg)) (k q), zero_mem _]

structure Ultra (M : I → Y.Mod H) (W : Deg H → Type) [∀ a, AddCommGroup (W a)] [∀ a, Module Y.flat.Cᵐᵒᵖ (W a)] where
  l (a : Deg H) : Limit Y.C Y.flat.C (W a) fun q => (M q).obj a
  whole (a : Deg H) : (l a).IsWhole
  finite (q : I) (a : Deg H) : elen ((M q).obj a) ≠ ∞
  act (a b : Deg H) : Y.flat.Fn → W a →ₗ[Y.flat.Cᵐᵒᵖ] W b
  comp {a b c : Deg H} {s t} : s ∈ Y.wideSec ↑(b - a) → t ∈ Y.wideSec ↑(c - b) → act b c t ∘ₗ act a b s = act a c (t * s)
  tracks {a b : Deg H} {s : I → Y.Ring} : (∀ q, s q ∈ Y.all.sec ↑(b - a)) → Y.seq s ∈ Y.wideSec ↑(b - a) → (l a).Tracks (l b) (fun q => (mul (M q) a b (s q)).hom) (act a b (Y.seq s))

theorem Ultra.respects {M : I → Y.Mod H} {W : Deg H → Type} [∀ a, AddCommGroup (W a)] [∀ a, Module Y.flat.Cᵐᵒᵖ (W a)] (U : Ultra M W) (big : X.IsBig H) (thick : AreUniformlyThick tripleUltrafilter.1 M)
    (am : IsAmple (Y.all.rich H) p) {R : ∀ q a, Submodule Y.Cᵐᵒᵖ ((M q).obj a)} {f : I → X.F} (h : ∀ᶠ q in tripleUltrafilter, Respects p (R q) θ δ a b (f q)) (lt : θ' < θ)
    (cv : Cvx (a - c)) (narrow : Cvx (θ' • p - (a - c))) {σ β} (x : σ ∈ Y.wideSec ↑(a - c)) (y : β ∈ Y.wideSec ↑(b - c)) (rank : 1 - θ' ≤ ‖σ‖)
    (near : ‖mk₃ (ground Y <| f ·) * σ - β‖ ≤ θ') : Rk ((((U.l a).lim (R · a)).comap (U.act c a σ)).map (U.act c b β)) ((U.l b).lim (R · b)) ≤ .ofReal δ := by
  refine ENNReal.le_of_forall_pos_le_add fun ε z _ => ?_
  obtain ⟨ζ, pos, small⟩ := thick c ε z
  obtain ⟨t, ⟨t0, k⟩, mem⟩ := ((eventually_narrow am (sub_pos.2 lt)).and (Ioc_mem_nhdsGT pos)).exists
  obtain ⟨τ₀, den, all⟩ := exists_dens big (s := ![σ, β]) (D := ![(a - c).1, (b - c).1]) (Fin.forall_fin_two.2 ⟨x, y⟩)
  obtain ⟨⟨σ₀, f₁, e₁⟩, β₀, f₂, e₂⟩ := Fin.forall_fin_two.1 all
  obtain ⟨⟨τ, eτ, mτ⟩, ⟨σ', eσ, mσ⟩, β', eβ, mβ⟩ := And.intro (exists_seq_eq_mem_sec big t0 den.fat) (And.intro (exists_seq_eq_mem_sec big t0 f₁) (exists_seq_eq_mem_sec big t0 f₂))
  replace e₁ : σ * Y.seq τ = Y.seq σ' := by rwa [eτ, eσ]
  replace e₂ : β * Y.seq τ = Y.seq β' := by rwa [eτ, eβ]
  replace mσ (q) : σ' q ∈ Y.all.sec ↑(a - lower c t) := sub_lower a c t ▸ mσ q
  replace mβ (q) : β' q ∈ Y.all.sec ↑(b - lower c t) := sub_lower b c t ▸ mβ q
  have unit : IsUnit (Y.seq τ) := eτ ▸ den.unit
  have wide : Y.seq τ ∈ Y.wideSec ↑(c - lower c t) := by
    rw [eτ, Transport.sub_lower_self]; exact wideSec_mono (big.smul t0).nonneg (den.fat.mem big Transport.convex_zero)
  simp only [zero_add] at mτ
  have onto : Rk ⊤ (U.act (lower c t) c (Y.seq τ)).range ≤ ε := by
    refine (U.tracks (fun q => Transport.sub_lower_self c t ▸ mτ q) wide).coker (U.whole _).onto (U.whole _).onto ?_
    filter_upwards [small, (tendsto_mk₃ (Y.fn <| τ ·)).eventually_const_le ((sub_lt_self 1 pos).trans_le (isUnit_iff_rank.1 unit).ge)] with q l u
    exact (ENNReal.toReal_le_toReal (Rk_row_ne_top (U.finite q c) _ _) ENNReal.coe_ne_top).1 ((le_add_of_nonneg_left ENNReal.toReal_nonneg).trans (l t mem _ (mτ q) u))
  set S := ((U.l a).lim (R · a)).comap (U.act c a σ)
  rw [add_comm]
  refine (Rk.triangle _ (((S.comap (U.act (lower c t) c (Y.seq τ))).map (U.act (lower c t) c (Y.seq τ))).map (U.act c b β)) _).trans (add_le_add ?_ ?_)
  · grw [Rk.map_le, Submodule.map_comap_eq, Rk.inf_self, ← onto, le_top (a := S)]
  rw [← Submodule.map_comp, ← Submodule.comap_comp, U.comp wide x, U.comp wide y, e₁, e₂,
    (U.tracks mσ (e₁ ▸ Y.wide.mul_mem_sub wide x)).comap (U.whole _).onto (U.whole _), ← Rk.closure_left, ← (U.tracks mβ (e₂ ▸ Y.wide.mul_mem_sub wide y)).map]
  refine (U.l b).los ?_
  have r₁ : 1 - θ < ‖Y.seq σ'‖ := by rw [← e₁]; have := rank_mul_le_left (σ * Y.seq τ) ↑unit.unit⁻¹; rw [mul_assoc, unit.mul_val_inv, mul_one] at this; linarith
  have r₂ : ‖mk₃ (ground Y <| f ·) * Y.seq σ' - Y.seq β'‖ < θ := by rw [← e₁, ← e₂, ← mul_assoc, ← sub_mul]; exact ((rank_mul_le_left ..).trans near).trans_lt lt
  rw [seq_apply, seq_apply, ← map_mul, ← map_sub] at r₂
  filter_upwards [h, (tendsto_mk₃ (Y.fn <| σ' ·)).eventually_const_le r₁, (tendsto_mk₃ _).eventually_le_const r₂] with q h r₁ r₂
  have := @h (a - lower c t) (σ' q) (β' q) ⟨show Cvx _ from (cv.add (Cvx.polar.smul t0.le)).congr (by rw [Over.lower]; module),
    show Cvx _ from (narrow.add k).congr (by rw [Over.lower]; module), mσ q, by rw [sub_add_sub_cancel]; exact mβ q, r₁, r₂⟩
  rwa [sub_sub_cancel] at this

def ultraNext (L : Flat fun _ => N) : Ultra (fun _ => N) fun a => (Over.spread L.mod).obj a :=
  ⟨next L, isWhole_next L, L.finite, fun a b s => ((reindexSites Y.flat).map (ModuleCat.ofHom (Free.act L a b s))).hom, fun m n => LinearMap.ext (Free.act_act L m n), Free.act_lim L⟩

def ultraFlat {M : I → Y.Mod H} (L : Flat M) : Ultra M fun a => L.mod.obj a :=
  ⟨rowLimit L, isWhole_rowLimit L, L.finite, fun a b s => (L.wide.act a b (Y.wide.of (b - a) s)).hom, fun m n => congrArg (·.hom) (act_of L.wide m n),
    fun m k v => Subtype.ext (.trans (L.limit.of_module.comm k _).symm (L.act_lim m v))⟩

theorem Respects.flat {M : I → Y.Mod H} (L : Flat M) (big : X.IsBig H) (thick : AreUniformlyThick tripleUltrafilter.1 M) (am : IsAmple (Y.all.rich H) p) {R : ∀ q a, Submodule Y.Cᵐᵒᵖ ((M q).obj a)} {f}
    (h : ∀ᶠ q in tripleUltrafilter, Respects p (R q) θ δ a b f) (lt : θ' < θ) : Respects (N := L.mod) p (fun a => (rowLimit L a).lim (R · a)) θ' δ a b f := fun e σ q r => by
  have eq {a b : Deg H} {s} (m : s ∈ Y.flat.all.sec ↑(b - a)) : (mul L.mod a b s).hom = (ultraFlat L).act a b (Y.flat.fn s) := congrArg (·.hom) ((Y.flatMap H).res_act L.wide m)
  have x : σ ∈ Y.flat.all.sec ↑(a - (a - e)) := by rw [sub_sub_cancel]; exact r.den
  have y : q ∈ Y.flat.all.sec ↑(b - (a - e)) := by rw [← sub_add]; exact r.num
  rw [eq x, eq y]
  exact (ultraFlat L).respects big thick am h lt (Cvx.of r.convex).congr (Cvx.of r.narrow).congr (fn_mem_wideSec x) (fn_mem_wideSec y) r.rank r.near

theorem Respects.next (L : Flat fun _ => N) (big : X.IsBig H) (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => N) (am : IsAmple (Y.all.rich H) p) {R f}
    (h : Respects (N := N) p R θ δ a b (ev f)) (lt : θ' < θ) : Respects (N := Over.spread L.mod) p (fun a => (next L a).lim fun _ => R a) θ' δ a b f := fun e σ q r => by
  have eq {a b : Deg H} {s} (m : s ∈ Y.flat.all.sec ↑(b - a)) : (mul (Over.spread L.mod) a b s).hom = (ultraNext L).act a b (ev (Y.flat.fn s)) := LinearMap.ext (mul_next L m)
  have x : σ ∈ Y.flat.all.sec ↑(a - (a - e)) := by rw [sub_sub_cancel]; exact r.den
  have y : q ∈ Y.flat.all.sec ↑(b - (a - e)) := by rw [← sub_add]; exact r.num
  rw [eq x, eq y]
  refine (ultraNext L).respects big thick am (f := fun _ => ev f) (.of_forall fun _ => h) lt (Cvx.of r.convex).congr (Cvx.of r.narrow).congr (ev_mem_wide x) (ev_mem_wide y)
    (r.rank.trans (norm_hom ev _).ge) ?_
  change ‖ground Y.flat (ev f) * _ - _‖ ≤ _
  rw [map_ev, ← map_mul, ← map_sub, norm_hom]; exact r.near

variable (X) (lim : Tendsto ω (𝓝[>] 0) (𝓝 0))
include lim

theorem eventually_reach (l : d ≤ K) (s) (z : 0 < ε) : ∀ᶠ ζ in 𝓝 0, ∀ {Y : X.Over} {H} {p a b : Deg H} {𝒵 t} {N : Y.Mod H}, X.IsBig H → IsAmple (Y.all.rich H) p →
    IsDeep p (2 * (K + 1)) ω 𝒵 N s → In K p a → In K p b → t ∈ Y.all.sec ↑(b - a) → ‖Y.fn t‖ ≤ ζ → reach N a b t ≤ ε := by
  obtain ⟨θ, small, m⟩ := (((((tendsto_deepModuleThinness lim d (K + 1) s).const_mul 2).add ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (cost d (K + 1) * s))).eventually_le_const
    (by simpa using z)).and (Ioc_mem_nhdsGT one_pos)).exists
  have K0 : 0 ≤ K := d.cast_nonneg.trans l
  have θ0 := m.1
  filter_upwards [eventually_le_nhds (show 0 < θ ^ d * θ / (2 * K + θ) ^ d by positivity)] with ζ le Y H p a b 𝒵 t N big am h x y i rank
  have c : Cvx p := am.nef
  have cv := c.smul (x := 2 * K) (by positivity)
  have pos := vol_pos big am
  obtain ⟨w, j, unit⟩ := Y.exists_central (x.1.add y.2)
  have mem : w.1 * t ∈ Y.all.sec ↑((2 * K) • p) := by convert Y.all.mul j i using 2; simp; module
  obtain ⟨τ, mτ, _, -, large, e⟩ := Free.exists_fraction (s := w.1 * t) (g := 0) (c.smul θ0.le) (c.smul θ0.le) (vol_pos big (am.smul θ0)) θ0.le (by
    grw [map_zero, Submodule.map_zero, Free.Rk_map_le cv (c.smul θ0.le) mem, ← Submodule.coe_add, ← add_smul, Submodule.coe_smul, Submodule.coe_smul, X.vol_smul c (by positivity),
      X.vol_smul c θ0.le, map_mul, rank_mul_le_right, rank, le]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp)))
  rw [zero_mul, mul_assoc, unit.mul_right_eq_zero] at e
  obtain ⟨a, rfl⟩ : ∃ a', a' + θ • p = a := ⟨_, sub_add_cancel ..⟩
  have low : In (K + 1) p a := ((x.add (In.of (K := θ) (c.smul θ0.le) Cvx.zero.congr).neg).mono c (by linarith [m.2])).congr
  obtain ⟨ker, near⟩ := h.thin am (by linarith) low (x.mono c (by simp)) m (c.smul θ0.le) Cvx.zero.congr
  have r := ker.le (h.plain.isOver a) (c.smul θ0.le) mτ
  have sub : reach N a (a + θ • p) τ ≤ _ := ENNReal.toReal_mono (Rk_row_ne_top (h.finite _) _ _) (Rk.mono_left (Y := ⊥) (range_le_ker (M := N) (mem_step mτ a) i e))
  rw [ker_eq (h.finite _)] at sub
  dsimp only [id] at small
  nlinarith [h.dim_le am (by linarith) low, (abs_le.1 near).2, dim_nonneg (M := N) (a := a)]

theorem respects_of_left (l : d ≤ K) (s) (z : 0 < ε) : ∀ᶠ θ in 𝓝[>] 0, ∀ {Y : X.Over} {H} {p a b e : Deg H} {𝒵 τ β f δ} {N : Y.Mod H} {R : ∀ a, Submodule Y.Cᵐᵒᵖ (N.obj a)},
    X.IsBig H → IsAmple (Y.all.rich H) p → IsDeep p (2 * (K + 1 + 1)) ω 𝒵 N s → In K p a → In K p b → IsConvex e.1 → IsConvex (θ • p - e).1 → τ ∈ Y.all.sec e →
    β ∈ Y.all.sec ↑(b + e - a) → 1 - θ ≤ ‖Y.fn τ‖ → ‖Y.fn τ * ground Y f - Y.fn β‖ ≤ θ → 0 ≤ δ →
    Rk ((R a).map (mul N a (b + e) β).hom) ((R b).map (mul N b (b + e) τ).hom) ≤ .ofReal δ → Respects p R θ (δ + ε) a b f := by
  have t := tendsto_id.mono_left (nhdsWithin_le_nhds (s := .Ioi 0) (a := (0 : ℝ)))
  filter_upwards [((tendsto_deepModuleThinness lim d (K + 1 + 1) s).add (t.const_mul (cost d (K + 1 + 1) * s))).eventually_le_const (u := ε / 2) (by simpa using z), Ioc_mem_nhdsGT one_pos,
    (add_zero (0 : ℝ) ▸ t.add t).eventually (eventually_reach X lim (K := K + 1) (by linarith) s (half_pos z))]
    with θ small m tiny Y H p a b e 𝒵 τ β f δ N R big am h x y cv narrow mτ mβ rank near δ0 le e' σ q r
  have c : Cvx p := am.nef
  have mσ : σ ∈ Y.all.sec ↑(a - (a - e')) := by rw [sub_sub_cancel]; exact r.den
  have mq : q ∈ Y.all.sec ↑(b - (a - e')) := by rw [← sub_add]; exact r.num
  have top : In (K + 1) p (b + e) := (y.add (.of cv narrow)).mono c (by linarith [m.2])
  have mem := sub_mem (Y.all.mul_mem_sub mq (mem_step mτ b)) (Y.all.mul_mem_sub mσ mβ)
  replace tiny := tiny big am h (((x.add (In.of r.convex r.narrow).neg).mono c (by linarith [m.2])).congr) top mem (by
    rw [show Y.fn (τ * q - β * σ) = (Y.fn τ * ground Y f - Y.fn β) * Y.fn σ - Y.fn τ * (ground Y f * Y.fn σ - Y.fn q) by rw [map_sub, map_mul, map_mul]; noncomm_ring]
    exact (norm_sub_le ..).trans (add_le_add ((rank_mul_le_left ..).trans near) ((rank_mul_le_right ..).trans r.near)))
  have ker : Rk (mul N b (b + e) τ).hom.ker ⊥ ≤ .ofReal (ε / 2) := by
    rw [ENNReal.le_ofReal_iff_toReal_le (Rk_row_ne_top (h.finite _) _ _) (half_pos z).le, ker_eq (h.finite _)]
    have low := y.mono c (K' := K + 1 + 1) (by linarith)
    dsimp only [id] at small
    nlinarith [(h.thin am (by linarith) low (top.mono c (by simp)) m cv narrow).1.le (h.plain.isOver b) cv mτ, h.dim_le am (by linarith) low, dim_nonneg (M := N) (a := b), m.1]
  replace tiny := (ENNReal.le_ofReal_iff_toReal_le (Rk_range_ne_top (h.finite _) _) (half_pos z).le).2 tiny
  rw [← add_halves ε, ← add_assoc, ENNReal.ofReal_add (by positivity) (half_pos z).le, ENNReal.ofReal_add δ0 (half_pos z).le]
  refine (Exact.gauge_le_map Rk (mul N b (b + e) τ).hom le_top le_top).trans (add_le_add (le_trans (Rk.mono ?_ (sup_bot_eq _).le) ((Rk.sup_sup ..).trans (add_le_add le tiny))) (by simpa using ker))
  rintro _ ⟨_, ⟨u, i, rfl⟩, rfl⟩
  refine Submodule.mem_sup.2 ⟨_, ⟨_, i, rfl⟩, _, ⟨u, rfl⟩, ?_⟩
  have := congr($(mul_add_hom (M := N) (Y.all.mul_mem_sub mσ mβ) mem) u)
  rw [add_sub_cancel] at this
  exact (congrArg (· + _) (mul_mul mσ mβ u)).trans (this.symm.trans (mul_mul mq (mem_step mτ b) u).symm)

end FormsAsCovers.Summit.Robustness.Covers
