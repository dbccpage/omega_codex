import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.Exhaustion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Splitting.Subquotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.BoundaryEquation

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Strong
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Filter Topology Set
open Transport hiding along
open Robustness.Hodge (Under HasDeepSizeBound thinOf)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Tests.Space (polar)
open FormsAsCovers.Tests.Filtration (of_mem)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {R : Type} [Ring R] [BigLength R] {E F : (Y.all.axes H).Mod R}
  {b g h h' k : Deg H} {a c m r K : ℝ} {ω : ℝ → ℝ} [NeZero d]
open Robustness.Hodge (gaugeOf)
open Language.Thick (coh)
open Prime.Split (nef_of act_then)

omit [NeZero d] in
theorem irreg_le_lossAt (a b s) : Frame.irreg E b ≤ Frame.irreg E a + lossAt a b s E :=
  hasSum_le (fun j => by split_ifs <;> linarith [isoError_eq ((coh j E).act a b s), rank_le_src ((coh j E).act a b s), isoError_nonneg ((coh j E).act a b s)])
    (Frame.hasSum_irreg E b) ((Frame.hasSum_irreg E a).add (hasSum_lossAt a b s E))

omit [NeZero d] in
theorem lossAt_le (n : h ∈ (Y.all.rich H).nef) (l : Dom (Y.all.rich H) (K • h) b) (g s) : lossAt b (b + g) s E ≤ cost d K * loss h g s E := by
  grw [← loss_tw n l, loss_eq_sum, ← Finset.single_le_sum (fun _ _ => (hasSum_lossAt ..).nonneg fun _ => isoError_nonneg _) (Finset.mem_range.2 d.succ_pos), lossAt_tw]; simp [add_comm]

variable (X) in
set_option maxHeartbeats 1600000 in
theorem exists_section : ∃ C : ℝ, ∀ᶠ K : ℕ in atTop, ∀ {H : (convex P).Convex} {𝒯 U} {b z v : Deg H} {a r ω ε}, HasNorm X 𝒯 U ∅ b a → HasNorm X 𝒯 0 {z.1} b 0 → Grows 𝒯 → X.IsBig H.1 → 0 ≤ a →
    IsConvex b.1 → 0 ≤ b.1 → IsConvex z.1 → 0 ≤ z.1 → 0 ≤ v.1 → X.Negligible b v → (0 : ℝ) < r → Tendsto ω (𝓝[>] 0) (𝓝 0) → 0 < ε → ∀ᶠ N : ℝ in atTop,
    ∀ {Y : X.Over} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (Y.all.axes H).Mod R} {M} {h e g : Deg H} {m η σ s y}, IsConvex (h - r • (polar H + N • b)).1 → IsConvex (h.1 - U) →
      IsConvex (h - K • (z - v)).1 → IsConvex e.1 → IsConvex (h - 2 • e).1 → Dom (Y.all.rich H) h g → σ ∈ Y.all.deg H e → s * Y.all.of z 1 = y * σ → 0 ≤ m →
      (∀ θ ∈ Ioc 0 1, gaugeOf h θ E ≤ ω θ * m) → Generic.IsNear (thicks Y H) h K M E η → (∀ n ∈ Finset.Icc 1 K, rank (M.act (n • h) (n • h + e) σ) ≤ η) → loss h g s E ≤ η →
        ∀ τ ∈ 𝒯 h, |τ E.obj.chi| ≤ a * C * η + ε * m := by
  obtain ⟨⟨C, L, L0, rest⟩, β, L', D, -, win⟩ := And.intro (exists_rest X) (Generic.exists_windows d (a := (d + 1) * 2) (by omega))
  have c₁ := cost_twist_constant_pos d 1; have c₂ := cost_twist_constant_pos d 2; have c₃ := cost_twist_constant_pos d (d + 2); have c₄ := Robustness.Hodge.hypersurfaceConstantCost_pos (r := d)
  have pass := Generic.one_le_passCost (r := d) (K := L' + 1) (C := D)
  obtain ⟨B, hB⟩ : ∃ B, B = Generic.koszulPassCostBound d (L' + 1) D + cost d (d + 2) * cost d 2 := ⟨_, rfl⟩
  have B1 : 1 ≤ B := by rw [hB]; exact le_add_of_le_of_nonneg pass (by positivity)
  refine ⟨C * B, (eventually_ge_atTop (2 * L + L' + 1 + (d + 1) * 2)).mono fun K large H 𝒯 U b z v a r ω ε norm zero grows big a0 nb b0 nz z0 v0 neg r0 lim ε0 => ?_⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = L + d + 1 := ⟨_, rfl⟩
  obtain ⟨Λ, one, dom⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((tendsto_id.atTop_mul_const r0).eventually ((finite_Iic J).eventually_all.2 fun n _ =>
    (IsAmple.polar (A := X.self.all.rich H)).eventually (n • L • v)))).exists
  have c₅ := cost_twist_constant_pos d (2 + Λ); have c₆ := cost_twist_constant_pos d (Λ + 1); have c₇ := cost_twist_constant_pos d (2 * J)
  obtain ⟨δ, δ0, lδ⟩ := exists_pos_mul_lt (half_pos ε0) (a * C * (cost d (2 * J) + cost d (d + 2) * ((1 + cost d 1) * (Robustness.Hodge.hypersurfaceConstantCost d * cost d (2 + Λ)))))
  obtain ⟨θ, mθ, lθ⟩ := (Eventually.and (Ioc_mem_nhdsGT one_pos) ((lim.const_mul (1 + cost d (Λ + 1))).eventually_le_const (u := δ) (by simpa))).exists
  have scale : Tendsto (· * (2 + Λ)) (𝓝[>] 0) (𝓝[>] (0 : ℝ)) := by simpa using TendstoNhdsWithinIoi.mul_const (b := 2 + Λ) (by positivity) (tendsto_id (x := 𝓝[>] (0 : ℝ)))
  filter_upwards [eventually_ge_atTop 0, (finite_Iic J).eventually_all.2 fun n _ => (neg.smul b0 v0 (n * L)).scale big (mul_pos mθ.1 r0), rest norm zero a0 nb nz z0 r0
    (ω := fun t => if t * (2 + Λ) ≤ 1 / 2 then cost d (2 + Λ) * (1 + cost d 1) * ω (t * (2 + Λ)) else (2 + cost d 1) * cost d (2 + Λ) * ω 1)
    ((mul_zero (cost d (2 + Λ) * (1 + cost d 1)) ▸ (lim.comp scale).const_mul (cost d (2 + Λ) * (1 + cost d 1))).congr'
      ((scale.eventually (Ioc_mem_nhdsGT one_half_pos)).mono fun _ l => (ite_eq_left l.2).symm)) (half_pos ε0)]
    with N N0 eff rest Y R _ _ _ E M h e g m η σ s y holds has small ne half dg mem eq m0 deep near dead light τ admits
  have o : Holds (X := X) h (polar H + N • b) r := ⟨r0, add_mem (by exact H.2) ((X.self.all.rich H).nef.smul_mem (x := b) N0 nb), holds⟩
  have am : IsAmple (Y.all.rich H) h := ⟨r, r0, o.round N0 nb⟩
  have nh := am.nef; have η0 := (loss_nonneg ..).trans light
  replace dom (n l) := Holds.dom (Y := Y) (k := polar H) ⟨r0, H.2, o.round N0 nb⟩ (zero_le_one.trans one) (dom n l)
  replace small : h - L • (z - v) ∈ (Y.all.rich H).nef := by
    have : 0 < K := by omega
    exact nef_of (add_mem ((Y.all.rich H).nef.smul_mem (x := h - K • (z - v)) (show 0 ≤ (L / K : ℝ) by positivity) small)
      ((Y.all.rich H).nef.smul_mem (sub_nonneg.2 (div_le_one_of_le₀ (a := (L : ℝ)) (b := K) (mod_cast by omega) K.cast_nonneg)) nh)) (by match_scalars <;> field_simp; ring)
  have more : 2 • h + L • v - h ∈ (Y.all.rich H).nef := nef_of (add_mem small (nsmul_mem (x := z) nz L))
  have nef : 2 • h + L • v ∈ (Y.all.rich H).nef := nef_of (add_mem more nh)
  have dv := one_nsmul (L • v) ▸ dom 1 (mem_Iic.2 (by omega))
  have two : Dom (Y.all.rich H) ((2 : ℝ) • h) (2 • h) := ((Dom.refl nh).add (.refl nh)).congr
  have wide : Dom (Y.all.rich H) ((2 + Λ) • h) (2 • h + L • v) := (two.add dv).congr
  have slight {n} (l : n ≤ J) : loss h (n • L • v) (Y.all.of (n • L • v) 1) E ≤ δ * m := by
    grw [Robustness.Hodge.along_le_narrow nh (g := n • L • v) (nsmul_nonneg (nsmul_nonneg v0 L) n) (dom n l) mθ.1.le mθ.2
      (((eff n l).add (.of_convex (Divisors.smul_mem mθ.1.le holds))).mono (le_of_eq (by push_cast; rw [show (polar H).1 = H.1 from rfl]; module))),
      show thinOf h θ E ≤ _ from (le_add_of_nonneg_right (mul_nonneg mθ.1.le (size_nonneg ..))).trans (deep θ mθ), ← mul_assoc, lθ]
  have shift {n} (l : n ≤ J) : lossAt ((n * 2) • h) (n • (2 • h + L • v)) (Y.all.of (n • L • v) 1) E ≤ cost d (2 * J) * (δ * m) := by
    grw [smul_add, ← mul_smul n 2, lossAt_le (K := 2 * J) nh (.of_nef (nsmul_mem nh _) (nef_of (Robustness.Ranks.nef_sub nh (show n * 2 ≤ J * 2 by omega)))), slight l]
  refine (rest (E := E) (M := coh 0 E) (h := 2 • h + L • v)
    (η := B * η + (cost d (2 * J) + cost d (d + 2) * ((1 + cost d 1) * (Robustness.Hodge.hypersurfaceConstantCost d * cost d (2 + Λ)))) * (δ * m))
    (show 2 • h + L • v - r • (polar H + N • b) ∈ (Y.all.rich H).nef from nef_of (add_mem more o.rest)) (sub_add_sub_cancel _ h.1 U ▸ Divisors.add_mem (u := (2 • h + L • v).1 - h.1) more has)
    (show 2 • h + L • v - L • z ∈ (Y.all.rich H).nef from nef_of (add_mem small nh)) m0 (fun t i => ?_) ⟨?_, ⟨_, 𝟙 _, 𝟙 _, fun n _ => ⟨⟨nofun, nofun, nofun⟩, ?_⟩⟩, fun n i => ?_⟩ ?_ τ (grows more admits)).trans
    (by linarith only [mul_le_mul_of_nonneg_right lδ.le m0])
  · split_ifs with l
    · grw [mul_assoc, ← deep _ ⟨mul_pos i.1 (by positivity), by linarith only [l]⟩]
      exact Prime.Split.gauge_change (κ := thicks Y H) rfl nh wide (by linarith only [one]) i.1.le l E
    have := size_nonneg (2 • h + L • v) E
    grw [gaugeOf, i.2, show thinOf _ t E ≤ _ from thin_le_of (by positivity) fun _ _ _ => loss_le_size nef (.of_abs nef (y := 1) ((abs_of_pos i.1).trans_le i.2)) .., size_le nh wide,
      show size h E ≤ _ from (le_add_of_nonneg_of_le (thin_nonneg ..) (one_mul _).ge).trans (deep 1 (by simp))]
    linarith only
  · constructor
    any_goals exact fun _ => False.elim
    exact thick_iff.1 ((thick_iff.2 near.has.thick).change nh (by positivity) wide)
  · rw [and_self, isoError_eq, show rank (GrMod.Hom.app (𝟙 (coh 0 E)) _) = _ from rank_id _]; exact le_of_eq_of_le (b := 0) (by ring) (by positivity)
  · have := Finset.mem_Icc.1 i
    grw [irreg_le_lossAt, shift (n := n) (by omega), near.irreg _ (Finset.mem_Icc.2 (by omega))]
    exact add_le_add (le_mul_of_one_le_left η0 B1) (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
  obtain ⟨ρ, w⟩ := win ⟨⟨Y.all.rich H, ⟨R⟩⟩, Frame.moves Y H, h, am, thicks Y H⟩
  have sub : Finset.Icc 1 (L' + 1) ⊆ .Icc 1 K := Finset.Icc_subset_Icc_right (by omega)
  have few := Generic.IsNear.rank_le (K := L' + 1) (g := e) ⟨near.has, let ⟨Z, u, v, k⟩ := near.roof; ⟨Z, u, v, (k · <| sub ·)⟩, (near.irreg · <| sub ·)⟩ w L'.lt_succ_self ne
    (nef_of ((Y.all.rich H).nef.smul_mem (x := h - 2 • e) (inv_pos.2 two_pos).le half)) (dead _ (Finset.mem_Icc.2 (by omega)))
  have first (a b s) : isoError ((coh 0 E).act a b s) ≤ lossAt a b s E := le_hasSum (hasSum_lossAt a b s E) 0 fun _ _ => isoError_nonneg _
  have step := (first ..).trans (shift (n := d + 1) (by omega))
  have last := (first ..).trans (lossAt_le (K := d + 2) (b := (d + 1) • (2 • h + L • v) + z) nef (.of_nef (add_mem (nsmul_mem nef _) nz)
    (nef_of (add_mem (add_mem small nh) (Robustness.Ranks.nef_sub (h := z) nz (Nat.one_le_of_lt L0))))) g s)
  have unit := one_nsmul (L • v) ▸ slight (n := 1) (by omega)
  have up {x c} (k : Dom (Y.all.rich H) (x • h) c) := k.of_le nh (y := 2 + Λ)
  have add : loss (2 • h + L • v) g s E ≤ _ + _ * (_ * loss _ (L • v) (Y.all.of (L • v) 1) E) := Robustness.Hodge.loss_add_le (y := .of (Y.all.cen (L • v) 1) (of_mem (L • v) 1))
    (up dv (by simp)) (up two (by linarith only [one])) (up (x := 1) dg.congr (by linarith only [one])) s E
  grw [add, loss_le nh two, light, loss_le nh (.refl wide.nef), unit] at last
  have lies : Y.all.of ((d + 1) • L • v) 1 ∈ Y.all.deg H ((d + 1) • (2 • h + L • v) - ((d + 1) * 2) • h) := by convert of_mem (F := Y.all) ((d + 1) • L • v) 1 using 2; module
  generalize (d + 1) • (2 • h + L • v) = c at step last lies; generalize ((d + 1) * 2) • h = p at step few lies
  have x := rank_sylvester ((coh 0 E).act p c (Y.all.of ((d + 1) • L • v) 1)) ((coh 0 E).act c (c + e) σ)
  grw [act_then lies, show σ * Y.all.of ((d + 1) • L • v) 1 = _ from Subring.mem_center_iff.1 (Y.all.cen ((d + 1) • L • v) 1).2 σ, ← act_then (a := p) (b := p + e) (by simpa),
    rank_comp_le_left, few] at x
  grw [Generic.rank_le_error _ ((coh 0 E).act _ (c + z + g) s), last, act_then (by simpa using of_mem (F := Y.all) z 1), eq, ← act_then (b := c + e) (by simpa), rank_comp_le_left, hB]
  linarith only [x, step, isoError_eq ((coh 0 E).act p c (Y.all.of ((d + 1) • L • v) 1)), rank_le_src ((coh 0 E).act p c (Y.all.of ((d + 1) • L • v) 1))]

end FormsAsCovers.Summit.Strong
