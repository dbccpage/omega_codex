import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.SlowerModelLevels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ThetaUnits.CauchyFamily
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.FullNorm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Join
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology
open Summit.Transport (Dom IsAmple AreSmall)
open Covers (Cvx cvx)
open Diagonal (IsLarge)
open scoped Grand.Volume
variable {P I : Type} [Divisors P] {d n N : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {S : Robustness.Scale I H} {h : Deg H} {β : Set (P → P)} {a b Δ Δ' ε slack y : ℝ}

theorem deep_le {l : Filter I} {t D} {p : I → Deg H} (k : Summit.Transport.Deep X l t D p a) (le : a ≤ b) : Summit.Transport.Deep X l t D p b := fun _ w ε z =>
  let ⟨J, _, c, θ, x, y, k⟩ := k w ε z
  ⟨J, _, c, θ, x, y, k.mono fun i k _ E f => (k f).trans (by have := Summit.Transport.size_nonneg (p i) E; dsimp only; gcongr)⟩

theorem dom_of {u v : Deg H} (x : Cvx u) (y : Cvx (v - u)) : Dom (X.self.all.rich H) v u := ⟨(y.add (x.add x)).congr (b := v + u), y⟩

theorem full_le [NeZero d] {X₁ : Summit.Model P d} (e : Summit.Model.Shift X₁.self X.self id) {t : Summit.Transport.Test H} {Y : X.Over} {E : Y.Cx H}
    (k : ∀ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R] ⦃E : (X₁.self.all.axes H).Mod R⦄, ExactTestTheory.IsAlong E → |t E.obj.chi| ≤ b * Summit.Transport.size h E) {u g : Deg H}
    (am : IsAmple (X.self.all.rich H) u) (large : IsLarge u.1) (cv : Cvx g) (dom : Dom (X.self.all.rich H) (a • g) h) (fine : Summit.Transport.IsThick E ∧ Summit.Transport.size g E ≤ y) :
    |t E.obj.chi| ≤ |b| * (Summit.Transport.cost d a * y) := by
  have along : ExactTestTheory.IsAlong E := ExactTestTheory.isAlong_of (Y := Y) (h := u) (Diagonal.SheafComparison.Thick.of_isThick fine.1 am large.nonneg) am large
  have same : SameDegrees H H id := ⟨(Tests.Space.polar H).2, 1, one_pos, by simpa using Summit.Transport.convex_zero⟩
  have := k (e.isAlong_cx same ((Covers.shift Y (.refl _)).isAlong_cx same along))
  rw [e.chi_directImage, e.size_directImage, Summit.Model.Shift.chi_directImage, Summit.Model.Shift.size_directImage] at this
  exact le_trans (b := b * Summit.Transport.size h E) this (mul_le_mul (le_abs_self b) ((Summit.Transport.size_le (A := Y.all.rich H) cv dom E).trans
    (mul_le_mul_of_nonneg_left fine.2 (Summit.Transport.cost_twist_constant_pos ..).le)) (Summit.Transport.size_nonneg ..) (abs_nonneg b))

theorem good_mono {F : Factor X} {Z} (k : F.IsGood S h Z β a Δ ε) (x : a ≤ b) (y : Δ ≤ Δ') : F.IsGood S h Z β b Δ' ε :=
  have {h t} (k : F.IsBounded S h Z t a Δ) : F.IsBounded S h Z t b Δ' := ⟨deep_le k.1 x, fun W m z o u p q => deep_le (k.2 W m z o u p q) y⟩
  { k with own := this k.own, moved ρ m := this (k.moved ρ m) }

variable [NeZero d] {Ω : Lin} [World Ω] [Arith Ω] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Polytopes.Ready Ω n} (D : Whole.Data X c)

theorem tendsto_cast : Tendsto ((↑) : ℚ → ℝ) (𝓝[>] 0) (𝓝[>] 0) :=
  Rat.cast_zero (α := ℝ) ▸ Rat.continuous_coe_real.continuousWithinAt.tendsto_nhdsWithin fun _ => (Rat.cast_lt (K := ℝ)).2

theorem eventually_margin : ∀ᶠ j in atTop, ∀ κ > (0 : ℚ), ∀ᶠ r in 𝓝[>] 0, ∀ {H} (p : Whole.PolarisationData D H), p.j = j → p.κ = κ → p.r = r → D.HasMargin (fibre p) p.κ := by
  obtain ⟨⟨C, C0, margin⟩, M, M0, low⟩ := And.intro D.exists_margin (D.low (A := majorant) (IsConvex.isDivisor Divisors.majorant_mem))
  refine margin.mono fun j margin κ κ0 => (tendsto_cast.eventually (Ioc_mem_nhdsGT (show 0 < κ / C / M by positivity))).mono ?_
  rintro r ⟨r0, le⟩ H p rfl rfl rfl
  replace low := low.self_of_nhds 1 (by simp) (p.κ / C / M) (r0.le.trans le)
  rw [div_mul_cancel₀ _ M0.ne'] at low
  refine margin _ κ0 (IsConvex.isDivisor (Divisors.smul_mem r0.le Divisors.majorant_mem))
    (low.mono fun v => le_trans (by simpa using mul_le_mul_of_nonneg_right le (majorant_pos v).le)) p.base.1 fun v => ?_
  have x := p.le.2 v; have y := mul_nonneg p.mem.1.1.le (p.le.1 v)
  dsimp [LinearMap.funLeft] at x ⊢; linarith only [x, y]

theorem tilt_mem (κ k g) : D.tilt κ k g ∈ Deg H := by
  obtain ⟨ψ, e⟩ := D.exists_tilt κ k g
  have neg : D.order (-ψ) = -D.order ψ := funext fun _ => by simp [Whole.Moving.order]
  exact e ▸ ⟨0, by simpa using! (D.x_mem ψ).1, by simpa [neg] using! (D.x_mem (-ψ)).1⟩

variable (c) in
theorem exists_cell {V : Set (GL (Fin n) 𝔸)} (m : V ∈ 𝓝 1) : ∃ K : Set (Blur.Diagonal.Label n), IsCompact K ∧ Subtype.val '' K ⊆ V ∧ {g : c.𝔾 | g.1 ∈ Subtype.val '' K} ∈ 𝓝 1 := by
  obtain ⟨K, near, sub, compact⟩ := Blur.Thick.Embed.exists_compact ((continuous_subtype_val.tendsto (1 : Blur.Diagonal.Label n)) m)
  exact ⟨K, compact, Set.image_subset_iff.2 sub, mem_of_superset ((continuous_subtype_val.subtype_mk fun g : c.𝔾 =>
    show g.1 ∈ Blur.Diagonal.Label n from ⟨Blur.True.special_le (c.le g.2), Blur.True.absDet_special _ (c.le g.2)⟩).tendsto 1 near) fun _ k => ⟨_, k, rfl⟩⟩

theorem weighs_mono [Variety.Consts (Middle.Legs c.toSetup) X.self.Fn] {far T m} {E : Middle.Scene c.toSetup X N far} {U : Middle.Input E T m} {Good v cell u x C t}
    (h : Whole.Weighs U Good v cell u x a C t) (le : a ≤ b) : Whole.Weighs U Good v cell u x b C t := h.imp fun _ => .imp_right fun h j good S B e l r z k =>
  h j good S B e (le.trans l) r z ⟨k.1, k.2, k.3, k.4, k.le.imp fun _ => .imp_right fun k σ s rank sum near =>
    k σ s rank (sum.trans le) fun g m M alike e o i => (near g m M alike e o i).trans le⟩

set_option maxHeartbeats 400000
variable {D} {p : Whole.PolarisationData D H} (good : (D.slowFactor slack).IsGood S h p.Z β a Δ ε)
include good

theorem eventually_small (pos : 0 ≤ ε) (le : 2 * ε ≤ b) : ∀ᶠ i in S.l, AreSmall D.slow.self (S.𝒵 i) (b • (slowLevel p S i).p) := good.small.mono fun i k z m =>
  (k.2 z m).imp_right <| .imp fun _ => .imp_right fun dom => dom.mono <| (((cvx (ample_fibre p)).smul (show 0 ≤ b by linarith only [pos, le])).add
    (p.cZ.smul (show 0 ≤ b * height S i - ε * S.N i by nlinarith only [pos, le, le_height S i, height_pos S i]))).congr
      (b := b • (fibre p + height S i • p.Z) - (ε * S.N i) • p.Z)

theorem eventually_comes (lt : ε < 1) : ∀ᶠ i in S.l, ∀ z ∈ S.𝒵 i, D.footed.Comes (S.N i • p.Z.1 - z) := by
  obtain ⟨_, few⟩ := good.few
  filter_upwards [few, S.top.eventually_gt_atTop 0] with i k pos z m
  obtain ⟨⟨u, a, x⟩, v, b, y⟩ := And.intro (k.2 z m).1.1 (bases_smul p.base (mul_pos (sub_pos.2 lt) pos)).1
  exact ⟨u + v, Divisors.add_mem a b, (D.footed.map.isPull.linear.map_add u v).trans ((congrArg₂ (· + ·) x y).trans (by module))⟩

omit good in
theorem dom_polar (pos : 0 < y) (eq : p.h = y • h) {i} (N0 : 0 ≤ S.N i) {g : Deg H} (more : Cvx (g - (fibre p + height S i • p.Z))) :
    Dom (X.self.all.rich H) ((((1 - p.κ) * y)⁻¹ + 2) • g) (h + S.N i • p.Z) := by
  have κ := sub_pos.2 p.mem.1.2
  have z := (inv_pos.2 (mul_pos κ pos)).le
  have cv : Cvx h := ((cvx p.ample).smul (inv_pos.2 pos).le).congr (by rw [eq, inv_smul_smul₀ pos.ne'])
  refine dom_of (cv.add (p.cZ.smul N0)) <| (((more.smul (add_nonneg z zero_le_two)).add (((p.cQ.smul κ.le).add (p.cZ.smul (height_pos S i).le)).smul z)).add
    (((cvx (ample_fibre p)).smul zero_le_two).add (p.cZ.smul (sub_nonneg.2 (le_height S i))))).congr ?_
  rw [fibre, eq]; match_scalars <;> field_simp <;> ring

variable (large : IsLarge p.h.1) (pos : 0 < y) (eq : p.h = y • h) (w : ℝ)
include large pos eq

theorem exists_norm : ∃ b, ∀ᶠ i in S.l, Diagonal.SheafComparison.HasNorm D.slow (w • S.t i) (slowLevel p S i).p b :=
  good.full.elim fun _ full => ⟨_, ((full.hasNorm w _).and (S.top.eventually_ge_atTop 0)).mono fun i k => k.1 (slowLevel p S i).ample
    (let ⟨t, z, l⟩ := large_fibre large; ⟨t, z, l.trans (smul_le_smul_of_nonneg_left (le_add_of_nonneg_right ((slowFrame S large).base.mem i).1) z.le)⟩)
    (dom_polar pos eq k.2 (Cvx.zero.congr (sub_self _).symm))⟩

theorem exists_limit {J : Type} {𝒰 : Ultrafilter J} {s : J → I} (lim : Tendsto s 𝒰 S.l) {Y : J → X.Over} {E : ∀ q, (Y q).Cx H} {k x : ℝ} (one : 1 ≤ k)
    (fine : ∀ q, Summit.Transport.IsThick (E q) ∧ Summit.Transport.size (k • (p.Q + p.h + S.N (s q) • p.Z)) (E q) ≤ x) : ∃ v, Tendsto (fun q => w * S.t (s q) (E q).obj.chi) 𝒰 (𝓝 v) := by
  obtain ⟨b, full⟩ := good.full
  suffices ∀ᶠ q : J in 𝒰, |S.t (s q) (E q).obj.chi| ≤ |b| * (Summit.Transport.cost d (((1 - p.κ) * y)⁻¹ + 2) * x) from 
    ((isCompact_closedBall (0 : ℝ) (|b| * (Summit.Transport.cost d (((1 - p.κ) * y)⁻¹ + 2) * x))).ultrafilter_le_nhds (𝒰.map fun q => S.t (s q) (E q).obj.chi)
      (tendsto_principal.2 (this.mono fun _ => (mem_closedBall_zero_iff (E := ℝ)).2))).elim
      fun v k => ⟨w * v, Tendsto.const_mul w k.2⟩
  filter_upwards [lim.eventually full, lim.eventually (height_eq S)] with q full e
  have N0 : 0 ≤ S.N (s q) := by linarith only [e, height_pos S (s q)]
  have more : Cvx (k • (p.Q + p.h + S.N (s q) • p.Z) - (fibre p + height S (s q) • p.Z)) := (((p.cQ.add (cvx p.ample)).smul (show 0 ≤ k - (1 - p.κ) by linarith only [one, p.mem.1.1])).add
    (p.cZ.smul (show 0 ≤ k * S.N (s q) - height S (s q) by nlinarith only [e, one, N0]))).congr
  exact full_le D.same (E := E q) full p.ample large (((p.cQ.add (cvx p.ample)).add (p.cZ.smul N0)).smul (zero_le_one.trans one)) (dom_polar pos eq N0 more) (fine q)

end FormsAsCovers.Summit.Robustness.Join
