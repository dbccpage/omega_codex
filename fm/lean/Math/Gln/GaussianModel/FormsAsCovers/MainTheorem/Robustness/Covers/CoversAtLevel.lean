import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.SecondCover

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ

variable {P V : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [AddCommGroup V] [Module Y.Cᵐᵒᵖ V]

variable (X H) in
structure Degrees where
  (p u h : Deg H)
  big : X.IsBig H
  ample : IsAmple (X.self.all.rich H) u
  le : Cvx (p - u)
  near : In 1 p h

namespace Degrees
variable (g : Degrees X H)
theorem cu : Cvx g.u := g.ample.nef
theorem cp : Cvx g.p := (g.cu.add g.le).congr
theorem au (Y : X.Over) : IsAmple (Y.all.rich H) g.u := g.ample
theorem ap (Y : X.Over) : IsAmple (Y.all.rich H) g.p := ample_of g.ample one_pos g.le.congr Y
end Degrees

structure Side (g : Degrees X H) (K T δ η r : ℝ) (ρ : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V) (Γ Ker : Deg H → Submodule Y.Cᵐᵒᵖ V) (M : Y.Mod H) where
  shows : Shows M g.h η ρ Γ Ker (InConvexDegreeRange (T / 4) g.u (K + 2) g.p)
  t : ℝ
  mem : t ∈ Set.Ioo (T - δ) T ∧ T / 2 < t
  Z : Deg H → Submodule Y.Cᵐᵒᵖ V
  image : IsImage ρ r Z
  le (a : Deg H) : Z a ≤ Ker (a + t • g.u)
  near {a : Deg H} : InConvexDegreeRange T g.u K g.u a → Rk (Ker (a + t • g.u)) (Z a) ≤ .ofReal η

variable {g : Degrees X H} {K T δ η r : ℝ} {ρ : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V} {Γ Ker Z : Deg H → Submodule Y.Cᵐᵒᵖ V} {M : Y.Mod H} {a : Deg H}

def Side.toLimitAmbientSpace (S : Side g K T δ η r ρ Γ Ker M) (W : LimitAmbientSpace ρ) (L : Flat fun _ => M) : Side g K T δ η r W.act (W.sub <| Γ ·) (W.sub <| Ker ·) (Over.spread L.mod) :=
  ⟨(S.shows.nonempty_shows_limitAmbientSpace g.big W L).some, S.t, S.mem, _, S.image.isImage_limitAmbientSpace g.big W, fun a => W.p.mono fun _ => S.le a, fun w => (W.Rk_le ..).trans (S.near w)⟩

theorem IsImage.len {o} (k : IsImage ρ r Z o) (c : Cvx a) : Rk (Z a) ⊥ ≤ .ofReal (r * X.vol a) ∧ (o → Rk (Z a) ⊥ = .ofReal (r * X.vol a)) := by
  obtain ⟨E, size, -, e, inj, eq⟩ := k
  rw [eq a c, Rk.closure_left, ← size a c, Sheaf.size, ENNReal.ofReal_toReal (E.finite a)]
  exact ⟨le_self_add.trans (Rk.range_add_ker _).le, fun h => by simpa [LinearMap.ker_eq_bot.2 (inj h c)] using! Rk.range_add_ker (e.val a)⟩

theorem Shows.reach (S : Shows M g.h η ρ Γ Ker (InConvexDegreeRange (T / 4) g.u (K + 2) g.p)) {o r' t θ ε} {n : ℕ} (free : IsImage ρ r Γ o) (image : IsImage ρ r' Z)
    (ex : ∀ 𝔸, Transport.Same (Y.all.axes H) 𝔸 → ∀ a, In (K + 2 + 1) g.p a → In (K + 2 + 1) g.p (a + (d + 1) • 𝔸.h) → IsExactAt 𝔸 M a) (n0 : 0 < (n : ℝ)) (many : d * K / n ≤ T / 4)
    (mt : t ∈ Set.Icc (T / 2) 2) (mθ : θ ∈ Set.Ioo 0 T) (small : 2 ^ (d + 1) * .ofReal η ≤ ε) (base : Rk (Ker (θ • g.u + t • g.u)) (Z (θ • g.u)) ≤ ε) (w : InConvexDegreeRange T g.u K g.u a) (K0 : 0 ≤ K) :
    Rk (Ker (a + t • g.u)) (Z a) ≤ (d + 2) ^ n * ε := by
  obtain ⟨e, am, rfl⟩ : ∃ e, IsAmple (Y.all.rich H) e ∧ θ • g.u + (n : ℝ) • e = a :=
    ⟨_, (ample_of (a := a - θ • g.u) g.ample (sub_pos.2 mθ.2) w.low.congr Y).smul (inv_pos.2 n0), by rw [smul_inv_smul₀ n0.ne', add_sub_cancel]⟩
  have ce : Cvx e := am.nef
  have T0 : 0 < T / 4 := by linarith [mθ.1, mθ.2]
  have short : Cvx ((K / n) • g.u - e) := ((w.high.add (g.cu.smul mθ.1.le)).smul (inv_pos.2 n0).le).congr (by match_scalars <;> field_simp <;> ring)
  have cv (k : ℕ) : Cvx (θ • g.u + (k : ℝ) • e) := (g.cu.smul mθ.1.le).add (ce.smul k.cast_nonneg)
  suffices ∀ k ≤ n, Rk (Ker (θ • g.u + (k : ℝ) • e + t • g.u)) (Z (θ • g.u + (k : ℝ) • e)) ≤ (d + 2) ^ k * ε from this n le_rfl
  intro k l
  induction k with
  | zero => simpa using base
  | succ k ih =>
    obtain ⟨b, eb⟩ : ∃ b, b = θ • g.u + (k : ℝ) • e + t • g.u - d • e := ⟨_, rfl⟩
    have win (i) (m : i ≤ d + 1) : InConvexDegreeRange (T / 4) g.u (K + 2) g.p (b + i • e) := by
      rify at l m; subst eb
      exact ⟨((((cv (k + i)).add (short.smul d.cast_nonneg)).add (g.cu.smul (sub_nonneg.2 mt.1))).add (g.cu.smul (sub_nonneg.2 many))).congr,
        (((w.high.add (g.le.smul (x := K + 2) (by linarith))).add (g.cu.smul (sub_nonneg.2 mt.2))).add (ce.smul (x := n - k + d - i) (by linarith))).congr⟩
    have inside (i m) := (In.of (cvx (ample_of g.ample T0 (win i m).low Y)) (win i m).high).add g.near
    have key := S.step (𝔸 := am.axes) (a := b) free ce (ample_of g.ample T0 (win 0 zero_le).low.congr Y)
      (isExactAt_twist (ex _ inferInstance _ (inside 0 zero_le).congr ((inside _ le_rfl).congr (by rw [am.axes_h]; module)))) win
    rw [show b + (d + 1) • am.axes.h = θ • g.u + ((k + 1 : ℕ) : ℝ) • e + t • g.u by rw [am.axes_h, eb]; module, show b + d • am.axes.h = _ from eb ▸ sub_add_cancel ..] at key
    refine (Rk.triangle ..).trans ((add_le_add (key.trans small) ((Rk.iSup_le_sum ..).trans (Finset.sum_le_sum fun i _ => (Rk.map_left ..).trans_le
      ((Rk.anti_right (image.maps (cv k) (cv _) ?_)).trans (ih (by omega)))))).trans ?_)
    · exact value_mem (by convert am.axes.mem i using 2; rw [am.axes_h]; module)
    rw [Fin.sum_const, nsmul_eq_mul]
    exact (add_le_add (le_mul_of_one_le_left' (one_le_pow₀ (n := k) (le_add_left one_le_two : (1 : ℝ≥0∞) ≤ d + 2))) le_rfl).trans_eq (by push_cast; ring)

variable (X) in
set_option maxHeartbeats 800000 in
theorem exists_side (K0 : 0 ≤ K) : ∀ᶠ K' in atTop, ∀ {ω T η}, Tendsto ω (𝓝[>] 0) (𝓝 0) → T ∈ Set.Ioc 0 1 → 0 < η → ∀ s, ∃ η₁ ∈ Set.Ioc 0 η, ∀ m > 0, ∃ m' > 0,
    ∀ {Y : X.Over} {H} (g : Degrees X H) {V : Type} [AddCommGroup V] [Module Y.Cᵐᵒᵖ V] {ρ : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V} {Γ : Part H ρ} {M : Y.Mod H} {𝒵 δ} (φ : Γ.mod ⟶ M.twist g.h)
      (W : LimitAmbientSpace ρ) (L : Flat fun _ => M), 0 < δ → IsDeep g.p K' ω 𝒵 M s → Γ.IsFree (m / X.vol g.u) → (∀ a, InConvexDegreeRange (T / 4) g.u (K + 2) g.p a → Rk ⊤ (φ.app a).hom.range ≤ .ofReal η₁) →
      Nonempty (Side g K T δ η (m' / X.vol g.u) W.act (W.sub <| Γ.row ·) (fun a => W.sub (Rk.closure ((Part.ker φ).row a))) (Over.spread L.mod)) := by
  filter_upwards [eventually_ge_atTop (676 * (K + 2 + 1)), eventually_ge_atTop (2 * (K + 3 + d))] with K' far near ω T η lim ⟨T0, T1⟩ η0 s
  obtain ⟨n, n0, many⟩ := ((tendsto_natCast_atTop_atTop.eventually_gt_atTop (0 : ℝ)).and ((tendsto_const_div_atTop_nhds_zero_nat (d * K)).eventually_le_const (div_pos T0 four_pos))).exists
  obtain ⟨ε, ε0, tiny⟩ := exists_pos_mul_lt η0 ((d + 2) ^ n * 3)
  obtain ⟨η₁, small, z, le⟩ := ((((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (2 ^ (d + 1) : ℝ)).eventually_le_const (u := 3 * ε) (by simpa)).and (Ioc_mem_nhdsGT (lt_min η0 ε0))).exists
  refine ⟨η₁, ⟨z, le.trans (min_le_left ..)⟩, fun m m0 => ?_⟩
  obtain ⟨θ, close, θ0, θT⟩ := ((((tendsto_deepModuleThinness lim d (K + 3 + d) s).add (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto'
    (f := fun θ : ℝ => m * ((T + θ / 2) ^ d - (T - θ / 2) ^ d)) (by fun_prop) 0 0 (by simp)))).eventually_le_const (u := ε) (by simpa)).and (Ioo_mem_nhdsGT T0)).exists
  obtain ⟨m', m'0, large⟩ := ((eventually_gt_atTop 0).and (((tendsto_const_nhds (x := (m * (T + θ / 2) ^ d) ^ 2)).div_atTop
    (tendsto_id.atTop_mul_const (pow_pos (half_pos θ0) d))).eventually_le_const ε0)).exists
  refine ⟨m', m'0, fun {Y H} g V _ _ ρ Γ M 𝒵 δ φ W L δ0 deep free onto => ?_⟩
  have pos := vol_pos g.big g.ample
  have vol (m) {x : ℝ} (z : 0 ≤ x) : m / X.vol g.u * X.vol ↑(x • g.u) = m * x ^ d := by rw [Submodule.coe_smul, X.vol_smul g.cu z]; field_simp
  obtain ⟨S₁⟩ := free.shows g.big φ fun a w => ⟨ample_of g.ample (div_pos T0 four_pos) (InConvexDegreeRange.low w) Y, onto a w⟩
  obtain ⟨S⟩ := S₁.nonempty_shows_limitAmbientSpace g.big W L
  obtain ⟨x, mx, xT⟩ := exists_between (max_lt (sub_lt_self T δ0) (sub_lt_self T (half_pos θ0)))
  rw [max_lt_iff] at mx
  have x0 : 0 < x := by linarith
  obtain ⟨t, ⟨xt, tT⟩, Z, image, sub, long⟩ := free.exists_second g.big (Part.ker φ) (fun _ => Submodule.map_subtype_le ..) W (g.au Y) x0.le xT (half_pos θ0) (div_pos m'0 pos)
  refine ⟨S.mono (le.trans (min_le_left ..)) fun _ => id, t, ⟨⟨by linarith, tT⟩, by linarith⟩, Z, image, sub, fun w => (S.reach (θ := θ / 2) (ε := .ofReal (3 * ε)) (free.image.isImage_limitAmbientSpace g.big W) image
    (fun _ _ _ => (deep.mono (g.ap Y) far).exactAt_next (g.ap Y) (by linarith) L) n0 many ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (le_trans (by simp [ENNReal.ofReal_mul, ENNReal.ofReal_pow]) (ENNReal.ofReal_le_ofReal small)) ?_ w K0).trans (le_trans ?_ (ENNReal.ofReal_le_ofReal tiny.le))⟩
  swap
  · rw [mul_assoc, ENNReal.ofReal_mul (p := (d + 2) ^ n) (by positivity), ENNReal.ofReal_pow (by positivity)]; simp [ENNReal.ofReal_add]
  replace sub := sub ((θ / 2) • g.u)
  rw [← add_smul] at sub ⊢
  have y0 : 0 < θ / 2 + t := by linarith
  have win {y} (a : x ≤ y) (b : y ≤ 2) : InConvexDegreeRange (T / 4) g.u (K + 2) g.p (y • g.u) :=
    ⟨(g.cu.smul (x := y - T / 4) (by linarith)).congr, ((g.le.smul (x0.le.trans a)).add (g.cp.smul (x := K + 2 - y) (by linarith))).congr⟩
  have inside {y} (a : x ≤ y) (b : y ≤ 2) : In (K + 3 + d) g.p (y • g.u + g.h) :=
    ((In.of (g.cu.smul (x0.le.trans a)) (win a b).high).add g.near).mono g.cp (by linarith [d.cast_nonneg (α := ℝ)])
  have eq : x • g.u + g.h + (θ / 2 + t - x) • g.u = (θ / 2 + t) • g.u + g.h := by module
  have diff := ((deep.mono (g.ap Y) near).thin (g.ap Y) (θ := θ) (by linarith) (inside le_rfl (by linarith)) (eq ▸ inside (by linarith) (by linarith)) ⟨θ0, by linarith⟩
    (g.cu.smul (x := θ / 2 + t - x) (by linarith)) ((g.le.smul θ0.le).add (g.cu.smul (x := θ / 2 - t + x) (by linarith))).congr).2
  have one := (Rk.triangle _ _ ⊥).trans (add_le_add (S₁.len ((g.au Y).smul x0)).1 (Rk.closure_left ..).le)
  have two := add_le_add (add_le_add ((S.len ((g.au _).smul y0)).2 (win (by linarith) (by linarith))) (le_refl (Rk (W.sub (Rk.closure ((Part.ker φ).row ((θ / 2 + t) • g.u)))) (Z ((θ / 2) • g.u))))) long
  rw [add_assoc (ENNReal.ofReal η₁), add_assoc (ENNReal.ofReal η₁), Rk.add_of_le (S.le ((g.au _).smul y0)) sub, Rk.add_of_le (sub.trans (S.le ((g.au _).smul y0))) bot_le] at two
  replace two := two.trans (add_le_add le_rfl ((W.Rk_le _ _).trans' (W.p.Rk_bot _).ge))
  rw [free.len (g.cu.smul y0.le), vol m y0.le, free.dim (g.cu.smul (by linarith)), vol m (by linarith), vol m' (half_pos θ0).le, ← ENNReal.ofReal_add z.le (by positivity)] at two
  obtain ⟨f, -⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top two)
  replace two := ENNReal.toReal_le_of_le_ofReal (by positivity) two
  rw [ENNReal.toReal_add f ENNReal.ofReal_ne_top, ENNReal.toReal_add (ENNReal.add_ne_top.1 f).1 (ENNReal.add_ne_top.1 f).2, ← Model.dim, dim_next, ENNReal.toReal_ofReal'] at two
  replace two := two.trans' (add_le_add le_rfl (le_max_left ..))
  replace one := ENNReal.toReal_le_add one (deep.finite _) ((Part.ker φ).ne_top _ _)
  rw [← Part.dim_mod, ← Part.dim_mod, ← Model.dim, free.dim (g.cu.smul x0.le), vol m x0.le] at one
  rw [eq] at diff
  have up : m * (θ / 2 + t) ^ d ≤ m * (T + θ / 2) ^ d := by gcongr m * ?_ ^ d; linarith
  have down : m * (T - θ / 2) ^ d ≤ m * x ^ d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) mx.2.le d) m0.le
  dsimp only [id] at large
  exact (ENNReal.le_ofReal_iff_toReal_le (ENNReal.add_ne_top.1 f).2 (by positivity)).2 (by linarith [(abs_le.1 diff).1, min_le_right η ε])

end FormsAsCovers.Summit.Robustness.Covers
