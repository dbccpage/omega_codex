import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.LinearGrowth
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.ComplexFormulaApproximation

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Strong
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Filter Topology Transport Products Products.Lat
open Grand.Limit (Divisors IsConvex)
open Products.Generic (Site)
open FormsAsCovers.Tests.Space (polar)
open FormsAsCovers.Tests.Mods (row)
open FormsAsCovers.Tests.Filtration (of_mem)
open FormsAsCovers.Shear (tw twAdd)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F} {b : Deg H} {K : ℝ}

theorem isPencil_of {e n} {z : Fin 2 → W.Scalar e} {c : Deg H} (h : Divides (W.Y n) (fun j => (z j).1 n) (F.deg e n) c) : IsPencil ((W.Y n).all.axes H) (F.deg e n) :=
  ⟨_, _, rfl, rfl, Generic.noZero_form h⟩

theorem dom_deg {g e : Lat.Point} {Y : X.Over} (l : ∀ i, g i ≤ K * e i) (n) : Dom (Y.all.rich H) (K • F.deg e n) (F.deg g n) :=
  .of_nef (by simpa using! Products.Lat.Frame.convex_sub (F := F) (g := g) (e := g) (s := 0) (t := 1) (fun _ => by rw [zero_mul]; positivity) n) (by simpa only [one_smul] using! Products.Lat.Frame.convex_sub (F := F) (g := g) (s := 1) (by simpa using l) n)

theorem nef_deg {Y : X.Over} (g n) : F.deg g n ∈ (Y.all.rich H).nef := one_smul ℝ (F.deg g n) ▸ (dom_deg (g := g) (by simp) n).nef

variable (F b) in
def HasLongBase : Prop := ∀ ⦃q : ℝ → ℝ → Prop⦄, (∀ c > 0, ∀ᶠ N in atTop, q c N) → ∀ᶠ n in F.𝒰, ∃ c N, q c N ∧ Holds (X := X) (F.deg 1 n) (polar H + N • b) c

variable (S : Site W)

noncomputable abbrev stretch (p : Lat.Point) (n : ι) (i : ℕ) : Deg H := F.deg p n + 2 ^ i • F.deg (S.L.up 1) n + 2 ^ i • F.deg (Dir.slow.by 1) n

theorem deg_legs (t : ℕ) (n) : F.deg (S.L.up t) n = t • F.deg (S.L.up 1) n ∧ F.deg (Dir.slow.by t) n = t • F.deg (Dir.slow.by 1) n := by
  simp [Leg.up, Lat.Frame.deg_by, mul_smul, Nat.cast_smul_eq_nsmul]

set_option maxHeartbeats 1000000 in
theorem HasNorm.eventually_le {𝒯 U a} (norm : HasNorm X 𝒯 U ∅ b a) (a0 : 0 ≤ a) (grows : Grows 𝒯) (late : HasLongBase F b) {e o p : Lat.Point} (pos : 0 ≤ K) (de : ∀ i, e i ≤ K * p i) (near : ∀ i, o i ≤ K * p i)
    (has : ∀ n, IsConvex ((F.deg p n).1 - U)) {κ ε : ℝ} (κ0 : 0 < κ) (ε0 : 0 < ε) (μ : ℝ) : ∀ᶠ n in F.𝒰, ∀ ⦃Q : (W.Y n).Cx H⦄ ⦃s⦄, IsThick Q → Rough.IsTame (F.deg 1 n) κ (μ * W.unit n) Q →
      (∀ m ≤ d, ∀ᶠ i in atTop, row Q (F.deg ((S.add (o + m • p)).far i) n) ≤ s * S.unit n i) → ∀ τ : Test H, (∀ i, (4 ^ i : ℝ) • τ ∈ 𝒯 (stretch S p n i)) →
        |τ (Rough.shift (F.deg (S.g + e) n) Q.obj.chi)| ≤ (a * cost d (2 * K) * (d + 1) ^ 3 * s + ε) * W.unit n := by
  obtain ⟨L, dom⟩ := ([S.g + e, p + 1, S.L.up 1, Dir.slow.by 1].finite_toSet.eventually_all.2 fun g _ => eventually_all.2 fun i => eventually_ge_atTop (g i : ℝ)).exists
  obtain ⟨C, C0, far⟩ := exists_doubles (G := Deg H) d L
  have c₁ := cost_twist_constant_pos d 1; have c₂ := cost_twist_constant_pos d (2 * K); have c₃ := Robustness.Hodge.hypersurfaceConstantCost_pos (r := d)
  have power (c : ℝ) {η : ℝ} (p : 0 < η) : ∃ θ ∈ Set.Ioc (0 : ℝ) (1 / 2), c * θ ^ κ ≤ η := (Eventually.and (Ioc_mem_nhdsGT one_half_pos)
    ((((Real.continuous_rpow_const κ0.le).continuousWithinAt (x := 0)).tendsto.const_mul c).eventually_le_const (by simpa [κ0.ne']))).exists
  obtain ⟨⟨θ, ⟨θ0, θ1⟩, lθ⟩, ⟨δ, δ0, lδ⟩, ξ, ξ0, lξ⟩ := And.intro (power (a * Robustness.Hodge.hypersurfaceConstantCost d * C * μ) (div_pos ε0 three_pos)) <|
    And.intro (exists_pos_mul_lt (div_pos ε0 three_pos) (cost d 1 * C * μ)) (exists_pos_mul_lt (div_pos ε0 three_pos) (a * cost d (2 * K) * (d + 1) ^ 3))
  choose! ω mem lω using fun η => power (1 + cost d 1) (η := η)
  choose! ζ norm using fun (c) (p : 0 < c) => (norm (θ * c) (by positivity) (ω := (ω · * c)) (fun _ q => mul_pos (mem _ q).1 p) δ δ0).exists
  filter_upwards [late norm] with n ⟨c, N, le, holds⟩ Q s thick tame rows τ admits
  have u0 := W.pos n; have c0 := holds.pos
  have x (t : ℕ) : IsPencil ((W.Y n).all.axes H) (t • F.deg (S.L.up 1) n) := (deg_legs S t n).1 ▸ isPencil_of (Products.Lat.Stage.divides_vertex (W := W) F.fastAxis _ n)
  have y (t : ℕ) : IsPencil ((W.Y n).all.axes H) (t • F.deg (Dir.slow.by 1) n) := (deg_legs S t n).2 ▸ isPencil_of (Products.Lat.Stage.divides_vertex (W := W) F.slowAxis _ n)
  obtain ⟨i, small⟩ := (eventually_size_le x y (E := Q) (a := F.deg (S.g + o) n) (h := F.deg p n) (mul_lt_mul_of_pos_right (lt_add_of_pos_right s ξ0) u0) fun m l =>
    (rows m l).mono fun i l => by
      refine le_of_eq_of_le (congrArg _ ?_) (l.trans_eq (by rw [Site.unit]; ring))
      simp only [Site.far, one_mul, Nat.cast_one, Lat.Frame.deg_add, ← (deg_legs S _ n).1, ← (deg_legs S _ n).2, ← Nat.cast_smul_eq_nsmul ℚ≥0 m p, Lat.Frame.deg_smul]
      simp [Nat.cast_smul_eq_nsmul, add_assoc]).exists
  have nef (g) := nef_deg (F := F) (Y := W.Y n) g n
  have legs : 2 ^ i • F.deg (S.L.up 1) n + 2 ^ i • F.deg (Dir.slow.by 1) n ∈ ((W.Y n).all.rich H).nef := add_mem (nsmul_mem (nef _) _) (nsmul_mem (nef _) _)
  have step : stretch S p n i - F.deg p n ∈ ((W.Y n).all.rich H).nef := Set.mem_of_eq_of_mem (by unfold stretch; abel) legs
  replace dom (g m) := dom_deg (F := F) (Y := W.Y n) (e := 1) (K := L) (g := g) (by simpa using dom g m) n
  replace far {μ : (W.Y n).Cx H → ℝ} (m : IsSize μ) : total μ (stretch S p n i + F.deg 1 n) ((tw _ _ (F.deg (S.g + e) n)).obj Q) ≤ C * 4 ^ i * total μ (F.deg 1 n) Q :=
    le_of_eq_of_le (congrArg (total μ · _) (by dsimp only [stretch]; rw [Lat.Frame.deg_add]; abel))
      (far m (by simpa only [one_nsmul] using x 1) (by simpa only [one_nsmul] using y 1) (nef 1) ((List.forall_mem_map (f := (F.deg · n))).2 dom) Q i)
  replace admits := admits i
  change size (stretch S p n i) _ ≤ _ at small
  generalize stretch S p n i = h at step far admits small
  have sizes := far (isSize_row 0); have losses (g x) := far (isSize_lossAt 0 g x)
  simp only [← size_total, ← loss_total] at sizes losses
  have nh : h ∈ ((W.Y n).all.rich H).nef := sub_add_cancel h _ ▸ add_mem step (nef p)
  have nθ := ((W.Y n).all.rich H).nef.smul_mem θ0.le (nef 1)
  have sz := size_nonneg (F.deg 1 n) Q
  have bounded : size (F.deg 1 n) Q ≤ μ * W.unit n := by simpa using (le_add_of_nonneg_left (thin_nonneg ..)).trans (tame 1 (by simp))
  have μ0 := sz.trans bounded
  have thin {θ} (m : θ ∈ Set.Ioc (0 : ℝ) (1 / 2)) : thinAt (F.deg 1 n) θ Q ≤ μ * W.unit n * θ ^ κ :=
    (le_add_of_nonneg_right (mul_nonneg m.1.le sz)).trans (tame θ ⟨m.1, by linarith only [m.2]⟩)
  have steady : Steady ((tw _ _ (F.deg (S.g + e) n)).obj Q) (h + F.deg 1 n) (polar H + N • b) (C * 4 ^ i * (μ * W.unit n)) (ω · * c) (ζ c) := by
    refine ⟨thick_iff.2 ((thick.twist _).tendsto (add_mem nh (nef 1))), sizes.trans (mul_le_mul_of_nonneg_left bounded (by positivity)),
      fun η p _ t m => thin_le_of (by positivity) fun x inj deg => (losses _ _).trans ?_⟩
    grw [loss_le_thin inj deg, Robustness.Hodge.thin_le_thinAt (nef 1) (holds.dom (mem _ p).1.le (.of_abs holds.low ((abs_of_pos m.1).trans_le m.2))) (mem _ p).2, thin (mem _ p)]
    linarith only [mul_le_mul_of_nonneg_right (lω _ p) (show 0 ≤ C * 4 ^ i * (μ * W.unit n) by positivity)]
  have dθ : Dom ((W.Y n).all.rich H) (F.deg 1 n) (θ • F.deg 1 n) := (Dom.of_abs (x := θ) (y := 1) (nef 1) (by rw [abs_of_pos θ0]; linarith only [θ1])).congr
  replace le := le (h := h + θ • F.deg 1 n) ⟨by positivity, holds.low, Set.mem_of_eq_of_mem (by module) (add_mem nh (((W.Y n).all.rich H).nef.smul_mem θ0.le holds.rest))⟩
    (Eq.subst (motive := IsConvex) (by push_cast; abel) (Divisors.add_mem (u := (h - F.deg p n + θ • F.deg 1 n).1) (add_mem step nθ) (has n)))
    (steady.change (add_mem nh (nef 1)) one_pos ((Dom.refl nh).add dθ).congr) (by simp [IsAnnihilatedByEquations]) _ (grows (by rw [add_sub_cancel_left]; exact nθ) admits)
  obtain ⟨z, sec, unit⟩ := (W.Y n).exists_central (U := (θ • F.deg 1 n).1) (by exact nθ)
  have wide := sub_le_iff_le_add'.1 (le_of_abs_le (Robustness.Hodge.abs_size_sub_le (h := h + F.deg 1 n) (q := h) (A := (W.Y n).all.rich H)
    (e := .of ((W.Y n).all.cen (θ • F.deg 1 n) z) (of_mem (θ • F.deg 1 n) _)) (by simpa using! (Dom.zero nh).add dθ) ((Dom.refl nh).add (.zero (nef 1))).congr ((tw _ _ (F.deg (S.g + e) n)).obj Q)))
  have K0 {g : Lat.Point} (l : ∀ i, g i ≤ K * p i) : Dom ((W.Y n).all.rich H) (K • h) (F.deg g n) := (dom_deg l n).mono (smul_sub K h _ ▸ ((W.Y n).all.rich H).nef.smul_mem pos step)
  have back := size_tw (K := 2 * K) nh ((K0 de).sub (K0 near)).congr (a := F.deg e n - F.deg o n) ((tw _ _ (F.deg (S.g + o) n)).obj Q)
  rw [(isSize_size h).iso (twAdd (by simp only [Lat.Frame.deg_add]; abel) Q : _ ≅ (tw _ _ (F.deg (S.g + e) n)).obj Q)] at back
  have slight : loss (h + F.deg 1 n) (θ • F.deg 1 n) ((W.Y n).all.of (θ • F.deg 1 n) z) ((tw _ _ (F.deg (S.g + e) n)).obj Q) ≤ C * 4 ^ i * (μ * W.unit n * θ ^ κ) :=
    (losses _ _).trans (mul_le_mul_of_nonneg_left ((loss_le_thin (U := injective _ H) ⟨_, _, sec, unit, rfl⟩ (of_mem ..)).trans (thin ⟨θ0, θ1⟩)) (by positivity))
  replace wide : size (h + θ • F.deg 1 n) _ ≤ _ := wide.trans (add_le_add back (mul_le_mul_of_nonneg_left slight c₃.le))
  have four : (0 : ℝ) < 4 ^ i := by positivity
  grw [wide, small, LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos four, show _ = Rough.shift _ Q.obj.chi from funext (Transport.Frame.chi_shift Q (F.deg (S.g + e) n))] at le
  refine le_of_mul_le_mul_left (le.trans ?_) four
  linarith only [mul_le_mul_of_nonneg_right (add_le_add (add_le_add lθ lδ.le) lξ.le) (mul_pos four u0).le]

end FormsAsCovers.Summit.Strong
