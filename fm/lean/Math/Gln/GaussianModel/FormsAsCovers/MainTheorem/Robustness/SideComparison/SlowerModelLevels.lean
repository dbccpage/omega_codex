import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.SmallPolarisationMultiple
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ComparabilityHypothesis
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.Degrees
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.ExactSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.GoodFactorHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ExactForm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.BoundTransfer
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.DeterminantBound

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Join
open GaussianFoundations GaussianFoundations.Galois Grand Grand.Limit Filter Topology Set
open FormsAsCovers.Summit.Transport (cost cost_twist_constant_pos AreSmall IsAmple Dom)
open Summit.Diagonal (IsLarge)
open Covers (Cvx)
open scoped Pointwise

variable {P I : Type} [Divisors P] {d n : ℕ} [NeZero d] {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready L n} {D : Whole.Data X c} {H : (convex P).Convex}

theorem deep_congr {l : Filter I} {p p' : I → Deg H} {t 𝒵 𝒵' a} (k : Transport.Deep X l t 𝒵 p a) (e : ∀ᶠ i in l, 𝒵 i = 𝒵' i ∧ p i = p' i) : Transport.Deep X l t 𝒵' p' a := fun _ w ε z =>
  let ⟨J, _, b, θ, x, y, k⟩ := k w ε z
  ⟨J, _, b, θ, x, y, (k.and e).mono fun _ k => by rw [← k.2.1, ← k.2.2]; exact k.1⟩

theorem settles_div {P₀ : Type} [Divisors P₀] {d₀} {X₀ : Summit.Model P₀ d₀} {pull U} {f : X₀.Hom X pull} {l : Filter I} {V : I → Compare.Level X pull U} {t o} {a B ε : ℝ}
    (h : Compare.HasNearQuotientTests f l V t o a 0) (pos : 0 < B) (le : a ≤ B) (ε0 : 0 ≤ ε) : Compare.HasNearQuotientTests f l V (B⁻¹ • t) o 1 ε := by
  intro κ 𝓚 _ s lim Y F Q T b η m η0 deep akin even good
  filter_upwards [h lim η0 deep akin even good, good] with j h good
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg ε0 ((Transport.size_nonneg ..).trans (good.2 true).2.2.2.2))
  simp only [Transport.value, Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 pos), inv_mul_le_iff₀ pos] at h ⊢
  exact h.trans (by linear_combination η * le)

section
variable (p : Whole.PolarisationData D H) (S : Robustness.Scale I H)

abbrev fibre : Deg H := (1 - p.κ : ℝ) • (p.Q + p.h)

def height (i : I) : ℝ := max 1 (S.N i - 1)

theorem height_pos (i) : 0 < height S i := lt_max_of_lt_left one_pos
theorem height_eq : ∀ᶠ i in S.l, height S i = S.N i - 1 := (S.top.eventually_ge_atTop 2).mono fun _ _ => max_eq_right (by linarith)
theorem le_height (i) : S.N i ≤ 2 * height S i := by linarith [show 1 ≤ height S i from le_max_left .., show _ ≤ height S i from le_max_right ..]

theorem ample_fibre : IsAmple (D.slow.self.all.rich H) (fibre p) :=
  let ⟨δ, z, (l : IsConvex (p.h - δ • (convex P).polar H).1)⟩ := p.ample
  IsAmple.smul (show IsAmple (D.slow.self.all.rich H) (p.Q + p.h) from ⟨δ, z, show Cvx (p.Q + p.h - δ • (convex P).polar H) from (p.cQ.add (Cvx.of l)).congr⟩) (sub_pos.2 p.mem.1.2)

abbrev slowLevel (i : I) : Compare.Level D.slow D.footed.pull (fibre p).1 :=
  ⟨H, fibre p, height S i • p.Z, ⟨height S i • p.base.1.choose, Divisors.smul_mem (height_pos S i).le p.base.1.choose_spec.1⟩, S.𝒵 i, rfl,
    (congrArg (height S i • ·) p.base.1.choose_spec.2).symm.trans (D.footed.map.isPull.linear.map_smul ..).symm, (ample_fibre p).nef, ⟨p.big.1, p.big.2, p.big.3⟩,
    (ample_fibre p).add (p.cZ.smul (height_pos S i).le)⟩

theorem bases_smul {Z} {x : ℝ} (m : Z ∈ D.bases) (pos : 0 < x) : x • Z ∈ D.bases :=
  let ⟨⟨v, cv, e⟩, a, z, l⟩ := m
  ⟨⟨x • v, Divisors.smul_mem pos.le cv, (D.footed.map.isPull.linear.map_smul ..).trans (congrArg _ e)⟩, a / x, div_pos z pos, by rwa [smul_smul, div_mul_cancel₀ _ pos.ne']⟩

theorem cone_of_bases {Z} (m : Z ∈ D.bases) : Z ∈ D.footed.map.base.cone :=
  let ⟨v, cv, e⟩ := m.1; ⟨v, ⟨cv, fun q => let ⟨x, k⟩ := D.footed.onto q; (Whole.Data.nonneg m x).trans_eq (by rw [← e, k])⟩, e⟩

variable {p} (large : IsLarge p.h.1)
include large

theorem large_fibre : IsLarge (fibre p).1 :=
  let ⟨a, z, l⟩ := large; have κ := sub_pos.2 p.mem.1.2
  ⟨a / (1 - p.κ), div_pos z κ, l.trans (by
    rw [Submodule.coe_smul, smul_smul, div_mul_cancel₀ _ κ.ne']; exact smul_le_smul_of_nonneg_left (le_add_of_nonneg_left fun x => c.Θ.Q_nonneg _ _ (D.pr x)) z.le)⟩

theorem row_injective (i) : Function.Injective (slowLevel p S i).row := fun a b e => by
  obtain ⟨k, k0, l⟩ := large_fibre large
  have z := height_pos S i
  replace e x : (a.1 - b.1) * (fibre p).1 x = (b.2 - a.2) * height S i * p.Z.1 x := by
    have k := (show a.1 * (fibre p).1 x + a.2 * (height S i * p.Z.1 x) = b.1 * (fibre p).1 x + b.2 * (height S i * p.Z.1 x) from congr($(e).1 x))
    linear_combination k
  have first : a.1 = b.1 := by
    by_contra ne
    obtain ⟨y, y0, le⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (k * ((b.2 - a.2) * height S i / (a.1 - b.1))))).exists
    have big : X.IsBig p.Z := IsLarge.isBig ⟨y, y0, fun x => (l x).trans (le_of_eq_of_le (by
      have := sub_ne_zero.2 ne; change k * _ = _; field_simp; linear_combination e x) (mul_le_mul_of_nonneg_right le (Whole.Data.nonneg p.base x)))⟩ p.cZ le_rfl
    obtain ⟨C, order⟩ := Whole.Data.hasOrder p.base (A := 0) .zero
    obtain ⟨T, one, far⟩ := ((eventually_ge_atTop 1).and (eventually_gt_atTop (C / X.vol p.Z))).exists
    specialize order T one
    have := big.3; have := D.dim.1; have := NeZero.pos (2 * frank n - 2)
    grw [zero_add, X.vol_smul p.cZ (zero_le_one.trans one), ← pow_le_pow_right₀ one (show D.fibration.e + 1 ≤ d by omega), pow_succ, mul_assoc, mul_comm C] at order
    exact ((div_lt_iff₀ big.3).1 far).not_ge (le_of_mul_le_mul_left order (by positivity))
  obtain ⟨⟨q⟩, y, y0, le⟩ := And.intro (Divisors.nonempty D.footed.Q) p.base.2
  obtain ⟨x, same⟩ := D.footed.onto q
  have pos : 0 < p.Z.1 x := pos_of_mul_pos_right ((majorant_pos q).trans_le ((same _).ge.trans (le x))) y0.le
  exact Prod.ext first (Eq.symm (by simpa [first, z.ne', pos.ne', sub_eq_zero] using e x))

def slowFrame : Frame D.footed.map (slowLevel p S) :=
  have up := (large_fibre large).nonneg; have base i := bases_smul p.base (height_pos S i)
  { proper i := ⟨up, ⟨Whole.Data.nonneg (base i), (base i).1.convex⟩, row_injective S large i,
      let ⟨t, l, z⟩ := (((large_fibre large).eventually_le H.2).and (eventually_gt_atTop 0)).exists
      ⟨t⁻¹, inv_pos.2 z, le_add_of_le_of_nonneg ((inv_smul_le_iff_of_pos z).2 l) (Whole.Data.nonneg (base i))⟩⟩
    large := large_fibre large
    B := D.exact
    base := D.isBase fun i => ⟨Whole.Data.nonneg (base i), le_add_of_nonneg_left up⟩
    toric i := (slowLevel p S i).base.symm ▸ D.isToric (slowLevel p S i).z.2
    cleared i := (slowLevel p S i).base.symm ▸ D.areCleared (slowLevel p S i).z.2 ((slowLevel p S i).base ▸ base i)
    F := D.outline.shape.rest ()
    one := one_mem (D.outline.shape.rest ())
    turns := D.turns }
end

set_option maxHeartbeats 1600000 in
variable (D) in
theorem exists_settled (slack m a : ℝ) (o : ℕ) : ∀ᶠ B : ℝ in atTop, ∀ᶠ ε₀ : ℝ in 𝓝[>] 0, ∀ᶠ j in atTop, ∀ᶠ H in Summit.Fibres.polars P, ∀ ⦃h : Deg H⦄, IsLarge h.1 → h.1 ≤ m • majorant →
    ∀ y > (0 : ℝ), ∀ κ : ℚ, ∃ Δ > 0, ∀ p : Whole.PolarisationData D H, p.j = j → p.κ = κ → (p.κ : ℝ) ≤ 1 / 2 → p.h = y • h → D.footed.IsInner p.Z → ∀ ⦃I : Type⦄ (S : Robustness.Scale I H) ⦃β⦄,
      (D.slowFactor slack).IsGood S h p.Z β a Δ ε₀ → ∀ z : I → Deg H, (∀ i, S.𝒵 i = {(z i).1}) →
        Transport.Deep D.slow S.l (B⁻¹ • S.t) S.𝒵 (fun i => fibre p + height S i • p.Z) 1 ∧ ∀ ε ≥ 0, Compare.HasNearQuotientTests D.footed.map S.l (slowLevel p S) (B⁻¹ • S.t) o 1 ε := by
  obtain ⟨N, w, K, N0, footed⟩ := Diagonal.exists_footed d
  obtain ⟨C, C0, settles⟩ := Robustness.Exact.exists_settles d o w
  obtain ⟨x, x0, settles, x1⟩ := (settles.and (eventually_le_nhds one_pos)).exists_gt
  obtain ⟨f, frames⟩ := (Transport.Frame.exists_rounds d (2 / x)).exists
  obtain ⟨A, A0, A', β, near, has⟩ := D.exists_has (m := max 1 m) D.toSlow (D.slowFactor slack) rfl (by positivity) one_half_pos
  have one : 1 ∈ β := (le_inf (tendsto_iff_comap.1 (by simpa using tendsto_pure_nhds (fun g : FormsAsCovers.Cover.Model.Special n => resGL n g.toGL) 1)) (by simp) : pure 1 ≤ D.small) near
  have c₁ := cost_twist_constant_pos d 1; have c₂ := cost_twist_constant_pos d (2 / x); have f1 := frames.1; have c₃ := Hecke.one_le_supportFrameCostConst (d := d)
  obtain ⟨b, b0, eb⟩ : ∃ b > 0, f * cost d (2 / x) * (1 * cost d 1 * (A * (2 * (cost d 1 * max 1 a) + 1))) = b := ⟨_, by positivity, rfl⟩
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (cost d 1 * b), eventually_ge_atTop (C * (|K| * b))] with B B0 l₁ l₂
  filter_upwards [Ioc_mem_nhdsGT (show 0 < (Hecke.supportFrameCostConst d)⁻¹ by positivity), Ioc_mem_nhdsGT (show 0 < f⁻¹ * (x / 2) by positivity),
    Ioc_mem_nhdsGT (show 0 < (N : ℝ)⁻¹ * (x / 2) by positivity)] with ε ⟨ε0, e₁⟩ ⟨_, e₂⟩ ⟨_, e₃⟩
  filter_upwards [has] with j has
  have := D.countable
  filter_upwards [eventually_countable_forall.2 fun i => Summit.Fibres.polars_mem (P := P) (u := D.zeros i) (Submodule.subset_span
    (Divisors.sup_mem (D.half.pull (Polytopes.isHull_hull D.shtukas.units (c.Θ.finite _).smul_set (c.Θ.nonempty _).smul_set _).convex) IsConvex.zero))] with H deg h large top y y0 κ
  obtain ⟨Δ, Δ0, tiny⟩ := exists_pos_mul_lt one_pos (|A' ((1 - κ) * y)| * 2)
  refine ⟨Δ, Δ0, fun p ej eκ half eh inner I S _ good z single => ?_⟩
  subst ej eκ
  have κ := sub_pos.2 p.mem.1.2; have am := ample_fibre p; have cU : Cvx (fibre p) := am.nef; have big : D.slow.IsBig H := ⟨p.big.1, p.big.2, p.big.3⟩
  have wide := large_fibre (p := p) (let ⟨t, z, l⟩ := large; ⟨t / y, div_pos z y0, by rwa [eh, Submodule.coe_smul, smul_smul, div_mul_cancel₀ _ y0.ne']⟩)
  have small {u v : ℝ} {ν : I → ℝ} (a : 0 ≤ u) (b : 0 ≤ v) (le : ∀ i, 0 ≤ S.N i → ε * S.N i ≤ u * v * ν i) : ∀ᶠ i in S.l, AreSmall D.slow.self (S.𝒵 i) (u • v • (fibre p + ν i • p.Z)) :=
    (good.small.and (S.top.eventually_ge_atTop 0)).mono fun i k g m => (k.1.2 g m).imp_right (.imp fun _ => .imp_right fun dom =>
      dom.mono (show Cvx (u • v • (fibre p + ν i • p.Z) - (ε * S.N i) • p.Z) from ((cU.smul (mul_nonneg a b)).add (p.cZ.smul (sub_nonneg.2 (le i k.2)))).congr))
  have below {u} (z : 0 ≤ u) (l : ε ≤ u * (x / 2)) i (_ : 0 ≤ S.N i) : ε * S.N i ≤ u * x * height S i := by grw [l, le_height]; linarith only
  have deep := (has 1 one 1 one _ (mul_pos κ y0) (S := S) (h := h) (Z := p.Z) (u := fibre p) (a := max 1 a) (z := 0) ⟨Whole.Data.deep_le good.own.deep (le_max_right ..), good.own.boundary⟩
    (by positivity) Δ0 big deg (by
      obtain ⟨δ, z, (l : IsConvex (p.h - δ • (convex P).polar H).1)⟩ := p.ample
      rw [← inv_smul_smul₀ y0.ne' h, ← eh]; exact IsAmple.smul ⟨δ, z, l⟩ (inv_pos.2 y0)) le_rfl
    ⟨large.nonneg, fun v => (top v).trans (by
      simpa [mul_add] using mul_le_mul (le_max_right 1 m) (le_add_of_nonneg_right (majorant_pos (D.turn 1 v)).le) (majorant_pos v).le (by positivity))⟩ p.base
    ⟨wide.nonneg, show Cvx (fibre p - ((1 - p.κ) * y) • h) from (p.cQ.smul κ.le).congr (by rw [fibre, eh]; module), by
      have k : Cvx (fibre p - (1 / 2 : ℝ) • p.Q) := ((p.cQ.smul (sub_nonneg.2 half)).add ((Cvx.of p.ample.nef).smul κ.le)).congr
      rw [show resGL n (1 : FormsAsCovers.Cover.Model.Special n).toGL • c.Θ.Φ p.j = c.Θ.Φ p.j by simp]; exact k⟩
    ((good.small.and (small (u := (Hecke.supportFrameCostConst d)⁻¹) (v := 1) (ν := S.N) (by positivity) zero_le_one fun i z => by grw [mul_one (Hecke.supportFrameCostConst d)⁻¹, e₁])).mono fun i k => ⟨k.1.1, by simpa only [one_smul] using k.2⟩)).deep
  replace deep : Transport.Deep D.slow S.l S.t S.𝒵 (fun i => x • (fibre p + height S i • p.Z)) b := by
    have long := Fine.deep_more (h' := fun i => (2 / x) • x • (fibre p + height S i • p.Z)) (Whole.Data.deep_le deep (b := A * (2 * (cost d 1 * max 1 a) + 1)) (by grw [← mul_assoc _ 2 Δ, tiny]))
      ((S.top.eventually_ge_atTop 0).mono fun i z => ⟨cU.add (p.cZ.smul z), by
        rw [smul_smul (2 / x), div_mul_cancel₀ _ x0.ne']; exact (cU.add (p.cZ.smul (sub_nonneg.2 (le_height S i)))).congr⟩) (by positivity) one_pos le_rfl
    rw [one_smul] at long
    have same : ∀ᶠ i in S.l, {g ∈ S.𝒵 i | AreSmall D.slow.self (S.𝒵 i) (f⁻¹ • x • (fibre p + height S i • p.Z))} = S.𝒵 i :=
      (small (u := f⁻¹) (by positivity) x0.le (below (by positivity) e₂)).mono fun _ k => sep_eq_self_iff_mem_true.2 fun _ _ => k
    exact eb ▸ deep_congr (Far.Short.deep_shorter (deep_congr long (same.mono fun _ e => ⟨e.symm, rfl⟩)) ((one_le_div x0).2 (x1.trans one_le_two)) frames (fun _ => big)
      (fun i => (slowLevel p S i).ample.smul x0) (fun _ g m => m.2 g m.1) (by positivity)) (same.mono fun _ e => ⟨e, rfl⟩)
  refine ⟨Fine.deep_more deep (.of_forall fun i => have k := cU.add (p.cZ.smul (height_pos S i).le); ⟨k.smul x0.le, (k.smul (sub_nonneg.2 x1)).congr⟩) b0.le (inv_pos.2 B0)
    (by rwa [mul_assoc, inv_mul_le_one₀ B0]), fun _ => settles_div ?_ B0 l₂⟩
  rw [← mul_zero (C * (|K| * b))]
  refine settles x0 D.inscribes (wide.isBig cU le_rfl) wide (.of_forall fun i => D.hasVertices _ (bases_smul p.base (height_pos S i)) (inner.smul (height_pos S i).le)) (by positivity) le_rfl ?_
  have grows i : x / 2 * S.N i ≤ x * height S i := by grw [le_height]; linarith only
  have main := footed D.footed (V := fun i => Robustness.Exact.scaled D.footed.map x0 (slowLevel p S i)) (g := fun i (_ : Unit) => z i) (t := S.t) (l := S.l) (𝓜 := D.small.map D.turn) (a := b)
    (E := fun i => ⟨(x * height S i) • p.Z.1, cone_of_bases (bases_smul p.base (mul_pos x0 (height_pos S i)))⟩)
  have large : IsLarge (x • (fibre p).1) := let ⟨t, z, l⟩ := wide; ⟨t / x, div_pos z x0, by rwa [smul_smul, div_mul_cancel₀ _ x0.ne']⟩
  specialize main large (Whole.Data.tendsto_deep p.base (tendsto_atTop_mono grows (S.top.const_mul_atTop (half_pos x0))) fun _ => rfl) (by
      filter_upwards [good.small, good.few.choose_spec, S.top.eventually_ge_atTop 0] with i k comes pos
      have m : (z i).1 ∈ S.𝒵 i := (single i).symm ▸ rfl
      obtain ⟨up, g, e, dom⟩ := k.2 _ m
      obtain rfl := Subtype.ext e
      have le := below (u := (N : ℝ)⁻¹) (by positivity) e₃ i pos
      rw [mul_assoc] at le
      replace dom := dom.of_le p.cZ le
      rw [mul_smul] at dom
      refine ⟨(mul_smul ..).symm, by simpa using single i, fun _ => ⟨up, ?_, dom⟩⟩
      have := height_pos S i
      convert add_mem (cone_of_bases (comes.2 _ m).1) (D.footed.map.base.cone.smul_mem (sub_nonneg.2 (le.trans (mul_le_of_le_one_left (by positivity)
        (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 N0))))) (cone_of_bases p.base)) using 1
      module)
    (by simpa only [mul_smul] using! good.finite D.slow (am.smul x0) large (half_pos x0) (.of_forall grows)) (fun Λ m => by
      obtain ⟨V, near, le⟩ := mem_comap.1 (mem_inf_principal.1 m)
      filter_upwards [Summit.Total.tendsto_label () near] with g a b
      exact le a (D.footed_le (b ()).1)) b0 (deep_congr deep (.of_forall fun _ => ⟨rfl, smul_add ..⟩))
  intro κ l s lim Y E η m R pos smooth akin size
  exact (main lim pos smooth akin size).mono fun _ l => l.trans (by rw [zero_mul, add_zero]; gcongr; exact le_abs_self K)

end FormsAsCovers.Summit.Robustness.Join
