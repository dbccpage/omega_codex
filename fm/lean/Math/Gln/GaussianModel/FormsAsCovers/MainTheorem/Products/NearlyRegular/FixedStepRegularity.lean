import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.BoundedSteps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.SharpConditions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.CentredCondition
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.FunctorImage

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing Filter Topology FormsAsCovers.Hall.Angles.Regular FormsAsCovers.Hall.Angles.Ordinary
open FormsAsCovers.Hall.Angles.Ordinary renaming Action → Acts
open Spans (Seeds)

set_option maxHeartbeats 800000 in
theorem exists_fixed (r : ℕ) {θ β : ℝ} (m : |θ| < π / 2) (mβ : β ∈ Ioc 0 1) : ∀ᶠ δ in 𝓝 0, ∀ e : ℚ, |(e : ℝ)| ≤ δ → ∀ z : CentralCharge r, dist z (charge r 1) < δ → Admissible z →
    ∀ K > 0, ∀ ξ > 0, ∃ steps : List Datum, (∀ d ∈ steps, d.a ≠ d.b) ∧ ∀ {𝒮 : Stock} (s : Setting r) (α : Acts 𝒮 s) H σ, ∀ W ≥ 0, Good σ z K → Sees σ e W H →
    ∃ τ w, ImChain ξ σ z (4 * (r + 1)) τ w ∧ ∀ S : Seeds 𝒮, (∀ d ∈ steps, S.Fits d) → ∀ ε > 0, ∃ V, ∃ N > (0 : ℝ), S.Made steps.length V N ∧
      ∀ X, (τ.rotate θ).Between (-(π / 2) + β) (π / 2 - β) X →
        Total (fun j => |H ((α.apply V X)⟦j⟧) - if j = 0 then s.χ (α.apply V X) 0 else 0|) (N * (ε * ‖s.χ X‖)) := by
  have := two_le_pi; have := pi_lt_four; obtain ⟨β0, _⟩ := mβ
  obtain ⟨R, a, k, ca, a0, a1, k0, hk, const⟩ := exists_turned_roots r m
  have big : r ≤ 4 * (r + 1) := by omega
  generalize 4 * (r + 1) = J at *
  obtain ⟨c, c0, sep⟩ := exists_separate r
  obtain ⟨K₀, k₁, k₂⟩ : ∃ K, ‖charge r (R.poly J 0)‖ + 1 ≤ K ∧ 2 * 16 ^ J / c ≤ K := ⟨_, le_max_left .., le_max_right ..⟩
  have K0 : 0 < K₀ := lt_of_lt_of_le (by positivity) k₂
  have S0 := speed_nonneg r K₀
  obtain ⟨d, d0, detect⟩ := exists_detect (Complex.reCLM.comp (Complex.exp (θ * .I) • ideal r)) (ideal_nondeg m) one_pos
  obtain ⟨ζ, ζ0, l₀, l₁, l₂, l₃, l₄⟩ := ((small_mul (2 * K₀) (sin_pos_of_pos_of_lt_pi (half_pos β0) (by angles))).and ((eventually_le_nhds one_pos).and
    ((eventually_le_nhds (half_pos c0)).and ((eventually_lt_nhds d0).and ((Finset.range J).eventually_all.2 fun k _ =>
      eventually_lt_nhds (abs_pos.2 fun h : (R.γ k 1).re = 0 => R.ne k 1 (Complex.ext h (R.one k)))))))).exists_gt
  obtain ⟨δ₀, δ0, path⟩ := Spans.exists_steps (r := r) R J ζ0 ζ ζ0
  filter_upwards [eventually_lt_nhds δ0, small_mul (speed r K₀) (half_pos β0)] with δ δ1 δ2 e le z near adm K Kp ξ ξ0
  have e₁ : speed r K₀ * |(e : ℝ)| ≤ β / 2 := by grw [le, δ2]
  have e₂ : speed r K₀ * |((-e : ℚ) : ℝ)| ≤ β / 2 := by simpa
  obtain ⟨w, steps, ok, -, hw, -, K', -, C, C0, path⟩ := path (fun _ => z) (fun _ => near.trans δ1) (fun _ => adm) K Kp ξ ξ0
  refine ⟨steps, fun d m h => ?_, fun s α H σ W W0 good sees => ?_⟩
  · obtain ⟨-, k, l, n⟩ := ok.2 d m
    have : d.q = 0 := by simpa [h, d.pos.1.ne', d.pos.2.1.ne'] using d.eq
    exact (l₄ k (Finset.mem_range.2 l)).not_gt (by simpa [this] using n)
  obtain ⟨τ, path, good, chain, flat, mass, jets⟩ := path s σ true good
  refine ⟨_, _, flat, fun S fits ε pos => ?_⟩
  obtain ⟨_, -, build⟩ := S.exists_construction r steps fits 2 (π / 2) (π / 2) (by angles)
  have s0 := sin_pos_of_pos_of_lt_pi β0 (by angles)
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt pos (4 * W * C * C * (K₀ / sin β))
  obtain ⟨V, N, N0, made, build⟩ := build η η0
  refine ⟨V, N, N0, made, fun X b => ?_⟩
  have near (t u) (l : dist u (charge r (R.poly J t)) < ζ) (v) :
      |k t * ((Complex.exp (a t * .I) • u) v).re - (Complex.exp (θ * .I) * ideal r v).re| ≤ ζ * ‖v‖ := by
    rw [← const t, ← mul_sub, abs_mul, abs_of_pos (hk t).1, _root_.smul_apply, smul_eq_mul, ← Complex.sub_re, ← mul_sub]
    grw [(hk t).2, Complex.abs_re_le_norm]; simpa using (u - _).le_of_opNorm_le ((dist_eq_norm ..).symm.trans_le l.le) v
  have g : Good (τ 0) (w (true, 0)) K₀ := { good 0 with
    norm := by linarith [norm_le_insert' (w (true, 0)) (charge r (R.poly J 0)), dist_eq_norm (w (true, 0)) _ ▸ (hw (true, 0)).2]
    bound X := by
      obtain ⟨k, l, h⟩ := sep (s.χ X)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right k₂ (by simp))
      rw [div_mul_eq_mul_div, le_div_iff₀ c0]
      linarith only [h, R.poly_zero k ▸ jets k (l.trans big) X, mul_le_mul_of_nonneg_right l₂ (norm_nonneg (s.χ X))] }
  have close := close_of_path (τ := fun t => (τ t).rotate (a t)) (w := fun t => Complex.exp (a t * .I) • w (true, t)) (fun t x p => by
      filter_upwards [path t _ (half_pos p), ((by fun_prop : Continuous fun u => |a t - a u|).tendsto' t 0 (by simp)).eventually_le_const (half_pos p)] with u h l
      exact (Offset.turns (.refl _) (.refl _) h).mono) (good_rotate g _) (fun t => good_rotate (good t) _) k0 (hk · |>.1) ⟨by angles, by angles⟩ ζ0.le l₀
    (fun t => near t _ (hw (true, t)).2) fun v x y => by
      obtain ⟨b, -, l⟩ := detect v
      rw [Hall.Angles.Regular.move, quot_eq _ (by simp [x]), x, smul_zero, add_zero] at l
      exact norm_le_zero_iff.1 (by nlinarith only [l.trans y, l₃])
  simp only [a0, a1] at close
  have x : ((τ 1).comap (s.T e)).above (-(π / 2)) X := show (τ 1).above _ _ from
    above.of_shift (a := π / 2 - 0) (close.2 _ ((((good_rotate g θ).turns e e₁).above b.1).shift (-1)))
  have y : ((τ 1).comap (s.T (-e))).below (π / 2) X := show (τ 1).below _ _ from
    below.mono (a := π / 2 - 0) (close.1 _ (((good_rotate g θ).turns _ e₂).below b.2).mono)
  have m₀ : (τ 0).mass X ≤ K₀ / sin β * ‖s.χ X‖ := by
    have := (Stability.mass_mul_cos_le _ (θ := 0) (w := π / 2 - β) b.mono (by angles)).trans (Stability.proj_le ..)
    rw [Stability.mass_rotate, cos_pi_div_two_sub, (good_rotate g θ).Z] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ s0]; exact this.trans (ContinuousLinearMap.le_of_opNorm_le _ (good_rotate g θ).norm _)
  have m₁ {e : ℚ} (l : speed r K₀ * |(e : ℝ)| ≤ β / 2) : ((τ 1).comap (s.T e)).mass X ≤ C * (C * (2 * (K₀ / sin β * ‖s.χ X‖))) := by
    grw [Stability.mass_comap, (mass 1 _).1, (mass 0 _).2, g.mass_twist (l.trans (by angles)), m₀]
  obtain ⟨-, build⟩ := build s α X
  have lo := (build _ _ (chain.comap e)).1 x; have hi := (build _ _ (chain.comap (-e))).2 y
  grw [(Stability.mass_lo_eq_zero _).2 x, m₁ e₁] at lo; grw [(Stability.mass_hi_eq_zero _).2 y, m₁ e₂] at hi
  intro J; grw [sees _ J, lo, hi, ← small.le]; exact le_of_eq (by ring)

open Transport Transport.Frame Robustness.Ranks RamanujanBound.Axes RamanujanBound.Axes.Large GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw twAdd twZero)
open Language.Thick (coh len_coh)

variable {r : ℕ}

local instance (i : Case r) : Same i.𝔸 i.𝔸 := have h j : ∃ n, i.𝔸.x j ^ n ∈ Ideal.span (range i.𝔸.x) := ⟨1, Ideal.subset_span ⟨j, (pow_one _).symm⟩⟩; ⟨h, h⟩

theorem switch_self {i : Case r} (X : i.𝔸.Mod i.c.R) : Nonempty (X ≅ (switch i.𝔸).obj X) :=
  have e := (i.𝔸.Q i.c.R).objObjPreimageIso X.obj
  ⟨ObjectProperty.isoMk _ (e.symm ≪≫ ((Same.model (𝔸 := i.𝔸) (R := i.c.R) i.𝔸).1.app _).symm ≪≫ (Same.large ..).mapIso e)⟩

structure IsSolid (i : Case r) (T : i.𝔸.Mod i.c.R → Prop) : Prop where
  ext {X Y Z} : IsExt X Y Z → T X → T Z → T Y
  cut {h C z σ θ X Y Z} : IsSharp i.A h C z σ → σ.Cuts θ X Y Z → T Y → T X ∧ T Z

def RegularisesNarrowComplexes (i : Case r) (steps : List Datum) (w : ℝ) (s : Set (i.𝔸.Mod i.c.R)) : Prop := ∀ S : Seeds (centralSectionMatrices i.A.divisible), (∀ d ∈ steps, S.Fits d) → ∀ ε > 0,
  ∃ V, ∃ N > (0 : ℝ), S.Made steps.length V N ∧ ∀ X ∈ s, ∀ g, Dom i.A (w • i.𝔸.h) g → side {-(2 * (r + 1) : ℤ)}ᶜ (Ordinary.apply V X) g ≤ N * ε

set_option maxHeartbeats 800000 in
theorem exists_smooth (r : ℕ) [NeZero r] : (∀ (i : Case r) (X : i.𝔸.Mod i.c.R), IsZero X) ∨ ∃ steps : List Datum, (∀ d ∈ steps, d.a ≠ d.b) ∧ ∃ w > 0, ∃ C ≥ 0, ∃ K : ℕ, ∀ i : Case r,
    ∃ τ : Stability (i.𝔸.Mod i.c.R), (∀ X, τ.mass X ≤ C * ‖X‖ ∧ ‖X‖ ≤ C * τ.mass X) ∧ (∀ X, Lacks i true K X → τ.below (1 / 10) X) ∧
      (∀ X, Lacks i false K X → τ.above (-(1 / 10)) X) ∧ (∀ m, RegularisesNarrowComplexes i steps w {X | τ.Between (-(1 / 4)) (1 / 4) X ∧ ‖X‖ ≤ m}) ∧
      (∀ g, Dom i.A (w • i.𝔸.h) g → ∀ θ X, τ.above (θ + 1 / 10) X → τ.above θ ((tw _ _ g).obj X)) ∧ ∀ T, IsSolid i T → ∀ θ X, T X → T (τ.lo θ X) ∧ T (τ.hi θ X) := by
  obtain ⟨v, std⟩ := Grand.GradedComplexes.exists_standard r 0
  let s : Scale r := ⟨1 / 10, by simp, le_rfl, 0, v + 1⟩
  replace std (i : Case r) := std s v.le_succ i.𝔸 i.A.regular i.c.R
  by_cases moment : 0 < ∑ n, (s.coef n).im * n.1; swap
  · exact .inl fun i X => FinPart.isZero_iff.2 (Large.isZero_iff.2 fun a j => let ⟨M, e, _⟩ := X.obj.exists_module j
      by_contra fun n => moment (moment_pos s ⟨M.obj a, (e a ▸ cohomologyLength_ne_top₂ X.2 a j).lt_top⟩ (e a ▸ n)))
  obtain ⟨K₀, K0, ref⟩ := exists_reference r
  obtain ⟨δ', p', ref⟩ := ref (1 / 10) (by simp)
  obtain ⟨δ, p, less, fixed⟩ := ((eventually_le_nhds p').and (exists_fixed r (θ := 0) (by simpa using pi_pos) ⟨one_pos, le_rfl⟩)).exists_gt
  obtain ⟨e, e0, l⟩ := exists_pos_rat_lt p
  obtain ⟨C, ρ, good, mass, ⟨z, K, Kp, ζ, ζ0, adm, base⟩, computes⟩ := exists_family (s := Case.s (r := r)) (fun i => action i.A.divisible i.c.R) (H := fun _ => h₀)
    (ν := fun i (X : i.𝔸.Mod i.c.R) => ‖X‖) (fun _ => hasKoszul _ _) (fun _ => isLength_h₀ _)
    (fun z K i σ => Centred i z K σ ∧ dist z (charge r 1) < δ ∧ ∃ W ≥ 0, Sees σ e W h₀) fun γ pos a a0 b b0 => by
    obtain ⟨z, near, adm, K, K0, W, W0, h⟩ := exists_base s (by simp [s]) moment std (lt_min pos p) {a, b, e} (by simp [a0, b0, e0])
    rw [lt_min_iff] at near
    exact ⟨z, near.1, adm, K, K0, W, W0, fun i => (h i).imp fun _ ⟨g, k, c, m⟩ => ⟨g, k a (by simp), k b (by simp), ⟨c, near.2, W, W0, k e (by simp)⟩, m⟩⟩
  choose σ centred g close using base
  obtain ⟨centred, near, sees⟩ := (forall_and.1 centred).imp_right forall_and.1
  obtain empty | ⟨⟨c⟩⟩ := isEmpty_or_nonempty (Case r)
  · exact .inl empty.elim
  obtain ⟨ξ, ξ0, _, ref⟩ := ref z ((near c).trans_le less) K Kp
  obtain ⟨steps, ne, fixed⟩ := fixed e ((abs_of_pos (mod_cast e0)).trans_le l.le) z (near c) adm K Kp _ (lt_min ξ0 ζ0)
  have turns (i τ w) (k : ImChain (min ξ ζ) (σ i) z (4 * (r + 1)) τ w) : (ρ i).Turns τ.toSlicing id (1 / 10) := by
    obtain ⟨ρ', good', -, t⟩ := ref _ _ (g i)
    replace t := t τ w (k.mono (min_le_left ..))
    have b : (2 : ℝ) < π := by linarith only [pi_gt_three]
    exact ((Stability.rigid (show (ρ i).Turns ρ'.toSlicing id 2 from ((close i τ w (k.mono (min_le_right ..))).comp t.symm).mono (by norm_num))
      (fun X => by rw [(good i).Z, good'.Z]; simp) b le_rfl (Stability.rigidBound_pos zero_le_two b)).comp t).mono (by norm_num)
  have K0 := (good c).nonneg
  have sharp (i : Case r) {K} narrow := sharp_of_uniform (R := i.c.R) (K := K) i.A i.A .polar (good i) (mass i) narrow fun θ m ε p ζ q => computes θ m ε p ζ q i
  generalize idealBound r = K₀ at good K0
  have sides b := side_ideal (σ := σ) (𝓕 := regulars r b) (φ := 1 / 10) (b := b) (fun a _ ⟨K, h⟩ => ⟨K + |(a : ℝ)|, fun c _ k => h c _ k.twist⟩)
    ⟨K, fun c X h => (centred c).2 b X h⟩ g Kp adm (fun v d => by simp [(centred c).1 v d]) good ζ0 close (by simp)
  choose L narrow using fun b => (sides b : ∃ _, _)
  obtain ⟨N, big⟩ := exists_nat_ge (max (L true) (L false))
  have v0 := speed_nonneg r K₀
  obtain ⟨w, w0, slow⟩ := exists_pos_mul_lt (a := (1 / 20 : ℝ)) (by simp) (speed r K₀)
  refine .inr ⟨steps, ne, w, w0, |C|, by positivity, N, fun i => ?_⟩
  have bound (X : i.𝔸.Mod i.c.R) : (ρ i).mass X ≤ |C| * ‖X‖ ∧ ‖X‖ ≤ |C| * (ρ i).mass X :=
    ⟨(mass i X).1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (FinPart.norm_nonneg X)), (mass i X).2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) ((ρ i).mass_nonneg X))⟩
  have turn {g} := (turns_of_multiples (σ := ρ i) i.A .polar v0 fun a p θ X b => by
    have t : (ρ i).Turns _ (tw i.𝔸 i.c.R (i.A.divisible.deg (1 * -a))).obj _ := (good i).speed (-a)
    rw [one_mul, map_neg, Language.Rich.deg_eq, Rat.cast_neg, abs_neg, abs_of_nonneg (by positivity)] at t
    exact t.below b).2 (g := g) w0.le
  refine ⟨(ρ i).rotate (2 * (r + 1) * π), fun X => by rw [Stability.mass_rotate]; exact bound X,
    fun X k => Slicing.below.mono (θ := 1 / 10 - 2 * (r + 1) * π) (narrow true i X fun a l => k a (l.trans (max_le_iff.1 big).1)) (by linarith only),
    fun X k => Slicing.above.mono (θ := -(1 / 10) - 2 * (r + 1) * π) (narrow false i X fun a l => k a (l.trans (max_le_iff.1 big).2)) (by linarith only),
    fun m S fits ε pos => ?_, fun _ dom θ X k => show (ρ i).above (θ - 2 * (r + 1) * π) _ from
      ((turn dom).above (show (ρ i).above (θ + 1 / 10 - 2 * (r + 1) * π) X from k)).mono (by linarith only [slow]), fun T solid θ X => ?_⟩; swap
  · obtain ⟨_, _, _, f⟩ := sharp i (K := max (L true) (L false)) fun b X k => narrow b i X fun a l => k a (l.trans (by cases b <;> simp))
    exact solid.cut f (θ := θ) ⟨Slicing.isExt .., (((ρ i).rotate _).below_lo θ X).of_iso (switch_self _).some, (((ρ i).rotate _).above_hi θ X).of_iso (switch_self _).some⟩
  obtain ⟨W, W0, sees⟩ := sees i
  obtain ⟨τ, _, chain, fixed⟩ := fixed i.s (action i.A.divisible i.c.R) h₀ _ W W0 (g i) sees
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt pos (K₀ * (|C| * (cost r w * m)))
  obtain ⟨V, n, n0, made, fixed⟩ := fixed S fits η η0
  refine ⟨V, n, n0, made, fun X ⟨b, le⟩ a dom => ?_⟩
  have t := turn dom
  replace b := (turns i _ _ chain).between (t.between (show (ρ i).Between (-(1 / 4) - 2 * (r + 1) * π) (1 / 4 - 2 * (r + 1) * π) X from ⟨b.1, b.2⟩))
  have main := fixed (((tw _ _ a).obj X)⟦-(2 * (r + 1) : ℤ)⟧)
    ⟨show τ.above (-(π / 2) + 1 - 0) _ from b.1.shift (-(2 * (r + 1) : ℤ)) (by push_cast; linarith only [pi_gt_three, slow]),
      show τ.below (π / 2 - 1 - 0) _ from b.2.shift (-(2 * (r + 1) : ℤ)) (by push_cast; linarith only [pi_gt_three, slow])⟩
  generalize -(2 * (r + 1) : ℤ) = o at main ⊢
  refine hasSum_le_of_sum_le (hasSum_side ..) fun J => le_trans ?_ ((main.move (-o) J).trans (mul_le_mul_of_nonneg_left ?_ n0.le))
  · refine Finset.sum_le_sum fun j _ => ?_
    by_cases h : j = o; simp [h]
    rw [Set.indicator_of_mem h, ite_eq_right (by omega), sub_zero, h₀_shift]
    refine le_trans (le_of_eq ?_) (le_abs_self _)
    erw [cohomologyLength_congr₂ ((isFin _).ι.mapIso ((action i.A.divisible i.c.R).shift V ((tw _ _ a).obj X) o).some)]
    erw [Frame.homologyLength_shift, neg_add_cancel_right, ← Ordinary.serreQuotientLength_rows V j X a]
    exact len_congr ((GrMod.eval _ _ a).mapIso (Summit.Transport.Frame.coh_apply V j X).some)
  · have k := size_tw (K := w) i.A.mem dom X; have := cost_twist_constant_pos r w
    rw [size_polar, size_polar] at k
    grw [(good i).bound, (ρ i).mass_shift, (bound _).1, k, le, mul_comm, small]

def Moved (i : Case r) (h : i.G) (P E Q P' : i.𝔸.Mod i.c.R) : Prop := IsZero P' ∨ ∃ (τ : Stability (i.𝔸.Mod i.c.R)) (O : _),
  (∀ g, Dom i.A h g → ∀ θ X, τ.above (θ + 1 / 10) X → τ.above θ ((tw _ _ g).obj X)) ∧ τ.above (-(1 / 10)) E ∧ IsExt P O (τ.lo (-(1 / 5)) Q) ∧ P' = τ.lo (1 / 4) O

set_option maxHeartbeats 400000 in
theorem exists_carry (r : ℕ) [NeZero r] : ∃ steps : List Datum, (∀ d ∈ steps, d.a ≠ d.b) ∧ ∃ w > 0, ∃ C ≥ 0, ∃ N : ℕ, ∀ (i : Case r) {P E Q : i.𝔸.Mod i.c.R} {δ}, IsExt P E Q →
    Regular i.A ((N : ℝ) • i.𝔸.h) E → (∀ n : ℤ, |n| ≤ N → irreg P (n • i.𝔸.h) ≤ δ ∧ irreg Q (n • i.𝔸.h) ≤ δ) →
    ∃ P' Q' O S S', IsExt P' E Q' ∧ IsExt S Q O ∧ IsExt S' Q' O ∧ ‖S‖ ≤ C * δ ∧ ‖S'‖ ≤ C * δ ∧ RegularisesNarrowComplexes i steps w {P', Q'} ∧
      Moved i (w • i.𝔸.h) P E Q P' ∧ ∀ T, IsSolid i T → T P → T Q → T S ∧ T S' ∧ T Q' := by
  obtain zero | ⟨steps, ne, w, w0, C, C0, K, main⟩ := exists_smooth r
  · refine ⟨[], by simp, 1, one_pos, 0, le_rfl, 0, fun i P E Q _ t _ _ => ⟨P, Q, Q, Q, Q, t, .zero_id (zero i Q) Q, .zero_id (zero i Q) Q, ?_, ?_, fun S _ ε p => ⟨[], 1, one_pos, .nil, fun _ _ _ _ => ?_⟩,
      .inl (zero i P), fun _ _ _ h => ⟨h, h, h⟩⟩⟩
    iterate 2 simp [FinPart.isNorm.zero (zero i Q)]
    rw [side_eq_zero fun j _ => Large.isZero_iff.1 (FinPart.isZero_iff.1 (zero i _)) _ j]; linarith
  obtain ⟨q, -, D, D1, range⟩ := exists_range r 0
  have c0 := cost_twist_constant_pos r (q + K)
  obtain ⟨c, hc⟩ : ∃ c, c = 4000 * (C * (cost r (q + K) * (D * D))) := ⟨_, rfl⟩
  have : 0 ≤ c := by rw [hc]; positivity
  refine ⟨steps, ne, w, w0, C * (8000 * c), by positivity, q + K, fun i P E Q δ t reg near => ?_⟩
  obtain ⟨τ, mass, lo, hi, smooth, turn, keeps⟩ := main i
  obtain ⟨ρ, k⟩ := range i .polar
  have δ0 := (irreg_nonneg ..).trans (near 0 (by positivity)).1
  have dom {n : ℤ} (l : |n| ≤ q + K) : Dom i.A ((q + K : ℝ) • i.𝔸.h) (-(n • i.𝔸.h)) := (Dom.of_abs (x := n) i.A.mem (mod_cast l)).neg.congr rfl
  have cut (n : ℤ) θ (X) := ((ρ.isExt θ ((tw _ _ (n • i.𝔸.h)).obj X)).map (tw _ _ (-(n • i.𝔸.h)))).iso₂ (twAdd (add_neg_cancel _) X ≪≫ twZero rfl X)
  have high : τ.mass (τ.hi (1 / 5) P) ≤ c * δ := by
    grw [hi_ext τ (cut (-(q + K)) (1 / 10) P) (1 / 10) (1 / 5), τ.mass_hi_eq_zero.2 (lo _ fun a l j p => (cohomologyLength_twist₂ ..).trans (k.no_pos (ρ.below_lo ..).mono
      (by convert (Dom.of_abs i.A.mem l).1 using 1; rw [Language.Rich.deg_eq]; module) p)), τ.mass_hi_le, (mass _).1, ← size_polar,
      size_tw i.A.mem (dom (by rw [abs_le]; omega)), k.le_mass, k.hi_le (η := δ) fun n m => ?_, hc]
    · linarith only
    · refine le_trans (le_of_eq ?_) (pos_le_irreg.trans (near (n + -(q + K)) (by rw [Finset.mem_Icc] at m; rw [abs_le]; omega)).1)
      simp [side, add_smul]
  have low : τ.mass (τ.lo (-(1 / 5)) Q) ≤ c * δ := by
    grw [lo_ext τ (cut K (-(1 / 10)) Q) (-(1 / 10)) (-(1 / 5)), add_comm, τ.mass_lo_eq_zero.2 (hi _ fun a l j p => (cohomologyLength_twist₂ ..).trans (k.clean (ρ.above_hi ..).mono
      (by convert (Dom.of_abs i.A.mem l).2 using 1; rw [Language.Rich.deg_eq]; module) j p)), τ.mass_lo_le, (mass _).1, ← size_polar,
      size_tw i.A.mem (dom (by rw [abs_le]; omega)), k.le_mass, k.lo_le (η := δ) fun n m => ?_, hc]
    · linarith only
    · refine le_trans (le_of_eq ?_) (neg_le_irreg.trans (near (n + K) (by rw [Finset.mem_Icc] at m; rw [abs_le]; omega)).2)
      simp [side, add_smul]
  have lacks (b) : Lacks i b K E := fun a l j m => reg (.of_abs i.A.mem (l.trans (by simp))) j (by cases b; exacts [ne_of_lt m, ne_of_gt m])
  obtain ⟨O, t₁, t₂⟩ := t.assoc' (τ.isExt (-(1 / 5)) Q)
  obtain ⟨Q', t₃, t₄⟩ := (τ.isExt (1 / 4) O).assoc t₂
  have above : τ.above (-(1 / 4)) Q' := t₄.above₂ (τ.above_hi ..).mono (τ.above_hi ..).mono
  have := pi_gt_three
  refine ⟨_, Q', _, _, _, t₃, τ.isExt .., t₄, ?_, ?_, fun S fits ε p => ?_, .inr ⟨τ, O, turn, hi _ (lacks _), t₁, rfl⟩, fun T s p q =>
    have q := keeps T s (-(1 / 5)) Q q; have o := (keeps T s (1 / 4) O (s.ext t₁ p q.1)).2; ⟨q.1, o, s.ext t₄ o q.2⟩⟩
  · grw [(mass _).2, low]; nlinarith only [mul_nonneg C0 (mul_nonneg ‹0 ≤ c› δ0)]
  · grw [(mass _).2, hi_ext τ t₁ (1 / 5) (1 / 4), high, τ.mass_hi_le, low]; linarith only
  obtain ⟨V, n, n0, made, h⟩ := smooth (max ‖τ.lo (1 / 4) O‖ ‖Q'‖) S fits ε p
  refine ⟨V, n, n0, made, ?_⟩
  rintro _ (rfl | rfl)
  exacts [h _ ⟨⟨t₃.above₁ (hi _ (lacks _)).mono above, τ.below_lo ..⟩, le_max_left ..⟩, h _ ⟨⟨above, t₃.below₃ (τ.below_lo ..) (lo _ (lacks _)).mono⟩, le_max_right ..⟩]

end FormsAsCovers.Summit.Products.Rough
