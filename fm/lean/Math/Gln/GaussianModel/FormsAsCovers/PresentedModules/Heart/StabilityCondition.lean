import Gln.GaussianModel.FormsAsCovers.PresentedModules.Heart.Basic
import Gln.GaussianModel.FormsAsCovers.PresentedModules.Heart.UniformRange
import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.HeartExistence

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Language
open CategoryTheory Limits Real Set Filter Topology RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes GenericFibreTheory.Rational
open FormsAsCovers.Hall.Angles.Ordinary (Levels Coeffs ideal idealBound action good_rotate h₀ h₀_shift)
open FormsAsCovers.Hall.Angles.Regular (Divisible speed)
open FormsAsCovers.Shear (tw)
open scoped NNReal

theorem rk_rotate {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [IsTriangulated D] (σ : Stability D) (a θ X) : (σ.rotate a).rk θ X = σ.rk (θ - a) X := by
  rw [Stability.rk, show (σ.rotate a).meas X = _ from σ.meas_map (τ := σ.rotate a) (F := id) (a := a) (z := Complex.exp (a * .I))
    (fun _ _ _ _ c => ⟨c.1, show σ.below _ _ from c.2.mono, show σ.above _ _ from c.3.mono⟩) (fun _ => rfl) X, Complex.nnnorm_exp_ofReal_mul_I, one_smul,
    MeasureTheory.integral_map (by fun_prop) (by fun_prop)]
  simp only [Stability.rk, sub_sub_eq_add_sub]

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}

open RamanujanBound.Descent Hall.Angles.Ordinary in
theorem exists_isIn' (d : Divisible 𝔸) (V : Construction (centralSectionMatrices d)) :
    ∃ W : Ordinary 𝒜, W.IsIn (d.deg '' Ici 0) ∧ ∀ (R : Type) [Ring R] [BigLength R] (X Y : 𝔸.Mod R), (X ≅ Y) → Nonempty ((action d R).apply V X ≅ W.apply Y) := by
  have := hasBinaryBiproducts_of_finite_biproducts (Mat_ (Deg 𝒜))
  have among {a} (p : 0 ≤ a) : Among (d.deg '' Ici 0) ((centralSectionMatrices d).O a) := ⟨_, .refl _, fun _ => ⟨1 * a, by simpa, rfl⟩⟩
  obtain ⟨V, h⟩ := V
  induction V with
  | nil => exact ⟨[], nofun, fun _ _ _ _ _ e => ⟨e⟩⟩
  | cons x V ih =>
    obtain ⟨⟨η, p, n, a, b, left, right⟩, k⟩ := List.forall_mem_cons.1 h
    obtain ⟨W, m, ih⟩ := ih k
    obtain ⟨_, i, u⟩ : Among (d.deg '' Ici 0) x.left := left ▸ ((among le_rfl).pow n).pow a
    obtain ⟨_, j, v⟩ : Among (d.deg '' Ici 0) x.right := right ▸ ((among p.le).pow n).pow b
    refine ⟨.mk (i.inv ≫ x.hom ≫ j.hom) :: W, List.forall_mem_cons.2 ⟨⟨u, v⟩, m⟩, fun R _ _ X Y e => ih R _ _ ?_⟩
    exact (coneCongr (f := ((onMod 𝔸 R).map x.hom).app X) (f' := ((onMod 𝔸 R).map (i.inv ≫ x.hom ≫ j.hom)).app Y)
      (Functor.mapIso _ e ≪≫ ((onMod 𝔸 R).mapIso i).app Y) (Functor.mapIso _ e ≪≫ ((onMod 𝔸 R).mapIso j).app Y)
      (by simpa [-NatTrans.naturality, -NatTrans.naturality_assoc] using (((onMod 𝔸 R).map x.hom).naturality_assoc e.hom (((onMod 𝔸 R).map j.hom).app Y)).symm)).symm

def middle (r : ℕ) : ℤ := -(2 * (r + 1))

structure Angles (d : Divisible 𝔸) where
  τ (c : Coeffs) : Stability (𝔸.Mod c.R)
  good (c : Coeffs) : Hall.Angles.Regular.Good (s := d.setting c.R one_pos) (τ c) (ideal r) (idealBound r)
  size : ∃ C > 0, ∀ c X, (τ c).mass X ≤ C * ‖X‖ ∧ ‖X‖ ≤ C * (τ c).mass X
  narrow : ∀ ξ > 0, ∃ K, ∀ c X, RegularWithin d K X → (τ c).Between (-ξ) ξ X
  ranks : ∀ θ, |θ| < π / 2 → ∀ ε > 0, ∃ (V : Ordinary 𝒜) (w : ℝ≥0), V.IsIn (d.deg '' Ici 0) ∧ ∀ (c : Coeffs) (X : 𝔸.Mod c.R) (J : Finset ℤ),
    ∑ n ∈ J, |w * ((V.apply X).obj.hl 0 n).toReal - (τ c).rk θ (X⟦n - middle r⟧)| ≤ ε * (τ c).mass X

theorem nonempty_angles [NeZero r] (l : Levels 𝔸) : Nonempty (Angles l.divisible) := by
  obtain ⟨C, τ, good, size, narrow, computes⟩ := exists_uniform l
  let σ (c : Coeffs) : Stability (𝔸.Mod c.R) := (τ c).rotate (2 * (r + 1) * π)
  have mass (c X) : (σ c).mass X = (τ c).mass X := congrFun (Stability.mass_rotate _) X
  refine ⟨σ, fun c => ?_, ⟨max C 1, by positivity, fun c X => mass c X ▸ ?_⟩,
    fun ξ p => (narrow ξ p).imp fun K h c X k => ⟨(h c X k).1.mono, (h c X k).2.mono⟩, fun θ m ε pos => ?_⟩
  · have g := good_rotate (good c) (2 * (r + 1) * π)
    rwa [Complex.exp_eq_one_iff.2 ⟨r + 1, by push_cast; ring⟩, one_smul] at g
  · exact ⟨(size c X).1.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (FinPart.isNorm.nonneg X)),
      (size c X).2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Stability.mass_nonneg ..))⟩
  obtain ⟨V, N, p, h⟩ := computes θ m ε pos
  obtain ⟨W, degrees, iso⟩ := exists_isIn' l.divisible V
  refine ⟨W, ⟨N⁻¹, (inv_pos.2 p).le⟩, degrees, fun c X J => ?_⟩
  rw [mass]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun n _ => ?_) (h c X J)
  have e : h₀ ((action l.divisible c.R).apply V (X⟦n⟧)) = h₀ ((W.apply X)⟦n⟧) := congrArg ENNReal.toReal (Large.cohomologyLength_congr₂ ((isFin _).ι.mapIso
    (((action l.divisible c.R).shift V X n).some ≪≫ (shiftFunctor _ n).mapIso (iso c.R X X (.refl _)).some)) 0 0)
  beta_reduce
  rw [← h₀_shift, ← e, div_eq_inv_mul, show θ + n * π = θ - 2 * (r + 1) * π + (n - middle r : ℤ) * π by simp only [middle]; push_cast; ring, ← Stability.rk_shift,
    ← rk_rotate (τ c)]
  rfl

instance [NeZero r] [Module ℝ G] (A : Rich 𝔸) : Nonempty (Angles A.divisible) := nonempty_angles A.levels

namespace Angles
variable {d : Divisible 𝔸} (Λ : Angles d) (c : Coeffs) {X : 𝔸.Mod c.R} {θ : ℝ}

theorem complete : Shear.IsComplete (Λ.τ c) := (Λ.good c).complete

theorem deform {t a} (h : Shear.IsTest (Λ.τ c) t a) (l : a ∈ Icc 0 (1 / 4)) : ∃ σ : Stability (𝔸.Mod c.R), (∀ X, σ.Z X = (Λ.τ c).Z X + t X) ∧
    Shear.IsComplete σ ∧ (Λ.τ c).Turns σ.toSlicing id (2 * a) ∧ Shear.Comparable (Λ.τ c) σ 2 := h.exists_deform (Λ.complete c) l

theorem stretch {a : ℝ} (p : 0 < a) : ∃ C, ∀ c, ∃ σ, Shear.IsShear (Λ.τ c) σ (fun X => a * ((Λ.τ c).Z X).im) ∧ Shear.IsComplete σ ∧ Shear.Comparable (Λ.τ c) σ C := by
  obtain ⟨β, o, small, tiny⟩ := ((eventually_le_nhds (half_pos p)).and (eventually_le_nhds (one_half_pos (α := ℝ)))).exists_gt
  simp only [← Shear.proj_top]
  refine ⟨_, fun c => Shear.exists_shear (Λ.complete c) ((Shear.isTest_proj _ _).const_mul a) (by positivity) (fun X b => ?_) ⟨o, tiny⟩⟩
  have k := (Λ.τ c).mass_mul_cos_le b (by linarith [two_le_pi])
  have l : 1 / 2 ≤ cos β := by nlinarith [one_sub_sq_div_two_le_cos (x := β)]
  have := (Λ.τ c).mass_nonneg X
  beta_reduce; grw [← k, ← l, small]; linarith

theorem turns (a : ℚ) : (Λ.τ c).Turns (Λ.τ c).toSlicing (tw 𝔸 c.R (d.deg a)).obj (speed r (idealBound r) * |(a : ℝ)|) := by
  have : (Λ.τ c).Turns (Λ.τ c).toSlicing (tw 𝔸 c.R (d.deg (1 * a))).obj _ := (Λ.good c).speed a
  rwa [one_mul] at this

theorem up {a : ℚ} (p : 0 ≤ a) (h : (Λ.τ c).below θ X) : (Λ.τ c).below θ ((tw 𝔸 c.R (d.deg a)).obj X) := by
  have : (Λ.τ c).below θ ((tw 𝔸 c.R (d.deg (1 * a))).obj X) := (Λ.good c).speed.up (Hall.Angles.Regular.speed_nonneg ..) p h
  rwa [one_mul] at this

theorem drop {a : ℚ} (p : 0 < a) (n : sin θ ≠ 0) : ∃ β > 0, ∀ c X, (Λ.τ c).below (θ + β) X → (Λ.τ c).below (θ - β) ((tw 𝔸 c.R (d.deg a)).obj X) := by
  obtain ⟨b, m, l⟩ := Hall.Angles.Regular.exists_narrow r (idealBound r) (ε := a) (mod_cast p)
  obtain ⟨β, ⟨o, -⟩, h⟩ := exists_drop (points_ideal r) m θ (by rwa [show θ - -(2 * (r + 1) * π) = θ + (r + 1 : ℕ) * (2 * π) by push_cast; ring, sin_add_nat_mul_two_pi])
  refine ⟨β, o, fun c X k => ?_⟩
  have : (Λ.τ c).below _ ((tw 𝔸 c.R (d.deg (1 * a))).obj X) :=
    (Λ.good c).speed.below (Hall.Angles.Regular.speed_nonneg ..) ((h (Λ.good c) X).1 k) (b := a) (mod_cast l.le)
  rwa [one_mul] at this

theorem points (r : ℕ) : Points (ideal r) 0 := fun v z => by
  rw [points_ideal r v z, Complex.exp_eq_one_iff.2 ⟨-(r + 1), by push_cast; ring⟩]; simp

open Hall.Angles.Regular in
theorem charge {p : Polynomial ℝ} (h : ∀ n : ℕ, X.obj.chi (n • 𝔸.h) = p.eval (n : ℝ)) : (Λ.τ c).Z X = ideal r (jet r p) :=
  ((Λ.good c).Z X).trans <| congrArg (ideal r <| jet r ·) <| Polynomial.eq_of_infinite_eval_eq _ _ <|
    (infinite_range_of_injective Nat.cast_injective).mono <| range_subset_iff.2 fun n => by
      have e := (d.exists_poly X).choose_spec.2 (n • 1)
      rw [map_nsmul, d.one, h] at e
      simpa using e.symm

variable (m : |θ| < π / 2)

include m in
theorem exists_terms : ∃ (V : ℕ → Ordinary 𝒜) (w : ℕ → ℝ≥0), ∀ i, (V i).IsIn (d.deg '' Ici 0) ∧ ∀ (c : Coeffs) (X : 𝔸.Mod c.R) (J : Finset ℤ),
    ∑ n ∈ J, |w i * (((V i).apply X).obj.hl 0 n).toReal - (Λ.τ c).rk θ (X⟦n - middle r⟧)| ≤ 1 / (i + 1) * (Λ.τ c).mass X := by
  choose V w h using fun i : ℕ => Λ.ranks θ m (1 / (i + 1)) (by positivity)
  exact ⟨V, w, h⟩

def V : ℕ → Ordinary 𝒜 := (Λ.exists_terms m).choose

@[inherit_doc V] def w : ℕ → ℝ≥0 := (Λ.exists_terms m).choose_spec.choose

theorem total (i X) (J : Finset ℤ) :
    ∑ n ∈ J, |Λ.w m i * (((Λ.V m i).apply X).obj.hl 0 n).toReal - (Λ.τ c).rk θ (X⟦n - middle r⟧)| ≤ 1 / (i + 1) * (Λ.τ c).mass X :=
  ((Λ.exists_terms m).choose_spec.choose_spec i).2 c X J

theorem uniform (i X) : |Λ.w m i * (((Λ.V m i).apply X).obj.hl 0 (middle r)).toReal - (Λ.τ c).rk θ X| ≤ 1 / (i + 1) * (Λ.τ c).mass X := by
  simpa [Stability.rk_shift] using Λ.total c m i X {middle r}

theorem tendsto (X) : Tendsto (fun i => Λ.w m i * (((Λ.V m i).apply X).obj.hl 0 (middle r)).toReal) atTop (𝓝 ((Λ.τ c).rk θ X)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (Λ.uniform c m · X)
    (by simpa only [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ((Λ.τ c).mass X)))

def explicit : Explicit ((Λ.τ c).rotate (-θ)) := ⟨middle r, Λ.V m, Λ.w m, fun X => by simpa [rk_rotate] using Λ.tendsto c m X⟩

theorem centre : |(0 : ℝ)| < π / 2 := by simpa using pi_pos

theorem exists_heart [Module ℝ G] (A : Tests.Ample 𝔸) : ∃ H : Heart c.R d A, H.τ = Λ.τ c ∧ H.E.j = middle r ∧ H.E.V = Λ.V centre ∧ H.E.w = Λ.w centre := by
  obtain ⟨C, p, size⟩ := Λ.size
  obtain ⟨a, eq, nef, β, steps, fits, slopes⟩ := exists_fits A (σ := Λ.τ c) (Λ.good c) (points r) p (size c)
  refine ⟨⟨Λ.τ c, Λ.complete c, ⟨C, p, size c⟩, ⟨middle r, _, _, Λ.tendsto c centre⟩, fun i => ((Λ.exists_terms centre).choose_spec.choose_spec i).1,
    Λ.uniform c centre, Λ.total c centre, fun X x h => ?_, a, eq ▸ smallUnit_pos .., eq, nef, β, steps, fits, fun F h => ?_⟩, rfl, rfl, rfl, rfl⟩
  · have z := Λ.charge c (X := X) (p := .C x) fun n => by rw [← d.one, ← map_nsmul, h]; simp
    rw [points r _ (by simpa using Hall.Angles.Regular.der_jet (r := r) (p := .C x) (by simp) 1)] at z
    simp [Shear.rank, z, Hall.Angles.Regular.jet_apply]
  · obtain ⟨⟨K, narrow⟩, b, h⟩ := And.intro (Λ.narrow 1 one_pos) (eventually_atTop.1 h)
    obtain ⟨k, l⟩ := exists_rat_gt K
    refine (eventually_ge_atTop (b + k)).mono fun q big => slopes _ (narrow c _ fun x small j n => ?_)
    have : -k < x := mod_cast (abs_lt.1 (small.trans_lt l)).1
    simpa using h (x + q) (by linarith) j n

end Angles
end FormsAsCovers.Language
