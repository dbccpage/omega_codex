import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.OrdinaryComplexes.UniformStability
import Gln.GaussianModel.FormsAsCovers.PresentedModules.Heart.TwistClass

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Rate.Fast
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes GenericFibreTheory.Rational FormsAsCovers.Language
open FormsAsCovers.Hall.Angles.Ordinary (Levels Coeffs ideal idealBound action good_rotate h₀ h₀_shift)
open FormsAsCovers.Hall.Angles.Regular (Divisible speed)
open FormsAsCovers.Shear (tw)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {R : Type} [Ring R] [BigLength R]

structure Kernel (d : Divisible 𝔸) (σ : Stability (𝔸.Mod R)) (θ ε : ℝ) (ξ : ℚ) where
  V : Ordinary 𝒜
  w : ℝ
  pos : 0 < w
  length : V.length = 4 * (r + 1)
  short : V.IsIn (d.deg '' Set.Icc 0 ξ)
  ranks (X : 𝔸.Mod R) (J : Finset ℤ) : ∑ n ∈ J, |w * ((V.apply X).obj.hl 0 n).toReal - σ.rk θ (X⟦n - middle r⟧)| ≤ ε * σ.mass X

structure Frame (d : Divisible 𝔸) extends Angles d where
  kernel (c : Coeffs) {θ ε : ℝ} {ξ : ℚ} : |θ| < π / 2 → 0 < ε → 0 < ξ → Nonempty (Kernel d (τ c) θ ε ξ)

open RamanujanBound.Descent Hall.Angles.Ordinary in
theorem exists_brief (d : Divisible 𝔸) {ξ : ℚ} {N} (V : Short.Brief (centralSectionMatrices d) ξ N) :
    ∃ W : Ordinary 𝒜, W.length = N ∧ W.IsIn (d.deg '' Set.Icc 0 ξ) ∧ ∀ (R : Type) [Ring R] [BigLength R] (X Y : 𝔸.Mod R), (X ≅ Y) → Nonempty ((action d R).apply V X ≅ W.apply Y) := by
  have := hasBinaryBiproducts_of_finite_biproducts (Mat_ (Deg 𝒜))
  have among {a} (p : a ∈ Set.Icc 0 ξ) : Among (d.deg '' Set.Icc 0 ξ) ((centralSectionMatrices d).O a) := ⟨_, .refl _, fun _ => ⟨1 * a, by rwa [one_mul], rfl⟩⟩
  obtain ⟨V, rfl, h⟩ := V
  induction V with
  | nil => exact ⟨[], rfl, nofun, fun _ _ _ _ _ e => ⟨e⟩⟩
  | cons x V ih =>
    obtain ⟨⟨η, p, lt, n, a, b, left, right⟩, k⟩ := List.forall_mem_cons.1 h
    replace lt := (Rat.cast_lt.1 lt).le
    obtain ⟨W, len, m, ih⟩ := ih k
    obtain ⟨_, i, u⟩ : Among (d.deg '' Set.Icc 0 ξ) x.left := left ▸ ((among ⟨le_rfl, p.le.trans lt⟩).pow n).pow a
    obtain ⟨_, j, v⟩ : Among (d.deg '' Set.Icc 0 ξ) x.right := right ▸ ((among ⟨p.le, lt⟩).pow n).pow b
    refine ⟨.mk (i.inv ≫ x.hom ≫ j.hom) :: W, congrArg (· + 1) len, List.forall_mem_cons.2 ⟨⟨u, v⟩, m⟩, fun R _ _ X Y e => ih R _ _ ?_⟩
    exact (coneCongr (f := ((onMod 𝔸 R).map x.hom).app X) (f' := ((onMod 𝔸 R).map (i.inv ≫ x.hom ≫ j.hom)).app Y)
      (Functor.mapIso _ e ≪≫ ((onMod 𝔸 R).mapIso i).app Y) (Functor.mapIso _ e ≪≫ ((onMod 𝔸 R).mapIso j).app Y)
      (by simpa [-NatTrans.naturality, -NatTrans.naturality_assoc] using (((onMod 𝔸 R).map x.hom).naturality_assoc e.hom (((onMod 𝔸 R).map j.hom).app Y)).symm)).symm

theorem nonempty_frame [NeZero r] (l : Levels 𝔸) : Nonempty (Frame l.divisible) := by
  obtain ⟨C, τ, good, size, narrow, computes⟩ := Short.exists_uniform l
  let σ (c : Coeffs) : Stability (𝔸.Mod c.R) := (τ c).rotate (2 * (r + 1) * π)
  have mass (c X) : (σ c).mass X = (τ c).mass X := congrFun (Stability.mass_rotate _) X
  suffices key : ∀ {θ ε : ℝ} {ξ : ℚ}, |θ| < π / 2 → 0 < ε → 0 < ξ → ∃ (V : Ordinary 𝒜) (w : ℝ), 0 < w ∧ V.length = 4 * (r + 1) ∧
      V.IsIn (l.divisible.deg '' Set.Icc 0 ξ) ∧ ∀ (c : Coeffs) (X : 𝔸.Mod c.R) (J : Finset ℤ),
        ∑ n ∈ J, |w * ((V.apply X).obj.hl 0 n).toReal - (σ c).rk θ (X⟦n - middle r⟧)| ≤ ε * (σ c).mass X by
    refine ⟨⟨σ, fun c => ?_, ⟨max C 1, by positivity, fun c X => mass c X ▸ ?_⟩, fun ξ p => (narrow ξ p).imp fun K h c X k => ⟨(h c X k).1.mono, (h c X k).2.mono⟩,
      fun θ m ε pos => ?_⟩, fun c _ _ _ m p q => let ⟨V, w, a, b, s, h⟩ := key m p q; ⟨V, w, a, b, s, h c⟩⟩
    · have g := good_rotate (good c) (2 * (r + 1) * π)
      rwa [Complex.exp_eq_one_iff.2 ⟨r + 1, by push_cast; ring⟩, one_smul] at g
    · exact ⟨(size c X).1.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (FinPart.isNorm.nonneg X)),
        (size c X).2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Stability.mass_nonneg ..))⟩
    obtain ⟨V, w, a, -, s, h⟩ := key m pos one_pos
    have sub := Set.image_mono (f := l.divisible.deg) (show Set.Icc (0 : ℚ) 1 ⊆ _ from Set.Icc_subset_Ici_self)
    exact ⟨V, ⟨w, a.le⟩, fun x m => ⟨fun i => sub ((s x m).1 i), fun i => sub ((s x m).2 i)⟩, h⟩
  intro θ ε ξ m pos ξ0
  obtain ⟨V, N, p, h⟩ := computes θ m ε pos ξ (mod_cast ξ0)
  obtain ⟨W, len, degrees, iso⟩ := exists_brief l.divisible V
  refine ⟨W, N⁻¹, inv_pos.2 p, len, degrees, fun c X J => ?_⟩
  rw [mass]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun n _ => ?_) (h c X J)
  have e : h₀ ((action l.divisible c.R).apply V (X⟦n⟧)) = h₀ ((W.apply X)⟦n⟧) := congrArg ENNReal.toReal (Large.cohomologyLength_congr₂ ((isFin _).ι.mapIso
    (((action l.divisible c.R).shift V X n).some ≪≫ (shiftFunctor _ n).mapIso (iso c.R X X (.refl _)).some)) 0 0)
  beta_reduce
  rw [← h₀_shift, ← e, div_eq_inv_mul, show θ + n * π = θ - 2 * (r + 1) * π + (n - middle r : ℤ) * π by simp only [middle]; push_cast; ring, ← Stability.rk_shift,
    ← rk_rotate (τ c)]

end FormsAsCovers.Rate.Fast
