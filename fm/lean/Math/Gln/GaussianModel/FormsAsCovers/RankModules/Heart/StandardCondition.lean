import Gln.GaussianModel.FormsAsCovers.RankModules.Heart.TwistContinuity
import Gln.GaussianModel.FormsAsCovers.ShearedStability.StandardTwist
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.TwistSizes

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Labels
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Shear
open FormsAsCovers.Tests (Ample)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} (R : Type) [Ring R] [BigLength R]

variable (𝔸) in
def scalar (a b : G) : Subring.center B →+ (tw 𝔸 R a ⟶ tw 𝔸 R b) :=
  .mk' (fun x => ⟨fun E => ObjectProperty.homMk ((𝔸.mul R x a b).app E.obj), fun _ _ f => ObjectProperty.hom_ext _ ((𝔸.mul R x a b).naturality f.hom)⟩)
    fun x y => NatTrans.ext (funext fun E => ObjectProperty.hom_ext _ (NatTrans.congr_app (𝔸.mul_of_add R x y) E.obj))

variable {R} in
theorem nil_congr {y : Form 𝒜} {E F : 𝔸.Mod R} (e : E ≅ F) (h : Nil y E.obj) : Nil y F.obj :=
  have c := (Tests.Mods.nilClass (𝔸 := 𝔸) (R := R) y).fin
  c.ext₂ ((IsExt.id_zero E (isZero_zero _)).iso₂ e) h (c.zero (isZero_zero _))

variable {R} in
theorem nil_tw {y : Form 𝒜} {E : 𝔸.Mod R} {a : G} : Nil y ((tw 𝔸 R a).obj E).obj ↔ Nil y E.obj :=
  ⟨fun h => nil_congr (twAdd (add_neg_cancel a) E ≪≫ twZero rfl E) h.twist, (·.twist)⟩

variable {R} in
theorem nil_of_scalar {y : Form 𝒜} {E N : 𝔸.Mod R} {a b : G} (e : a + y.g = b) {p : _ ⟶ N} (t : IsTri ((scalar 𝔸 R a b y.cen).app E) p) : Nil y N.obj :=
  Nil.cone (n := 1) (E := (𝔸.twist R a).obj E.obj) (p := (𝔸.twistAdd R a y.g b e).hom.app E.obj ≫ p.hom)
    ((FinPart.isTri_iff.1 t).of_iso (.refl _) ((𝔸.twistAdd R a y.g b e).app E.obj).symm (.refl _)
      (((Iso.comp_inv_eq _).2 (𝔸.toTwist_twist R y.cen E.obj e).symm).trans (Category.id_comp _).symm)) (pow_one _) (one_smul ..)

variable [Module ℝ G] (A : Ample 𝔸) {g : G}

@[simps T sec] def perfect [Algebra ℚ R] (nef : g ∈ A.nef) : Perfect (𝔸.Mod R) r where
  T a := tw 𝔸 R (a • g)
  unit := eqToIso (congrArg (tw 𝔸 R) (zero_smul ℝ g)) ≪≫
    NatIso.ofComponents (fun E => ObjectProperty.isoMk _ ((𝔸.twistZero R).app E.obj)) fun f => ObjectProperty.hom_ext _ ((𝔸.twistZero R).hom.naturality f.hom)
  add E _ _ _ e := twAdd (by rw [← e, add_smul]) E
  sec a b := ((AddSubgroup.ofClass (𝒜 (b • g - a • g))).comap (Subring.center B).subtype.toAddMonoidHom).map (scalar 𝔸 R _ _)
  id_mem a := ⟨1, show (1 : B) ∈ 𝒜 _ from (sub_self (a • g)).symm ▸ SetLike.one_mem_graded 𝒜,
    NatTrans.ext (funext fun E => ObjectProperty.hom_ext _ (NatTrans.congr_app (𝔸.mul_of_one R) E.obj))⟩
  comp_mem := by
    rintro a b c _ _ ⟨x, m, rfl⟩ ⟨y, n, rfl⟩
    exact ⟨x * y, show x.1 * y.1 ∈ 𝒜 _ from sub_add_sub_cancel' (b • g) (a • g) (c • g) ▸ SetLike.mul_mem_graded (A := 𝒜) m n,
      NatTrans.ext (funext fun E => ObjectProperty.hom_ext _ (𝔸.mul_comp R x y E.obj m).symm)⟩
  divisible {n} ne E := by
    rw [← Int.cast_smul_eq_zsmul ℚ]
    exact ⟨(n : ℚ)⁻¹ • 𝟙 E, by simp [ne], by simp [ne]⟩
  sections {a b} l := by
    obtain ⟨s, d, z⟩ := A.sections (A.nef.smul_mem (sub_nonneg.2 l) nef)
    simp only [sub_smul] at d
    have e i : a • g + (s i).g = b • g := by simp [d]
    have c i := (Tests.Mods.nilClass (𝔸 := 𝔸) (R := R) (s i)).fin
    refine ⟨fun i => scalar 𝔸 R _ _ (s i).cen, fun i E => Nil (s i) E.obj, fun i => ⟨_, show (s i).x ∈ 𝒜 _ from d i ▸ (s i).mem, rfl⟩,
      fun E h => FinPart.isZero_iff.2 (Tests.Mods.covers_ofFn z E.obj _ (fun _ => id) (List.forall_mem_ofFn_iff.2 h)), ?_⟩
    rintro i E N (⟨p, t⟩ | ⟨k, t⟩)
    · exact ⟨nil_tw.1 (nil_of_scalar (e i) t), fun j h => nil_tw.1 ((c j).ext₃ t.isExt (nil_tw.2 h) (nil_tw.2 h))⟩
    · obtain ⟨_, u⟩ := t.rot
      exact ⟨nil_tw.1 (nil_congr (shiftShiftNeg _ (1 : ℤ)) ((c i).shift (-1) (nil_of_scalar (e i) u))),
        fun j h => nil_tw.1 ((c j).ext₂ t.isExt.inv ((c j).shift _ (nil_tw.2 h)) (nil_tw.2 h))⟩

theorem exists_fits [NeZero r] (s : Scale r) {n : ℕ} (l : r ≤ n) (l' : n + r < s.v) : ∃ β steps, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R]
    (σ : Stability (𝔸.Mod R)), Standard s σ → (perfect R A (nsmul_mem A.mem n)).Fits σ β steps := by
  obtain ⟨-, -, β, ⟨p, b⟩, strict⟩ : ∃ a ≥ (0 : ℝ), ∃ β ∈ Ioc (0 : ℝ) (1 / 2), ∀ (R : Type) [Ring R] [BigLength R] (σ : Stability (𝔸.Mod R)),
      Standard s σ → Strict σ (fun E => Shear.rank σ ((tw 𝔸 R (n • 𝔸.h)).obj E)) β :=
    let ⟨a, o, β, m, h⟩ := exists_strict 𝔸 s l l'; ⟨a, o, β, m, fun R _ _ σ k => (h R σ k).2⟩
  have := s.one_le_C
  have one : 1 ≤ n := (NeZero.pos r).trans_le l
  let K : ℝ := s.C * (2 * n) ^ Tests.Mods.twistCostConstant r * s.C
  have k : 0 < K := by positivity
  choose! steps pos slow using fun w p => exists_steps (w := w) r K p
  refine ⟨min β K⁻¹, steps, fun R _ _ _ σ h => ?_⟩
  have := s.le; have := pi_gt_three
  have down {m : ℕ} (b : m ≤ s.v) : σ.Raises σ.toSlicing (tw 𝔸 R (-(m • 𝔸.h))).obj s.ε :=
    (show (-m : ℤ) • 𝔸.h = -(m • 𝔸.h) by simp) ▸ (h.turns_twist (n := -m) (by simpa)).1
  have positive : (perfect R A (nsmul_mem A.mem n)).Positive σ := fun a _ _ p =>
    A.below (Raises.mono (one_nsmul 𝔸.h ▸ down (m := 1) (by omega) : σ.Raises _ (tw 𝔸 R (-𝔸.h)).obj s.ε)) (A.nef.smul_mem p (nsmul_mem A.mem n))
  have mild : σ.Raises σ.toSlicing (tw 𝔸 R ((-1 : ℝ) • n • 𝔸.h)).obj 1 := by rw [neg_one_smul]; exact (down (by omega)).mono
  have mass (a : ℝ) (m : a ∈ Icc 0 1) E : σ.mass ((tw 𝔸 R (a • n • 𝔸.h)).obj E) ≤ K * σ.mass E := by
    have nef := nsmul_mem A.mem n
    grw [h.mass_le, Tests.Mods.norm_tw_le A one (add_mem nef (A.nef.smul_mem m.1 nef))
      (by simpa only [sub_smul, one_smul] using A.nef.smul_mem (sub_nonneg.2 m.2) nef) (.refl _), h.norm_le E]
    exact le_of_eq (by ring)
  exact ⟨positive, ⟨by positivity, min_le_of_left_le b⟩, mild, fun p => ⟨pos _ p, slow _ p _ positive mild mass⟩,
    fun m E => (mul_le_mul_of_nonneg_right (min_le_right ..) (σ.mass_nonneg _)).trans ((inv_mul_le_iff₀ k).2 (mass _ m E)),
    by simpa only [perfect_T, one_smul] using ((strict R σ h).steep b).mono (min_le_left β K⁻¹)⟩

end FormsAsCovers.Labels
