import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.SubmoduleHull
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.Mass

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Ranks
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh len_coh)
open Transport.Frame (irreg IsSharp)
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)
open FormsAsCovers.Shear (twAdd twZero)
open Real

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] (A : Rich 𝔸)

structure IsWindow (h : G) (a b N : ℕ) (C : ℝ) (σ : Stability (𝔸.Mod R)) : Prop where
  ample : IsAmple A h
  order : 1 ≤ a ∧ a ≤ b ∧ b ≤ N
  one_le : 1 ≤ C
  complete : Shear.IsComplete σ
  mass_le (X : 𝔸.Mod R) : σ.mass X ≤ C * size h X
  le_mass (X : 𝔸.Mod R) : size h X ≤ C * σ.mass X
  up {g : G} {θ : ℝ} {X : 𝔸.Mod R} : g ∈ A.nef → σ.below θ X → σ.below θ ((tw 𝔸 R g).obj X)
  turns {δ : ℝ} {g : G} : 0 ≤ δ → Dom A (δ • h) g → σ.Turns σ.toSlicing (tw 𝔸 R g).obj (C * δ)
  cut {X Y Z : 𝔸.Mod R} {θ : ℝ} : IsExt X Y Z → σ.below (θ + 2) X → σ.above θ Z → Frame.Below A h C 1 X Y
  left {X : 𝔸.Mod R} : σ.above (1 / 5) X → Clean A ((r + 2) • b • h) 1 X.obj
  hi_le {X : 𝔸.Mod R} {η : ℝ} : (∀ n ∈ Icc 1 N, side (.Ioi 0) X (n • h) ≤ η) → σ.mass (σ.hi (1 / 5) X) ≤ C * η
  lo_le {X : 𝔸.Mod R} {η : ℝ} : (∀ n ∈ Icc 1 N, side (.Iio 0) X (n • h) ≤ η) → σ.mass (σ.lo (-(1 / 5)) X) ≤ C * η
  key {X Q : 𝔸.Mod R} {Z : GrMod 𝒜 (Spaces R)} {η : ℝ} (φ : Z ⟶ coh 0 X) (f : X ⟶ Q) : (∀ n ∈ Icc 1 N, irreg Q (n • h) ≤ η) →
    len ((coh 0 Q).obj (a • h)) ≤ rank (φ.app (a • h) ≫ (cohMap f).app _) + η → len ((coh 0 Q).obj (b • h)) ≤ len (Z.obj (b • h)) + C * η ∧
      (σ.above (-2) X → σ.above (-2) Q → len (Z.obj (b • h)) ≤ len ((coh 0 Q).obj (b • h)) + η → ∃ (O : _) (j : O ⟶ X),
        φ.app (a • h) ≫ (cohMap (toCone j)).app _ = 0 ∧ σ.below (1 / 10) O ∧ σ.mass (cone (j ≫ f)) ≤ C * η)

namespace IsWindow
variable {A} {h c : G} {a b N n : ℕ} {C η : ℝ} {σ : Stability (𝔸.Mod R)} {X Q : 𝔸.Mod R} (w : IsWindow A h a b N C σ)
include w

theorem clean (x : σ.above (-2) X) : Clean A ((r + 2) • b • h) 0 X.obj := fun c m j l => by
  have := pi_gt_three
  simpa [Frame.homologyLength_shift] using w.left (x.shift (-1)) m (j + 1) (by omega)

theorem isRow (m : b • h - c ∈ A.nef) : IsRow σ (At 𝔸 R c) := by
  obtain ⟨K, d⟩ := (w.ample.eventually c).exists
  have := w.one_le; have := cost_twist_constant_pos r K
  refine ⟨fun t => len_tri t c, fun x => len_eq_zero (w.left x (nef_trans ?_ m) 0 one_pos), cost r K * C, by positivity, fun X => ?_⟩
  · simpa using nef_sub (m := 1) (n := r + 2) (nsmul_mem w.ample.nef b)
  · grw [len_le_row 0 c X, row_le w.ample.nef d, w.le_mass, mul_assoc]

theorem row_le (l : n ≤ N) (X) : Tests.Mods.row X (n • h) ≤ cost r N * C * σ.mass X := by
  have := cost_twist_constant_pos r N
  grw [Transport.row_le w.ample.nef (K := N) ((Dom.of_abs w.ample.nef (x := n) (by simpa)).congr rfl), w.le_mass, mul_assoc]

theorem factor (f : Q ⟶ X) (q : σ.above (-2) Q) (x : σ.above (-2) X) (reg : ∀ n ∈ Icc 1 N, irreg Q (n • h) ≤ η) (l : rank ((cohMap f).app (a • h)) ≤ η) :
    ∃ (O : _) (j : O ⟶ Q), j ≫ f = 0 ∧ σ.below (1 / 10) O ∧ σ.mass (cone j) ≤ C * η := by
  obtain ⟨K, i, t⟩ := IsTri.cocone f
  have : Mono ((cohMap i).app (b • h)) := (w.isRow (by simp)).mono t x
  obtain ⟨O, j, -, k⟩ := (w.key (𝟙 _) i reg (by simpa [len_tri t])).2 (t.isExt.above₁ q x) q
    (le_add_of_le_of_nonneg (len_le_of_mono ((cohMap i).app _)) ((rank_nonneg _).trans l))
  exact ⟨O, j ≫ i, by simp [t.zero], k⟩

theorem quot_le {K} {i : K ⟶ Q} {f : Q ⟶ X} (t : IsTri i f) (k : σ.below (1 / 5) K) (q : σ.above (-2) Q) (x : σ.above (-(7 / 4)) X)
    (reg : ∀ n ∈ Icc 1 N, irreg Q (n • h) ≤ η) (l : rank ((cohMap f).app (a • h)) ≤ η) : σ.mass X ≤ 145 * (C * η) := by
  have := pi_gt_three
  obtain ⟨O, j, z, low, small⟩ := w.factor f q x.mono reg l
  obtain ⟨u, e⟩ := t.lift j z
  have t := (ext_comp e).iso₃ t.coneIso
  linarith [Frame.mass_sub_le t ((ext_cone u).below₃ low k).mono x, σ.isNorm.le₃ t]

end IsWindow

theorem exists_window (r : ℕ) [NeZero r] {a : ℕ} (big : r < a) : ∃ b o N : ℕ, 2 ≤ o ∧ o + r ≤ N ∧ ∀ C₀ : ℝ, ∀ᶠ C in atTop, ∀ (i : Frame.Case r) {h z} {σ : Stability (i.𝔸.Mod i.c.R)},
    Rate.Moves i.𝒜 .univ → IsSharp i.A h C₀ z σ → IsWindow i.A h a b N C (σ.comap (tw _ _ (o • h))) := by
  obtain ⟨b, ab, ℓ, bl, C₁, key⟩ := exists_key r big
  obtain ⟨q, lq, C₂, one₂, first⟩ := exists_range r ((r + 2) * b + ℓ)
  obtain ⟨N, qN, C₃, one₃, second⟩ := exists_range r (q + 2)
  refine ⟨b, q + 1, N + r, by omega, by omega, fun C₀ => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, cost r (q + 1 : ℕ) = c := ⟨_, rfl⟩
  have c0 : 0 < c := hc ▸ cost_twist_constant_pos ..
  filter_upwards [(eventually_all_finset {C₀, C₀ * c, C₀ * c * C₁, C₁, c * Frame.cutCostErrorConstant r C₀ * c, 4000 * C₀ * c * C₂ * C₂, 4000 * C₀ * c * C₃ * C₃}).2
    fun x _ => eventually_ge_atTop x] with C hC
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at hC
  obtain ⟨l₀, l₁, l₂, l₃, l₄, l₅, l₆⟩ := hC
  intro i h z σ moves f
  have nef := f.ample.nef; have one := f.one_le; have := pi_gt_three
  obtain ⟨⟨τ, k⟩, τ', k'⟩ := And.intro (first i f.ample) (second i f.ample)
  have dom : Dom i.A (((q + 1 : ℕ) : ℝ) • h) ((q + 1) • h) := (Dom.refl (nsmul_mem nef (q + 1))).congr
  have back (X : i.𝔸.Mod i.c.R) := twAdd (add_neg_cancel ((q + 1) • h)) X ≪≫ twZero rfl X
  have swap g (X : i.𝔸.Mod i.c.R) := twAdd (add_comm ((q + 1) • h) g) X ≪≫ (twAdd rfl X).symm
  have size₁ (X : i.𝔸.Mod i.c.R) := hc ▸ size_tw nef dom X
  have size₂ X := hc ▸ ((isSize_size h).iso (back X)).ge.trans (size_tw nef dom.neg _)
  set ρ := σ.comap (tw i.𝔸 i.c.R ((q + 1) • h))
  have mass X : ρ.mass X ≤ C₀ * c * size h X := by grw [Stability.mass_comap, f.mass_le, size₁, mul_assoc]
  have below {X : i.𝔸.Mod i.c.R} (x : ∀ c, c - q • h ∈ i.A.nef → ∀ j > 0, X.obj.hl c j = 0) : ρ.below (1 / 10) X :=
    f.of_no_pos fun g d j p => (cohomologyLength_twist₂ ..).trans (x _ (by convert d.1 using 1; module) j p)
  have low X := below (X := τ.lo (1 / 10) X) fun _ m _ => k.no_pos (τ.below_lo ..).mono m
  have high X : ρ.above (-(1 / 10)) (τ'.hi (-(1 / 10)) X) :=
    f.of_no_neg fun g d j p => (cohomologyLength_twist₂ ..).trans (k'.clean (τ'.above_hi ..).mono (by convert d.2 using 1; module) j p)
  have left {X} (x : ρ.above (1 / 5) X) := k.left (X := X) <| Slicing.isZero_lo.1 <| (IsZero.iff_id_eq_zero _).2 <|
    (τ.below_lo ..).hom_ext (((low X).perp x (by norm_num) _).trans zero_comp.symm)
  have clean {X} (x : ρ.above (-2) X) : Clean i.A (ℓ • h) 0 X.obj := fun c m j l => by
    simpa [Frame.homologyLength_shift] using left (x.shift (-1)) (nef_trans (nef_sub nef) m) (j + 1) (by omega)
  have mem : 1 ∈ Icc 1 (N + r) := mem_Icc.2 (by omega)
  refine ⟨f.ample, by omega, one.trans l₀, Shear.isComplete_comap _ f.complete, fun X => (mass X).trans (mul_le_mul_of_nonneg_right l₁ (size_nonneg ..)), fun X => ?_,
    fun m x => (f.up m x).of_iso (swap ..), fun {δ g} p d => ?_, fun {X Y Z θ} t x y => ?_, fun x => (left x).mono (by rw [smul_smul]; exact nef_sub nef),
    fun {X η} l => ?_, fun {X η} l => ?_, fun {X Q Z η} φ u reg onto => ?_⟩
  · have := ρ.mass_nonneg X
    grw [← l₁, size₂, f.le_mass, Stability.mass_comap]; linarith only
  · have t := (f.turns p d).mono (mul_le_mul_of_nonneg_right l₀ p)
    exact ⟨fun _ _ x => (t.below x).of_iso (swap ..), fun _ _ x => (t.above x).of_iso (swap ..)⟩
  · have b := f.cut moves (t.map (tw _ _ ((q + 1) • h))) (Slicing.below.mono (σ := σ.toSlicing) x) y
    have := b.nonneg; have := size_nonneg h Y
    refine ⟨one_pos, by linarith, ?_, fun {δ g} s p l d => ?_⟩
    · grw [size₂ X, (one_mul _).ge.trans b.size, size₁, ← l₄]; linarith only
    have := loss_nonneg h g s Y
    grw [← (isSize_loss h g s).iso (back X), loss_tw nef dom.neg, hc, (one_mul _).ge.trans (b.loss s p l d), size₁, loss_tw nef dom, hc, ← l₄]; linarith only
  · have := side_nonneg.trans (l 1 mem)
    grw [hi_ext ρ (τ.isExt (1 / 10) X) (1 / 10) (1 / 5), ρ.mass_hi_eq_zero.2 (low X), ρ.mass_hi_le, mass, k.le_mass,
      k.hi_le fun n m => l n (by rw [mem_Icc] at m ⊢; omega), ← l₅]
    linarith only
  · have := side_nonneg.trans (l 1 mem)
    grw [lo_ext ρ (τ'.isExt (-(1 / 10)) X) (-(1 / 10)) (-(1 / 5)), ρ.mass_lo_eq_zero.2 (high X), ρ.mass_lo_le, mass, k'.le_mass,
      k'.lo_le fun n m => l n (by rw [mem_Icc] at m ⊢; omega), ← l₆]
    linarith only
  have := (Frame.irreg_nonneg ..).trans (reg 1 mem)
  obtain ⟨later, key⟩ := key i f.ample φ u (fun n m => reg n (by rw [mem_Icc] at m ⊢; omega)) onto
  refine ⟨by grw [later, l₃], fun x y small => ?_⟩
  obtain ⟨O, j, z, pos, near⟩ := key (clean x) (clean y) small
  exact ⟨O, j, z, below fun c m => pos c (nef_trans m (nef_sub nef)), by grw [mass, near, ← l₂]; linarith only⟩

end FormsAsCovers.Summit.Robustness.Ranks
