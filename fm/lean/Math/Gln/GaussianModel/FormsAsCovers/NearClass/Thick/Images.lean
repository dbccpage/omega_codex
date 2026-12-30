import Gln.GaussianModel.FormsAsCovers.NearClass.NormBound.ComplexAxioms
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.ThickComplexes.Main

noncomputable section

namespace FormsAsCovers.Near

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Tests Mods Cox Real Finset Filter Topology
open Infinity.Thickness (Thick isTriClass_thick ext_of cos_maximalWidth mass_res_le subtheory)
open scoped ZeroObject

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {θ a ε : ℝ} {L X I Λ J : 𝔸.Mod R} {y : Form 𝒜} {Z : Set (Form 𝒜)}
  {Q : 𝔸.Mod R → Prop} {t : 𝔸.Mod R → ℝ}

theorem mass_le_proj (b : σ.Between θ (θ + π / 2) L) : σ.mass L ≤ 2 * σ.proj (θ + π / 4) L := by
  have := σ.mass_mul_cos_le' (θ := θ + π / 4) (w := π / 3) b.mono (by angles) (by angles)
  rw [cos_pi_div_three] at this; linarith

theorem mass_le_res (k : Kills y (𝟙 L.obj)) : σ.mass L ≤ σ.mass (res y L) := by
  obtain ⟨u, v, one⟩ := exists_factor k
  have i := FinPart.shiftIso (res y L) (-1)
  exact (σ.mass_retract (B := (res y L)⟦(-1 : ℤ)⟧) ⟨ObjectProperty.homMk (u ≫ i.inv), ObjectProperty.homMk (i.hom ≫ v),
    ObjectProperty.hom_ext _ (by simpa using one)⟩).trans_eq (σ.isNorm.shift ..)

variable (σ θ L X I) in
structure IsImage : Prop where
  ext : IsExt L X I
  sub : σ.Between θ (θ + π / 2) L
  quot : σ.Between θ (θ + π / 4) I

def imageCostMassFactor : ℝ := 2 + 8 / cos (23 * π / 48)

theorem imageCostMassFactor_pos : 0 < imageCostMassFactor := by have := cos_maximalWidth; rw [imageCostMassFactor]; positivity

namespace IsImage

theorem refl (b : σ.Between θ (θ + π / 4) X) : IsImage σ θ 0 X X := ⟨.zero_id (isZero_zero _) _, .zero (isZero_zero _), b⟩

variable (s : IsImage σ θ L X I)
include s

theorem trans (k : IsImage σ θ Λ I J) : ∃ W, IsExt L W Λ ∧ IsImage σ θ W X J :=
  (s.ext.assoc' k.ext).imp fun _ h => ⟨h.1, h.2, h.1.between s.sub k.sub, k.quot⟩

theorem mass_le : σ.mass L + σ.mass I ≤ 2 * σ.mass X := by
  linarith [mass_le_proj s.sub, mass_le_proj (θ := θ) s.quot.mono, σ.proj_additive (θ + π / 4) s.ext, σ.proj_le (θ + π / 4) X, σ.norm_Z_le X]

theorem within (h : Respects σ 1 Z) (q : Mods.Within 1 Z X) : Mods.Within 1 Z L ∧ Mods.Within 1 Z I :=
  let ⟨_, _, t⟩ := s.ext
  ⟨⟨avoids_one _, fun w m => kills_sub t s.sub.below (h.slight w m (avoids_one _) s.quot.above) (q.2 w m).tgt⟩,
    avoids_one _, fun w m => kills_quot t s.sub.below (h.slight w m (avoids_one _) s.quot.above) (q.2 w m).src⟩

theorem res_le [Module ℝ G] (A : Ample 𝔸) (m : IsMild σ) (small : 𝔸.h - y.g ∈ A.nef ∧ 𝔸.h - -y.g ∈ A.nef) (p : 0 ≤ ε)
    (lip : ∀ φ N, σ.proj φ (res y N) ≤ ε * σ.mass N) : σ.mass (res y L) ≤ imageCostMassFactor * (σ.mass (res y X) + ε * σ.mass X) ∧
      σ.mass (res y I) + ε * σ.mass I ≤ imageCostMassFactor * (σ.mass (res y X) + ε * σ.mass X) := by
  have pos N := mul_nonneg p (σ.mass_nonneg N)
  have sum := mul_le_mul_of_nonneg_left s.mass_le p
  have : σ.mass (res y L) ≤ 8 / cos (23 * π / 48) * (σ.mass (res y X) + ε * σ.mass X) := by
    rw [div_mul_eq_mul_div]
    exact (mass_res_le A m small.1 small.2 s.ext s.sub.below s.quot.above).trans
      (div_le_div_of_nonneg_right (by linarith [lip (θ + 7 * π / 48) L, pos I, pos X]) cos_maximalWidth.le)
  have tri := σ.isNorm.le_add (ext_of y s.ext).rot
  rw [σ.isNorm.shift] at tri
  rw [imageCostMassFactor]; constructor <;> linarith [pos L, pos X, σ.mass_nonneg (res y X)]

end IsImage

theorem exists_image_small_cone (h : Respects σ 1 Z) {β m : ℝ} (pε : 0 ≤ ε) (raise : σ.Raises σ.toSlicing (tw y.g).obj (π / 8))
    (lip : ∀ φ N, σ.proj φ (res y N) ≤ ε * σ.mass N) {k : ℕ} (s : ∀ j ≤ k, Slight σ 1 (j • y.g) ∧ σ.above θ ((tw (j • y.g)).obj X))
    (q : Mods.Within 1 Z X) (b : σ.Between θ (θ + π / 4) X) (lt : 2 * σ.proj (θ + π / 4) X < k * β) (le : 2 * σ.proj (θ + π / 4) X ≤ m) :
    ∃ L I, IsImage σ θ L X I ∧ Kills (y ^ k) (𝟙 L.obj) ∧ σ.mass (res y I) ≤ β + (ε * m + β) / cos (7 * π / 16) ∧
      ∀ e, (∀ j ≤ k, Slight σ 1 (j • y.g + e) ∧ σ.above θ ((tw (j • y.g + e)).obj X)) → σ.above θ ((tw e).obj I) := by
  induction k generalizing X with
  | zero => have := mass_le_proj (θ := θ) b.mono; simp only [Nat.cast_zero] at lt; linarith [σ.mass_nonneg X]
  | succ k ih =>
    have one := one_nsmul y.g ▸ s 1 (by simp)
    obtain ⟨L, I, W, e, e', sum, hi, ⟨-, kl, bl⟩, qi, bi, ai⟩ := exists_image h q b one.2 one.1
    have split := σ.proj_additive (θ + π / 4) e
    have mL := mass_le_proj bl
    obtain big | small := le_total β (σ.mass L)
    · obtain ⟨Λ, J, i, n, quiet, up⟩ := ih (fun j _ => ⟨(s j (by omega)).1, ai _ (s j (by omega)).1 (succ_nsmul' y.g j ▸ (s _ (by omega)).2)⟩) qi bi
        (by push_cast at lt; linarith) (by linarith [σ.mass_nonneg L])
      obtain ⟨V, x, i⟩ := IsImage.trans ⟨e, bl, bi⟩ i
      exact ⟨V, J, i, pow_succ' y k ▸ Mods.kills_ext (FinPart.isExt_iff.1 x) kl n, quiet, fun g s => up g fun j _ =>
        ⟨(s j (by omega)).1, ai _ (s j (by omega)).1 (by rw [← add_assoc, ← succ_nsmul']; exact (s _ (by omega)).2)⟩⟩
    refine ⟨0, X, .refl b, (FinPart.isZero_iff.1 (isZero_zero _)).eq_of_src .., ?_, fun g s => by simpa only [zero_nsmul, zero_add] using (s 0 (by simp)).2⟩
    have lo : σ.below (θ + 3 * π / 8) W := e'.rot.below₂ (raise b.below).mono (bi.below.shift 1)
    have x := σ.mass_mul_cos_le' (θ := θ - π / 16) (w := 7 * π / 16) ⟨hi.mono, lo.mono⟩ (by angles) (by angles)
    refine sum.trans_le (add_le_add small ((le_div_iff₀ cos_wide).2 ?_))
    linarith [σ.proj_additive (θ - π / 16) e, σ.proj_additive (θ - π / 16) e', σ.proj_additive (θ - π / 16) (ext_res y X), lip (θ - π / 16) X,
      σ.proj_le (θ - π / 16) L, σ.norm_Z_le L, mul_le_mul_of_nonneg_left ((mass_le_proj b.mono).trans le) pε]

theorem abs_le_of_steps (h : Respects σ 1 Z) {b : ℝ} (pa : 0 ≤ a) (zero : ∀ X, IsZero X → t X = 0) (closed : ∀ {L X I}, IsImage σ θ L X I → Q X → Q I)
    {y : ℕ → Form 𝒜} {d : ℕ → G} {k : ℕ} (e : ∀ i, (y i).g = d (i + 1) - d i) (s : ∀ i ≤ k, ∀ j ≤ k, Slight σ 1 (d j - d i))
    (le : ∀ i L X I, IsImage σ θ L X I → Q X → Mods.Within 1 Z L → Kills (y i) (𝟙 L.obj) → |t X - t I| ≤ a * σ.mass L + b)
    (x : Q X) (q : Mods.Within 1 Z X) (bx : σ.Between θ (θ + π / 4) X) (up : ∀ j ≤ k, σ.above θ ((tw (d j - d 0)).obj X))
    (n : Kills (∏ i ∈ range k, y i) (𝟙 X.obj)) : |t X| ≤ a * (2 * σ.proj (θ + π / 4) X) + k * b := by
  induction k generalizing X y d with
  | zero =>
    simpa [zero X (FinPart.isZero_iff.2 ((avoids_one _).isZero (nil_of_kills n)))] using mul_nonneg pa ((σ.mass_nonneg X).trans (mass_le_proj (θ := θ) bx.mono))
  | succ k ih =>
    rw [prod_range_succ', mul_comm] at n
    obtain ⟨L, I, ext, ⟨ql, kl, bl⟩, qi, ki, bi, ai⟩ := h.step q bx (e 0 ▸ up 1 (by simp)) (e 0 ▸ s 0 (by simp) 1 (by simp))
      (Respects.prod_g (d := fun i => d (i + 1)) (fun i => e (i + 1)) k ▸ s 1 (by simp) (k + 1) le_rfl) n
    have := ih (d := fun i => d (i + 1)) (fun i => e (i + 1)) (fun i _ j _ => s _ (by omega) _ (by omega)) (fun i => le (i + 1)) (closed ⟨ext, bl, bi⟩ x) qi bi
      (fun j _ => ai _ (s _ (by omega) _ (by omega)) (by rw [e, sub_add_sub_cancel']; exact up _ (by omega))) ki
    rw [σ.proj_additive _ ext]; push_cast
    linarith [le 0 L X I ⟨ext, bl, bi⟩ x ql kl, abs_sub_abs_le_abs_sub (t X) (t I), mul_le_mul_of_nonneg_left (mass_le_proj bl) pa]

variable (σ Q t) in
structure AddsOn : Prop extends IsTriClass Q where
  sub {θ X Y W} : IsExt X Y W → σ.below (θ + π / 2) X → σ.above θ W → Q Y → Q X
  add {X Y W} : IsExt X Y W → Q X → Q Y → Q W → t Y = t X + t W

namespace AddsOn

variable (on : AddsOn σ Q t)
include on

theorem eq_zero (X) (z : IsZero X) : t X = 0 := by simpa using on.add (.id_zero X z) (on.zero z) (on.zero z) (on.zero z)

theorem split (e : IsExt L X I) (b : σ.below (θ + π / 2) L) (a : σ.above θ I) (x : Q X) : Q L ∧ Q I ∧ t X = t L + t I :=
  have l := on.sub e b a x; ⟨l, on.ext₃ e l x, on.add e l x (on.ext₃ e l x)⟩

theorem image (s : IsImage σ θ L X I) (x : Q X) : Q L ∧ Q I ∧ t X = t L + t I := on.split s.ext s.sub.below s.quot.above x

theorem abs_le (h : Respects σ 1 Z) (le : ∀ θ X, σ.Between θ (θ + π / 4) X → (∀ g, Slight σ 1 g → σ.above θ ((tw g).obj X)) → Q X → Mods.Within 1 Z X →
    |t X| ≤ a * σ.mass X) (X) : Q X → Mods.Within 1 Z X → |t X| ≤ a * σ.mass X := by
  induction X using σ.thin_induction (w := π / 8) (by positivity) with
  | thin θ X b => exact le (θ - π / 8) X b.mono fun g s => s (avoids_one _) b.above
  | cut θ X Y W c u v =>
    intro y q
    obtain ⟨x, w, e⟩ := on.split c.isExt c.below.mono c.above y
    grw [e, abs_add_le, u x (h.within c q).1, v w (h.within c q).2, σ.mass_cuts c, mul_add]

theorem even (h : Respects σ 1 Z) {A : ℝ} {n : ℕ} (pa : 0 ≤ a) (pA : 0 ≤ A) (pn : 0 < n) (raise : σ.Raises σ.toSlicing (tw y.g).obj (π / 8))
    (lip : ∀ φ N, σ.proj φ (res y N) ≤ A / n * σ.mass N) (near : ∀ N, Q N → Mods.Within 1 Z N → Kills (y ^ n) (𝟙 N.obj) → |t N| ≤ a * σ.mass N)
    (off : ∀ N, Q N → Mods.Within 1 Z N → |t N| ≤ a * σ.mass N + a * n * σ.mass (res y N)) (s : ∀ j ≤ n, Slight σ 1 (j • y.g)) :
    ∀ X, Q X → Mods.Within 1 Z X → |t X| ≤ (5 + (2 * A + 3) / cos (7 * π / 16)) * a * σ.mass X := on.abs_le h fun θ X b up x q => by
  obtain e | pos := (σ.mass_nonneg X).eq_or_lt
  · simp [← e, on.eq_zero X (σ.mass_eq_zero.1 e.symm)]
  have le := (σ.proj_le (θ + π / 4) X).trans (σ.norm_Z_le X)
  obtain ⟨L, I, i, k, quiet, -⟩ := exists_image_small_cone h (β := 3 * σ.mass X / n) (m := 2 * σ.mass X) (by positivity) raise lip (fun j l => ⟨s j l, up _ (s j l)⟩) q b
    (by rw [mul_div_cancel₀ _ (by positivity)]; linarith) (by linarith)
  obtain ⟨u, v, e⟩ := on.image i x
  have := cos_wide
  grw [e, abs_add_le, near L u (i.within h q).1 k, off I v (i.within h q).2, quiet, ← add_assoc, ← mul_add, i.mass_le]
  apply le_of_eq; field_simp; ring

end AddsOn

end FormsAsCovers.Near
