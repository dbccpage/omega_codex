import Gln.GaussianModel.FormsAsCovers.ShearedStability.GoodSheaves.AdditiveBounds

noncomputable section
namespace FormsAsCovers.Shear.Good
open CategoryTheory Limits Set RamanujanBound

variable {C : Type*} [Category C] [Abelian C] [SemiLength C] {δ : C → ℝ} {E O T : C} {ξ c e : End E} {n : ℕ} {s ρ η κ τ Λ : ℝ}

structure IsRoof (ι : O ⟶ E) (ξ c e : End E) (n : ℕ) (η κ : ℝ) : Prop where
  mono : Mono ι
  unit : IsUnit ξ
  comm : Commute c ξ
  poly {T Y : C} (t : T ⟶ E) (p : E ⟶ Y) : (∀ j ≤ n, t ≫ (c ^ j : End E) ≫ p = 0) → t ≫ e ≫ p = 0
  cross : len E ≤ 2 * RamanujanBound.rank (ι ≫ e ≫ cokernel.π ι) + η
  spare : RamanujanBound.rank (ι ≫ (c * ξ : End E) ≫ cokernel.π ι) ≤ κ

structure IsStart (δ : C → ℝ) (ξ e : End E) (f : E ⟶ T) (n : ℕ) (s ρ τ : ℝ) : Prop where
  high : High δ (-(2 * s)) τ T
  low : Low δ (2 * s) τ (kernel f)
  tail {Q : C} (u : E ⟶ Q) : High δ (-s) (s * ρ) Q → RamanujanBound.rank (kernel.ι (orbit ξ f n) ≫ u) ≤ 9 * ρ
  cover {A Y : C} (a : A ⟶ E) (t : E ⟶ Y) : Low δ s (s * ρ) A → kernel.ι f ≫ t = 0 → kernel.ι f ≫ e ≫ t = 0 → RamanujanBound.rank (a ≫ t) ≤ 20 * ρ

namespace IsRoof
variable {ι : O ⟶ E} (R : IsRoof ι ξ c e n η κ) (add : IsAdditive δ) (hi : High δ (-Λ) (s * ρ) E) (lo : Low δ Λ (s * ρ) E)
  (d : 2 * δ O ≤ δ E + s * ρ) (hs : 0 < s) (hΛ : 2 * s ≤ Λ) (hη : Λ * η ≤ s * ρ)
include R add hi lo d hs hΛ hη

theorem tail {Z Q : C} (i : Z ⟶ cokernel ι) [Mono i] (z : Low δ (-(2 * s)) (s * ρ) Z) (k : T ⟶ E)
    (h : ∀ j ≤ n, k ≫ (c ^ j : End E) ≫ cokernel.π ι ≫ cokernel.π i = 0) (u : E ⟶ Q) (q : High δ (-s) (s * ρ) Q) : RamanujanBound.rank (k ≫ u) ≤ 9 * ρ := by
  have := R.mono
  let f := biprod.lift (cokernel.π ι) (e ≫ cokernel.π ι)
  have x := rank_frobenius ι f biprod.fst
  have y := rank_comp_le_left (ι ≫ f) biprod.snd
  rw [biprod.lift_fst, cokernel.condition, RamanujanBound.rank_zero, rank_of_epi (cokernel.π ι)] at x
  rw [Category.assoc, biprod.lift_snd] at y
  have l := Low.pullback (m := η) (z.ext (add.tilt _) (.biprod ..) z) add f (biprod.map i i) hi
    ((lo.quot (cokernel.π ι)).ext (add.tilt _) (.biprod ..) (lo.quot (cokernel.π ι))) (by rw [len_biprod]; linarith [R.cross])
  rw [← pullback.lift_fst_assoc (f := f) (g := biprod.map i i) k (biprod.lift (Abelian.monoLift i (k ≫ cokernel.π ι) (by simpa using h 0 (by simp)))
    (Abelian.monoLift i (k ≫ e ≫ cokernel.π ι) (by simpa using R.poly k _ h))) (by apply biprod.hom_ext <;> simp [f])]
  have := add.of_mono ι; have := add.biprod (cokernel ι) (cokernel ι)
  exact (rank_comp_le_right ..).trans (l.rank_le q _ (9 * ρ))

theorem cover {A B Y O' : C} (j : O' ⟶ O) [Mono j] (r : len O ≤ len O' + η) (d' : δ O' ≤ δ O + 2 * s * ρ) (a : A ⟶ E) (t : E ⟶ Y)
    (h : Low δ s (s * ρ) A) (b : High δ (2 * s) (s * ρ) B) (g : O' ⟶ B) (u v : B ⟶ Y) (hu : g ≫ u = j ≫ ι ≫ t) (hv : g ≫ v = j ≫ ι ≫ e ≫ t) :
    RamanujanBound.rank (a ≫ t) ≤ 17 * ρ + 3 * η := by
  have := R.mono
  let f := biprod.desc (j ≫ ι) (j ≫ ι ≫ e)
  have x := rank_frobenius biprod.inl f (cokernel.π ι)
  have y := rank_comp_le_right biprod.inr (f ≫ cokernel.π ι)
  simp only [f, biprod.inl_desc, biprod.inl_desc_assoc, biprod.inr_desc_assoc, Category.assoc, cokernel.condition, comp_zero, RamanujanBound.rank_zero] at x y
  rw [rank_of_mono (j ≫ ι)] at x
  have z := rank_sylvester j (ι ≫ e ≫ cokernel.π ι)
  rw [rank_of_mono j] at z
  have l := h.pullback (m := 3 * η) add f a ((hi.sub (j ≫ ι)).ext (add.tilt _) (.biprod ..) (hi.sub (j ≫ ι))) lo (by rw [len_biprod]; linarith [R.cross])
  have k := rank_le_pullback f a (a ≫ t)
  rw [← pullback.condition_assoc, show f ≫ t = biprod.map g g ≫ biprod.desc u v by apply biprod.hom_ext' <;> simp [f, hu, hv], ← Category.assoc] at k
  have := add.biprod O' O'
  linarith [rank_comp_le_left (pullback.fst f a ≫ biprod.map g g) (biprod.desc u v), R.cross, rank_le_src (ι ≫ e ≫ cokernel.π ι),
    l.rank_le (b.ext (add.tilt _) (.biprod ..) b) (pullback.fst f a ≫ biprod.map g g) (17 * ρ)]

theorem exists_start (hκ : 2 ^ n * κ ≤ η) (hτ : τ ∈ Ioc 0 (s * ρ)) : ∃ (T : C) (f : E ⟶ T), IsStart δ ξ e f n s ρ τ := by
  have := R.mono; have := hτ.1; have := hτ.2
  have pκ := (rank_nonneg _).trans R.spare
  have small : 2 * s * η ≤ s * ρ := (mul_le_mul_of_nonneg_right hΛ (.trans (by positivity) hκ)).trans hη
  obtain ⟨Z, i, _, z, h⟩ := ((Low.move (lo.quot (cokernel.π ι)) (-(2 * s)) le_rfl).floor (add.tilt _)).exists_best (s := τ / 2 / 2 ^ n)
    (add.tilt _) (by positivity)
  replace h : High δ _ (τ / 2) _ := (h.copies (add.tilt _) n).mono (le_of_eq (by field_simp))
  let v := orbit (c * ξ) (cokernel.π ι ≫ cokernel.π i) n
  obtain ⟨X, j, _, x, y⟩ := (High.move (hi.sub (kernel.ι v)) (2 * s) le_rfl).exists_best (add.tilt _) (half_pos hτ.1)
  have y' : High δ (-(2 * s)) (τ / 2) (cokernel j) := fun A a _ => by rw [tilt]; linarith [High.le y a, mul_nonneg hs.le (len_nonneg A)]
  refine ⟨_, cokernel.π (j ≫ kernel.ι v), (y'.ext (add.tilt _) (.cokernel_comp ..) (h.sub (Abelian.factorThruCoimage v))).mono,
    (x.quot (Abelian.factorThruImage (j ≫ kernel.ι v))).mono, fun u q => ?_, fun a t l p q => ?_⟩
  · have := (isUnit_iff_isIso _).1 (R.unit.pow n)
    refine .trans (by simp) (R.tail add hi lo d hs hΛ hη i (z.mono (by linarith [div_le_self (half_pos hτ.1).le (one_le_pow₀ (n := n) one_le_two)]))
      (kernel.ι (orbit ξ (cokernel.π (j ≫ kernel.ι v)) n) ≫ (ξ ^ n : End E)) (fun k l => ?_) (inv (ξ ^ n : End E) ≫ u) q)
    have x : (ξ ^ n : End E) ≫ (c ^ k : End E) = (ξ ^ (n - k) : End E) ≫ ((c * ξ) ^ k : End E) := by
      rw [← End.mul_def, ← End.mul_def, R.comm.mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' l]
    rw [Category.assoc, reassoc_of% x, ← Category.assoc]
    refine comp_orbit (show _ ≫ v = 0 from ?_) k l
    simpa using comp_orbit (kernel.condition (orbit ξ (cokernel.π (j ≫ kernel.ι v)) n)) (n - k) (by omega) =≫ cokernel.desc _ v (by simp)
  have r : RamanujanBound.rank (ι ≫ v) ≤ η := by linarith [rank_orbit (p := cokernel.π ι ≫ cokernel.π i) ι (by simp) R.spare n]
  have k := h.le (image.ι (ι ≫ v))
  rw [len_image] at k
  refine (R.cover add hi lo d hs hΛ hη (kernel.ι (ι ≫ v)) (by rw [len_kernel]; linarith) (by linarith [add.kernel (ι ≫ v), mul_le_mul_of_nonneg_left r hs.le])
    a t l y.mono (kernel.lift v (kernel.ι (ι ≫ v) ≫ ι) (by simp) ≫ cokernel.π j)
    (cokernel.desc j (kernel.ι v ≫ t) (by simpa using Abelian.factorThruImage _ ≫= p))
    (cokernel.desc j (kernel.ι v ≫ e ≫ t) (by simpa using Abelian.factorThruImage _ ≫= q)) (by simp) (by simp)).trans ?_
  nlinarith

end IsRoof
end FormsAsCovers.Shear.Good
