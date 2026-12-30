import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.CutErrorBounds
import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.Cuts

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Hodge
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing FormsAsCovers.Language Real Finset Transport Transport.Frame MeasureTheory
open FormsAsCovers.Shear (tw twAdd twZero)
open RamanujanBound.Descent (cone ext_cone nine)

section
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {X : D} {θ : ℝ}

theorem abs_cos_le_arch (l : |θ| ≤ 3 * π / 2) : |cos θ| ≤ 2 * Stability.arch θ - cos θ := by
  have p := Stability.arch_nonneg θ
  have : cos θ ≤ Stability.arch θ := (le_total |θ| (π / 2)).elim (fun h => (Stability.arch_of_le h).ge) fun h =>
    (cos_abs θ ▸ cos_nonpos_of_pi_div_two_le_of_le h (by linarith)).trans p
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem mass_le_ranks (h : σ.Between (θ + 1 / 2 - 3 * π / 2) (θ + 3 * π / 2) X) :
    σ.mass X / 4 ≤ 2 * σ.rk θ X - σ.proj θ X + (2 * σ.rk (θ + 1 / 2) X - σ.proj (θ + 1 / 2) X) := by
  have e θ : 2 * σ.rk θ X - σ.proj θ X = ∫ t, 2 * Stability.arch (t - θ) - cos (t - θ) ∂σ.meas X := by
    rw [integral_sub (σ.integrable (by fun_prop) _) (σ.integrable (by fun_prop) _), integral_const_mul, σ.proj_eq_integral]; rfl
  rw [e, e, ← integral_add (σ.integrable (by fun_prop) _) (σ.integrable (by fun_prop) _)]
  refine le_of_eq_of_le (by simp [div_eq_mul_inv]) (integral_mono_ae (integrable_const (4⁻¹ : ℝ)) (σ.integrable (by fun_prop) _)
    ((σ.ae_of_between h).mono fun t ⟨a, b⟩ => ?_))
  have s := sin_sub (t - θ) (t - (θ + 1 / 2))
  rw [show t - θ - (t - (θ + 1 / 2)) = 1 / 2 by ring] at s
  have k x y : |sin x * cos y| ≤ |cos y| := by grw [abs_mul, abs_sin_le_one, one_mul]
  linarith [abs_cos_le_arch (θ := t - θ) (abs_le.2 ⟨by linarith, by linarith⟩), abs_cos_le_arch (θ := t - (θ + 1 / 2)) (abs_le.2 ⟨by linarith, by linarith⟩),
    abs_le.1 (k (t - θ) (t - (θ + 1 / 2))), abs_le.1 (k (t - (θ + 1 / 2)) (t - θ)), show 1 / 4 ≤ sin (1 / 2) from
      le_trans (by field_simp; linarith [pi_le_four]) (mul_le_sin (by simp) (by linarith [two_le_pi]))]

theorem sum_rk_quarter (σ : Stability D) (θ : ℝ) (J : Finset ℤ) (X : D) : ∑ k ∈ J, σ.rk (k * (π / 4) + θ) X ≤ 4 * σ.mass X := by
  rw [← sum_fiberwise_of_maps_to (g := (· % 4)) (t := Ico (0 : ℤ) 4) fun _ _ => by simp; omega]
  refine (sum_le_card_nsmul _ _ (σ.mass X) fun i _ => ?_).trans (by simp)
  refine le_of_eq_of_le ?_ (Hall.Angles.Ordinary.sum_rk_le (θ := i * (π / 4) + θ) (J := {k ∈ J | k % 4 = i}.image (· / 4)) ..)
  rw [sum_image fun a m b n e => by simp at m n e; omega]
  refine sum_congr rfl fun k m => ?_
  have : (k : ℝ) = i + 4 * (k / 4 : ℤ) := mod_cast by simp at m; omega
  congr 1; rw [this]; ring

abbrev quarter (σ : Stability D) (k : ℤ) (X : D) : D := σ.slice (k * (π / 4)) (k * (π / 4) + π / 4) X

theorem exists_quarterKernelsImages (σ : Stability D) (X : D) : ∃ J : Finset ℤ, ∀ t : D → ℝ, (∀ θ, IsZero (σ.lo θ X) → t (σ.lo θ X) = 0) → (∀ θ, (σ.lo θ X ≅ X) → t (σ.lo θ X) = t X) →
    (∀ θ, σ.Cuts θ (σ.lo θ X) (σ.lo (θ + π / 4) X) (σ.slice θ (θ + π / 4) X) → t (σ.lo (θ + π / 4) X) = t (σ.lo θ X) + t (σ.slice θ (θ + π / 4) X)) →
    t X = ∑ k ∈ J, t (quarter σ k X) := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (σ.exists_above X) (σ.exists_below X)
  have pos : 0 < π / 4 := by positivity
  obtain ⟨i, li⟩ := exists_int_lt (a / (π / 4))
  obtain ⟨j, lj⟩ := exists_int_gt (max (i : ℝ) (b / (π / 4)))
  rw [max_lt_iff, div_lt_iff₀ pos] at lj
  refine ⟨.Ico i j, fun t zero iso add => ?_⟩
  rw [← iso _ (hb.mono lj.2.le).loIso]
  have l : i ≤ j := mod_cast lj.1.le
  clear lj
  induction j, l using Int.leInduction with
  | base => simpa using zero _ (isZero_lo.2 (ha.mono ((lt_div_iff₀ pos).1 li).le))
  | succ j l ih =>
    rw [← insert_Ico_right_eq_Ico_add_one l, sum_insert (by simp), Int.cast_add, Int.cast_one, add_one_mul, add _ (σ.cuts_lo (by linarith) X), ih, add_comm]

end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r]
  {𝔸 𝔸' : Axes 𝒜 r} [Same 𝔸 𝔸'] {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {g : G} {z : B} {θ φ δ : ℝ} {X Y Z : 𝔸.Mod R}

variable (r) in
def scale : Scale r := ⟨1 / 10, by simp, le_rfl, 0, (Grand.GradedComplexes.exists_standard r 0).choose + 1⟩

variable (𝔸') in
abbrev sight : 𝔸.Mod R ⥤ (lines r).Mod R := switch 𝔸' ⋙ FinPart.map (𝔸'.U R)

variable (𝔸') in
def gap (g : G) (z : B) (X : 𝔸.Mod R) : (lines r).Mod R := (FinPart.map (up r R)).obj (cone (Thick.mul 0 g z ((switch 𝔸').obj X)))

variable (𝔸') in
def sliceTwistIso (g : G) (X : 𝔸.Mod R) : (sight 𝔸').obj ((tw 𝔸 R g).obj X) ≅ (FinPart.map (up r R)).obj ((Thick.down g).obj ((switch 𝔸').obj X)) :=
  (FinPart.map (𝔸'.U R)).mapIso (switchTw g X).symm ≪≫ (FinPart.map (up r R)).mapIso (Thick.pushIso g _)

variable (𝔸') in
theorem mass_gap (g z) (X : 𝔸.Mod R) : letI m := ((scale r).lines R).mass (gap 𝔸' g z X)
    m ≤ (scale r).C ^ 2 * loss 𝔸'.h g z X ∧ loss 𝔸'.h g z X ≤ (scale r).C * m := by
  rw [← loss_switch (𝔸' := 𝔸'), loss_polar]; exact Thick.mass_up ..

variable (𝔸') in
theorem mass_sight (X : 𝔸.Mod R) : ((scale r).lines R).mass ((sight 𝔸').obj X) ≤ (scale r).C ^ 2 * size 𝔸'.h X := by
  rw [← size_switch (𝔸' := 𝔸'), size_polar]
  exact (Thick.mass_up _ ((FinPart.map (𝔸'.toSpace.push R)).obj _)).1.trans_eq congr(_ * ENNReal.toReal $(𝔸'.toSpace.esize_push R ((switch 𝔸').obj X).obj))

variable [Module ℝ G] {A : Rich 𝔸}

structure IsPlain (𝔸' : Axes 𝒜 r) [Same 𝔸 𝔸'] (A : Rich 𝔸) (σ : Stability (𝔸.Mod R)) : Prop where
  ample : IsAmple A 𝔸'.h
  sees : σ.Turns ((scale r).lines R).toSlicing (sight 𝔸').obj (1 / 80)
  convex {g : G} {θ : ℝ} {X : 𝔸.Mod R} : g ∈ A.nef → σ.below θ X → σ.below θ ((tw 𝔸 R g).obj X)
  turns {g : G} : Dom A 𝔸'.h g → σ.Turns σ.toSlicing (tw 𝔸 R g).obj (1 / 10)
  mass_le (X : 𝔸.Mod R) : σ.mass X ≤ (scale r).C * size 𝔸'.h X
  le_mass (X : 𝔸.Mod R) : size 𝔸'.h X ≤ (scale r).C * σ.mass X
  mass_le_slice_mass (X : 𝔸.Mod R) : σ.mass X ≤ ((scale r).lines R).mass ((sight 𝔸').obj X)

variable (R) in
theorem exists_plain [Algebra ℚ R] (am : IsAmple A 𝔸'.h) : ∃ σ : Stability (𝔸.Mod R), IsPlain 𝔸' A σ := by
  obtain ⟨σ, st⟩ := (Grand.GradedComplexes.exists_standard r 0).choose_spec (scale r) (Nat.le_succ _) 𝔸' am.richOfAmple.regular R
  have us : Thick.IsUsual (scale r) σ := ⟨st, Nat.le_add_left ..⟩
  have sz (X : 𝔸.Mod R) : size 𝔸'.h X = ‖(switch 𝔸').obj X‖ := (size_switch X).symm.trans (size_polar _)
  have up {g} (d : Dom A 𝔸'.h g) : σ.Raises σ.toSlicing (tw 𝔸' R g).obj (1 / 10) := fun _ X b =>
    (am.richOfAmple.below us.mild d.1 ((st.turns_twist (n := -1) (by simpa using us.2)).below b)).of_iso (twAdd (by simp) X)
  refine ⟨σ.comap (switch 𝔸'), am, ?_, fun n b => (am.richOfAmple.below us.mild n b).of_iso (switchTw ..),
    fun d => ⟨fun _ _ b => (up d b).of_iso (switchTw ..), fun _ _ a => (Tests.Mods.lowers_of_raises (up d.neg) a).of_iso (switchTw ..)⟩,
    fun X => ?_, fun X => ?_, fun X => ?_⟩
  · have t := st.turns_U.mono (show (1 / 10 / 8 : ℝ) ≤ 1 / 80 by norm_num)
    exact ⟨fun _ _ b => t.below b, fun _ _ a => t.above a⟩
  all_goals rw [Stability.mass_comap]
  exacts [sz X ▸ st.mass_le _, sz X ▸ st.norm_le _, st.mass_le_U _]

variable (r) in
irreducible_def localCostSliceConstant : ℝ := 8 * (scale r).C ^ 3 * (1 + slope r)

theorem localCostSliceConstant_pos : 0 < localCostSliceConstant r := by have := (scale r).one_le_C; have := slope_pos r; have := cost_twist_constant_pos r 1; rw [localCostSliceConstant_def]; positivity

namespace IsPlain
variable (f : IsPlain 𝔸' A σ)
include f

section
variable (d : Dom A 𝔸'.h g) (c : (Thick.down 0).obj ((switch 𝔸').obj X) ⟶ (Thick.down g).obj ((switch 𝔸').obj X))
include d

theorem below_cone (b : σ.below θ X) : ((scale r).lines R).below (θ + 1 / 8) ((FinPart.map (up r R)).obj (cone c)) :=
  have l {g} (d : Dom A 𝔸'.h g) := (f.sees.below ((f.turns d).below b)).of_iso (sliceTwistIso 𝔸' g X)
  ((ext_cone c).map _).below₃ (l (.zero d.nef)) (l d).mono

theorem above_cone (a : σ.above θ X) : ((scale r).lines R).above (θ - π - 1 / 8) ((FinPart.map (up r R)).obj (cone c)) :=
  have l {g} (d : Dom A 𝔸'.h g) := (f.sees.above ((f.turns d).above a)).of_iso (sliceTwistIso 𝔸' g X)
  ((ext_cone c).map _).above₃ (l (.zero d.nef)) (l d).mono

theorem rk_quot (t : IsExt X Y Z) (b : σ.below θ Z) (l : θ + 1 / 8 + π / 2 ≤ φ) :
    ((scale r).lines R).rk φ (gap 𝔸' g z Y) ≤ ((scale r).lines R).rk φ (gap 𝔸' g z X) := by
  obtain ⟨u, _, t⟩ := t.map (switch 𝔸')
  obtain ⟨c, -, e⟩ := nine (t.map (Thick.down 0)) (t.map (Thick.down g)) (Thick.mul_comm u 0 g z)
  exact (Stability.rk_le₂ _ (e.map (FinPart.map (up r R))) φ).trans_eq (by rw [Stability.rk_of_below _ (f.below_cone d c b) l, add_zero]; rfl)

theorem rk_sub (t : IsExt X Y Z) (a : σ.above θ Z) (l : φ + 1 / 8 + π / 2 ≤ θ) :
    ((scale r).lines R).rk φ (gap 𝔸' g z X) ≤ ((scale r).lines R).rk φ (gap 𝔸' g z Y) := by
  obtain ⟨u, _, t⟩ := t.map (switch 𝔸')
  obtain ⟨c, -, e⟩ := nine (t.map (Thick.down 0)) (t.map (Thick.down g)) (Thick.mul_comm u 0 g z)
  exact (Stability.rk_le₁ _ (e.map (FinPart.map (up r R))) φ).trans_eq (by rw [Stability.rk_of_above _ (f.above_cone d c a), add_zero]; rfl)

end

variable (p : 0 ≤ δ) (l : δ ≤ 1) (d : Dom A (δ • 𝔸'.h) g)
include p l d

theorem loss_le (b : σ.Between (θ + 5 / 8 - π / 2) (θ + π) X) {m : ℝ} (k : ∀ φ ∈ ({θ, θ + 1 / 2} : Set ℝ), ((scale r).lines R).rk φ (gap 𝔸' g z X) ≤ m) :
    loss 𝔸'.h g z X ≤ localCostSliceConstant r * (2 * m + δ * size 𝔸'.h X) := by
  have e := d.of_le f.ample.nef l
  have one := (scale r).one_le_C; have := slope_pos r; have := cost_twist_constant_pos r 1; have := size_nonneg 𝔸'.h X
  have m0 : 0 ≤ m := (Stability.rk_nonneg ..).trans (k θ (by simp))
  rw [one_smul] at e
  have pr φ : |((scale r).lines R).proj φ (gap 𝔸' g z X)| ≤ (scale r).C ^ 2 * slope r * (δ * size 𝔸'.h X) := by
    have add := ((scale r).lines R).proj_additive φ
    rw [gap, ← sub_eq_of_eq_add' (add ((ext_cone _).map _)), ← add.iso (sliceTwistIso ..), ← add.iso (sliceTwistIso ..), add.iso ((sight 𝔸').mapIso (twZero rfl X))]
    exact abs_tw_le f.ample (add.comp (sight 𝔸')) (sq_nonneg _) (fun E => (Rate.Fast.abs_proj ..).trans (mass_sight 𝔸' E)) p l d X
  have key : ((scale r).lines R).mass (gap 𝔸' g z X) ≤ 16 * ((scale r).C ^ 2 * m) + 8 * ((scale r).C ^ 2 * slope r * (δ * size 𝔸'.h X)) := by
    have := two_le_pi
    linarith [mass_le_ranks (θ := θ) (X := gap 𝔸' g z X) ⟨(f.above_cone e _ b.1).mono, (f.below_cone e _ b.2).mono⟩, k θ (by simp), k (θ + 1 / 2) (by simp),
      abs_le.1 (pr θ), abs_le.1 (pr (θ + 1 / 2)), le_mul_of_one_le_left m0 (one_le_pow₀ (n := 2) one)]
  grw [(mass_gap ..).2, key, localCostSliceConstant_def, ← sub_nonneg]; ring_nf; positivity

theorem loss_slice (θ) (X : 𝔸.Mod R) : loss 𝔸'.h g z (σ.slice θ (θ + π / 4) X) ≤ localCostSliceConstant r * (2 * (((scale r).lines R).rk (θ + (1 / 8 - π / 2)) (gap 𝔸' g z X) +
    ((scale r).lines R).rk (θ + (1 / 8 - π / 2 + 1 / 2)) (gap 𝔸' g z X)) + δ * size 𝔸'.h (σ.slice θ (θ + π / 4) X)) := by
  have := pi_gt_three
  have e : Dom A 𝔸'.h g := (d.of_le f.ample.nef l).congr
  refine f.loss_le p l d (θ := θ + (1 / 8 - π / 2)) (σ.between_slice ..).mono fun φ m => ?_
  grw [f.rk_quot e (σ.cuts_lo (a := θ) (by linarith) X).1.rot ((σ.below_lo ..).shift (θ := θ - π) 1), f.rk_sub e (σ.isExt ..) (σ.above_hi ..)]
  all_goals obtain rfl | rfl := m
  any_goals linarith
  all_goals simp [add_assoc]

theorem loss_image (t : IsExt X Y Z) (b : σ.Between (θ - π / 8) (θ + π / 4) Y) (k : σ.below (θ - 3 * π / 8) Z) :
    loss 𝔸'.h g z Y ≤ localCostSliceConstant r * (2 * ((scale r).C ^ 2 * loss 𝔸'.h g z X) + δ * size 𝔸'.h Y) := by
  have := pi_gt_three
  refine f.loss_le p l d (θ := θ + π / 8 + 1 / 8) b.mono fun φ m => ?_
  grw [f.rk_quot (d.of_le f.ample.nef l).congr t k (by obtain rfl | rfl := m <;> linarith), Stability.rk_le_mass, (mass_gap ..).1]

theorem sum_loss_le (J : Finset ℤ) (X : 𝔸.Mod R) :
    ∑ k ∈ J, loss 𝔸'.h g z (quarter σ k X) ≤ localCostSliceConstant r * (16 * ((scale r).C ^ 2 * loss 𝔸'.h g z X) + δ * ∑ k ∈ J, size 𝔸'.h (quarter σ k X)) := by
  have := localCostSliceConstant_pos (r := r)
  refine (sum_le_sum fun k _ => f.loss_slice p l d ..).trans ?_
  simp only [← mul_sum, sum_add_distrib]
  grw [sum_rk_quarter, sum_rk_quarter, (mass_gap ..).1]; linarith

end IsPlain

end FormsAsCovers.Summit.Robustness.Hodge
