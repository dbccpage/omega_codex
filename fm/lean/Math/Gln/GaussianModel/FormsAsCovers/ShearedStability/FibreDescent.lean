import Gln.GaussianModel.FormsAsCovers.ShearedStability.Defs
import Gln.GaussianModel.Ramanujan.Descent.LineDescent

noncomputable section
namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] {σ : Stability D} {A B C E T O P M : D} {θ φ a b a' b' w η κ : ℝ} {n : ℕ}

theorem proj_le_rk (h : σ.Between (θ - 3 * π / 2) (θ + π / 2) E) : σ.proj θ E ≤ σ.rk θ E := by
  linarith [σ.proj_additive θ (σ.isExt (θ - π / 2) E), σ.rk_eq_proj (h.below.between_hi (θ - π / 2)), σ.rk_hi_le θ (θ - π / 2) E,
    σ.proj_nonneg (θ := θ - π) (h.above.between_lo (θ - π / 2)).mono, proj_sub_pi σ θ (σ.lo (θ - π / 2) E)]

theorem mass_le_of_rk (h : σ.Between (φ - 3 * π / 2) φ E) :
    σ.mass E + σ.proj φ E + σ.proj (φ - π / 2) E ≤ 2 * σ.rk φ E + 2 * σ.rk (φ - π / 2) E := by
  have c := σ.cuts (φ - π) E
  have d := σ.cuts (φ - π / 2) (σ.hi (φ - π) E)
  have h₁ := mass_le_quadrant σ (a := φ - π / 2 - π) (b := φ - π) (h.above.between_lo (φ - π)).mono (by ring)
  have h₂ := mass_le_quadrant σ (c.above.between_lo (φ - π / 2)) (by ring)
  have k := (h.below.hi (φ - π)).between_hi (φ - π / 2)
  simp only [proj_sub_pi] at h₁ h₂
  linarith [mass_le_quadrant σ k (by ring), σ.mass_cuts c, σ.mass_cuts d, σ.proj_additive φ c.1, σ.proj_additive φ d.1,
    σ.proj_additive (φ - π / 2) c.1, σ.proj_additive (φ - π / 2) d.1, σ.rk_eq_proj (θ := φ) k.mono,
    σ.rk_eq_proj (θ := φ - π / 2) (h.below.between_hi (φ - π)).mono, σ.rk_hi_le (φ - π / 2) (φ - π) E,
    (σ.rk_hi_le φ (φ - π / 2) _).trans (σ.rk_hi_le φ (φ - π) E)]

namespace Point
variable (L : Point D)

def fibIso (e : L.up.obj A ≅ B) : L.fib B ≅ L.fib A := coneCongr e (L.up.mapIso e) (L.comm _).symm ≪≫ (L.koszul A).some

theorem ext_biprod (A B : D) : IsExt (L.fib A) (L.fib (A ⊞ B)) (L.fib B) := by
  obtain ⟨c, e, t⟩ := nine (.biprod A B) ((IsTri.biprod A B).map L.up) (L.comm biprod.inl)
  rw [← L.comm, cancel_epi] at e
  rwa [e] at t

theorem additive_fib {ζ : D → ℝ} (h : TriAdditive ζ) (E : D) : ζ (L.fib E) = ζ (L.up.obj E) - ζ E := by linarith [h (ext_cone (L.x E))]

variable {L}

theorem Kills.comp {e : T ⟶ A} (h : L.Kills n e) (f : A ⟶ B) : L.Kills n (e ≫ f) := by
  induction n generalizing A B with
  | zero => rw [Kills] at h ⊢; rw [h, zero_comp]
  | succ n ih => rw [Kills, Category.assoc, L.comm, ← Category.assoc]; exact ih h _

theorem IsPow.kills {y : A ⟶ E} (h : L.IsPow n y) {e : T ⟶ A} (z : e ≫ y = 0) : L.Kills n e := by
  induction h with
  | zero y _ => exact (cancel_mono y).1 (by simpa using z)
  | succ _ ih => exact ih (by simpa using z)

namespace Descends

theorem mono (h : L.Descends σ M a b) (l : a ≤ a') (l' : b ≤ b') : L.Descends σ M a' b' :=
  have ⟨V, W, e, x, y⟩ := h; ⟨V, W, e, x.trans l, y.trans l'⟩

variable (L σ) in
theorem self (M : D) : L.Descends σ M 0 (σ.mass M) :=
  have z := (ext_cone (L.x _)).rot.isZero (L.up.map_isZero (isZero_zero D)) (Functor.map_isZero _ (isZero_zero D))
  ⟨_, M, fun _ h => by rw [h.zero z, zero_add], (σ.mass_zero z).le, le_rfl⟩

variable (L σ) in
theorem fib (B : D) : L.Descends σ ((L.fib B)⟦(-1 : ℤ)⟧) (σ.mass (L.fib B)) 0 :=
  ⟨B⟦(-1 : ℤ)⟧, _, fun _ h => by rw [h.zero (isZero_zero D), add_zero, h.iso (L.shift B).some],
    by rw [σ.mass_iso (L.shift B).some, σ.mass_shift], (σ.mass_zero (isZero_zero D)).le⟩

theorem ext (t : IsExt A B C) : L.Descends σ A a b → L.Descends σ C a' b' → L.Descends σ B (a + a') (b + b') :=
  fun ⟨V, W, e, x, y⟩ ⟨V', W', e', x', y'⟩ => ⟨V ⊞ V', W ⊞ W', fun ζ h => by linarith [h t, e ζ h, e' ζ h, h (L.ext_biprod V V'), h.biprod W W'],
    by linarith [σ.isNorm.le_add (L.ext_biprod V V')], by rw [σ.mass_biprod]; linarith⟩

end Descends

variable (t : σ.Turns σ.toSlicing L.up.obj (π / 6))
include t

theorem below_of_up (h : σ.below θ (L.up.obj E)) : σ.below (θ + π / 6) E :=
  σ.below_iff.2 fun _ a => (Perp.map_iff L.up).1 (h.perp (t.above a))

theorem below_fib (h : σ.below θ E) : σ.below θ (L.fib E) :=
  have e := L.up.objObjPreimageIso E
  ((ext_cone _).below₃ (below_of_up t (h.of_iso e.symm)) (h.of_iso e.symm)).of_iso (L.fibIso e).symm

theorem below_up (h : σ.below θ E) : σ.below θ (L.up.obj E) := (ext_cone _).below₂ h (below_fib t h)

theorem above_fib (h : σ.above θ E) : σ.above (θ - π) (L.fib E) := (ext_cone _).above₃ h (t.above h).mono

theorem IsPow.above {y : A ⟶ E} (h : L.IsPow n y) (k : σ.above θ A) : σ.above (θ - π) E := by
  have f := above_fib t k
  replace k : σ.above (θ - π) A := k.mono
  induction h with
  | zero y _ => exact k.of_iso (asIso y)
  | succ _ ih => exact ih (f.of_iso (L.koszul _).some.symm) ((ext_cone _).above₂ k f)

theorem rk_fib_le (f : A ⟶ B) (k : σ.below θ (cone f)) (l : θ + π / 2 ≤ a) : σ.rk a (L.fib B) ≤ σ.rk a (L.fib A) := by
  have u := L.up.objObjPreimageIso A
  have v := L.up.objObjPreimageIso B
  obtain ⟨g, e⟩ := L.up.map_surjective (u.hom ≫ f ≫ v.inv)
  have k' : σ.below θ (L.up.obj (cone g)) := (k.of_iso (coneCongr u v (by simp [e]))).of_iso (coneMap L.up g)
  obtain ⟨c, -, s⟩ := nine (tri_cone g) ((tri_cone g).map L.up) (L.comm g)
  rw [σ.rk_iso (L.fibIso u), σ.rk_iso (L.fibIso v)]
  linarith [σ.rk_le₂ s a, σ.rk_of_below ((ext_cone c).below₃ (below_of_up t k') k') l]

theorem iterate (b : σ.Between (φ - π / 3) φ B) (f : ∀ a ≥ φ - π / 2, σ.rk a (L.fib B) ≤ κ) (e : T ⟶ B) (k : L.Kills n e)
    (r : σ.rk (φ - π / 3) (cone e) ≤ η) :
    L.Descends σ B (σ.proj φ B + σ.proj (φ - π / 2) B + 4 * n * κ) (2 * (σ.proj (φ - π / 2) B + η) + 4 * n * κ) := by
  induction n generalizing B η with
  | zero =>
    obtain ⟨u, hu⟩ := (tri_cone e).desc (𝟙 _) ((Category.comp_id e).trans k)
    have := σ.proj_nonneg (θ := φ - π / 2) b.mono
    refine (Descends.self σ L B).mono ?_ ?_ <;> push_cast
    · linarith [σ.proj_nonneg (θ := φ) b.mono]
    · linarith [rk_retract (σ := σ) (θ := φ - π / 3) ⟨_, u, hu⟩, σ.rk_eq_proj (θ := φ - π / 3) b.mono, mass_le_two_proj (θ := φ - π / 3) b.mono]
  | succ n ih =>
    have bA : σ.Between (φ - π / 2) φ (L.up.obj B) := ⟨(t.above b.above).mono, below_up t b.below⟩
    have bW := bA.above.between_lo (φ - π / 3)
    have c := σ.isTri (φ - π / 3) (L.up.obj B)
    have bC : σ.below (φ - π) _ := (bW.below.shift 1).of_iso c.coneIso'.symm
    have bF : σ.Between _ _ (L.fib B) := ⟨above_fib t b.above, below_fib t b.below⟩
    have h := ih (η := η + κ) (bA.below.between_hi _)
      (fun a l => (rk_fib_le t _ bC (by angles)).trans ((σ.rk_iso (L.koszul B).some).trans_le (f a l))) _
      (Kills.comp (n := n) (e := e ≫ L.x _) k (σ.hiπ (φ - π / 3) _)) ((σ.rk_le₂ (ext_comp rfl) _).trans (by
        rw [σ.rk_of_below bC]; linarith [σ.rk_le₂ (ext_comp (f := e) (g := L.x B) rfl) (φ - π / 3), f (φ - π / 3) (by angles)]))
    have z a := (L.additive_fib (σ.proj_additive a) B).trans (congrArg (· - _) (σ.proj_additive a c.isExt))
    refine ((Descends.fib σ L B).ext (ext_cone _).inv ((Descends.self σ L _).ext c.isExt h)).mono ?_ ?_ <;> push_cast
    · linarith [mass_le_of_rk (φ := φ) bF.mono, f φ (by angles), f _ le_rfl, z φ, z (φ - π / 2), σ.proj_nonneg (θ := φ) bW.mono,
        σ.proj_nonneg (θ := φ - π / 2) bW.mono]
    · linarith [mass_le_two_proj (θ := φ - π / 2) bW.mono, z (φ - π / 2), f _ le_rfl, proj_le_rk (θ := φ - π / 2) bF.mono]

theorem narrow (p : O ⟶ P) (q : O ⟶ M) (i : T ⟶ M) (hw : w ∈ Icc 0 (1 / 2)) (bO : σ.below φ O) (bP : σ.below φ P) (bM : σ.Between (φ - w) φ M)
    (f : ∀ a ≥ φ - π / 2, σ.rk a (L.fib M) + σ.rk a (L.fib P) ≤ κ) (k : ∀ X (u : M ⟶ X) (v : P ⟶ X), q ≫ u = p ≫ v → L.Kills n (i ≫ u))
    (h : w * σ.mass M + σ.mass (cone p) + σ.mass (cone i) + n * κ ≤ η) : L.Descends σ M (σ.mass M + 60 * η) (60 * η) := by
  obtain ⟨w₀, w₁⟩ := hw
  have := pi_gt_three
  let g := biprod.lift q (-p)
  let u := biprod.inl ≫ toCone g
  have mu : σ.mass (cone u) = σ.mass (cone p) := by
    rw [σ.mass_iso (cross (tri_cone g) (.biprod _ _)).some, biprod.lift_snd, σ.mass_iso (coneNeg _)]
  have bA : σ.below φ (cone g) := (ext_cone g).below₃ bO (bM.below.biprod bP)
  have c := σ.isTri (φ - π / 3) (cone g)
  have bC : σ.below (φ - π) _ := ((σ.below_lo (φ - π / 3) _).shift 1).of_iso c.coneIso'.symm
  have d := iterate t (κ := κ) (η := σ.mass (cone p) + σ.mass (cone i)) (bA.between_hi (φ - π / 3))
    (fun a l => by
      grw [rk_fib_le t _ bC (by angles), rk_fib_le t (θ := φ - π) _ ((bO.shift 1).of_iso (tri_cone g).coneIso'.symm) (by angles),
        σ.rk_le₂ (L.ext_biprod M P), f a l]) _
    ((k _ u (biprod.inr ≫ toCone g) (by
      have := (congrArg (· ≫ toCone g) biprod.lift_eq).symm.trans (tri_cone g).zero
      simpa [add_neg_eq_zero] using this)).comp (σ.hiπ (φ - π / 3) _))
    ((σ.rk_le₂ (ext_comp rfl) _).trans (by
      rw [σ.rk_of_below bC]; linarith [σ.rk_le_mass (φ - π / 3) (cone (i ≫ u)), σ.isNorm.le_add (ext_comp (f := i) (g := u) rfl)]))
  have mW : σ.mass (σ.lo (φ - π / 3) (cone g)) ≤ 16 * σ.mass (cone p) := by
    have l := σ.mass_lo_ext (b := φ - π / 3) (a := φ - w) (w := π / 6) (ext_cone u) ⟨by angles, by angles⟩
    have : √3 < 7 / 4 := (sqrt_lt' (by norm_num)).2 (by norm_num)
    rw [cos_pi_div_six, σ.mass_lo_eq_zero.2 bM.above] at l
    nlinarith [σ.mass_lo_le (φ - w) (cone u), σ.mass_nonneg (σ.lo (φ - π / 3) (cone g))]
  have pm a E := abs_le.1 ((σ.abs_proj_le a E).trans (σ.norm_Z_le E))
  have z a : σ.proj a (σ.hi (φ - π / 3) (cone g)) ≤ σ.proj a M + 17 * σ.mass (cone p) := by
    linarith [σ.proj_additive a (ext_cone u), σ.proj_additive a c.isExt, (pm a (cone u)).2, (pm a (σ.lo (φ - π / 3) (cone g))).1]
  have side : σ.proj (φ - π / 2) M ≤ w * σ.mass M := by
    have l := σ.mass_mul_cos_le (θ := φ - π / 2 + π) (w := w + π / 2) bM.mono (by angles)
    rw [cos_add_pi_div_two, σ.proj_add_pi] at l
    linarith [mul_le_mul_of_nonneg_left (sin_le w₀) (σ.mass_nonneg M)]
  have : 0 ≤ n * κ := mul_nonneg n.cast_nonneg ((add_nonneg (σ.rk_nonneg ..) (σ.rk_nonneg ..)).trans (f _ le_rfl))
  have := σ.mass_nonneg (cone p); have := σ.mass_nonneg (cone i); have := mul_nonneg w₀ (σ.mass_nonneg M)
  refine ((Descends.self σ L _).ext (ext_cone u).inv ((Descends.self σ L _).ext c.isExt d)).mono ?_ ?_
  · linarith [z φ, z (φ - π / 2), (pm φ M).2]
  · linarith [z (φ - π / 2), σ.mass_shift (cone u) (-1)]

end Point
end FormsAsCovers.Shear
