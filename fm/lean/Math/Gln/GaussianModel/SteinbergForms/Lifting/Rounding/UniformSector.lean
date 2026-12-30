import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.Existence

noncomputable section

namespace SteinbergForms.Lifting.OnLines
open CategoryTheory Limits RamanujanBound Axes Large RamanujanBound.Lines RamanujanBound.Symmetric Slicing Preadditive poly Monomial
open Finset hiding sum_comp
open scoped ENNReal

universe u v

variable {r : ℕ} [NeZero r]

section
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℚ C] [SemiLength C] {R : Type} [Ring R] [BigLength R] (F : C ⥤ ModuleCat.{0} R) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] (hF : ∀ W, elen (F.obj W) = .ofReal (len W))

include hF in
theorem exists_theory {u M : ℝ} (pos : 0 < u) (p : 0 ≤ M)
    (fin : ∀ W, ∃ f, u * ((scale r).lines R).mass ⟨(sheaf r R).obj (series (orthant r) (F.obj W)), f⟩ ≤ M * len W)
    (back : ∀ E, (sector r R pos).σ.mass E ≤ M * (sector r R pos).σ.mass ((sector r R pos).τ.obj E)) : ∃ L : (sector r R pos).Line C M,
      ∀ e : box r 0, L.Theory (fun b : Descent e.1 => b.deg.toNat) fun f a j => (hrank f.hom (place e a) j).toReal := by
  choose fin bound using fin
  let O := (isFin _).lift (F ⋙ functor R (orthant r) ⋙ sheaf r R) fin
  have : O.Additive := ⟨ObjectProperty.hom_ext _ (F ⋙ functor R (orthant r) ⋙ sheaf r R).map_add⟩
  have ne {X Y : (lines r).Mod R} (f : X ⟶ Y) a j : hrank f.hom a j ≠ ∞ := ne_top_of_le_ne_top (cohomologyLength_ne_top₂ X.2 a j) (hrank_le_src ..)
  refine ⟨⟨O, fun h => FinPart.isTri_iff.2 (isTri_sheaf (functor_exact (s := orthant r) (h.map_of_exact F))), fun W => between_sheaf (good _) (fin W), p,
    fun W => (Stability.mass_scale _ pos).trans_le (bound W), back⟩, fun e => ⟨by simp,
      fun f g a j => ⟨ENNReal.toReal_mono (ne _ _ _) (hrank_comp_le_left ..), ENNReal.toReal_mono (ne _ _ _) (hrank_comp_le_right ..)⟩, ?_,
      fun f a => funext fun j => congrArg _ ((hrank_twist ..).trans (by congr 1; ext; simp [place]; ring)),
      fun i => funext₂ fun _ _ => congrArg _ (cohomologyLength_congr₂ ((isFin _).ι.mapIso i) ..),
      fun W a j => (congrArg _ (series_orthant_eq_sum_length F hF e.2 W a j)).trans (ENNReal.toReal_ofReal (ite_nonneg (sum_nonneg fun _ _ => len_nonneg _) le_rfl)), ?_⟩⟩
  · rintro X Y Z f g ⟨h, m⟩ a j
    have k {X Y Z : (lines r).Mod R} {f : X ⟶ Y} {g : Y ⟶ Z} (t : IsTri f g) :
        (hrank (𝟙 Y : Y ⟶ Y).hom (place e a) j).toReal = (hrank f.hom (place e a) j).toReal + (hrank g.hom (place e a) j).toReal :=
      (congrArg _ (cohomologyLength_eq_hrank_add (FinPart.isTri_iff.1 t) ..)).trans (ENNReal.toReal_add (ne _ _ _) (ne _ _ _))
    have s {X Y : (lines r).Mod R} (f : X ⟶ Y) : hrank (f⟦(1 : ℤ)⟧').hom (place e a) j = hrank f.hom (place e a) (j + 1) :=
      ((hrank_comp_iso ..).symm.trans (congrArg (hrank · _ _) (((isFin _).ι.commShiftIso (1 : ℤ)).hom.naturality f))).trans
        ((hrank_iso_comp ..).trans (hrank_shift f.hom 1 ..))
    have m' := Pretriangulated.rot_of_distTriang _ m
    have := k (f := h) (g := f⟦(1 : ℤ)⟧') (neg_neg (f⟦(1 : ℤ)⟧') ▸ (isTri_of_mem (Pretriangulated.rot_of_distTriang _ m')).neg_right)
    rw [← CategoryTheory.Functor.map_id, s, s] at this
    linarith [k ⟨h, m⟩, k (f := g) (g := h) (isTri_of_mem m')]
  · intro V W δ a
    rw [← ENNReal.ofReal_le_iff_le_toReal (ne _ _ _), ENNReal.ofReal_sum_of_nonneg fun _ _ => rank_nonneg _]
    refine (le_hrank F hF e.2 δ a).trans_eq (congrArg (hrank · _ _) (Eq.symm ?_))
    simp only [Sector.Line.times, comp_sum, ← Functor.map_comp_assoc]
    exact (isFin _).ι.map_sum ..

end

theorem _root_.SteinbergForms.Lifting.Pure.mono {h x k} {η δ : ℝ} (p : Pure h x k η) (l : η ≤ δ) : Pure h x k δ := fun j => (p j).trans (by split <;> simp [l])

variable (r) in
theorem exists_line : ∃ (w : ℕ) (K M : ℝ) (c : ℕ → ℂ), 0 ≤ K ∧ (∑ j ∈ range w, c j).re = 1 ∧
    ∀ {C : Type u} [Category.{v} C] [Abelian C] [Linear ℚ C] [SemiLength C] {R : Type} [Ring R] [BigLength R] (F : C ⥤ ModuleCat.{0} R) [F.Additive]
      [PreservesFiniteLimits F] [PreservesFiniteColimits F], (∀ W, elen (F.obj W) = .ofReal (len W)) →
        ∃ (S : Sector ((lines r).Mod R) (r + 1)) (L : S.Line C M), L.Rounds w K c := by
  obtain ⟨u, pos, one⟩ : ∃ u > 0, u * _ = 1 := ⟨_, inv_pos.2 (point_pos r), inv_mul_cancel₀ (point_pos r).ne'⟩
  obtain ⟨K₁, _, finite⟩ := exists_finite r
  obtain ⟨K₂, _, back⟩ := exists_untwist r
  obtain ⟨K₃, _, low⟩ := exists_low r
  obtain ⟨w, hw⟩ : ∃ w, w = (scale r).far.toNat + 2 * r + 3 := ⟨_, rfl⟩
  obtain ⟨W, res⟩ := exists_resolution.{u, v} (r + 1) w
  obtain ⟨B, hb⟩ := ((box r 0).image fun e => Fintype.card (Descent e)).exists_le
  obtain ⟨N, hn⟩ := ((range w).image fun a => #(monomials (r + 1) a)).exists_le
  simp only [forall_mem_image, mem_range] at hb hn
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ, ∀ f : ℕ → ℂ, ∑ j ∈ range (W + 3 * r + 3), c j * f j =
      u * ∑ e ∈ box r 0, weight (fun _ => (scale r).point) e * ∑ b : Descent e, f (r + 1 + (r + 1 + b.deg.toNat)) := by
    refine ⟨fun j => ∑ e ∈ box r 0, ∑ b : Descent e, if r + 1 + (r + 1 + b.deg.toNat) = j then u * weight (fun _ => (scale r).point) e else 0, fun f => ?_⟩
    simp only [sum_mul, mul_sum, sum_comm (s := range _)]
    exact sum_congr rfl fun e _ => sum_congr rfl fun b _ => by have := b.mem.2; simp [mul_assoc]; omega
  refine ⟨W + 3 * r + 3, (u * K₁ * N + K₂) ^ 4 * W + u * (K₃ + ∑ e ∈ box r 0, ‖weight (fun _ => (scale r).point) e‖) *
    ((r + 2) * (2 * r + 3) * B * (N + 1) * W), u * K₁ * N + K₂, c, by positivity, ?_, fun {C _ _ _ _ R _ _} F _ _ _ hF => ?_⟩
  · rw [show ∑ j ∈ _, c j = _ by simpa using hc 1, Complex.re_ofReal_mul, one]
  have free (X : C) {a} (l : a < w) : len (((free (r + 1)).obj X).obj a) ≤ N * len X := by have := len_nonneg X; grw [← hn l]; simp
  obtain ⟨L, T⟩ := exists_theory (r := r) (M := u * K₁ * N + K₂) F hF pos (by positivity) (fun X => by
      have := len_nonneg X
      refine (finite (x := N * len X) (by positivity) (good _) fun a l => ?_).imp fun _ l => by grw [l]; nlinarith
      have := isIso_toSeries (r := r) (W := X) (a := a) F rfl
      exact ((objectLength_congr (asIso (toSeries r F X a a))).symm.trans (hF _)).trans_le (ENNReal.ofReal_le_ofReal (free X (by omega)))) fun E => by
    simp only [sector_σ, Stability.mass_scale]
    grw [back R E, mul_left_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (mul_nonneg pos.le (Stability.mass_nonneg ..))
  refine ⟨_, L, fun P => ?_⟩
  replace res := (res P).trans (mul_le_mul_of_nonneg_left (defect_mono P (show W ≤ W + 3 * r + 3 by omega)) W.cast_nonneg)
  have := defect_nonneg (W + 3 * r + 3) P
  dsimp only at res; generalize defect (W + 3 * r + 3) P = d at *
  have miss i (l : i ≤ r + 1) b (k : b < w) : miss (syzygy.obj^[i] ((poly.shift (r + 1)).obj P)) b ≤ W * d := by
    grw [← res, ← single_le_sum (s := range (r + 1 + 1)) (fun _ _ => add_nonneg (sum_nonneg fun _ _ => miss_nonneg ..) (defect_nonneg ..))
      (mem_range_succ_iff.2 l), ← single_le_sum (fun _ _ => miss_nonneg ..) (mem_range.2 k), ← defect_nonneg, ← sum_nonneg fun _ _ => len_nonneg _]
    simp
  have last b (k : b < w) : len ((syzygy.obj^[r + 1] ((poly.shift (r + 1)).obj P)).obj b) ≤ W * d := by
    grw [← res, ← single_le_sum (fun _ _ => len_nonneg _) (mem_range.2 k),
      ← sum_nonneg fun _ _ => add_nonneg (sum_nonneg fun _ _ => miss_nonneg ..) (defect_nonneg ..), zero_add]
  obtain ⟨K, X, j, φ, t, b, kills, desc, pure⟩ := L.exists_pure (η := W * d + N * (W * d)) T (r + 1) ((poly.shift (r + 1)).obj P)
    (fun i l b k => (miss i l b k).trans (le_add_of_nonneg_right (by positivity))) fun b k => by grw [free _ k, last b k, last 0 (by omega)]
  replace pure e (m : e ∈ box r 0) a (l : a ≤ (scale r).far.toNat) := (pure ⟨e, m⟩ a fun b => by have := b.mem.2; omega).mono
    (δ := (2 * r + 3) * B * (N + 1) * W * d) (by grw [hb m]; push_cast; linarith)
  refine ⟨by grw [show poly.miss (syzygy.obj ((poly.shift (r + 1)).obj P)) 2 ≤ _ from miss 1 (by simp) 2 (by omega), add_mul, mul_assoc _ (W : ℝ) d]; exact le_add_of_nonneg_right (by positivity),
    X, φ, ⟨K, j, t, b⟩, ?_, fun ψ z e => t.desc _ (desc _ ψ z ?_), ?_, ?_⟩
  · obtain ⟨f, e⟩ := exists_linear ((poly.shift (r + 1)).obj P)
    rw [← e, L.O.map_comp_assoc, kills (by simp), Limits.comp_zero]
  · rw [← kernel.lift_ι _ _ (linear_desc _), L.O.map_comp_assoc, e, Limits.comp_zero]
  · refine (Stability.mass_scale _ pos).trans_le ((mul_le_mul_of_nonneg_left (low (X := X) (by positivity) fun a m =>
      (exists_place (scale r).le_far m).elim fun e h => by rw [← h.2]; exact ⟨_, pure e h.1 _ le_rfl⟩ :
        _ ≤ _ * (((r + 1 : ℕ) + 1) * ((2 * r + 3) * B * (N + 1) * W * d))) pos.le).trans ?_)
    grw [← sum_nonneg fun _ _ => norm_nonneg _, ← show 0 ≤ (u * K₁ * N + K₂) ^ 4 by positivity]; push_cast; linarith
  · rw [poly.charge, hc, show (sector r R pos).σ.Z X = u * hilb X.obj _ from congrArg ((u : ℂ) * ·) (stab_Z (scale r).point X), hilb]
    simp only [← mul_sub, ← sum_sub_distrib]
    grw [norm_mul, norm_sum_le, sum_le_sum (g := fun e => ‖weight (fun _ => (scale r).point) e‖ * ((r + 2) * ((2 * r + 3) * B * (N + 1) * W * d))) fun e m => ?_,
      ← sum_mul, ← show 0 ≤ (u * K₁ * N + K₂) ^ 4 by positivity, ‹K₃ ≥ 0›, Complex.norm_of_nonneg pos.le]
    · linarith
    have := abs_chi_sub_le (X := X.obj) (pure e m 0 (by simp))
    rw [show place e (0 + (r + 1)) = e by ext; simp [place], zero_add] at this
    rw [norm_mul]; gcongr; exact_mod_cast this

end SteinbergForms.Lifting.OnLines
