import Gln.GaussianModel.RankTwo.SecondReduction.Series.Taylor.AnalyticFamilies
import Gln.GaussianModel.RankTwo.Square.Margins.Main
import Gln.GaussianModel.RankTwo.Square.Margins.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
namespace RankTwoForms.Integers.HugePrime
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Real ValuedField Square

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  {ι κ : Type} [Finite ι] [Finite κ] {Φ : HugePrime Q W} {S S' : Set Site} {ψ : Posn → ℝ} {F : Q.Factor} {θ ε ε' η w C C' M ρ : ℝ}

theorem _root_.LE.le.within_sup {K : Lin} [Tensor K] [ValuedField K] {Y Z : K.Mod ι} (l : Y ≤ ball 0) : Y ≲ Z ⊔ ball θ := by within

theorem _root_.RankTwoForms.Integers.len_lat_sup_ball {K : Lin} [Tensor K] [ValuedField K] {Y : K.Mod ι} (l : Y ≤ ball 0) (X : K.Sub ι) (p : 0 ≤ θ) :
    len Y (lat X ⊔ ball θ) = len Y (sub X ⊔ ball θ) := by
  rw [lat, sup_comm, ← sup_inf_assoc_of_le _ (ball_le_ball p), len_inf_of_le l, sup_comm]

variable (Φ) in
theorem exists_level (ρ : ℝ) : ∃ M φ, Gentle (|ρ| + 2) M φ ∧ ∀ u : Posn, |u.1| ≤ ρ → Φ.depth φ u = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨|ρ| + 1, |ρ| + 2, by positivity, by linarith⟩
  have p := Φ.unit_pos
  obtain ⟨M, g⟩ := exists_gentle (φ := fun u => b u / (Φ.unit * exp u)) (R := |ρ| + 2) (b.contDiff.div (by fun_prop) fun _ => by positivity)
    (fun _ => div_nonneg b.nonneg (by positivity)) fun u h => le_of_not_ge fun l => h (by rw [b.zero_of_le_dist (by simpa [b]), zero_div])
  exact ⟨M, _, g, fun u l => by rw [depth, b.one_of_mem_closedBall (by simp [b]; linarith [le_abs_self ρ])]; field_simp⟩

section
variable {R : Posn → Φ.K.Mod ι} {T : Posn → Φ.K.Mod κ} {Z : L.Sub ι}

theorem IsTaylor.hasHeight (z : Φ.IsTaylor F ψ ε R Z) (g : Gentle ρ M ψ) (e : ε < η) (l : w ≤ F.width) (b : Bdl Z) (t : Z ≤ (F.T w).pow ι)
    (h : F.width * ht Z ≤ C) : Φ.HasHeight F ψ w η (C + Nat.card ι * (max (w - mass ψ) 0 * comass ψ + Q.E ψ)) R := by
  have k := F.bundle_kernel_inf_truncation g.tame w
  refine ⟨Z ⊔ (F.K ψ ⊓ F.T w).pow ι, ⟨(z.toInto.sup_K g.profile g.continuous e).anti (by grw [inf_le_left]), z.full.trans ?_⟩, Bdl.sup b (Bdl.pow k),
    le_sup_right, sup_le t (by grw [inf_le_right]), ?_⟩
  · have := F.width_pos; gcongr; exact le_sup_left
  · have := F.width_pos; grw [ht_sup_le b (Bdl.pow k), ht_pow k, mul_add, h, mul_left_comm, F.ht_K_T_le g.tame l]

theorem isTaylor_baseSubspace_inf_T (o : On F.sitesᶜ Z) (p : Profile ψ) (m : mass ψ ≤ w) (l : w ≤ F.width) :
    Φ.IsTaylor F ψ 0 (fun _ => lat (Φ.old Z)) (Z ⊓ (F.T w).pow ι) := by
  refine add_zero (0 : ℝ) ▸ (isTaylor_baseSubspace o p (m.trans l)).of_le inf_le_left ?_
  have := GaussianFoundations.inf_pow_sup (X := Z) (Q := F.T w) (Q' := F.K ψ) (F.indep_T o w) (F.indep_K o ψ)
  rw [F.T_sup_K p m, pow_top, inf_top_eq] at this
  rw [excess_eq_zero₂.2 (this.le.trans (sup_le_sup_left inf_le_right _)), mul_zero]

omit [Q.Crossings] in
theorem _root_.RankTwoForms.Square.Factor.ht_inf_T_pow (F : Q.Factor) (o : On F.sitesᶜ Z) (b : Bdl Z) (p : 0 ≤ w) (l : w ≤ F.width) :
    F.width * ht (Z ⊓ (F.T w).pow ι) = w * ht Z := by
  rw [ht_inf_pow b (F.bundle_T w) (F.indep_T o w)]; simp [← mul_assoc, F.rk_T p l]

theorem IsTaylor.right_pow {R : Posn → Φ.K.Mod Unit} {Z} (z : Φ.IsTaylor F ψ ε R Z) (r : ∀ u, R u ≤ ball 0) :
    Φ.IsTaylor F ψ (Nat.card κ * ε) (fun u => (R u).pow κ) (Z.pow κ) where
  into := z.into.mono fun α h u => by
    grw [← h u]
    rw [outside, outside, baseSubspace_pow, lat_pow, Lax.map_pow, ← ball_pow (ι := κ), ← pow_sup, ← pow_sup, len_pow _ _]
    simp; exact le_of_eq (by ring)
  full := by
    have this (u) := len_pow (ι := κ) (R u) (ball (Φ.depth ψ u)) (within_ball (r u) _)
    simp only [ball_pow] at this
    simp only [total, this, mul_div_assoc, MeasureTheory.integral_const_mul]
    grw [← total, z.full]; simp; exact le_of_eq (by ring)

theorem HasHeight.mono (h : Φ.HasHeight F ψ w ε C R) (e : ε ≤ η) (c : C ≤ C') : Φ.HasHeight F ψ w η C' R :=
  let ⟨B, z, b, l, t, h⟩ := h; ⟨B, z.mono e, b, l, t, h.trans c⟩

end

namespace BoundedSeq
variable {R R' : ℕ → Posn → Φ.K.Mod ι} {T : ℕ → Posn → Φ.K.Mod κ}

theorem of_series (a : ∀ n, Φ.Analytic S (R n))
    (q : ∀ θ ≥ 0, ∀ ε > 0, ∃ d > 0, ∀ᶠ n in atTop, ∀ u u' : Posn, |u.1| ≤ 1 → |u'.1| ≤ 1 → ‖u - u'‖ ≤ d → len (R n u) (R n u' ⊔ ball θ) ≤ ε)
    (h : ∀ ρ M ψ, Gentle ρ M ψ → ∀ᶠ w in atTop, ∃ C, ∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ F in wide Q S,
      ∃ Z, Φ.IsTaylor F ψ ε (R n) Z ∧ Bdl Z ∧ Z ≤ (F.T w).pow ι ∧ F.width * ht Z ≤ C) : Φ.BoundedSeq S R where
  analytic := a
  equicontinuous θ _ e := (q _ (le_max_right θ 0) _ e).imp fun _ h => ⟨h.1, h.2.mono fun n h u u' l l' k =>
    (len_mono_right _ (by gcongr; simp) ((a n).le u).within_sup).trans (h u u' l l' k)⟩
  height g := (h _ _ _ g).mono fun w ⟨_, h⟩ => ⟨_, fun _ e => (h _ (half_pos e)).mono fun _ h => (h.and (eventually_wide S w)).mono
    fun _ ⟨⟨_, z, b, t, h⟩, l⟩ => z.hasHeight g (half_lt_self e) l b t h⟩

protected theorem old {A : ℕ → L.Sub ι} (o : ∀ n, On S (A n)) (h : ∀ n, Bdl (A n) ∧ ht (A n) ≤ C) : Φ.BoundedSeq S fun n _ => lat (Φ.old (A n)) :=
  of_series (fun n => .old (o n)) (fun _ _ _ e => ⟨1, one_pos, by simp [len_of_le, e.le]⟩) fun _ _ ψ g => by
    filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (mass ψ)] with w p m
    refine ⟨w * C, fun _ e => .of_forall fun n => ?_⟩
    filter_upwards [eventually_wide S w, eventually_off S] with F l s
    refine ⟨_, (isTaylor_baseSubspace_inf_T (On.mono (o n) s) g.profile m l).mono e.le, Bdl.inf (h n).1 (Bdl.pow (F.bundle_T w)), inf_le_right, ?_⟩
    grw [F.ht_inf_T_pow (On.mono (o n) s) (h n).1 p l, (h n).2]

protected theorem ball (p : 0 ≤ θ) : Φ.BoundedSeq S fun _ _ => (ball θ : Φ.K.Mod ι) :=
  of_series (fun _ => .ball continuous_const fun _ => p) (fun _ _ _ e => ⟨1, one_pos, .of_forall fun _ _ _ _ _ _ => (len_of_le le_sup_left).trans_le e.le⟩)
    fun ρ _ ψ g => by
      obtain ⟨_, φ, k, d⟩ := Φ.exists_level ρ
      replace k := k.smul p
      have q := k.profile.sup g.profile
      filter_upwards [eventually_ge_atTop (mass (θ • φ ⊔ ψ))] with w m
      refine ⟨Nat.card ι * (max (w - mass (θ • φ)) 0 * comass (θ • φ) + Q.E (θ • φ)), fun ε e => .of_forall fun _ => (eventually_wide S w).mono fun F l => ?_⟩
      have b := F.bundle_kernel_inf_truncation k.tame w
      refine ⟨(F.K (θ • φ) ⊓ F.T w).pow ι, add_zero ε ▸ ((isTaylor_K k.profile k.continuous g.profile (m.trans l) e).congr fun u => ?_).of_le
        (by grw [inf_le_left]) ?_, Bdl.pow b, by grw [inf_le_right], by grw [ht_pow b, mul_left_comm, F.ht_K_T_le k.tame l]⟩
      · have e : Φ.depth (θ • φ) u = θ * Φ.depth φ u := by simp [depth, mul_left_comm]
        by_cases z : ψ u = 0
        · simp [show Φ.depth ψ u = 0 by simp [depth, z], p, Φ.depth_nonneg (k.nonneg u)]
        · rw [e, d u (g.near z), mul_one]
      · rw [← pow_sup, excess_eq_zero₂.2 (pow_mono ((F.K_T_sup_K k.profile q le_sup_left m l).ge.trans (sup_le_sup_left (F.K_anti g.profile q le_sup_right) _))),
          mul_zero]

variable (r : Φ.BoundedSeq S R)
include r

theorem mono (l : S ⊆ S') : Φ.BoundedSeq S' R := ⟨fun n => (r.analytic n).mono l, r.equicontinuous,
  fun g => (r.height g).mono fun _ ⟨C, h⟩ => ⟨C, fun ε e => (h ε e).mono fun _ h => wide_anti l h⟩⟩

theorem map (f : Mat ι κ) : Φ.BoundedSeq S fun n u => (R n u).map f := by
  refine of_series (fun n => (r.analytic n).map f) (fun θ _ _ e => (r.equicontinuous θ e).imp fun _ h => ⟨h.1, h.2.mono fun n h u u' l l' k => ?_⟩)
    fun _ _ ψ g => (r.height g).mono fun w ⟨C, h⟩ => ⟨C, fun ε e =>
      (h (ε / (extent ψ + 1)) (by have := extent_nonneg ψ; positivity)).mono fun n h => ?_⟩
  · have := (r.analytic n).le u
    grw [← h u u' l l' k, ← len_map_le f (R n u) _ this.within_sup, Lin.Sub.map_sup]
    exact len_mono_right _ (by grw [map_ball_le]) (.trans_le ((within_ball this θ).map f) le_sup_right)
  · filter_upwards [h, eventually_off S] with F ⟨B, z, b, _, t, h⟩ s
    exact ⟨_, (z.map ((r.analytic n).family.mono s) g.profile g.continuous f).mono (mul_div_cancel₀ _ (by linarith [extent_nonneg ψ])).le,
      Bdl.map b, map_le_iff.2 (t.trans (pow_le_comap _ f)), (mul_le_mul_of_nonneg_left (ht_map_le f b) F.width_pos.le).trans h⟩

protected theorem move (g : Equiv.Perm Site) : Φ.BoundedSeq (g '' S) fun n u => move g (R n u) := by
  refine of_series (fun n => (r.analytic n).move g) (fun θ _ _ e => (r.equicontinuous θ e).imp fun _ h => ⟨h.1, h.2.mono fun n h u u' l l' k => ?_⟩)
    fun _ _ ψ k => (r.height k).mono fun w ⟨C, h⟩ => ⟨C, fun ε e => (h ε e).mono fun n h => ?_⟩
  swap
  · simpa using (len_move g _ _).trans_le (h u u' l l' k)
  · refine eventually_wide_iff.2 <| (eventually_wide_iff.1 h).imp fun _ h F l d => ?_
    obtain ⟨B, z, b, -, t, h⟩ := h (F.copy g⁻¹) l (by simpa [Set.disjoint_image_right, ← Equiv.image_symm_eq_preimage] using d)
    refine ⟨perm g B, ⟨?_, ?_⟩, by simpa, by simpa [← perm_mul] using (perm g).mono t, by rwa [ht_perm g b]⟩
    · simpa [outside, ← perm_mul] using (z.copy g).into
    · simpa [← perm_mul] using (z.copy g).full

theorem inf_comap (t : Φ.BoundedSeq S T) (f : Mat ι κ) (l : ∀ n u, ball θ ≤ T n u) : Φ.BoundedSeq S fun n u => R n u ⊓ (T n u).comap f := by
  refine of_series (fun n => (r.analytic n).inf_comap (t.analytic n) f (l n)) (fun s _ _ e => ?_) fun _ _ ψ g => ?_
  · obtain ⟨d, p, h⟩ := r.equicontinuous (max θ s) (half_pos e)
    obtain ⟨d', p', h'⟩ := t.equicontinuous θ (half_pos e)
    refine ⟨min d d', lt_min p p', (h.and h').mono fun n h u u' a b k => ?_⟩
    have x := h.1 u u' a b (le_min_iff.1 k).1; have y := h.2 u u' a b (le_min_iff.1 k).2
    rw [sup_eq_left.2 (l n u')] at y
    have w : R n u ≲ R n u' ⊔ ball (max θ s) := ((r.analytic n).le u).within_sup
    have w' : T n u ≲ T n u' := (within_ball ((t.analytic n).le u) θ).trans_le (l n u')
    have i : ball (max θ s) ≤ (T n u').comap f := by grw [← l n u', ← ball_le_comap, ← le_max_left]
    refine (len_mono_right _ ?_ (w.inf_inf (w'.comap f))).trans ((len_inf_inf _ _ _ _ w (w'.comap f)).trans (by linarith [len_comap_le f _ _ w']))
    rw [sup_comm, sup_inf_assoc_of_le _ i, sup_comm]; gcongr; simp
  · obtain ⟨ρ, M, χ, k, i, d⟩ : ∃ ρ M χ, Gentle ρ M χ ∧ ψ ≤ χ ∧ ∀ u, ψ u ≠ 0 → θ ≤ Φ.depth χ u := by
      rename_i ρ _
      obtain ⟨_, φ, k, d⟩ := Φ.exists_level ρ
      replace k := k.smul (abs_nonneg θ)
      refine ⟨_, _, _, (g.widen (le_max_left ρ (|ρ| + 2))).add (k.widen (le_max_right ..)), le_add_of_nonneg_right k.nonneg, fun u z => ?_⟩
      have : Φ.depth (ψ + |θ| • φ) u = Φ.depth ψ u + |θ| * Φ.depth φ u := by simp [depth]; ring
      rw [this, d u (g.near z)]; linarith [le_abs_self θ, Φ.depth_nonneg (g.nonneg u)]
    filter_upwards [r.height k, t.height k] with w ⟨C, h⟩ ⟨C', h'⟩
    refine ⟨C + C', fun ε e => ?_⟩
    have := extent_nonneg χ
    have p : 0 < ε / (extent χ + 1) ^ 2 / 3 := by positivity
    filter_upwards [h _ p, h' _ p] with n h h'
    filter_upwards [h, h', eventually_off S] with F ⟨B, z, b, _, u, h⟩ ⟨B', z', b', lo, _, h'⟩ s
    have z := (z.inf_comap (η := ε / (extent χ + 1)) z' ((r.analytic n).family.mono s) ((t.analytic n).family.mono s) k.profile k.continuous f
      (by field_simp; norm_num)).smaller (((r.analytic n).family.inf_comap (t.analytic n).family (Φ.continuous_depth k.continuous) f).mono s)
        k.profile k.continuous g.profile i
    have q : B ⊓ (B' ⊔ (F.K χ).pow κ).comap f = B ⊓ B'.comap f := by
      rw [← inf_eq_left.2 (u.trans (pow_le_comap _ f)), inf_assoc, inf_assoc, ← Lin.Sub.comap_inf, ← Lin.Sub.comap_inf, inf_comm _ (_ ⊔ _),
        sup_inf_assoc_of_le _ ‹_›, ← pow_inf, sup_eq_left.2 lo, inf_eq_right.2 ‹B' ≤ _›]
    refine ⟨_, ((q ▸ z).mono (by field_simp; rfl)).congr fun u => ?_, Bdl.inf b (Bdl.comap b'), inf_le_left.trans u, ?_⟩
    swap
    · by_cases z : ψ u = 0
      · simp [show Φ.depth ψ u = 0 by simp [depth, z], inf_le_of_left_le ((r.analytic n).le u)]
      · rw [sup_eq_left.2 ((ball_le_ball (d u z)).trans (l n u))]
    · have := F.width_pos; grw [ht_inf_le b (Bdl.comap b'), ht_comap_le f b', mul_add, h, h']

theorem prod (t : Φ.BoundedSeq S T) : Φ.BoundedSeq S fun n u => (R n u).prod (T n u) := by
  refine of_series (fun n => (r.analytic n).prod (t.analytic n)) (fun s _ _ e => ?_) fun _ _ ψ g => ?_
  · obtain ⟨d, p, h⟩ := r.equicontinuous s (half_pos e)
    obtain ⟨d', p', h'⟩ := t.equicontinuous s (half_pos e)
    refine ⟨min d d', lt_min p p', (h.and h').mono fun n h u u' a b k => ?_⟩
    rw [← ball_prod, ← Lin.Sub.prod_sup, len_prod _ _ _ _ ((r.analytic n).le u).within_sup ((t.analytic n).le u).within_sup]
    linarith [h.1 u u' a b (le_min_iff.1 k).1, h.2 u u' a b (le_min_iff.1 k).2]
  · filter_upwards [r.height g, t.height g] with w ⟨C, h⟩ ⟨C', h'⟩
    refine ⟨C + C', fun ε e => ?_⟩
    filter_upwards [h _ (half_pos e), h' _ (half_pos e)] with n h h'
    filter_upwards [h, h', eventually_off S] with F ⟨B, z, b, _, u, h⟩ ⟨B', z', b', _, u', h'⟩ s
    exact ⟨_, add_halves ε ▸ z.prod z' ((r.analytic n).family.mono s) ((t.analytic n).family.mono s) g.profile, Bdl.prod b b',
      (prod_mono u u').trans fun _ => by simp, by grw [ht_prod b b', mul_add, h, h']⟩

theorem sup (t : Φ.BoundedSeq S R') : Φ.BoundedSeq S fun n u => R n u ⊔ R' n u := by simpa only [Lin.Sub.sup_eq_map] using (r.prod t).map _

end BoundedSeq
end RankTwoForms.Integers.HugePrime
