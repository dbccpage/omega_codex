import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Reduction
import Gln.GaussianModel.Foundations.Motives.PolynomialValues.Jets

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Crossing
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Stage
open Integers (PrimePlace placesOver window log_prime_pos)
open Rules (IsOpenProfile mass)
open Marks (MeanLE)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {A : Stage D Z} {h a τ r ξ e e' ι P : ℝ}
  {p : Nat.Primes} {X : L.Sub Unit}

theorem half_le_log (p : Nat.Primes) : 1 / 2 ≤ log p := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (mod_cast p.2.two_le))

theorem integral_of_tiles {G : Type} [Fintype G] [Nonempty G] {u : Z → ℝ} {x : ℕ × G → Z} (b : BddReal u) (low : ∀ z, -1 ≤ u z) (i : ι ∈ Ioc 0 (1 / 4))
    (l : 1 / 2 ≤ P) (pe : 0 ≤ e') (pos : ∀ i, Z.pos (x i) = i.1 * ι) (n : ∀ s ≥ ξ - 1, Nearly (onBand Z s) e (0 ≤ u ·))
    (k : ∀ z, ξ - 1 ≤ Z.pos z → ∑ i ∈ .range ⌊P / ι⌋₊ ×ˢ .univ, u (z * x i) ≤ ⌊P / ι⌋₊ * Fintype.card G * e') :
    ∫ z in unitBand Z ξ, u z ≤ 8 * P * (e + e') := by
  have := (n ξ (by simp)).nonneg; have pι := i.1
  let U s := ∫ z in unitBand Z s, max (u z) 0
  have int s : IntegrableOn (fun z => max (u z) 0) (unitBand Z s) := BddReal.integrable (by fun_prop)
  have sum (s) (m : ξ - 1 ≤ s) : ∑ i ∈ .range ⌊1 / 2 / ι⌋₊, U (s + i * ι) ≤ P / ι * (e + e') := by
    have v := setIntegral_mono_on (μ := volume) (integrable_finsetSum _ fun i _ => BddReal.integrable (by fun_prop)) (integrable_const _)
      (band_measurableSet Z s) fun z j => k z (m.trans j.1)
    have t (i) : ∫ z in unitBand Z s, u (z * x i) = ∫ z in unitBand Z (s + i.1 * ι), u z :=
      pos i ▸ (preserving_mul (x i) s).integral_comp (measurableEmbedding_mulRight _) u
    rw [integral_finsetSum _ fun i _ => BddReal.integrable (by fun_prop)] at v
    replace v : ∑ i ∈ .range ⌊P / ι⌋₊, ∫ z in unitBand Z (s + i * ι), u z ≤ ⌊P / ι⌋₊ * e' := le_of_mul_le_mul_left (a := (Fintype.card G : ℝ))
      (by simp [t, Finset.sum_product, ← Finset.mul_sum] at v; linarith) (by positivity)
    have w (i : ℕ) : U (s + i * ι) ≤ (∫ z in unitBand Z (s + i * ι), u z) + e := by
      have := ((n (s + i * ι) (m.trans (by simp; positivity))).imp (Q := fun z => max (u z) 0 - u z ≤ 0) (by simp)).integral_le le_rfl zero_le_one
        fun z => by grind
      rw [integral_sub (int _) b.integrable] at this; linarith
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := .range ⌊P / ι⌋₊) (by gcongr) fun _ _ _ => by positivity).trans ?_
    grw [Finset.sum_le_sum fun i _ => w i, Finset.sum_add_distrib, v, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.floor_le (by positivity)]; linarith
  have two (i) (m : i ∈ Finset.range ⌊1 / 2 / ι⌋₊) : U ξ ≤ U (ξ - 1 + i * ι) + U (ξ + i * ι) := by
    have a : i * ι ≤ 1 / 2 := (le_div_iff₀ pι).1 (Nat.lt_of_lt_floor (Finset.mem_range.1 m)).le
    have b : 0 ≤ i * ι := by positivity
    exact (setIntegral_mono_set ((int _).union (int _)) (.of_forall fun _ => le_max_right ..) (.of_forall fun z (m : z ∈ unitBand Z ξ) =>
      show z ∈ unitBand Z _ ∪ unitBand Z _ by simp only [unitBand] at m ⊢; grind)).trans
      (setIntegral_union (by simp only [unitBand]; grind) (band_measurableSet ..) (int (ξ - 1 + i * ι)) (int (ξ + i * ι))).le
  replace two := Finset.sum_le_sum two
  have q : 1 / 4 / ι ≤ ⌊1 / 2 / ι⌋₊ := le_trans (by field_simp; linarith [i.2]) (Nat.sub_one_lt_floor _).le
  have : 0 ≤ U ξ := by positivity
  grw [Finset.sum_add_distrib, sum _ le_rfl, sum ξ (by simp), Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← q] at two
  exact (integral_mono b.integrable (int ξ) fun _ => le_max_left ..).trans (by field_simp at two; linarith)

variable (A) in
def Apart (h : ℝ) (p : Nat.Primes) (v : L.Place) (a : ℝ) : Prop := ∀ (I : Type) (ξ) (z : I → Z) (s : Finset I),
  (∀ i j x, 0 < A.outer (x * (z i)⁻¹) → 0 < A.outer (x * (z j)⁻¹) → i = j) → (∀ i ∈ s, Z.pos (z i) ∈ Icc ξ (ξ + log p - A.ι)) →
    rk (s.inf fun i => redAt v a (A.K h (z i))) = 1 - s.card * (h * A.μ)

theorem ae_apart (g : p ∈ A.C.good) (ph : 0 < h) (l : h ≤ A.R) (w : h * log p < A.w) : ∀ᵐ v ∂placesOver D p, ∀ a > 0, Apart A h p v a := by
  filter_upwards [A.C.apart_all p g, ae_liesOver D p] with v apart o a pa I ξ z s d m
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n ih =>
    let V := Z.pos ⁻¹' Ioo (ξ - A.t) (ξ - A.t + log p)
    let U := ⋃ j ∈ s, {x | 0 < A.outer (x * (z j)⁻¹)}
    have mem {j x} (k : j ∈ s.cons i n) (q : 0 < A.outer (x * (z j)⁻¹)) : x ∈ V := by
      have := A.pos_mem q; simp at this; constructor <;> linarith [(m j k).1, (m j k).2]
    have sub : U ⊆ V := iUnion₂_subset fun j k _ => mem (by simp [k])
    have oV := Local.isOpenProfile_constIndicatorProfile_Icc (U := V) ph.le (isOpen_Ioo.preimage Z.continuous_pos) (preimage_mono Ioo_subset_Icc_self)
    have oU := Local.isOpenProfile_constIndicatorProfile_Icc (U := U) ph.le (isOpen_biUnion fun j _ => (A.open_outer.shift (z j)).lsc.isOpen_preimage 0)
      (sub.trans (preimage_mono Ioo_subset_Icc_self))
    have le {W : Set Z} (j) (k : ∀ x, 0 < A.outer (x * (z j)⁻¹) → x ∈ W) : Z.shift (z j) (h • A.outer) ≤ constIndicatorProfile h W :=
      le_indicator (fun _ _ => mul_le_of_le_one_right ph.le (A.outer_le _)) fun x n => mul_nonpos_of_nonneg_of_nonpos ph.le (not_lt.1 (mt (k x) n))
    have top : _ ⊔ constIndicatorProfile h U ≤ constIndicatorProfile h V := sup_le (le i fun _ => mem (by simp)) (indicator_le_indicator_of_subset sub fun _ => ph.le)
    have f := A.isOpen_outer ph.le (z i)
    have fits : _ < (A.w : ℝ) := (Rules.mass_mono (f.sup oU).profile oV.profile top).trans_lt (by
      simpa [V, Motives.Values.mass_constIndicatorProfile_preimage, (log_prime_pos p).le, mul_comm] using w)
    have e := o.regular.sup_eq_top pa <| apart A.w _ _ _ f oU fits (le_antisymm (fun x => not_lt.1 fun k => by
      obtain ⟨j, m, q⟩ := mem_iUnion₂.1 (mem_of_indicator_ne_zero (lt_min_iff.1 k).2.ne')
      exact n (d i j x (pos_of_mul_pos_right (lt_min_iff.1 k).1 ph.le) q ▸ m)) (f.inf oU).nonneg)
      fun x k => mem_of_indicator_ne_zero (s := V) (k.trans_le (top x)).ne'
    have k : redAt v a (A.K h (z i)) ⊔ (s.inf fun i => redAt v a (A.K h (z i))) = ⊤ := top_unique <| e.ge.trans <| sup_le_sup_left (Finset.le_inf fun j m =>
      (redAt v a).mono (A.C.K_anti (A.isOpen_outer ph.le _) oU (Curves.masses f oU fits).2 (le j fun _ k => mem_iUnion₂.2 ⟨j, m, k⟩))) _
    have := rk_sup_add_inf (redAt v a (A.K h (z i))) (s.inf fun i => redAt v a (A.K h (z i)))
    rw [k, ih fun j k => m j (by simp [k]), Spec.rk_eq, A.rk_K ph.le l] at this
    simp at this ⊢; linarith

theorem tiles_disjoint (t : A.Tiles) (z x : Z) (i j : ℕ × Z.ker) (a : 0 < A.outer (x * (z * (Z.real (i.1 * A.ι) * i.2))⁻¹))
    (b : 0 < A.outer (x * (z * (Z.real (j.1 * A.ι) * j.2))⁻¹)) : i = j := by
  have zero (g : Z.ker) : Z.pos g = 0 := g.2
  have one (s) : Z.phase (Z.real s) = 1 := by simp [Z.phase_apply, Z.real_neg]
  have same (g : Z.ker) : Z.phase g = g := by simp [Z.phase_apply, zero]
  ext
  · have u := A.pos_mem a; have v := A.pos_mem b; simp [zero] at u v
    have : (i.1 : ℝ) < j.1 + 1 ∧ (j.1 : ℝ) < i.1 + 1 := by constructor <;> nlinarith [A.ι_pos]
    norm_cast at this; omega
  · have := ((congrArg Z.phase (t.eq_real a)).trans (one _)).trans ((congrArg Z.phase (t.eq_real b)).trans (one _)).symm
    simpa [one, same] using this

variable (A) in
def filled (h : ℝ) (X : L.Sub Unit) (v : L.Place) (a : ℝ) (z : Z) : ℝ := share (redAt v a (A.K h z)) (redAt v a X)

theorem filled_eq (ph : 0 < h) (l : h ≤ A.R) (v a z) : filled A h X v a z = exc (redAt v a X) (redAt v a (A.K h z)) / (h * A.μ) := by
  simp [filled, share, A.rk_K ph.le l]

theorem integrable_filled (ph : 0 < h) (l : h ≤ A.R) :
    Integrable (fun x => filled A h X x.1 (D.thick (h / 4) (Z.pos x.2 - A.t) (p, x.1)) x.2) ((placesOver D p).prod (onBand Z ξ)) := by
  simp only [filled_eq ph l, exc, Spec.rk_eq, A.rk_K ph.le l]
  refine (Integrable.sub ?_ (integrable_const _)).div_const _
  exact Meas.integrable_rk (v := Prod.fst) (a := fun x : L.Place × Z => D.thick (h / 4) (Z.pos x.2 - A.t) (p, x.1))
    (Families.sup _ (Meas.redAt _) (Meas.redAt_of ((A.uniformContinuous_K ph.le l).continuous.stronglyMeasurable.comp_measurable measurable_snd)))
    measurable_fst (by fun_prop) (Measure.quasiMeasurePreserving_fst.ae (ae_liesOver D p) |>.mono fun x o => Marks.thick_pos (ω := (p, x.1)) o (by positivity) _)

variable (A) in
def Fills (h ξ : ℝ) (p : Nat.Primes) (τ r e : ℝ) : Prop := ∃ F Ξ, A.Low F τ Ξ ∧
  r - e ≤ ∫ x, filled A h Ξ x.1 (D.thick (h / 4) (Z.pos x.2 - A.t) (p, x.1)) x.2 ∂(placesOver D p).prod (onBand Z ξ)

theorem Fills.mono (f : Fills A h ξ p τ r e) (l : e ≤ e') : Fills A h ξ p τ r e' := let ⟨F, Ξ, a, b⟩ := f; ⟨F, Ξ, a, by linarith⟩

theorem fills_large (x : A.Level τ r X) (m : h ∈ Icc A.R⁻¹ A.R) (f : A.R ≤ exp ξ) (big : A.R ^ 6 ≤ log p) : Fills A h ξ p τ r (12 * A.ε / h + 2 * A.ε) := by
  have pR := A.R_pos; have ph := (inv_pos.2 pR).trans_le m.1; have := A.μ_pos; have := A.ε_pos; have := log_prime_pos p
  have i := integrable_filled (X := X) (p := p) (ξ := ξ) ph m.2
  refine ⟨0, X, x.toLow, ?_⟩
  suffices k : Nearly (onBand Z ξ) A.ε fun z => r - ∫ v, filled A h X v (D.thick (h / 4) (Z.pos z - A.t) (p, v)) z ∂placesOver D p ≤ 12 * A.ε / h + A.ε by
    have := k.integral_le (by positivity) zero_le_one fun z => (sub_le_self _ (integral_nonneg fun _ => share_nonneg ..)).trans x.mem.2
    rw [integral_sub (integrable_const _) i.integral_prod_right] at this
    rw [integral_prod_symm _ i]; simp only [integral_const, probReal_univ, smul_eq_mul] at this; linarith
  refine (x.le_share ξ m).mono_ae le_rfl ?_
  filter_upwards [i.prod_left_ae, ae_restrict_mem (band_measurableSet Z ξ)] with z i mem s
  have far := f.trans (exp_le_exp.2 mem.1)
  obtain ⟨b, t⟩ := A.ht_K ph.le m.2 z
  have c := (cost_lengthBound_sup x.trimmed.bdl b).le (K := 2 * A.R ^ 4 * exp (Z.pos z - A.t) * (h * A.μ)) (by
    grw [← ht_nonneg (Bdl.sup x.trimmed.bdl b), add_sub_right_comm, x.trimmed.ht_sub_ht_inf_le_mul_exc b, t, exc, rk_le_one (X ⊔ _), A.rk_K ph.le m.2, sub_sub_cancel,
      A.pow_le 3 4, show -A.t ≤ Z.pos z - A.t by linarith [one_le_exp_iff.1 (A.one_le_R.trans far)]]; linarith)
  have k := (((Marks.mean_over (D := D) c p (Δ := h / 4 * log p * exp (Z.pos z - A.t)) (by positivity)).div (c := h * A.μ) (by positivity)).mono
    (b := 12 * A.ε / h) (by grw [← big, ← A.inv_le]; field_simp; linarith [A.big]) (.of_forall fun v => le_of_eq (by
      simp [filled_eq ph m.2, share, A.rk_K ph.le m.2, exc, ← sub_div, PrimeDivisors.thick]))).integral_le ((integrable_const (share (A.K h z) X)).sub i)
  rw [integral_sub' (integrable_const _) i] at k
  simp only [integral_const, probReal_univ, smul_eq_mul] at k; linarith [s (A.mem_free far)]

section
variable {v : L.Place} {Q : L.Sub Unit}

theorem sum_tiles (tiles : A.Tiles) (apart : Apart A h p v a) (ph : 0 < h) (l : h ≤ A.R) (mem : r ∈ Icc 0 1) (pe : 0 ≤ e) (z)
    (vanish : ∀ y, Z.pos z ≤ Z.pos y → redAt v a Q ≤ redAt v a (A.K h y))
    (rank : A.w * (1 - rk (redAt v a X ⊔ redAt v a Q)) ≤ (1 - r) * ((1 + A.ε) * (h * log p)) + e) [Fintype Z.ker] :
    ∑ i ∈ Finset.range ⌊log p / A.ι⌋₊ ×ˢ (.univ : Finset Z.ker), (r + 13 * A.ε - filled A h X v a (z * (Z.real (i.1 * A.ι) * i.2))) ≤
      ⌊log p / A.ι⌋₊ * Fintype.card Z.ker * (18 * A.ε + 4 / h * e) := by
  have := A.μ_pos; have pε := A.ε_pos; have pP := log_prime_pos p; have pw := A.w_pos; have pι := A.ι_pos; have hP := mul_pos ph pP
  set s : Finset (ℕ × Z.ker) := .range ⌊log p / A.ι⌋₊ ×ˢ .univ
  have pos (i) (m : i ∈ s) : Z.pos (z * (Z.real (i.1 * A.ι) * i.2)) ∈ Icc (Z.pos z) (Z.pos z + log p - A.ι) := by
    have := (le_div_iff₀ pι).1 ((Nat.le_floor_iff (by positivity)).1 (Finset.mem_range.1 (Finset.mem_product.1 m).1))
    simp only [Z.pos_mul, Z.pos_real, show Z.pos i.2 = 0 from i.2.2]; push_cast at this; constructor <;> linarith [mul_nonneg i.1.cast_nonneg pι.le]
  have k := Marks.excess_inf_le_sum₇ (redAt v a X) s fun i => redAt _ _ (A.K h (z * (Z.real (i.1 * A.ι) * i.2)))
  rw [exc, apart _ _ _ s (fun i j x => tiles_disjoint tiles z x i j) pos] at k
  replace k := le_trans (sub_le_sub_right (rk_mono (sup_le_sup_left (Finset.le_inf fun i m => vanish _ (pos i m).1) _)) _) k
  have card : (⌊log p / A.ι⌋₊ : ℝ) * Fintype.card Z.ker = s.card := by simp [s]
  have full : (1 - 3 * A.ε) * (h * log p) ≤ s.card * (h * A.μ) * A.w := by
    have b := (div_lt_iff₀ pι).1 (Nat.lt_floor_add_one (log p / A.ι))
    have : (1 - 3 * A.ε) * log p ≤ ⌊log p / A.ι⌋₊ * ((1 - A.ε) * A.ι) := by nlinarith only [b, pε, pι, half_le_log p, A.small, A.ι_le_inv, A.inv_le]
    grw [mul_left_comm, this, tiles.le_mass, ← card, μ, Nat.card_eq_fintype_card]; field_simp; rfl
  simp only [filled_eq ph l, card]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
  have most : 4 * (h * log p) ≤ 5 * (s.card * (h * A.μ) * A.w) := by nlinarith only [A.small, full, hP]
  have one : 1 ≤ 4 * (s.card * A.μ * A.w) := le_of_mul_le_mul_left (by nlinarith only [most, ph, half_le_log p]) ph
  grw [← k]; field_simp; refine le_of_mul_le_mul_left ?_ pw
  linarith [mul_le_mul_of_nonneg_left full (sub_nonneg.2 mem.2), mul_le_mul_of_nonneg_left most pε.le, mul_nonneg mem.1 (mul_pos pε hP).le,
    mul_le_mul_of_nonneg_right one pe]

theorem fills_place {Ξ F} (x : A.Level τ r X) (low : A.Low F τ Ξ) (tiles : A.Tiles) (apart : Apart A h p v a) (m : h ∈ Icc A.R⁻¹ (A.R / 2))
    (f : A.R⁻¹ ≤ exp (ξ - 1)) (pe : 0 ≤ e) (vanish : ∀ y, ξ - 1 ≤ Z.pos y → redAt v a Q ≤ redAt v a (A.K h y))
    (rank : A.w * (1 - rk (redAt v a Ξ ⊔ redAt v a Q)) ≤ (1 - r) * ((1 + A.ε) * (h * log p)) + e) :
    BddReal (filled A h Ξ v a) ∧ r - 8 * log p * (22 * A.ε + 4 / h * e) ≤ ∫ z in unitBand Z ξ, filled A h Ξ v a z := by
  have ph := (inv_pos.2 A.R_pos).trans_le m.1; have pε := A.ε_pos; have := tiles.finite; have := Fintype.ofFinite Z.ker
  have l : h ≤ A.R := by linarith [m.2]
  have bdd : BddReal (filled A h Ξ v a) := ⟨funext (filled_eq ph l v _) ▸ ((continuous_excess₃ continuous_const
    ((redMap v _).continuous.comp (A.uniformContinuous_K ph.le l).continuous)).div_const _).measurable,
    1, fun _ => (abs_of_nonneg (share_nonneg ..)).trans_le (share_le_one ..)⟩
  have := integral_of_tiles (u := fun z => r + 13 * A.ε - filled A h Ξ v a z) (x := fun i : ℕ × Z.ker => Z.real (i.1 * A.ι) * i.2) (ξ := ξ) (by fun_prop)
    (fun z => by linarith [x.mem.1, show filled A h Ξ v a z ≤ 1 from share_le_one ..]) ⟨A.ι_pos, by linarith [A.ι_small]⟩ (half_le_log p) (by positivity)
    (fun i => by simp [show Z.pos i.2 = 0 from i.2.2]) (fun s k => (x.share_le low m (f.trans (exp_le_exp.2 k))).imp fun z k =>
      sub_nonneg.2 (le_trans (by have := A.μ_pos; grw [filled_eq ph l, excess_redAt_le, share, A.rk_K ph.le l, sub_sub_cancel]) k))
    fun z k => sum_tiles tiles apart ph l x.mem pe z (fun y j => vanish y (k.trans j)) rank
  rw [integral_sub (integrable_const _) bdd.integrable] at this
  simp only [integral_const, probReal_univ, smul_eq_mul] at this; exact ⟨bdd, by linarith⟩

end

theorem fills_small (x : A.Level τ r X) (tiles : A.Tiles) (m : h ∈ Icc A.R⁻¹ (A.R / 2)) (f : A.R ^ 10 ≤ exp (ξ - 1)) (small : log p ≤ A.ε⁻¹)
    (g : p ∈ A.C.good) (wide : 2 * h * log p + 4 * A.b ≤ A.w) : Fills A h ξ p τ r (8 * log p * (22 * A.ε + 8 * A.ε / h)) := by
  have pR := A.R_pos; have ph := (inv_pos.2 pR).trans_le m.1; have pε := A.ε_pos; have pP := log_prime_pos p; have pw := A.w_pos
  have l : h ≤ A.R := by linarith [m.2]
  have two := mul_le_mul_of_nonneg_right (show A.ε ≤ 1 by linarith [A.small]) (mul_pos ph pP).le
  have mem : (1 + A.ε) * (h * log p) ∈ Ioc (h * log p) A.w := by constructor <;> linarith [mul_pos pε (mul_pos ph pP), A.b_pos]
  obtain ⟨T, mult⟩ := A.C.chain_all p g A.w (mod_cast pw)
  obtain ⟨F, Ξ, low, rank⟩ := x.chain small mult (c := (1 + A.ε) * (h * log p)) ⟨by positivity, by linarith⟩
  rw [exc, mult.2.2.1 _ ⟨by positivity, mem.2⟩, mul_sub, mul_sub, mul_div_cancel₀ _ pw.ne'] at rank
  have nT := (mult.2.1 ((1 + A.ε) * (h * log p))).1
  have i := integrable_filled (X := Ξ) (p := p) (ξ := ξ) ph l
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = A.ε * h * log p * exp (ξ - 1 - A.t) := ⟨_, rfl⟩
  have pΔ : 0 < Δ := by rw [hΔ]; positivity
  have b := low.trimmed.bdl
  have c := (cost_lengthBound_sup b nT.1).le (K := A.R ^ 4 * exp (-A.t))
    (by linarith [low.trimmed.ht_le (by positivity), nT.2, ht_nonneg (Bdl.sup b nT.1), ht_nonneg (Bdl.inf b nT.1)])
  replace c := ((Marks.mean_over (D := D) c p pΔ).mul pw.le).le (b := A.ε) (by
    grw [hΔ, sub_eq_add_neg _ A.t, exp_add, ← f, ← half_le_log p, ← m.1, A.w_le, ← A.inv_le]; field_simp; linarith [A.gap 0 2])
  refine ⟨F, Ξ, low, ?_⟩
  suffices k : MeanLE (placesOver D p) (8 * log p * (22 * A.ε + 8 * A.ε / h))
      fun v => r - ∫ z in unitBand Z ξ, filled A h Ξ v (D.thick (h / 4) (Z.pos z - A.t) (p, v)) z by
    have := k.integral_le ((integrable_const r).sub i.integral_prod_left)
    rw [integral_sub (integrable_const _) i.integral_prod_left] at this
    rw [integral_prod _ i]; simp only [integral_const, probReal_univ, smul_eq_mul] at this; linarith
  refine (((c.mul (c := 4 / h) (by positivity)).add (.const _ (22 * A.ε + 4 / h * A.ε))).mul (c := 8 * log p) (by positivity)).mono
    (le_of_eq (by rw [probReal_univ]; ring)) ?_
  filter_upwards [i.prod_right_ae, ae_liesOver D p, mult.2.2.2, ae_apart g ph l (mem.1.trans_le mem.2)] with v i o vanish apart
  have po := o.pos; have pa := mul_pos pΔ po
  replace vanish (z) (k : ξ - 1 ≤ Z.pos z) : redAt v (Δ * D.ord p v) (T ((1 + A.ε) * (h * log p))) ≤ redAt _ _ (A.K h z) := by
    refine ((vanish _ h (Z.pos z - A.t) _ (A.isOpen_outer ph.le z) (A.fits l z) ph (le_indicator (fun _ _ => mul_le_of_le_one_right ph.le (A.outer_le _))
      fun x n => mul_nonpos_of_nonneg_of_nonpos ph.le (not_lt.1 fun q => n ?_)) mem).mono (by grw [hΔ, k]; linarith)).le o.regular pa
    have := A.pos_mem q; simp at this; constructor <;> linarith [A.ι_small]
  generalize T ((1 + A.ε) * (h * log p)) = Q at rank vanish ⊢
  have loss : 0 ≤ rk (Ξ ⊔ Q) - rk (redAt v (Δ * D.ord p v) Ξ ⊔ redAt _ _ Q) := sub_nonneg.2 ((rk_mono ((redAt _ _).sup_le ..)).trans (by simp))
  obtain ⟨bdd, k⟩ := fills_place x low tiles (apart _ pa) m (by linarith [m.1, A.le_pow 10]) (add_nonneg pε.le (mul_nonneg pw.le loss)) vanish (by linarith)
  have deeper := setIntegral_mono_on bdd.integrable i (band_measurableSet Z ξ) fun z k => by
    simp only [filled_eq ph l]
    exact div_le_div_of_nonneg_right (exc_redAt_le_exc_redAt_of_le o.regular pa (hΔ ▸ Marks.thick_le (ω := (p, v)) o (by positivity) (by nlinarith only [A.small, ph])
      (by linarith only [k.1])) ..) (mul_pos ph A.μ_pos).le
  linarith only [k, deeper]

end GaussianFoundations.SlidingFunctions.Cells.Crossing
