import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.FlatFields.Folner
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.SignedVolume

noncomputable section
namespace SteinbergForms.Absolute.Flat
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {k : SubField K} {H : Set Site} {V X Y Z : K.Mod ι}

namespace Stage
variable (σ : Stage k H)

theorem w_nonneg (Y Z : K.Mod ι) : 0 ≤ σ.w Y Z := mul_nonneg (div_pos σ.p_pos σ.unit_pos).le (wt_nonneg ..)

theorem w_of_le (l : Y ≤ Z) : σ.w Y Z = 0 := by rw [w, wt_of_le (le_sup_of_le_left l), mul_zero]

theorem w_mono (h : V ≤ Y) (h' : Z ≤ X) (b : Y ≲ ball 0 := by within) : σ.w V X ≤ σ.w Y Z :=
  mul_le_mul_of_nonneg_left (wt_mono h (sup_le_sup_right h' _)) (div_pos σ.p_pos σ.unit_pos).le

theorem w_sup (X Y Z : K.Mod ι) (a : X ≲ ball 0 := by within) (b : Y ≲ ball 0 := by within) : σ.w (X ⊔ Y) Z = σ.w X (Y ⊔ Z) + σ.w Y Z := by
  rw [w, w, w, wt_sup σ.q X Y _ a b, sup_assoc, mul_add]

theorem w_le_add (X Y Z : K.Mod ι) (a : X ≲ ball 0 := by within) (b : Y ≲ ball 0 := by within) : σ.w X Z ≤ σ.w X (Y ⊔ Z) + σ.w Y Z :=
  (σ.w_mono le_sup_left le_rfl (a.sup b)).trans_eq (σ.w_sup X Y Z)

theorem w_triangle (X Y Z : K.Mod ι) (a : X ≲ ball 0 := by within) (b : Y ≲ ball 0 := by within) : σ.w X Z ≤ σ.w X Y + σ.w Y Z :=
  (σ.w_le_add X Y Z).trans (add_le_add (σ.w_mono le_rfl le_sup_left a) le_rfl)

theorem w_twist (n : ℤ) (Y Z : K.Mod ι) (b : Y ≲ ball 0 := by within) : σ.w (twist n Y) (twist n Z) = σ.q.val ^ n * σ.w Y Z := by
  rw [w, w, mul_left_comm, ← wt_twist σ.q n Y _ b, Hom.map_sup, twist_sub]

theorem w_map_le (f : Mat ι κ) (Y Z : K.Mod ι) (b : Y ≲ ball 0 := by within) : σ.w (Y.map f) (Z.map f) ≤ σ.w Y Z := by
  refine mul_le_mul_of_nonneg_left (le_trans (wt_mono le_rfl ?_ (by within)) (wt_map_le σ.q f Y _)) (div_pos σ.p_pos σ.unit_pos).le
  rw [Lin.Sub.map_sup, ← Hom.map_map]; exact sup_le_sup_left (sub.mono (map_le_iff.2 (pow_le_comap ..))) _

theorem w_prod (Y Z : K.Mod ι) (Y' Z' : K.Mod κ) (a : Y ≲ ball 0 := by within) (b : Y' ≲ ball 0 := by within) :
    σ.w (Y.prod Y') (Z.prod Z') = σ.w Y Z + σ.w Y' Z' := by
  have : σ.P.pow (ι ⊕ κ) = (σ.P.pow ι).prod (σ.P.pow κ) := by ext; simp
  rw [w, w, w, ← mul_add, ← wt_prod σ.q Y _ Y' _ a b, this, Lax.map_prod, Lin.Sub.prod_sup]

theorem w_pow (I J : K.Mod Unit) (b : I ≲ ball 0 := by within) : σ.w (I.pow ι) (J.pow ι) = Nat.card ι * σ.w I J := by
  rw [w, w, mul_left_comm, ← wt_pow σ.q I _ b]; simp [Lin.Sub.pow_sup]

theorem w_target {I J : K.Mod Unit} {A : K.Sub ι} (i : Lies H I) (j : Lies H J) (a : On Hᶜ A) (b : I ≲ ball 0 := by within) :
    σ.w (I.pow ι) (J.pow ι ⊔ sub A) = (Nat.card ι - rk A) * σ.w I J := by
  rw [w, w, mul_left_comm]; congr 1
  refine (wt_eq_of_len (c := Nat.card ι - rk A) (Y' := I) (Z' := J ⊔ sub σ.P) 0 fun n => ?_).trans (by simp)
  have o := σ.on_P
  have e := len_smul_left I (J ⊔ sub σ.P ⊔ ball n) (ball 0 ⊔ sub A)
  have f := lat_sup_sub ⊤ A
  rw [lat_top] at f
  rw [f, smul_sup_eq, smul_sup_eq, len_sup_of_le (le_sup_of_le_right (by simp))] at e
  simpa [exc, sup_assoc, sup_comm, sup_left_comm, mul_comm, Lin.Sub.pow_sup] using e

def Λ : K.Mod Unit := lat (σ.R 0)

def size (X : K.Sub ι) : ℝ := (rk X - Nat.card ι * rk (σ.R 0)) / σ.unit

theorem Λ_le : σ.Λ ≤ ball 0 := lat_le_ball _

theorem w_twist_bot (n : ℤ) : σ.w (twist n σ.Λ) ⊥ = σ.q.val ^ n / (1 - σ.q.val) := by
  have e := σ.w_twist n σ.Λ ⊥ σ.Λ_le.within
  have v : σ.p * wt σ.q σ.Λ (⊥ ⊔ sub (σ.P.pow Unit)) = value k σ.q σ.P σ.p := by simp [value, Λ, R]
  rw [Lax.map_bot] at e
  rw [e, w, div_mul_eq_mul_div, v, unit, div_mul_cancel_right₀ σ.value_pos.ne']; rfl

variable [IsConst k]

theorem div_zpow_nonneg_for_price (n : ℤ) : 0 ≤ σ.p / σ.q.val ^ n := (div_pos σ.p_pos (zpow_pos σ.q.pos n)).le

theorem R_mem (n A) : k (σ.R n A) := best_mem _ _ _ (σ.div_zpow_nonneg_for_price n)

theorem antitone {n m : ℤ} (l : n ≤ m) : σ.R m ≤ σ.R n := best_mono (σ.div_zpow_nonneg_for_price _) le_rfl <|
  div_le_div_of_nonneg_left σ.p_pos.le (zpow_pos σ.q.pos _) (zpow_le_zpow_right_of_le_one₀ σ.q.pos σ.q.lt_one.le l)

theorem on_R (n) : On H (σ.R n) := on_best (σ.div_zpow_nonneg_for_price n) (by simpa using σ.on_P)

theorem lies : Lies H σ.Λ := lies_lat.2 (σ.on_R 0)

theorem bounded (y : Lies Hᶜ Y) (b : Y ≲ ball 0) : σ.Λ • Y ≲ ball 0 := (smul_within σ.Λ_le.within ⟨H, σ.lies, y⟩).trans b

theorem excess_pow_div_unit_le (n : ℤ) (A) {X : K.Sub ι} (x : k X) :
    exc X ((σ.R n A).pow ι) / σ.unit ≤ σ.w (lat X) ((lat (σ.R n A) ⊔ sub A).pow ι) / σ.q.val ^ n := by
  have := excess_best_le σ.q ((sub (σ.P ⊔ A)).pow ι) (σ.div_zpow_nonneg_for_price n) x
  rw [best_pow (σ.div_zpow_nonneg_for_price n)] at this
  refine (div_le_div_of_nonneg_right this σ.unit_pos.le).trans_eq ?_
  simp only [w, R, lat_pow, Hom.map_sup, Lin.Sub.pow_sup, Lax.map_pow, sup_assoc, sup_comm ((sub A).pow ι)]; ring

theorem size_le (n m : ℤ) : σ.size (σ.R m) - σ.size (σ.R n) ≤ (σ.w (lat (σ.R m)) ⊥ - σ.w (lat (σ.R n)) ⊥) / σ.q.val ^ n := by
  have := div_le_div_of_nonneg_right (score_le_best σ.q (sub (σ.P ⊔ ⊥)) (σ.div_zpow_nonneg_for_price n) (σ.R_mem m ⊥)) σ.unit_pos.le
  simp only [score, size, w, R, bot_sup_eq, sup_bot_eq, pow_unit] at this ⊢
  linear_combination this

end Stage

variable (H) in
structure IsLat (Y : K.Mod ι) : Prop where
  lies : Lies Hᶜ Y
  le : Y ≲ ball 0
  ge : ball 0 ≲ Y

theorem isLat_ball (t : ℝ) : IsLat H (ball t : K.Mod ι) := ⟨by simp, by simp, by simp⟩

theorem IsLat.sup : IsLat H Y → IsLat H Z → IsLat H (Y ⊔ Z) := fun ⟨_, _, _⟩ ⟨_, _, _⟩ => ⟨by sites, by within, by within⟩

theorem IsLat.eventually (y : IsLat H Y) : ∀ᶠ n : ℤ in atTop, ball n ≤ Y ∧ Y ≤ ball (-n : ℤ) := by
  obtain ⟨⟨s, a⟩, t, b⟩ := And.intro (within_ball_iff.1 y.le) (ball_within_iff.1 y.ge)
  filter_upwards [tendsto_intCast_atTop_atTop.eventually_ge_atTop t, tendsto_intCast_atTop_atTop.eventually_ge_atTop (-s)] with n l l'
  exact ⟨(ball_le_ball l).trans b, a.trans (ball_le_ball (by push_cast; linarith))⟩

variable (k H) in
structure Window where
  I : Type
  𝒰 : Ultrafilter I
  σ : I → Stage k H
  countable : H.Countable
  tendsto : Tendsto (fun i => (σ i).q.val) 𝒰 (𝓝 1)
  shift (n : ℤ) : Tendsto (fun i => (σ i).w (twist 1 (lat ((σ i).R n))) (lat ((σ i).R (n + 1)))) 𝒰 (𝓝 0)
  shift' (n : ℤ) : Tendsto (fun i => (σ i).w (lat ((σ i).R (n + 1))) (twist 1 (lat ((σ i).R n)))) 𝒰 (𝓝 0)

namespace Window
variable (W : Window k H)

structure IsContainedInLimit (Y Z : W.I → K.Mod ι) : Prop where
  bounded (i) : Y i ≲ ball 0
  lim : Tendsto (fun i => (W.σ i).w (Y i) (Z i)) W.𝒰 (𝓝 0)

theorem tendsto_zpow (n : ℤ) : Tendsto (fun i => (W.σ i).q.val ^ n) W.𝒰 (𝓝 1) := by simpa using W.tendsto.zpow₀ n (by simp)

theorem tendsto_geom (n : ℤ) : Tendsto (fun i => (W.σ i).w (twist n (W.σ i).Λ) ⊥ - (W.σ i).w (W.σ i).Λ ⊥) W.𝒰 (𝓝 (-n)) := by
  have := ((hasDerivAt_zpow n (1 : ℝ) (by simp)).tendsto_slope.comp
    (tendsto_nhdsWithin_iff.2 ⟨W.tendsto, .of_forall fun i => (W.σ i).q.lt_one.ne⟩)).neg
  rw [one_zpow, mul_one] at this
  refine this.congr fun i => ?_
  have z := (W.σ i).w_twist_bot 0
  rw [Int.cast_zero, twist_zero] at z
  simp [slope_def_field, Stage.w_twist_bot, z, ← sub_div, ← div_neg, -one_div]

namespace IsContainedInLimit
variable {W} {X Y Z : W.I → K.Mod ι}

theorem of_le {f : W.I → ℝ} (t : Tendsto f W.𝒰 (𝓝 0)) (b : ∀ i, Y i ≲ ball 0) (l : ∀ i, (W.σ i).w (Y i) (Z i) ≤ f i) : W.IsContainedInLimit Y Z :=
  ⟨b, squeeze_zero (fun _ => Stage.w_nonneg ..) l t⟩

theorem mono {Y' Z' : W.I → K.Mod ι} (h : W.IsContainedInLimit Y Z) (l : ∀ i, Y' i ≤ Y i) (l' : ∀ i, Z i ≤ Z' i) : W.IsContainedInLimit Y' Z' :=
  of_le h.lim (fun i => (l i).trans_within (h.bounded i)) fun i => Stage.w_mono _ (l i) (l' i) (h.bounded i)

theorem cut (h : W.IsContainedInLimit X fun i => Y i ⊔ Z i) (h' : W.IsContainedInLimit Y Z) : W.IsContainedInLimit X Z :=
  of_le (by simpa using h.lim.add h'.lim) h.bounded fun i => Stage.w_le_add _ _ _ _ (h.bounded i) (h'.bounded i)

theorem trans (h : W.IsContainedInLimit X Y) (h' : W.IsContainedInLimit Y Z) : W.IsContainedInLimit X Z := (h.mono (fun _ => le_rfl) fun _ => le_sup_left).cut h'

theorem sup (h : W.IsContainedInLimit X Z) (h' : W.IsContainedInLimit Y Z) : W.IsContainedInLimit (fun i => X i ⊔ Y i) Z :=
  of_le (by simpa using (h.mono (fun _ => le_rfl) fun i => le_sup_right (a := Y i)).lim.add h'.lim) (fun i => (h.bounded i).sup (h'.bounded i))
    fun i => (Stage.w_sup _ _ _ _ (h.bounded i) (h'.bounded i)).le

protected theorem twist (h : W.IsContainedInLimit Y Z) (n : ℤ) : W.IsContainedInLimit (fun i => twist n (Y i)) fun i => twist n (Z i) :=
  of_le (by simpa using (W.tendsto_zpow n).mul h.lim) (by simpa using h.bounded) fun i => (Stage.w_twist _ n _ _ (h.bounded i)).le

protected theorem map (h : W.IsContainedInLimit Y Z) (f : Mat ι κ) : W.IsContainedInLimit (fun i => (Y i).map f) fun i => (Z i).map f :=
  of_le h.lim (fun i => by within [h.bounded i]) fun i => Stage.w_map_le _ f _ _ (h.bounded i)

protected theorem pow {Y Z : W.I → K.Mod Unit} (h : W.IsContainedInLimit Y Z) (ι : Type) [Finite ι] : W.IsContainedInLimit (fun i => (Y i).pow ι) fun i => (Z i).pow ι :=
  of_le (by simpa only [mul_zero] using h.lim.const_mul (Nat.card ι : ℝ)) (fun i => by within [h.bounded i]) fun i => (Stage.w_pow _ _ _ (h.bounded i)).le

end IsContainedInLimit

theorem le_twist (n : ℤ) : (W.IsContainedInLimit (fun i => lat ((W.σ i).R n)) fun i => twist n (W.σ i).Λ) ∧ W.IsContainedInLimit (fun i => twist n (W.σ i).Λ) fun i => lat ((W.σ i).R n) := by
  have a (n) : W.IsContainedInLimit (fun i => twist 1 (lat ((W.σ i).R n))) _ := ⟨by simp, W.shift n⟩
  have b (n) : W.IsContainedInLimit (fun i => lat ((W.σ i).R (n + 1))) _ := ⟨by simp, W.shift' n⟩
  induction n using Int.inductionOn' (b := 0) with
  | zero => simpa [Stage.Λ] using IsContainedInLimit.of_le tendsto_const_nhds (by simp) fun i => ((W.σ i).w_of_le (le_refl (lat ((W.σ i).R 0)))).le
  | succ n _ h => exact ⟨(b n).trans (by simpa [add_comm] using h.1.twist 1), .trans (by simpa [add_comm] using h.2.twist 1) (a n)⟩
  | pred n _ h =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp⟩
    exact ⟨by simpa using ((a n).trans h.1).twist (-1), by simpa using (h.2.trans (b n)).twist (-1)⟩

variable [IsConst k]

theorem tendsto_size (n : ℤ) : Tendsto (fun i => (W.σ i).size ((W.σ i).R n)) W.𝒰 (𝓝 (-n)) := by
  have ⟨a, b⟩ := W.le_twist n
  have t : Tendsto (fun i => (W.σ i).w (lat ((W.σ i).R n)) ⊥ - (W.σ i).w (W.σ i).Λ ⊥) W.𝒰 (𝓝 (-n)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [sub_zero] using (W.tendsto_geom n).sub b.lim)
      (by simpa only [add_zero] using (W.tendsto_geom n).add a.lim)
      (fun i => by linarith [(W.σ i).w_triangle _ _ ⊥ (b.bounded i) (a.bounded i)]) fun i => by linarith [(W.σ i).w_triangle _ _ ⊥ (a.bounded i) (b.bounded i)]
  have z (i) : (W.σ i).size ((W.σ i).R 0) = 0 := by simp [Stage.size]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [div_one] using t.div (W.tendsto_zpow n) one_ne_zero) t (fun i => ?_) fun i => ?_
  · simp only [Pi.div_apply, Stage.Λ]; linear_combination (W.σ i).size_le n 0 - z i
  · simpa [z, Stage.Λ] using (W.σ i).size_le 0 n

theorem tendsto_w (y : IsLat H Y) (z : IsLat H Z) : Tendsto (fun i => (W.σ i).w ((W.σ i).Λ • Y) ((W.σ i).Λ • Z)) W.𝒰 (𝓝 (len Y Z)) := by
  obtain ⟨n, ⟨a, b⟩, ⟨c, d⟩, n0⟩ := (y.eventually.and (z.eventually.and (eventually_ge_atTop 0))).exists
  have up (σ : Stage k H) {Y Z : K.Mod ι} (y : IsLat H Y) (z : IsLat H Z) (l : Y ≤ ball (-n : ℤ)) : σ.w (σ.Λ • Y) (σ.Λ • Z) ≤ σ.q.val ^ (-n - 1) * len Y Z := by
    refine (mul_le_mul_of_nonneg_left (wt_smul_le σ.q W.countable σ.lies σ.on_P y.lies z.lies (m := -n - 1) (by simpa using l) σ.Λ_le.within
      (y.le.trans z.ge)) (div_pos σ.p_pos σ.unit_pos).le).trans_eq ?_
    rw [div_mul_eq_mul_div, div_eq_iff σ.unit_pos.ne']; simp [Stage.unit, value, Stage.Λ, Stage.R]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ((((W.tendsto_geom (-n)).sub (W.tendsto_geom n)).const_mul (Nat.card ι : ℝ)).sub
    ((W.tendsto_zpow (-n - 1)).mul_const (len (ball (-n : ℤ)) (Y ⊔ Z) + len Z (ball n))) |>.mono_right (le_of_eq (congrArg _ ?_)))
    (by simpa only [one_mul] using (W.tendsto_zpow (-n - 1)).mul_const (len Y Z)) (fun i => ?_) fun i => up _ y z b
  · have e := len_add c d (by within)
    rw [← len_add (le_sup_right (a := Y)) (sup_le b d) (by within), len_sup, len_ball_ball (by simpa)] at e; linarith
  · dsimp only; generalize W.σ i = σ
    have := σ.lies; have := y.lies; have := z.lies
    have s := y.sup z
    have bd {Y : K.Mod ι} (y : IsLat H Y) := σ.bounded y.lies y.le
    have e (n : ℤ) : σ.w (σ.Λ • (ball n : K.Mod ι)) ⊥ = Nat.card ι * σ.w (twist n σ.Λ) ⊥ := by
      simpa using σ.w_pow (ι := ι) (twist n σ.Λ) ⊥ (by within [σ.Λ_le])
    have f : σ.w (σ.Λ • (Y ⊔ Z)) (σ.Λ • Z) = σ.w (σ.Λ • Y) (σ.Λ • Z) := by
      rw [smul_sup_eq, σ.w_sup _ _ _ (bd y) (bd z), σ.w_of_le le_rfl, sup_idem, add_zero]
    linarith [e n, e (-n), σ.w_triangle _ _ ⊥ (bd (isLat_ball (-n : ℤ))) (bd s), σ.w_triangle _ _ ⊥ (bd s) (bd z),
      σ.w_triangle _ _ ⊥ (bd z) (bd (isLat_ball n)), up σ (isLat_ball _) s le_rfl, up σ z (isLat_ball n) d]

theorem exists_bound (y : IsLat H Y) : ∃ (f : W.I → ℝ) (n : ℤ), Tendsto f W.𝒰 (𝓝 (ValuedField.vol Y (ball 0))) ∧
    ∀ i, ∀ X : K.Sub ι, k X → (W.σ i).size X ≤ f i + (W.σ i).w (lat X) ((W.σ i).Λ • Y) / (W.σ i).q.val ^ n := by
  obtain ⟨n, a, b⟩ := y.eventually.exists
  have le := (W.le_twist n).2.pow ι
  refine ⟨_, n, ((((W.tendsto_w y (isLat_ball n)).add le.lim).div (W.tendsto_zpow n) one_ne_zero).add
    ((W.tendsto_size n).const_mul (Nat.card ι : ℝ))).mono_right (le_of_eq (congrArg _ ?_)), fun i X x => ?_⟩
  · have := vol_twist_left n (ball 0 : K.Mod ι) (ball 0)
    rw [← vol_add_vol Y (ball n) (ball 0), vol_of_ge a]; simp at this; simp [this, mul_comm]
  have c := le.bounded i
  dsimp only [Pi.div_apply] at c ⊢; generalize W.σ i = σ at *
  have e := σ.excess_pow_div_unit_le n ⊥ x
  have d := σ.bounded y.lies y.le
  have q := zpow_pos σ.q.pos n
  rw [Lax.map_bot, sup_bot_eq] at e
  grw [σ.w_triangle _ _ _ (lat_within_ball X 0) d, σ.w_triangle _ _ _ d c] at e
  have := div_le_div_of_nonneg_right (rk_le_rk_add_excess X ((σ.R n).pow ι)) σ.unit_pos.le
  simp only [Stage.size, smul_ball_eq, rk_pow, Nat.card_unique, Nat.cast_one] at this ⊢
  linear_combination this + e

def Good (A : K.Sub Unit) : Prop := ∀ n, W.IsContainedInLimit (fun i => lat ((W.σ i).R n A)) fun i => lat ((W.σ i).R n) ⊔ sub A

end Window

theorem exists_window [IsConst k] (c : H.Countable) (big : H.Infinite) {T : K.Sub Unit} (slow : Slow k T) (sh : Shifts k T) :
    ∃ W : Window k H, ∀ A, Slow k A → On Hᶜ A → W.Good A := by
  classical
  obtain ⟨g, -, o⟩ := exists_perm_off c (X := (⊤ : K.Sub Unit)) (by simp) T
  let J := {A // Slow k A ∧ On Hᶜ A}
  let ε (n : ℕ) : ℝ := (n + 2)⁻¹
  have pos (n) : 0 < ε n := by positivity
  choose σ q h using fun i : Finset J × ℕ => exists_stage big (s := (insert ⟨_, slow.perm g, o⟩ i.1).image Subtype.val)
    (Finset.forall_mem_image.2 fun A _ => A.2.1) (Finset.forall_mem_image.2 fun A _ => A.2.2) (by simp) (sh.perm g)
    ⟨1 - ε i.2, by have : ε i.2 ≤ 2⁻¹ := inv_anti₀ two_pos (by simp); linarith, sub_lt_self _ (pos _)⟩ i.2 (pos i.2)
  let 𝒰 : Ultrafilter (Finset J × ℕ) := .of (atTop ×ˢ atTop)
  have snd : Tendsto Prod.snd 𝒰.1 atTop := tendsto_snd.mono_left (Ultrafilter.of_le _)
  have e : Tendsto (fun i => ε i.2) 𝒰.1 (𝓝 0) := (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp snd)).inv_tendsto_atTop
  have one : Tendsto (fun i => 1 - ε i.2) 𝒰.1 (𝓝 1) := by simpa using e.const_sub 1
  have z (n : ℤ) : Tendsto (fun i => (1 - ε i.2) ^ n * ε i.2) 𝒰.1 (𝓝 0) := by simpa using (one.zpow₀ n (by simp)).mul e
  have ev (n : ℤ) := (snd.eventually_ge_atTop n.natAbs).mono (h · n)
  refine ⟨⟨_, 𝒰, σ, c, by simpa only [q], fun n => squeeze_zero' (.of_forall fun _ => Stage.w_nonneg ..) ((ev n).mono fun _ h => h.1) (z _),
    fun n => squeeze_zero' (.of_forall fun _ => Stage.w_nonneg ..) ((ev n).mono fun _ h => h.2.1) (z _)⟩,
    fun A a o n => ⟨by simp, squeeze_zero' (.of_forall fun _ => Stage.w_nonneg ..) ?_ (z n)⟩⟩
  filter_upwards [ev n, (tendsto_fst.mono_left (Ultrafilter.of_le _)).eventually_ge_atTop ({⟨A, a, o⟩} : Finset J)] with i h l
  exact h.2.2 A (Finset.mem_image.2 ⟨⟨A, a, o⟩, Finset.mem_insert_of_mem (l (by simp)), rfl⟩)

end SteinbergForms.Absolute.Flat
