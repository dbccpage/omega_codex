import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.FlatFields.Limit

noncomputable section
namespace SteinbergForms.Absolute.Flat.Window
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {k : SubField K} {H : Set Site} (W : Window k H)

structure Fits (X : W.I → K.Sub ι) (Y : K.Mod ι) : Prop where
  isLat : IsLat H Y
  mem (i) : k (X i)
  le : W.IsContainedInLimit (fun i => lat (X i)) fun i => (W.σ i).Λ • Y
  size : Tendsto (fun i => (W.σ i).size (X i)) W.𝒰 (𝓝 (ValuedField.vol Y (ball 0)))

def Tight (Y : K.Mod ι) : Prop := ∃ X, W.Fits X Y

def sections (Y : K.Mod ι) (i : W.I) : K.Sub ι := best k (W.σ i).q ((W.σ i).Λ • Y ⊔ sub ((W.σ i).P.pow ι)) (2 * (W.σ i).p)

variable [IsConst k] {W} {X X₁ : W.I → K.Sub ι} {X' : W.I → K.Sub κ} {B Y Z : K.Mod ι} {Y' : K.Mod κ}

theorem IsContainedInLimit.kernel {V : W.I → K.Mod ι} {N : W.I → K.Mod κ} (h : W.IsContainedInLimit V fun i => (W.σ i).Λ • B) (b : IsLat H B) (y : IsLat H Y) (f : Mat ι κ)
    (v : W.IsContainedInLimit (fun i => (V i).map f) N) (l : ∀ i, ((W.σ i).Λ • Y).map f ≤ N i)
    (t : Tendsto (fun i => (W.σ i).w (((W.σ i).Λ • B).map f) (N i)) W.𝒰 (𝓝 (len B Y))) : W.IsContainedInLimit V fun i => (W.σ i).Λ • Y := by
  refine .of_le (by simpa only [sub_self, add_zero] using (((W.tendsto_w b y).sub t).add h.lim).add v.lim) h.bounded fun i => ?_
  have p := h.bounded i; have q := (W.σ i).bounded b.lies b.le
  have l := l i
  generalize W.σ i = σ at *
  have a := σ.w_sup (σ.Λ • B) (V i) (σ.Λ • Y)
  rw [sup_comm, σ.w_sup _ _ _ p q] at a
  have c := σ.w_map_le f (σ.Λ • B) (V i ⊔ σ.Λ • Y)
  rw [Lin.Sub.map_sup] at c
  linarith [σ.w_mono (le_refl (V i)) (le_sup_left (a := σ.Λ • B) (b := σ.Λ • Y)), σ.w_le_add ((σ.Λ • B).map f) ((V i).map f) (N i),
    σ.w_mono (le_refl ((σ.Λ • B).map f)) (sup_le_sup_left l ((V i).map f))]

theorem IsContainedInLimit.exists_bound (h : W.IsContainedInLimit (fun i => lat (X i)) fun i => (W.σ i).Λ • Y) (y : IsLat H Y) (m : ∀ i, k (X i)) :
    ∃ f, Tendsto f W.𝒰 (𝓝 (ValuedField.vol Y (ball 0))) ∧ ∀ i, (W.σ i).size (X i) ≤ f i :=
  have ⟨_, n, t, l⟩ := W.exists_bound y
  ⟨_, by simpa using t.add (h.lim.div (W.tendsto_zpow n) one_ne_zero), fun i => l i _ (m i)⟩

namespace Fits

theorem exact (h : W.Fits X Y) (h' : W.Fits X' Y') (f : Mat ι κ) :
    W.Fits (fun i => X i ⊓ (X' i).comap f) (Y ⊓ Y'.comap f) ∧ W.Fits (fun i => (X i).map f ⊔ X' i) (Y.map f ⊔ Y') := by
  have ⟨_, _, _⟩ := h.isLat; have ⟨_, _, _⟩ := h'.isLat
  have a : IsLat H (Y ⊓ Y'.comap f) := ⟨by sites, by within, by within⟩
  have b : IsLat H (Y.map f ⊔ Y') := ⟨by sites, by within, by within⟩
  have m (i) : k (X i ⊓ (X' i).comap f) := k.inf (h.mem i) (k.comap (h'.mem i))
  have m' (i) : k ((X i).map f ⊔ X' i) := k.sup (k.map (h.mem i)) (h'.mem i)
  have e (σ : Stage k H) : σ.Λ • (Y.map f ⊔ Y') = (σ.Λ • Y).map f ⊔ σ.Λ • Y' := by have := σ.lies; rw [smul_sup_eq, smul_map f]
  have u : W.IsContainedInLimit (fun i => lat (X i ⊓ (X' i).comap f)) fun i => (W.σ i).Λ • (Y ⊓ Y'.comap f) := by
    refine (h.le.mono (fun _ => lat_mono inf_le_left) fun _ => le_rfl).kernel h.isLat a f
      (h'.le.mono (fun i => (lat_map_le ..).trans (lat_mono (map_le_iff.2 inf_le_right))) fun _ => le_rfl) (fun i => ?_) ?_
    · have := (W.σ i).lies; rw [← smul_map f]; exact smul_le_right (map_le_iff.2 inf_le_right)
    rw [len_inf, ← len_map f Y Y', ← len_sup]
    refine (W.tendsto_w b h'.isLat).congr fun i => ?_
    have := (W.σ i).bounded h.isLat.lies h.isLat.le
    rw [e, Stage.w_sup _ _ _ _ (by within) ((W.σ i).bounded h'.isLat.lies h'.isLat.le), Stage.w_of_le _ le_rfl, sup_idem, add_zero]
  have v : W.IsContainedInLimit (fun i => lat ((X i).map f ⊔ X' i)) fun i => (W.σ i).Λ • (Y.map f ⊔ Y') := by
    simp only [e, lat_sup_const (k.map (h.mem _)) (h'.mem _), IsConst.lat_map f (h.mem _)]
    exact ((h.le.map f).mono (fun _ => le_rfl) fun _ => le_sup_left).sup (h'.le.mono (fun _ => le_rfl) fun _ => le_sup_right)
  obtain ⟨⟨p, s, x⟩, q, t, y⟩ := And.intro (u.exists_bound a m) (v.exists_bound b m')
  have size (i) : (W.σ i).size (X i) + (W.σ i).size (X' i) = (W.σ i).size (X i ⊓ (X' i).comap f) + (W.σ i).size ((X i).map f ⊔ X' i) := by
    have := exc_map_eq_exc_comap₂ f (X i) (X' i)
    rw [exc, excess_eq_rank_sub_rank_inf₂] at this
    simp only [Stage.size, ← add_div]; congr 1; linarith
  have vol : ValuedField.vol Y (ball 0) + ValuedField.vol Y' (ball 0) = ValuedField.vol (Y ⊓ Y'.comap f) (ball 0) + ValuedField.vol (Y.map f ⊔ Y') (ball 0) := by
    rw [← vol_add_vol Y (Y ⊓ Y'.comap f) (ball 0), ← vol_add_vol (Y.map f ⊔ Y') Y' (ball 0), vol_of_ge (inf_le_left (a := Y)),
      vol_of_ge (le_sup_right (a := Y.map f)), len_inf, len_sup,
      len_map f Y Y']; ring
  have sum := vol ▸ h.size.add h'.size
  exact ⟨⟨a, m, u, tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [add_sub_cancel_right] using sum.sub t) s (fun i => by linarith [size i, y i]) x⟩,
    b, m', v, tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [add_sub_cancel_left] using sum.sub s) t (fun i => by linarith [size i, x i]) y⟩

protected theorem inf (h : W.Fits X Y) (h' : W.Fits X₁ Z) : W.Fits (fun i => X i ⊓ X₁ i) (Y ⊓ Z) := by simpa using (h.exact h' 1).1

protected theorem sup (h : W.Fits X Y) (h' : W.Fits X₁ Z) : W.Fits (fun i => X i ⊔ X₁ i) (Y ⊔ Z) := by simpa using (h.exact h' 1).2

protected theorem prod (h : W.Fits X Y) (h' : W.Fits X' Y') : W.Fits (fun i => (X i).prod (X' i)) (Y.prod Y') := by
  have ⟨_, _, _⟩ := h.isLat; have ⟨_, _, _⟩ := h'.isLat
  refine ⟨⟨by sites, by within, by within⟩, fun i => k.prod (h.mem i) (h'.mem i), .of_le (by simpa using h.le.lim.add h'.le.lim)
    (fun _ => lat_within_ball ..) fun i => ?_, ?_⟩
  · have := (W.σ i).lies; rw [lat_prod, smul_prod_eq, Stage.w_prod _ _ _ _ _ (lat_within_ball ..) (lat_within_ball ..)]
  rw [← ball_prod, vol_prod Y (ball 0) Y' (ball 0)]
  exact (h.size.add h'.size).congr fun i => by simp [Stage.size, Nat.card_sum]; ring

theorem tendsto_excess₂ (h : W.Fits X Y) (h' : W.Fits X₁ Z) : Tendsto (fun i => exc (X i) (X₁ i) / (W.σ i).unit) W.𝒰 (𝓝 (len Y Z)) := by
  have ⟨_, _, _⟩ := h.isLat; have ⟨_, _, _⟩ := h'.isLat
  convert (h.sup h').size.sub h'.size using 2
  · simp only [exc, Stage.size]; ring
  · rw [← vol_add_vol (Y ⊔ Z) Z (ball 0), vol_of_ge le_sup_right, len_sup, add_sub_cancel_right]

end Fits

theorem fits_of_near (y : IsLat H Y) (h : ∀ ε > 0, ∃ Z, W.Tight Z ∧ len Y Z + len Z Y ≤ ε) : W.Fits (W.sections Y) Y := by
  have p (i) : 0 ≤ 2 * (W.σ i).p := (mul_pos two_pos (W.σ i).p_pos).le
  have m (i) : k (W.sections Y i) := best_mem _ _ _ (p i)
  obtain ⟨f, n, t, le⟩ := W.exists_bound y
  have key (ε) (e : 0 < ε) : ∀ᶠ i in W.𝒰, dist ((W.σ i).w (lat (W.sections Y i)) ((W.σ i).Λ • Y)) 0 < ε ∧
      dist ((W.σ i).size (W.sections Y i)) (ValuedField.vol Y (ball 0)) < ε := by
    have d : 0 < ε / 50 := by positivity
    obtain ⟨Z, ⟨X, x⟩, near⟩ := h _ d
    have ⟨_, _, _⟩ := x.isLat; have ⟨_, _, _⟩ := y
    filter_upwards [t.eventually_lt_const (lt_add_of_pos_right _ d), x.le.lim.eventually_lt_const d, x.size.eventually_const_lt (sub_lt_self _ d),
      (W.tendsto_w x.isLat y).eventually_lt_const (lt_add_of_pos_right _ d), (W.tendsto_zpow n).eventually_const_le (show (2 / 3 : ℝ) < 1 by norm_num)] with i a b c d q
    have l := le i _ (m i)
    have z := (W.σ i).w_nonneg (lat (W.sections Y i)) ((W.σ i).Λ • Y)
    grw [← q] at l
    have s : (W.σ i).size (X i) - 2 * (W.σ i).w (lat (X i)) ((W.σ i).Λ • Y) ≤
        (W.σ i).size (W.sections Y i) - 2 * (W.σ i).w (lat (W.sections Y i)) ((W.σ i).Λ • Y) := by
      have := div_le_div_of_nonneg_right (score_le_best (W.σ i).q ((W.σ i).Λ • Y ⊔ sub ((W.σ i).P.pow ι)) (p i) (x.mem i)) (W.σ i).unit_pos.le
      simp only [score, Stage.size, Stage.w, sections] at this ⊢; linear_combination this
    have := (W.σ i).w_triangle _ _ ((W.σ i).Λ • Y) (lat_within_ball (X i) 0) ((W.σ i).bounded x.isLat.lies x.isLat.le)
    have v : len Y Z - len Z Y + _ = _ := vol_add_vol Y Z (ball 0)
    have := len_nonneg Y Z; have := len_nonneg Z Y
    simp only [Real.dist_eq, abs_lt]; and_intros <;> linarith
  exact ⟨y, m, ⟨by simp, Metric.tendsto_nhds.2 fun ε e => (key ε e).mono fun _ => And.left⟩, Metric.tendsto_nhds.2 fun ε e => (key ε e).mono fun _ => And.right⟩

namespace Tight

theorem isLat (h : W.Tight Y) : IsLat H Y := h.choose_spec.isLat

theorem fits (h : W.Tight Y) : W.Fits (W.sections Y) Y := fits_of_near h.isLat fun _ e => ⟨Y, h, by simpa using e.le⟩

theorem of_tendsto {Z : ℕ → K.Mod ι} (y : IsLat H Y) (h : ∀ᶠ n in atTop, W.Tight (Z n)) (t : Tendsto (fun n => len Y (Z n) + len (Z n) Y) atTop (𝓝 0)) : W.Tight Y :=
  ⟨_, fits_of_near y fun _ e => have ⟨_, h⟩ := (h.and (t.eventually_le_const e)).exists; ⟨_, h⟩⟩

protected theorem inf : W.Tight Y → W.Tight Z → W.Tight (Y ⊓ Z) := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.inf h'⟩
protected theorem sup : W.Tight Y → W.Tight Z → W.Tight (Y ⊔ Z) := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.sup h'⟩
protected theorem prod : W.Tight Y → W.Tight Y' → W.Tight (Y.prod Y') := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.prod h'⟩
protected theorem comap (f : Mat ι κ) : W.Tight Y → W.Tight Y' → W.Tight (Y ⊓ Y'.comap f) := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, (h.exact h' f).1⟩
protected theorem map (f : Mat ι κ) : W.Tight Y → W.Tight Y' → W.Tight (Y.map f ⊔ Y') := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, (h.exact h' f).2⟩

end Tight

theorem vol_ball (t : ℝ) : ValuedField.vol (ball t : K.Mod ι) (ball 0) = Nat.card ι * -t := by
  simpa [mul_comm] using vol_twist_left t (ball 0 : K.Mod ι) (ball 0)

variable (W ι) in
theorem fits_ball (n : ℤ) : W.Fits (fun i => ((W.σ i).R n).pow ι) (ball n) :=
  ⟨isLat_ball _, fun _ => k.pow (Stage.R_mem ..), by simpa using (W.le_twist n).1.pow ι,
    vol_ball (K := K) (ι := ι) n ▸ ((W.tendsto_size n).const_mul _).congr fun i => by simp [Stage.size]; ring⟩

def trunc (n : ℕ) (A : K.Sub ι) : K.Mod ι := ball (-n) ⊓ (ball n ⊔ sub A)

theorem isLat_trunc {A : K.Sub ι} (o : On Hᶜ A) (n) : IsLat H (trunc n A) := by unfold trunc; exact ⟨by sites, by within, by within⟩

theorem fits_trunc {A : K.Sub ι} (o : On Hᶜ A) (n : ℕ) (m : ∀ i, k (X i)) (le : W.IsContainedInLimit (fun i => lat (X i)) fun i => (lat ((W.σ i).R n)).pow ι ⊔ sub A)
    {f : W.I → ℝ} (t : Tendsto f W.𝒰 (𝓝 (2 * n))) (l : ∀ i, exc (((W.σ i).R (-n)).pow ι) (X i) / (W.σ i).unit ≤ (Nat.card ι - rk A) * f i) :
    W.Fits (fun i => ((W.σ i).R (-n)).pow ι ⊓ X i) (trunc n A) := by
  have b := W.fits_ball ι (-n)
  have y := isLat_trunc o n
  push_cast at b
  have e : len (ball (-n)) (trunc n A) = (Nat.card ι - rk A) * (2 * n) := by
    have s := len_eq_of_le_left (lat_le_ball A) (ball (2 * n))
    have c : (ball (2 * n) ⊔ sub A) ⊓ ball 0 = lat A ⊔ ball (2 * n) := (sup_inf_assoc_of_le _ (ball_le_ball (by positivity))).trans (sup_comm ..)
    rw [len_ball_ball (by positivity), len_lat_ball A (by positivity), ← c, len_inf'] at s
    rw [trunc, len_inf, ← len_twist n (ball (-n)) (ball n ⊔ sub A)]; simp [← two_mul]; linarith
  have u : W.IsContainedInLimit (fun i => lat (((W.σ i).R (-n)).pow ι ⊓ X i)) fun i => (W.σ i).Λ • trunc n A := by
    refine (b.le.mono (fun _ => lat_mono inf_le_left) fun _ => le_rfl).kernel (N := fun i => (twist n (W.σ i).Λ).pow ι ⊔ sub A) b.isLat y 1 ?_ (fun i => ?_) ?_
    · exact (le.mono (by simp) fun i => by order).cut (((W.le_twist n).1.pow ι).mono (fun _ => le_rfl) (by simp))
    · have := (W.σ i).lies
      rw [Lin.Sub.map_one, trunc, smul_inf_eq, smul_sup_eq]
      exact inf_le_of_right_le (sup_le_sup (by simp) (by simpa using smul_le_span (W.σ i).Λ (sub A)))
    have t := (W.tendsto_w (ι := Unit) (isLat_ball (-n)) (isLat_ball n)).const_mul (Nat.card ι - rk A)
    convert t using 2 with i
    · have := (W.σ i).lies; have := (W.σ i).Λ_le
      simpa using (W.σ i).w_target (I := twist (-n) (W.σ i).Λ) (J := twist n (W.σ i).Λ) (by sites) (by sites) o
    · rw [e, len_ball_ball (by simp)]; simp [two_mul]
  have mem (i) := k.inf (b.mem i) (m i)
  obtain ⟨p, s, x⟩ := u.exists_bound y mem
  refine ⟨y, mem, u, tendsto_of_tendsto_of_tendsto_of_le_of_le ((b.size.sub (t.const_mul (Nat.card ι - rk A))).mono_right (le_of_eq (congrArg _ ?_))) s (fun i => ?_) x⟩
  · have ⟨_, _, _⟩ := y
    rw [← vol_add_vol (ball (-n)) (trunc n A) (ball 0), vol_of_ge (N := trunc n A) inf_le_left, e, add_sub_cancel_left]
  · have := l i
    simp only [excess_eq_rank_sub_rank_inf₂, Stage.size] at this ⊢; linear_combination this

theorem Good.tight {A : K.Sub Unit} (h : W.Good A) (o : On Hᶜ A) (n : ℕ) : W.Tight (trunc n A) := by
  have a := (W.le_twist (-n)).1; have b := (W.le_twist n).2
  have t := ((a.lim.add (W.tendsto_w (ι := Unit) (isLat_ball (-n)) (isLat_ball n))).add b.lim).div (W.tendsto_zpow n) one_ne_zero
  rw [len_ball_ball (by simp)] at t
  refine ⟨_, fits_trunc o n (fun i => (W.σ i).R_mem n A) (by simpa using h n) (t.mono_right (by simp [two_mul])) fun i => ?_⟩
  dsimp only [Pi.div_apply]; generalize W.σ i = σ
  have e := σ.excess_pow_div_unit_le n A (σ.R_mem (-n) ⊥)
  have f := σ.w_target (lies_lat.2 (σ.on_R (-n))) (lies_lat.2 (σ.on_R n)) o (lat_within_ball ..)
  have l : σ.R n ≤ σ.R n A := best_mono (σ.div_zpow_nonneg_for_price n) (sub.mono (by simp)) le_rfl
  have q := zpow_pos σ.q.pos n; have := σ.Λ_le
  simp only [pow_unit, smul_ball_eq] at e f ⊢
  grw [e, σ.w_mono le_rfl (sup_le_sup_right (lat_mono l) _) (lat_within_ball ..), f, mul_div_assoc]
  gcongr
  · simpa using rk_le_one A
  push_cast
  linarith [σ.w_triangle (lat (σ.R (-n))) (twist (-n) σ.Λ) (lat (σ.R n)), σ.w_triangle (twist (-n) σ.Λ) (twist n σ.Λ) (lat (σ.R n))]

theorem fits_const {A : K.Sub ι} (a : k A) (o : On Hᶜ A) (n : ℕ) : W.Fits (fun i => ((W.σ i).R (-n)).pow ι ⊓ (((W.σ i).R n).pow ι ⊔ A)) (trunc n A) := by
  refine fits_trunc o n (fun i => k.sup (k.pow (Stage.R_mem ..)) a) (.of_le tendsto_const_nhds (by simp) fun i => (Stage.w_of_le _ ?_).le)
    (((W.tendsto_size (-n)).sub (W.tendsto_size n)).mono_right (by simp [two_mul])) fun i => ?_
  · rw [lat_sup_const (k.pow (Stage.R_mem ..)) a, lat_pow]; exact sup_le_sup_left (by simp) _
  generalize W.σ i = σ
  have l : σ.R n ≤ σ.R (-n) := σ.antitone (by simp)
  have e (n) := rk_sup_pow (On.indep_compl (σ.on_R n) o).symm
  rw [exc, ← sup_assoc, ← Lin.Sub.pow_sup, sup_eq_left.2 l, sup_comm _ A, sup_comm _ A, e, e]
  simp only [Stage.size]; exact le_of_eq (by ring)

end SteinbergForms.Absolute.Flat.Window
