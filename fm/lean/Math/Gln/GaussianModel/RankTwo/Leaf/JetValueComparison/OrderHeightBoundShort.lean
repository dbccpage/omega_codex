import Gln.GaussianModel.RankTwo.Leaf.JetValueComparison.LengthInequalities
import Gln.GaussianModel.RankTwo.Leaf.Jensen.Degree
import Gln.GaussianModel.RankTwo.Foundations.Weights.Measure

noncomputable section
namespace RankTwoForms.Leaf.JetValueComparison
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset ValuedField MeasureTheory

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {ι α : Type} [Finite ι] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} {H : Heights 𝓕}
  {V : Place 𝓕 K} (O : Origin V) {A B : Pt → F.Sub ι} {X Y : F.Sub ι} {o o' c : ℝ} {θ : Angle}

theorem integrable {f : Angle → ℝ} (h : Continuous f := by fun_prop) : Integrable f := h.integrable_of_hasCompactSupport (.of_compactSpace _)

def mean : Weight Angle := .ofMeasure volume

theorem mean_eq {f : Angle → ℝ} (h : Continuous f := by fun_prop) : mean f = ∫ θ, f θ := Weight.ofMeasure_apply (integrable h)

instance : mean.IsMean := ⟨(mean_eq (f := fun _ => 1)).trans (by simp)⟩

theorem mean_add {f : Angle → ℝ} (h : Continuous f) (φ) : (mean fun θ => f (θ + φ)) = mean f := by rw [mean_eq, mean_eq, integral_add_right_eq_self]

def along (θ : Angle) : Ultrafilter (ℕ × Pt) := O.𝒱.bind fun t => (O.point t).map fun z => (t, z + (θ, 0))

theorem eventually_along {p : ℕ × Pt → Prop} : (∀ᶠ q in along O θ, p q) ↔ ∀ᶠ t in O.𝒱, ∀ᶠ z in O.point t, p (t, z + (θ, 0)) := eventually_bind

theorem tendsto_level (θ) : Tendsto (fun q => (q.1 : ℝ)) (along O θ : Filter (ℕ × Pt)) atTop :=
  tendsto_natCast_atTop_atTop.comp fun _ h => (eventually_along O).2 (Eventually.mono (O.le h) fun _ h => .of_forall fun _ => h)

theorem tendsto_point (θ) : Tendsto Prod.snd (along O θ : Filter (ℕ × Pt)) generic := fun _ h =>
  (eventually_along O).2 (.of_forall fun t => ((O.over t).rotate θ).generic h)

theorem eventually_level (θ) : ∀ᶠ q : ℕ × Pt in along O θ, 0 < (q.1 : ℝ) ∧ V.abs q.2.2 = V.radius q.1 :=
  ((tendsto_level O θ).eventually_gt_atTop 0).and <| (eventually_along O).2 <| .of_forall fun t => by
    simpa using Tendsto.eventually (O.over t) (V.eventually_abs_eq 0 t)

def Grows (θ : Angle) (f : ℕ × Pt → ℝ) (c : ℝ) : Prop := Tendsto (fun q => f q / q.1) (along O θ) (𝓝 c)

namespace Grows
variable {O} {f g : ℕ × Pt → ℝ} {a b : ℝ}

theorem of_tendsto (h : Tendsto f (along O θ) (𝓝 a)) : Grows O θ (fun q => f q * q.1) a :=
  h.congr' ((eventually_level O θ).mono fun _ h => (mul_div_cancel_right₀ _ h.1.ne').symm)

theorem level (c : ℝ) : Grows O θ (fun q => c * q.1) c := of_tendsto tendsto_const_nhds
theorem add (h : Grows O θ f a) (k : Grows O θ g b) : Grows O θ (fun q => f q + g q) (a + b) := by simpa only [Grows, add_div] using Tendsto.add h k
theorem sub (h : Grows O θ f a) (k : Grows O θ g b) : Grows O θ (fun q => f q - g q) (a - b) := by simpa only [Grows, sub_div] using Tendsto.sub h k
theorem times (h : Grows O θ f a) (k : Tendsto g (along O θ) (𝓝 b)) : Grows O θ (fun q => g q * f q) (b * a) := by simpa only [Grows, mul_div] using k.mul h
theorem mul (h : Grows O θ f a) (c : ℝ) : Grows O θ (fun q => c * f q) (c * a) := h.times tendsto_const_nhds

theorem sum (I : Finset α) {f : α → ℕ × Pt → ℝ} {a : α → ℝ} (h : ∀ j, Grows O θ (f j) (a j)) : Grows O θ (fun q => ∑ j ∈ I, f j q) (∑ j ∈ I, a j) := by
  simpa only [Grows, sum_div] using tendsto_finsetSum I fun j _ => h j

theorem le (h : Grows O θ f a) (k : Grows O θ g b) (l : ∀ᶠ z in generic, ∀ t : ℕ, 0 < (t : ℝ) → V.abs z.2 = V.radius t → f (t, z) ≤ g (t, z)) : a ≤ b :=
  le_of_tendsto_of_tendsto h k <| ((eventually_level O θ).and ((tendsto_point O θ).eventually l)).mono fun _ ⟨h, k⟩ =>
    div_le_div_of_nonneg_right (k _ h.1 h.2) h.1.le

end Grows

theorem len_div_le (Y A : K.Sub ι) (o : ℝ) (t : ℕ) : |len (lat Y) (ball (o * t) ⊔ sub A) / t| ≤ |o| * Nat.card ι := by
  rw [abs_of_nonneg (div_nonneg (len_nonneg ..) t.cast_nonneg)]
  refine div_le_of_le_mul₀ t.cast_nonneg (by positivity) ((len_le_mul_card (t := |o| * t) (by positivity) (le_sup_of_le_left ?_)).trans_eq (by ring))
  grw [twist_lat, inf_le_right]; gcongr; exact le_abs_self o

theorem length_div_le (A : Pt → F.Sub ι) (Y) (o : ℝ) (θ) (t : ℕ) : |V.length A (O.point t) (lat (V.emb Y)) (ball (o * t)) θ / t| ≤ |o| * Nat.card ι :=
  le_of_tendsto' ((V.tendsto_length A _ _ _ θ).div_const _).abs fun _ => len_div_le ..

theorem tendsto_short (A : Pt → F.Sub ι) (Y) (o : ℝ) (θ) :
    Tendsto (fun t : ℕ => V.length A (O.point t) (lat (V.emb Y)) (ball (o * t)) θ / t) O.𝒱 (𝓝 (O.short A Y o θ)) :=
  tendsto_ultrafilterLimitMean_of_le (.of_forall (length_div_le O A Y o θ))

@[fun_prop] theorem bdd_short {P : Type} (A : P → Pt → F.Sub ι) (Y : P → F.Sub ι) (θ : P → Angle) : Bdd fun p => O.short (A p) (Y p) o (θ p) :=
  ⟨_, fun _ => Weight.abs_le_const _ (length_div_le O _ _ o _)⟩

theorem grows (A : Pt → F.Sub ι) (Y) (o : ℝ) (θ) : Grows O θ (fun q => len (lat (V.emb Y)) (ball (o * q.1) ⊔ sub (V.emb (A q.2)))) (O.short A Y o θ) :=
  tendsto_nhds.2 fun _ u m => (eventually_along O).2 <| ((tendsto_short O A Y o θ).eventually (u.mem_nhds m)).mono fun t h =>
    ((V.tendsto_length A (O.point t) (lat (V.emb Y)) (ball (o * t)) θ).div_const _).eventually (u.mem_nhds h)

theorem short_rotate (A : Pt → F.Sub ι) (Y o φ θ) : O.short (fun z => A (z + (φ, 0))) Y o θ = O.short A Y o (θ + φ) := by
  simp only [Origin.short, V.length_rotate]

theorem short_nonneg : 0 ≤ O.short A Y o θ := (Grows.level 0).le (grows O A Y o θ) (by simp [len_nonneg])

theorem short_mono (l : X ≤ Y) : O.short A X o θ ≤ O.short A Y o θ := (grows O A X o θ).le (grows ..) (.of_forall fun _ _ _ _ => by dsimp; gcongr)

theorem short_le_add (p : 0 ≤ o) (h : ∀ᶠ z in generic, exc (A z) (B z) ≤ c) : O.short B Y o θ ≤ O.short A Y o θ + o * c :=
  (grows O B Y o θ).le ((grows ..).add (.level _)) <| h.mono fun z h t _ _ => by
    grw [len_sup_sub_le (d := o * t) (by positivity) (by simp [twist_lat]) (V.emb (A z)), V.emb.excess_hom_eq, h]; apply le_of_eq; ring

theorem short_le (p : 0 ≤ o) (h : ∀ᶠ z in generic, exc Y (A z) ≤ c) : O.short A Y o θ ≤ o * c :=
  (short_le_add O p h).trans <| add_le_of_nonpos_left <| (grows O _ Y o θ).le (.level 0) <|
    .of_forall fun _ _ _ _ => (len_of_le (le_sup_of_le_right (lat_le_sub _))).trans_le (by simp)

theorem short_le_short_add_excess (p : 0 ≤ o) : O.short A X o θ ≤ O.short A Y o θ + o * exc X Y :=
  (grows O A X o θ).le ((grows ..).add (.level _)) <| .of_forall fun z t _ _ => by
    dsimp only
    grw [len_triangle _ (lat (V.emb Y) ⊔ ball (o * t)) _, len_sup_of_le le_sup_left, add_comm]
    gcongr
    rw [sup_comm, lat.eq_1 (V.emb Y), ← sup_inf_assoc_of_le _ (ball_le_ball (by positivity)), len_inf_of_le (lat_le_ball _)]
    grw [len_sup_sub_le (d := o * t) (by positivity) (by simp [twist_lat]) (V.emb X), V.emb.excess_hom_eq, len_of_le (le_sup_of_le_right (lat_le_sub _))]
    apply le_of_eq; ring

theorem le_short (f : 𝓕.Fn A) (p : 0 ≤ o) : o * (rk Y - rank A) ≤ O.short A Y o θ :=
  (Grows.of_tendsto (((f.tendsto.comp (tendsto_point O θ)).const_sub _).const_mul o)).le (grows ..) <| .of_forall fun z t _ _ => by
    have := len_sup_sub_le (L := lat (V.emb Y)) (L' := ball (o * t)) (d := o * t) (by positivity) (by simp [twist_lat]) (V.emb (A z)) ⊥
    simp [len_lat_ball _ (show 0 ≤ o * t by positivity)] at this ⊢; linarith

theorem short_convex (p : 0 < o) (l : o ≤ o') : o' * O.short A Y o θ ≤ o * O.short A Y o' θ :=
  ((grows O A Y o θ).mul o').le ((grows ..).mul o) <| .of_forall fun z t q _ => by
    have := p.trans_le l
    have h : excMod (o * t) (V.emb Y) (V.emb (A z)) ≤ excMod (o' * t) (V.emb Y) (V.emb (A z)) := by rw [excMod_eq_test .., excMod_eq_test ..]; gcongr
    simp only [sup_comm (ball _)]
    rw [← mul_excMod .., ← mul_excMod ..]; grw [h]; apply le_of_eq; ring

theorem short_le_short (l : o ≤ o') : O.short A Y o' θ ≤ O.short A Y o θ + (o' - o) * Nat.card ι :=
  (grows O A Y o' θ).le ((grows ..).add (.level _)) <| .of_forall fun z t _ _ => by
    dsimp only
    grw [len_triangle _ (ball (o * t) ⊔ sub (V.emb (A z))) _, len_sup_right .., len_ball_ball (by gcongr)]; apply le_of_eq; ring

theorem short_sup (p : 0 < o) : O.short A (X ⊔ Y) o θ ≤ O.short A X o θ + O.short A Y o θ := by
  have : Grows O θ (fun q => len (lat (V.emb (X ⊔ Y))) (lat (V.emb X) ⊔ lat (V.emb Y) ⊔ ball (o * q.1))) (0 * o) :=
    (((tendsto_saturate (sup_le (lat_le_ball (V.emb X)) (lat_le_ball (V.emb Y)))).comp ((tendsto_level O θ).const_mul_atTop p)).mul_const o).congr
      fun q => by simp; field_simp
  refine ((grows O A _ o θ).le (this.add ((grows O A X o θ).add (grows O A Y o θ))) (.of_forall fun z t _ _ => ?_)).trans_eq (by ring)
  dsimp only
  grw [len_triangle _ (lat (V.emb X) ⊔ lat (V.emb Y) ⊔ ball (o * t)) _, len_sup_of_le le_sup_left, len_sup_le ..]

theorem rk_sup_le_short (f : 𝓕.Fn A) (p : 0 < o) : o * (rk (X ⊔ Y) - rank A) ≤ O.short A X o θ + O.short A Y o θ := (le_short O f p.le).trans (short_sup O p)

theorem eventually_dist (f : 𝓕.Fn A) (θ) (p : 0 < c) : ∀ᶠ φ in 𝓝 θ, ∀ᶠ z in generic, dist (A (z + (θ, 0))) (A (z + (φ, 0))) ≤ c :=
  have ⟨_, d, h⟩ := 𝓕.continuous f.choose_spec c p
  (eventually_norm_sub_lt θ d).mono fun φ l => ((tendsto_add (θ, 0)).eventually h).mono fun z h => by simpa [add_assoc, dist_comm] using h _ l.le

theorem equicontinuous (f : 𝓕.Fn A) (p : 0 ≤ o) (Y) : Equicontinuous fun (t : ℕ) θ => V.length A (O.point t) (lat (V.emb Y)) (ball (o * t)) θ / t := fun θ =>
  Metric.equicontinuousAt_iff_right.2 fun η e => by
    obtain ⟨c, q, l⟩ := exists_pos_mul_lt e o
    refine (eventually_dist f θ q).mono fun φ h t => lt_of_le_of_lt ?_ l
    rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
    refine div_le_of_le_mul₀ t.cast_nonneg (by positivity) (le_of_tendsto ((V.tendsto_length A _ _ _ θ).sub (V.tendsto_length A _ _ _ φ)).abs
      (Eventually.mono ((O.over t).generic h) fun z (h : _ ≤ c) => ?_))
    grw [abs_len_sup_sub_le (d := o * t) (by positivity) (by simp [twist_lat]), V.emb.dist_eq, h]; apply le_of_eq; ring

theorem continuous_short (f : 𝓕.Fn A) (p : 0 ≤ o) (Y) : Continuous (O.short A Y o) :=
  (tendsto_pi_nhds.2 (tendsto_short O A Y o)).continuous_of_equicontinuous (equicontinuous O f p Y)

theorem continuous_diag {f : F.Sub ι → Angle → ℝ} {Y : Angle → F.Sub ι} (y : Continuous Y) (p : 0 ≤ c) (h : ∀ θ, Continuous (f (Y θ)))
    (l : ∀ a b θ, f (Y a) θ ≤ f (Y b) θ + c * exc (Y a) (Y b)) (ψ) : Continuous fun θ => f (Y θ) (θ + ψ) := continuous_iff_continuousAt.2 fun θ => by
  refine (((h θ).comp (continuous_add_const ψ)).tendsto θ).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun φ => ?_) (by simpa using (tendsto_iff_dist_tendsto_zero.1 (y.tendsto θ)).const_mul c))
  have k (a b) := (l a b (φ + ψ)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (excess_le_dist₂ ..) p))
  exact abs_sub_le_iff.2 ⟨by simpa [add_comm, dist_comm] using k θ φ, by simpa [add_comm] using k φ θ⟩

theorem tendsto_integral (f : 𝓕.Fn A) (p : 0 ≤ o) (Y) :
    Tendsto (fun t : ℕ => (∫ θ, V.length A (O.point t) (lat (V.emb Y)) (ball (o * t)) θ) / t) O.𝒱 (𝓝 (mean (O.short A Y o))) := by
  have e := equicontinuous O f p Y
  have u := UniformFun.tendsto_iff_tendstoUniformly.1 ((e.tendsto_uniformFun_iff_pi O.𝒱 _).2 (tendsto_pi_nhds.2 (tendsto_short O A Y o)))
  refine Metric.tendsto_nhds.2 fun η q => (Metric.tendstoUniformly_iff.1 u _ (half_pos q)).mono fun t h => ?_
  rw [← integral_div, ← mean_eq (e.continuous t), dist_comm]
  exact (mean.abs_sub_le_const fun θ => (h θ).le).trans_lt (half_lt_self q)

theorem jensen_levels (j : V.Jensen H) (f : 𝓕.Fn A) (M M' : K.Mod ι) (t : ℕ) (w : M ≋ ball 0 := by within) (w' : M' ≋ ball 0 := by within) :
    ∫ θ, V.exponent A (O.point 0) M M' θ ≤ H.ht A * t + ∫ θ, V.exponent A (O.point t) M M' θ := by
  simpa using j.two (s := univ) (P := ![O.point 0, O.point t]) (w := 0) (t := ![(0 : ℕ), t]) (c := ![1, -1]) (a := -t) (b := 0) f w w'
    (by simpa using ⟨O.over 0, O.over t⟩) (by simp) fun x => by
    have := V.level_le 0 t x
    simp [V.level_eq_min_level (t := 0) t.cast_nonneg] at this ⊢; grind

theorem le_mean_short (j : V.Jensen H) (f : 𝓕.Fn A) (p : 0 < o) (Y) : o * ((rank fun z => Y ⊔ A z) - rank A) ≤ H.ht A + mean (O.short A Y o) := by
  refine le_of_forall_sub_le fun η e => ge_of_tendsto ((tendsto_integral O f p.le Y).const_add _) (O.le ?_)
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop p).eventually (V.tight_length f (O.over 0) Y (div_pos e p)), eventually_gt_atTop 0] with t h q
  have k := jensen_levels O j f (ball (o * t)) (lat (V.emb Y) ⊔ ball (o * t)) t
  have e (P θ) : V.exponent A P (ball (o * t)) (lat (V.emb Y) ⊔ ball (o * t)) θ = V.length A P (lat (V.emb Y)) (ball (o * t)) θ := by
    simp only [V.exponent_of_le A P le_sup_right, Place.length]; congr! 2; exact len_sup_of_le le_sup_left
  have := integral_mono (integrable_const _) (integrable (V.continuous_length f (O.over 0).generic _ _)) h
  simp only [e] at k
  simp only [integral_const, probReal_univ, one_smul] at this
  have q : (0 : ℝ) < t := mod_cast q
  field_simp at this ⊢; linarith

def loss (I : Finset α) (T : α → Pt → F.Sub Unit) (o : ℝ) (θ : Angle) : ℝ :=
  o * (corank fun z => I.inf (T · z)) - O.short (fun z => .pi fun j : I => T j z) (Lin.Sub.map (.pull Prod.snd) ⊤) o θ

variable (I : Finset α) {T : α → Pt → F.Sub Unit}

@[fun_prop] theorem bdd_loss {P : Type} (θ : P → Angle) : Bdd fun p => loss O I T o (θ p) := by unfold loss; fun_prop

theorem continuous_loss (f : ∀ j, 𝓕.Fn (T j)) (p : 0 ≤ o) : Continuous (loss O I T o) := continuous_const.sub (continuous_short O (.pi fun _ => f _) p _)

theorem pi_sup_pi {L : Lin} [Finite α] (X Y : α → L.Sub ι) : Lin.Sub.pi X ⊔ .pi Y = .pi fun j => X j ⊔ Y j := by
  ext x; simp only [Lin.Sub.mem_sup, Lin.Sub.mem_pi]
  refine ⟨fun ⟨a, h, b, k, e⟩ j => ⟨_, h j, _, k j, e ▸ rfl⟩, fun h => ?_⟩
  choose a h b k e using h
  exact ⟨a.uncurry, h, b.uncurry, k, funext fun p => congr($(e p.1) p.2)⟩

theorem comap_diag {L : Lin} (T : α → L.Sub Unit) : (Lin.Sub.pi fun j : I => T j).comap (.pull Prod.snd) = I.inf T := by ext; simp

theorem grows_loss (f : ∀ j, 𝓕.Fn (T j)) (o : ℝ) (θ) :
    Grows O θ (fun q => o * q.1 * (1 - rk (I.inf (T · q.2))) - len (ball 0) (meet (o * q.1) I fun j => V.emb (T j q.2))) (loss O I T o θ) := by
  have h : 𝓕.Fn fun z => I.inf (T · z) := .finsetInf f
  refine Tendsto.congr (fun q => .symm ?_) ((Grows.of_tendsto (((h.tendsto.comp (tendsto_point O θ)).const_sub 1).const_mul o)).sub (grows O _ _ o θ))
  dsimp only; congr 2
  · simp; ring
  have e : lat (V.emb (Lin.Sub.map (.pull Prod.snd) (⊤ : F.Sub Unit)) : K.Sub (I × Unit)) = (ball 0).map (.pull Prod.snd) := by
    refine le_antisymm ?_ (by simpa using lat_map_le _ (⊤ : K.Sub Unit))
    obtain e | ⟨⟨j⟩⟩ := isEmpty_or_nonempty I
    · exact fun x _ => Subsingleton.elim 0 x ▸ zero_mem _
    simp only [lat, Hom.map_map, Lax.map_top]
    rintro _ ⟨⟨x, -, rfl⟩, b⟩
    exact ⟨x, by simpa using mem_ball_iff.1 b (j, ()), rfl⟩
  rw [e, len_map .., Lax.map_pi, Lax.map_pi, ← pi_ball, pi_sup_pi, comap_diag I fun j => ball (o * q.1) ⊔ sub (V.emb (T j q.2))]; rfl

theorem mean_loss (j : V.Jensen H) (f : ∀ j, 𝓕.Fn (T j)) (p : 0 < o) (φ) : (mean fun θ => loss O I T o (θ + φ)) ≤ H.ht fun z => .pi fun j : I => T j z := by
  have h : 𝓕.Fn fun z => I.inf (T · z) := .finsetInf f
  have k : 𝓕.Fn fun z => .pi fun j : I => T j z := .pi fun _ => f _
  have := le_mean_short O j k p (Lin.Sub.map (.pull Prod.snd) ⊤)
  rw [tendsto_nhds_unique ((Functions.Fn.const _).tendsto_excess₂ k) ((h.tendsto.const_sub 1).congr fun z => by
    have := (Lin.Map.ofMat (.pull Prod.snd)).rk_preimage (.pi fun j : I => T j z)
    simp [comap_diag I (T · z)] at this; linarith)] at this
  rw [mean_add (continuous_loss O I f p.le)]; unfold loss corank; simpa

end RankTwoForms.Leaf.JetValueComparison
