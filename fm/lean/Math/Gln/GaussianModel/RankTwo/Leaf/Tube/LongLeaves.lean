import Gln.GaussianModel.RankTwo.Leaf.Tube.Basic
import Gln.GaussianModel.RankTwo.Leaf.Tube.LaplacianBound
import Gln.GaussianModel.RankTwo.Leaf.Jensen.Basic

noncomputable section
namespace RankTwoForms.Leaf
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Lattices ValuedField MeasureTheory Tube

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {ι α : Type} [Finite ι] [Finite α] [Nonempty α] {𝒜 : Line τ F} {𝓕 : Functions 𝒜}
  {V : Place 𝓕 K} {H : Heights 𝓕} {A B : Pt → F.Sub ι} {o δ D d : ℝ}

structure Term.Deep (T : Term F K ι) (D : ℝ) : Prop where
  M : T.M ∈ Set.Icc (ball D) (ball (-D))
  L : T.L ∈ Set.Icc (ball D) (ball (-D))
  o : T.o ≤ D

namespace Tube

theorem eventually_mem_Icc {M : K.Mod ι} (h : M ≲ ball 0 ∧ ball 0 ≲ M) : ∀ᶠ D in atTop, M ∈ Set.Icc (ball D) (ball (-D)) := by
  filter_upwards [h.1.eventually, h.2.eventually] with D a b
  exact ⟨by simpa using b, by simpa using twist_le_iff.1 a⟩

theorem twist_le_of_mem {M L : K.Mod ι} (m : M ∈ Set.Icc (ball D) (ball (-D))) (l : L ∈ Set.Icc (ball D) (ball (-D))) : twist (2 * |D|) M ≤ L := by
  grw [m.2, ← l.1, twist_ball]; gcongr; linarith [le_abs_self D]

theorem eventually_deep (T : Term F K ι) : ∀ᶠ D in atTop, T.Deep D := by
  filter_upwards [eventually_mem_Icc T.lattice_M, eventually_mem_Icc T.lattice_L, eventually_ge_atTop T.o] with D a b c using ⟨a, b, c⟩

theorem twist_lat_le (t : ℝ) (Y : K.Sub ι) : twist t (lat Y) ≤ ball t := (twist_lat ..).trans_le inf_le_right

variable (O : Origin V) (Y : F.Sub ι)

theorem length_div_mem (f : 𝓕.Fn A) (p : 0 ≤ o) (θ) (t : ℕ) :
    V.length A (O.point t) (lat (V.emb Y)) (ball (o * t)) θ / t ∈ Set.Icc 0 (o * target A) := by
  have := (Heights.Near.target_mem (η := 0) f f (by simp)).1
  exact ⟨div_nonneg (V.length_nonneg ..) t.cast_nonneg, div_le_of_le_mul₀ t.cast_nonneg (by positivity)
    ((V.length_le_mul f (O.over t).generic (by positivity) (twist_lat_le ..) θ).trans_eq (by ring))⟩

theorem short_mem (f : 𝓕.Fn A) (p : 0 ≤ o) (θ) : O.short A Y o θ ∈ Set.Icc 0 (o * target A) :=
  isClosed_Icc.mem_of_tendsto (tendsto_ultrafilterLimitMean _ _ (.of_mem (length_div_mem O Y f p θ))) (.of_forall (length_div_mem O Y f p θ))

theorem short_le_add (f : 𝓕.Fn A) (f' : 𝓕.Fn B) (p : 0 ≤ o) (h : ∀ᶠ z in generic, dist (A z) (B z) ≤ δ) (θ) :
    O.short B Y o θ ≤ O.short A Y o θ + o * δ := by
  refine le_of_tendsto_of_tendsto (tendsto_ultrafilterLimitMean _ _ (.of_mem (length_div_mem O Y f' p θ)))
    ((tendsto_ultrafilterLimitMean _ _ (.of_mem (length_div_mem O Y f p θ))).add_const _) ?_
  filter_upwards [O.le (eventually_gt_atTop 0)] with t (n : 0 < t)
  grw [V.length_le_add (O.over t).generic (by positivity) (twist_lat_le ..) (h.mono fun _ h => (excess_le_dist₂ ..).trans h) θ]
  apply le_of_eq; field_simp

theorem abs_short_sub_le (f : 𝓕.Fn A) (f' : 𝓕.Fn B) (p : 0 ≤ o) (h : ∀ᶠ z in generic, dist (A z) (B z) ≤ δ) (θ) :
    |O.short A Y o θ - O.short B Y o θ| ≤ o * δ := by
  have := short_le_add O Y f f' p h θ
  have := short_le_add O Y f' f p (δ := δ) (by simpa only [dist_comm] using h) θ
  grind

theorem continuous_short (f : 𝓕.Fn A) (p : 0 ≤ o) : Continuous (O.short A Y o) := Metric.continuous_iff.2 fun θ η e => by
  obtain ⟨c, q, l⟩ := exists_pos_mul_lt e o
  obtain ⟨b, s⟩ := id f
  obtain ⟨δ, d, h⟩ := 𝓕.continuous s c q
  refine ⟨δ, d, fun φ n => ?_⟩
  have := abs_short_sub_le O Y (A := fun z => A (z + (φ - θ, 0))) ⟨b, by simpa using 𝓕.affine (φ - θ, 0) one_ne_zero s⟩ f p
    (h.mono fun z h => h _ (dist_eq_norm φ θ ▸ n.le)) θ
  simp only [Origin.short, V.length_rotate, add_sub_cancel] at this
  exact this.trans_lt l

variable {I : Type*} {Φ Ψ : I → (Pt → F.Sub ι) → Angle → ℝ}

variable (𝓕) in
structure Steady (Φ : I → (Pt → F.Sub ι) → Angle → ℝ) : Prop where
  continuous (i) {A} : 𝓕.Fn A → Continuous (Φ i A)
  le : ∃ C, ∀ i A B δ, 𝓕.Fn A → 𝓕.Fn B → (∀ᶠ z in generic, dist (A z) (B z) ≤ δ) → ∀ θ, |Φ i A θ - Φ i B θ| ≤ C * δ

namespace Steady

theorem add : Steady 𝓕 Φ → Steady 𝓕 Ψ → Steady 𝓕 fun i A θ => Φ i A θ + Ψ i A θ
  | ⟨c, C, h⟩, ⟨c', C', h'⟩ => ⟨fun i _ f => (c i f).add (c' i f), C + C', fun i A B δ f f' d θ => by
    grw [add_sub_add_comm, abs_add_le, h i A B δ f f' d, h' i A B δ f f' d, add_mul]⟩

theorem div : Steady 𝓕 Φ → ∀ a, Steady 𝓕 fun i A θ => Φ i A θ / a
  | ⟨c, C, h⟩, a => ⟨fun i _ f => (c i f).div_const a, C / |a|, fun i A B δ f f' d θ => by
    grw [← sub_div, abs_div, h i A B δ f f' d, mul_div_right_comm]⟩

theorem sub (h : Steady 𝓕 Φ) (h' : Steady 𝓕 Ψ) : Steady 𝓕 fun i A θ => Φ i A θ - Ψ i A θ := by
  simpa [div_neg, sub_eq_add_neg] using h.add (h'.div (-1))

protected theorem abs : Steady 𝓕 Φ → Steady 𝓕 fun i A θ => |Φ i A θ|
  | ⟨c, C, h⟩ => ⟨fun i _ f => (c i f).abs, C, fun i A B δ f f' d θ => (abs_abs_sub_abs_le_abs_sub ..).trans (h i A B δ f f' d θ)⟩

protected theorem fold : Steady 𝓕 Φ → ∀ p k, Steady 𝓕 fun i A => fold p k (Φ i A)
  | ⟨c, C, h⟩, _, _ => ⟨fun i _ f => continuous_fold (c i f), C, fun i A B δ f f' d θ => fold_sub θ ▸ abs_fold_le (h i A B δ f f' d) θ⟩

protected theorem laplace {p} {j : ℕ} {r : ℝ} (q : 0 < r + j) : Steady 𝓕 Φ → Steady 𝓕 fun i A => laplace p j r (Φ i A)
  | ⟨c, C, h⟩ => ⟨fun i _ f => continuous_laplace q (c i f), 2 * C / (r + j), fun i A B δ f f' d θ => by
    rw [← laplace_sub q (c i f) (c i f')]; exact (abs_laplace_le q (h i A B δ f f' d) θ).trans_eq (by ring)⟩

theorem exponent {P : Ultrafilter Pt} (g : (P : Filter Pt) ≤ generic) {M L : I → K.Mod ι} (p : 0 ≤ d) (l : ∀ i, twist d (M i) ≤ L i)
    (l' : ∀ i, twist d (L i) ≤ M i) : Steady 𝓕 fun i A => V.exponent A P (M i) (L i) :=
  ⟨fun i _ f => V.continuous_exponent f g _ _ ⟨⟨d, l i⟩, d, l' i⟩, d, fun i _ _ _ _ _ => V.abs_exponent_sub_le g p (l i) (l' i)⟩

theorem order (D) : Steady 𝓕 fun (T : {T : Term F K ι // T.Deep D}) A => T.1.order O A := by
  refine ⟨fun T _ f => continuous_const.sub (continuous_short O _ f T.1.nonneg), 2 * D, fun T A B δ f f' d θ => ?_⟩
  have a := (Heights.Near.target_mem f f' d).2
  have b := (Heights.Near.target_mem (η := δ) f' f (by simpa only [dist_comm] using d)).2
  have := abs_le.1 (abs_short_sub_le O T.1.Y f f' T.1.nonneg d θ)
  have p := T.1.nonneg; have q := T.2.o
  unfold Term.order; rw [abs_le]; constructor <;> nlinarith

theorem rise {P P' : Ultrafilter Pt} (g : (P : Filter Pt) ≤ generic) (g' : (P' : Filter Pt) ≤ generic) (p : 0 ≤ d) (D) :
    Steady 𝓕 fun (T : {T : Term F K ι // T.Deep D}) A => T.1.rise A V P P' d := by
  refine .sub (exponent g (by positivity) (fun T => twist_le_of_mem T.2.L T.2.M) fun T => twist_le_of_mem T.2.M T.2.L)
    (exponent (d := |D| * d + 2 * |D|) g' (by positivity) (fun T => ?_) fun T => le_sup_of_le_right ?_) <;> rw [← twist_twist]
  · have := T.1.nonneg
    exact (twist_le _ (by positivity)).trans ((twist_le_twist le_rfl (sup_le inf_le_left (twist_le _ (by positivity)))).trans (twist_le_of_mem T.2.L T.2.M))
  · exact twist_le_twist (by grw [T.2.o, ← le_abs_self]) (twist_le_of_mem T.2.M T.2.L)

theorem lattice {P : Ultrafilter Pt} (g : (P : Filter Pt) ≤ generic) (D) :
    Steady 𝓕 fun (T : {T : Term F K ι // T.Deep D}) A => V.exponent A P T.1.M (ball 0) := by
  have b (T : {T : Term F K ι // T.Deep D}) : (ball 0 : K.Mod ι) ∈ Set.Icc (ball D) (ball (-D)) := by
    constructor <;> gcongr <;> linarith [T.1.nonneg, T.2.o]
  exact exponent g (by positivity) (fun T => twist_le_of_mem T.2.M (b T)) fun T => twist_le_of_mem (b T) T.2.M

theorem _root_.RankTwoForms.Leaf.Tube.continuous_max {f : α → Angle → ℝ} (c : ∀ i, Continuous (f i)) : Continuous fun θ => ⨆ i, f i θ := by
  cases nonempty_fintype α
  simp only [← Finset.sup'_univ_eq_ciSup]; exact .finset_sup'_apply _ fun i _ => c i

theorem near (h : Steady 𝓕 Φ) {k : ℝ} (p : 0 ≤ k) : ∃ C, ∀ {α : Type} [Finite α] [Nonempty α] (T : α → I) {A δ c}, 𝓕.Fn A → H.Near A δ c →
    (∀ B, 𝓕.Fn B → ∫ θ, ⨆ i, Φ (T i) B θ ≤ k * H.ht B) → ∫ θ, ⨆ i, Φ (T i) A θ ≤ k * c + C * δ := by
  obtain ⟨c, C, h⟩ := h
  refine ⟨C, fun T A δ a f ⟨B, f', d, l⟩ u => ?_⟩
  have x := continuous_max fun i => c (T i) f
  have y := continuous_max fun i => c (T i) f'
  refine (integral_circle_mono (g := fun θ => (⨆ i, Φ (T i) B θ) + C * δ) fun θ => ciSup_le fun i => ?_).trans ?_
  · linarith [le_of_abs_le (h (T i) A B δ f f' d θ), Finite.le_ciSup (fun i => Φ (T i) B θ) i]
  · grw [integral_add (integrable_circle _ y) (integrable_const _), u B f', l]; simp

end Steady
end Tube

namespace Sheets
variable {O : Origin V} {t t' : ℚ}

theorem inside_near (S : Sheets H O) (ι : Type) [Finite ι] (D : ℝ) (l : S.critical < t) (l' : t < t') : ∃ C, ∀ {α : Type} [Finite α] [Nonempty α]
    (T : α → Term F K ι) {A δ c}, (∀ i, (T i).Deep D) → 𝓕.Fn A → H.Near A δ c →
    ∫ θ, ⨆ i, ((T i).order O A θ + (T i).rise A V (S.point t) (S.point t') (t' - t) θ / (t' - t) -
      laplace V.p 0 (t - S.critical) (V.exponent A (S.point t) (T i).M (ball 0)) θ) ≤ c + C * δ := by
  have g (t) := (S.over t).generic
  obtain ⟨C, h⟩ := (((Steady.order (ι := ι) O D).add ((Steady.rise (V := V) (d := t' - t) (g t) (g t') (by simpa using l'.le) D).div (t' - t))).sub
    ((Steady.lattice (V := V) (g t) D).laplace (p := V.p) (j := 0) (r := t - S.critical) (by simpa))).near (H := H) zero_le_one
  simp only [one_mul] at h
  exact ⟨C, fun T _ _ _ d f n => h (fun i => ⟨T i, d i⟩) f n fun _ f => S.inside T f l l'⟩

theorem outside_near (S : Sheets H O) (ι : Type) [Finite ι] (D : ℝ) (l : S.critical - 1 < t) (u : t < S.critical) (l' : t < t') :
    ∃ C, ∀ {α : Type} [Finite α] [Nonempty α] (T : α → Term F K ι) {A δ c}, (∀ i, (T i).Deep D) → 𝓕.Fn A → H.Near A δ c →
    ∫ θ, ⨆ i, (fold V.p 1 (fun θ => (T i).order O A θ + (T i).rise A V (S.point t) (S.point t') (t' - t) θ / (t' - t)) θ -
      laplace V.p 1 (t - S.critical) (V.exponent A (S.point t) (T i).M (ball 0)) θ) ≤ c + C * δ := by
  have g (t) := (S.over t).generic
  obtain ⟨C, h⟩ := ((((Steady.order (ι := ι) O D).add ((Steady.rise (V := V) (d := t' - t) (g t) (g t') (by simpa using l'.le) D).div (t' - t))).fold V.p 1).sub
    ((Steady.lattice (V := V) (g t) D).laplace (p := V.p) (j := 1) (r := t - S.critical) (by push_cast; linarith))).near (H := H) zero_le_one
  simp only [one_mul] at h
  exact ⟨C, fun T _ _ _ d f n => h (fun i => ⟨T i, d i⟩) f n fun _ f => S.outside T f l u l'⟩

variable {𝓛 : Leaf 𝒜} {V : Place 𝓛.toFunctions K} {H : Heights 𝓛.toFunctions} {O : Origin V} (S : Sheets H O) {X : Marked 𝓛} {n : G → ℝ} {η : ℝ}

theorem _root_.RankTwoForms.Leaf.Marked.Sharp.near (h : X.Sharp H n) (C : ℝ) (e : 0 < η) : ∃ δ > 0, C * δ ≤ η ∧ ∀ᶠ g in long, H.Near (X.fn g) δ (X.r g * n g + δ) :=
  have ⟨δ, p, l⟩ := exists_pos_mul_lt e C; ⟨δ, p, l.le, h δ p⟩

theorem inside_long (h : X.Sharp H n) (D : ℝ) (l : S.critical < t) (l' : t < t') (e : 0 < η) : ∀ᶠ g in long, ∀ {α : Type} [Finite α] [Nonempty α]
    (T : α → Term F K Unit), (∀ i, (T i).Deep D) →
    ∫ θ, ⨆ i, ((T i).order O (X.fn g) θ + (T i).rise (X.fn g) V (S.point t) (S.point t') (t' - t) θ / (t' - t) -
      laplace V.p 0 (t - S.critical) (V.exponent (X.fn g) (S.point t) (T i).M (ball 0)) θ) ≤ X.r g * n g + η := by
  obtain ⟨C, c⟩ := S.inside_near Unit D l l'
  obtain ⟨δ, -, d, h⟩ := h.near (1 + C) e
  exact h.mono fun g h _ _ _ T b => (c T b (X.fn_fn g) h).trans (by linarith)

theorem outside_long (h : X.Sharp H n) (D : ℝ) (l : S.critical - 1 < t) (u : t < S.critical) (l' : t < t') (e : 0 < η) :
    ∀ᶠ g in long, ∀ {α : Type} [Finite α] [Nonempty α] (T : α → Term F K Unit), (∀ i, (T i).Deep D) →
    ∫ θ, ⨆ i, (fold V.p 1 (fun θ => (T i).order O (X.fn g) θ + (T i).rise (X.fn g) V (S.point t) (S.point t') (t' - t) θ / (t' - t)) θ -
      laplace V.p 1 (t - S.critical) (V.exponent (X.fn g) (S.point t) (T i).M (ball 0)) θ) ≤ X.r g * n g + η := by
  obtain ⟨C, c⟩ := S.outside_near Unit D l u l'
  obtain ⟨δ, -, d, h⟩ := h.near (1 + C) e
  exact h.mono fun g h _ _ _ T b => (c T b (X.fn_fn g) h).trans (by linarith)

theorem lipschitz_long (h : X.Sharp H n) {M M' : K.Mod Unit} (m : M ≲ ball 0 ∧ ball 0 ≲ M) (m' : M' ≲ ball 0 ∧ ball 0 ≲ M') (l : S.critical - 1 < t)
    (l' : t ≤ t') (e : 0 < η) : ∀ᶠ g in long,
    ∫ θ, |V.exponent (X.fn g) (S.point t') M M' θ - V.exponent (X.fn g) (S.point t) M M' θ| ≤ 2 * (X.r g * n g) * (t' - t) + η := by
  obtain ⟨D, a, b⟩ := ((eventually_mem_Icc m).and (eventually_mem_Icc m')).exists
  have s (t) := Steady.exponent (I := Unit) (V := V) (S.over t).generic (by positivity) (fun _ => twist_le_of_mem a b) fun _ => twist_le_of_mem b a
  obtain ⟨C, c⟩ := ((s t').sub (s t)).abs.near (H := H) (k := 2 * (t' - t)) (by simpa)
  obtain ⟨δ, -, d, h⟩ := h.near (2 * (t' - t) + C) e
  filter_upwards [h] with g h
  have := c (id : Unit → Unit) (X.fn_fn g) h
  simp only [ciSup_const] at this
  linarith [this fun B f => by linarith [S.lipschitz f m m' l l']]

end Sheets
end RankTwoForms.Leaf
