import Gln.GaussianModel.RankTwo.Leaf.GreenFunction.Sheets

noncomputable section
namespace RankTwoForms.Leaf.Green
open GaussianFoundations Filter Topology Finset MeasureTheory ValuedField Lin.Sub

variable {τ : Maass.Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {H : Heights 𝓛.toFunctions} (l : Links 𝓛 H) {η : ℝ}

theorem exists_pair (p : 0 < η) : ∃ E : Generators H (Fin 2) 1, ∀ {K : Lin} [Tensor K] [ValuedField K] (V : Place 𝓛.toFunctions K), ∀ a ∈ Set.Icc (0 : ℝ) 1,
    (1 + a / 2 - η) * target E.A < blend a (ord (l.origin V) E.A (E.Y 0) 2) (ord (l.origin V) E.A (E.Y 1) 2) := by
  obtain ⟨δ, q, d⟩ := exists_between (show 0 < min (η / 4) 1 by positivity)
  rw [lt_min_iff] at d
  have cos (θ) : mode 1 1 θ ∈ Set.Icc (-1) 1 := by simpa [abs_le] using abs_mode_le 1 1 θ
  let ψ : Fin 2 → C(𝕋, ℝ) := ![(1 - δ) • (1 + mode 1 1), (1 - δ) • (1 - mode 1 1)]
  have m (i θ) : 0 ≤ ψ i θ ∧ ψ i θ ≤ 2 := by have ⟨_, _⟩ := cos θ; fin_cases i <;> simp [ψ] <;> constructor <;> nlinarith
  have one : avg 1 = 1 := by simp [avg_apply]
  have := l.units ψ one_pos q (fun i θ => (m i θ).1) fun i => by rw [← avg_apply]; fin_cases i <;> simpa [ψ, one]
  rw [Nat.cast_one] at this
  refine this.imp fun E h K _ _ V a ⟨a0, a1⟩ => ?_
  let O := l.origin V
  have c (i) := continuous_ord (Y := E.Y i) O E.fn (ψ i).continuous fun θ => (m i θ).1
  have c' (i) := continuous_ord (Y := E.Y i) O E.fn continuous_const fun _ => zero_le_two
  let s (i) : C(𝕋, ℝ) := ⟨fun θ => ψ i θ * target E.A - ord O E.A (E.Y i) (ψ i θ) θ, .sub (by fun_prop) (c i)⟩
  have b (i) : avg (s i) ≤ δ * target E.A := by simpa [avg_apply, s, ord] using h V i
  have z (i θ) : 0 ≤ s i θ ∧ ψ i θ * target E.A - s i θ ≤ ord O E.A (E.Y i) 2 θ := by
    have : ord O E.A (E.Y i) 0 θ = 0 := by simp [ord, Origin.short, V.length_of_le]
    simpa [s, this] using And.intro (ord_le (Y := E.Y i) O E.fn le_rfl (m i θ).1 (m i θ).1 (add_zero _).ge θ)
      (ord_le (Y := E.Y i) O E.fn zero_le_two (m i θ).1 le_rfl (by simp [m]) θ)
  refine lt_of_lt_of_le (b := avg (((1 - δ) * target E.A) • (1 + a • (mode 1 1 * mode 1 1)) - s 0 - s 1)) ?_
    (integral_mono integrable (integrable (.add (.mul (by fun_prop) (c' 0)) (.mul (by fun_prop) (c' 1)))) fun θ => ?_)
  · simp [one, avg_mode_mul_mode]; nlinarith [b 0, b 1, E.pos, mul_pos q E.pos]
  have e : mode 1 a θ = a * mode 1 1 θ := by simp [mode_apply]
  have ⟨u, v⟩ : 0 ≤ 1 + a * mode 1 1 θ ∧ 0 ≤ 1 - a * mode 1 1 θ := by have ⟨_, _⟩ := cos θ; constructor <;> nlinarith
  dsimp only
  grw [e, ← (z 0 θ).2, ← (z 1 θ).2]
  simp [ψ]; nlinarith [mul_nonneg v (z 0 θ).1, mul_nonneg u (z 1 θ).1]

theorem blend_smul (a) (c : ℝ) (f g : C(𝕋, ℝ)) : blend a ⇑(c • f) ⇑(c • g) = c * blend a f g := by
  rw [blend, blend, ← integral_const_mul]; congr 1; ext; simp; ring

theorem blend_le {f g : C(𝕋, ℝ)} (h : ∀ θ, f θ ≤ η) (k : ∀ θ, g θ ≤ η) : blend 0 f g ≤ η :=
  (integral_mono (g := fun _ => η) integrable integrable fun θ => by simp; linarith [h θ, k θ]).trans (by simp)

theorem exponent_cut {ι : Type} [Finite ι] {A : Pt → F.Sub ι} (V : Place 𝓛.toFunctions K) (h : 𝓛.Fn A) {P : Ultrafilter Pt} (g : (P : Filter Pt) ≤ generic) (Y s θ) :
    V.exponent A P (lat Y ⊔ ball s) (ball 0) θ = s * target A - V.length A P (lat Y) (ball s) θ := by
  have := V.exponent_twist h g s (ball 0) (ball 0) θ
  simp at this; rw [length_eq (lat _) (ball _), this]; ring

variable [Complete F] [Maass.IsRich F]

include l in
theorem nonempty_units {V : Place 𝓛.toFunctions K} (J : V.Jensen H) : ∃ T, Nonempty (Units (degrees J) 1 T) := exists_units fun η p => by
  obtain ⟨E, h⟩ := exists_pair l p
  let O := l.origin V
  have r := E.pos
  obtain ⟨x, o⟩ := Orbit.exists_over V 0 0
  let Y (i) (T : ℕ) := lat (V.emb (E.Y i)) ⊔ ball (2 * T)
  have w (i T) : Y i T ≋ ball 0 := by simp only [Y]; within
  choose f e lim using fun i => exists_ord (Y := E.Y i) O E.fn zero_le_two (.refl _) 0
  simp only [inf_comm (ball 0), sub_zero, twist_ball, add_zero, ← lat.eq_1] at lim
  have large (a : ℝ) (m) := ((Continuous.tendsto (f := fun x : C(𝕋, ℝ) × C(𝕋, ℝ) => blend a x.1 x.2) (by unfold blend; fun_prop) _).comp
    ((lim 0).prodMk_nhds (lim 1))).eventually_const_lt (e 0 ▸ e 1 ▸ h V a m)
  have big (c : ℝ) (p : 0 < c) := (tendsto_natCast_atTop_atTop.const_mul_atTop p).mono_left O.le
  obtain ⟨T, one, small, a, b⟩ := (((big η p).eventually_ge_atTop 1).and <| ((big 2 two_pos).eventually
    (eventually_all.2 fun i => V.tight_length E.fn o.point (E.Y i) (half_pos (mul_pos p r)))).and <| (large 0 (by simp)).and (large 1 (by simp))).exists
  obtain ⟨y, φ, o', v⟩ := exists_orbit (O.over T)
  obtain ⟨S, z, m⟩ := exists_lattices J E.fn (E.ht_le.trans_eq (one_mul _))
  have := S.exists_smul (inv_pos.2 r).le
  rw [inv_mul_cancel₀ r.ne'] at this
  obtain ⟨M, s⟩ := this
  have q : (0 : ℝ) < T := by nlinarith
  have k (i) : rot φ (latticeExponentFunction V E.A (Y i T) y) = expC V E.A (O.point T) (Y i T) := by
    ext θ; rw [rot_apply, latticeExponentFunction_apply E.fn (w i T), expC_apply E.fn (O.over T).generic _ (w i T), V.exponent_eq_value, v _ (V.regular_expAt E.fn _ _ (w i T))]
  simp only [Function.comp, blend_smul, lt_inv_mul_iff₀ q, Complex.ofReal_zero, Complex.ofReal_one] at a b
  refine ⟨M, _, _, T, x, y, φ, by simpa using s 0 z, s _ (m _ (w 0 T)), s _ (m _ (w 1 T)), fun x θ => ?_, o, o', by simpa using one, ?_⟩
  · constructor <;> refine mul_nonneg (inv_pos.2 r).le (show 0 ≤ expC V _ _ _ θ from ?_) <;>
      rw [expC_apply E.fn x.generic _ (w _ T), V.exponent_of_le _ _ (sup_le (lat_le_ball _) (ball_le_ball (by positivity)))] <;>
      exact V.length_nonneg _ _ _ _ _ (w _ T).2
  simp only [Pi.smul_apply, map_smul, k, blend_smul, le_inv_mul_iff₀ r, inv_mul_le_iff₀ r, Rat.cast_natCast]
  refine ⟨?_, by linarith, by linarith⟩
  apply blend_le <;> intro θ <;> grw [latticeExponentFunction, expC_apply E.fn x.generic _ (w _ T), exponent_cut V E.fn x.generic, ← small, E.generates, ← target] <;> linarith

theorem eventually_critical {I : Type} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {V : ∀ i, Place 𝓛.toFunctions (K i)} {f : Filter I}
    (L : Liouville V f) (S : ∀ i, Sheets H (l.origin (V i))) (p : 0 < η) : ∀ᶠ i in f, -η ≤ (S i).critical := by
  obtain ⟨E, h⟩ := exists_pair l (η := 1 / 4) (by simp)
  obtain ⟨s, p, q⟩ := exists_rat_btwn p
  have r := E.pos
  filter_upwards [eventually_all.2 fun j => L (.fst + .snd) ((Functions.Fn.const (E.Y j)).prod E.fn) (target E.A / 8) (by positivity) s p] with i a
  by_contra! c
  let O := l.origin (V i)
  have o := (S i).over 0
  have small (j θ) : (V i).exponent E.A ((S i).point 0) (lat ((V i).emb (E.Y j)) ⊔ ball s) (ball 0) θ / s ≤ target E.A / 8 := by
    have := le_of_tendsto_of_tendsto ((((((Functions.Fn.const (E.Y j)).tendsto_excess₂ E.fn).sub_const (target E.A / 8)).const_mul (s : ℝ)).comp
      (tendsto_add (θ, 0))).mono_left o.generic) ((V i).tendsto_length E.A _ (lat ((V i).emb (E.Y j))) (ball s) θ) <|
      (eventually_map.1 ((a j).filter_mono (o.rotate θ).le)).mono fun z a => by
        rw [Lax.map_prod, ← Lin.Sub.sup_eq_map] at a
        dsimp only [Function.comp]; rw [sup_comm (ball _), ← mul_excMod _ _ p, excMod_eq_test _ _ p, exc]; gcongr _ * ?_; simp; linarith
    grw [div_le_iff₀ p, exponent_cut _ E.fn o.generic, ← this, E.generates, ← target]; linarith
  let g (j θ) := ord O E.A (E.Y j) 2 θ - (V i).exponent E.A ((S i).point 0) (lat ((V i).emb (E.Y j)) ⊔ ball s) (ball 0) θ / s * 2
  have le : ∫ θ, ⨆ j, g j θ ≤ H.ht E.A := by
    convert (S i).inside (t := -(s / 2)) (t' := 0) (fun j => ⟨ball 0, ball 0, E.Y j, 2, zero_le_two, Comm.refl _, Comm.refl _⟩) E.fn (by simp; linarith)
      (by simpa using p) using 5
    simp [g, O, ord, Term.order, Term.rise, Term.inner, laplace, Leaf.fold, lat, inf_comm, mul_div_cancel₀]; ring
  have c (j) := continuous_ord (Y := E.Y j) O E.fn continuous_const fun _ => zero_le_two
  have int : Integrable fun θ => ⨆ j, g j θ := integrable <| by
    simp only [← sup'_univ_eq_ciSup]
    exact .finset_sup'_apply _ fun j _ => (c j).sub ((((V i).continuous_exponent E.fn o.generic (lat _ ⊔ ball s) (ball 0)).div_const _).mul_const _)
  have := (h (V i) 1 (by simp)).trans_le <| integral_mono (g := fun θ => (⨆ j, g j θ) + target E.A / 4)
    (integrable (.add (.mul (by fun_prop) (c 0)) (.mul (by fun_prop) (c 1)))) (int.add (integrable_const _)) fun θ => by
      have b (j) : ord O E.A (E.Y j) 2 θ ≤ (⨆ j, g j θ) + target E.A / 4 := by grw [← le_ciSup (Finite.bddAbove_range _) j]; linarith [small j θ]
      have := abs_le.1 (abs_mode_le 1 1 θ)
      simp at this ⊢; nlinarith [b 0, b 1]
  simp [integral_add int] at this; linarith [E.ht_le]

instance : GreenClaims where
  sheets l _ J := have ⟨_, ⟨E⟩⟩ := nonempty_units l J; nonempty_sheets E _
  critical l _ _ _ _ _ _ J L := ⟨fun i => (nonempty_sheets (nonempty_units l (J i)).choose_spec.some _).some, fun _ => eventually_critical l L _⟩

end RankTwoForms.Leaf.Green
