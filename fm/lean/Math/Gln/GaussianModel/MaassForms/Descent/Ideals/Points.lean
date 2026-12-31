import Gln.GaussianModel.MaassForms.Curve.Places
import Gln.GaussianModel.MaassForms.Curve.Measure
import Gln.GaussianModel.Foundations.Places.Values

namespace Maass.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Places MeasureTheory Filter Topology Set

variable {Ω : Lin} [World Ω] [Sheaves Ω] [Places Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var}
  {ι κ : Type} [Finite ι] [Finite κ] {p : Ω.Place} {x y : P} {X Y : Ω.Sub ι} {K : Set G}

structure HasValues (v : C.Var) (p : Ω.Place) (y : P) : Prop where
  eq {ι : Type} [Finite ι] (X : Ω.Sub ι) : val p X = val p (v.val y X)

def placesAt (v : C.Var) (x : P) (K : Set G) : Set Ω.Place := {p | ∃ g ∈ K, HasValues v p (g • x)}

theorem dist_val_neutral (p : Ω.Place) (n : Neutral X) (n' : Neutral Y) : dist (val p X) (val p Y) = dist X Y := by
  simp only [dist_eq_excess_add_excess, exc, ← val_sup p n n', ← val_sup p n' n, Spec.rk_eq]

theorem continuous_dist_val_uncurry (X : Ω.Sub ι) : Continuous fun q : Ω.Sub ι × Ω.Place => dist (val q.2 X) (val q.2 q.1) :=
  continuous_prod_of_continuous_lipschitzWith _ 1 (continuous_dist_val X) fun p =>
    .mk_one fun Y Z => (dist_dist_dist_le_right ..).trans ((val p).dist_le Y Z)

variable [IsRich Ω]

theorem eq_of_val_eq {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {C : Curve Ω G P} {v : C.Var}
    (h : ∀ X : Ω.Sub Unit, v.val x X = v.val y X) : x = y := by
  let := pointTopology G P; have := PointTopology.t2Space G P
  by_contra n
  obtain ⟨ψ, one, s, -⟩ := exists_profile_nhds (((PointTopology.continuous_orbit G x).tendsto' 1 x (by simp)).eventually_ne n)
  obtain ⟨T, m, w, -⟩ := v.exists_frame (ψ.about x ⊔ ψ.about y).mass countable_empty
  have e := h (T.K (ψ.about v.pt))
  rw [v.val_K _ m, v.val_K _ m] at e
  have r := T.rk_K (ψ.about x ⊔ ψ.about y)
  rw [T.K_sup, ← e, inf_idem, T.rk_K, w, ← Divisor.mass_sub le_sup_left] at r
  have z : ψ.about x ⊔ ψ.about y - ψ.about x = 0 := by simpa [T.unit_pos.ne'] using r
  have := (ψ.le_about 1 y).trans (Divisor.le_def.1 (le_sup_right.trans (tsub_eq_zero_iff_le.1 z)) _)
  rw [one.self_of_nhds, one_smul] at this
  obtain ⟨u, a, b⟩ := Divisor.about_pos.1 (one_pos.trans_le this)
  exact s a.ne' b

variable (W : v.IsFunctionFieldOf)
include W

namespace HasValues
variable (h : HasValues v p y) (r : v.Rational y)
include h r

theorem dist_eq (X) (n : Neutral Y) : dist (val p X) (val p Y) = dist (v.val y X) Y := by
  rw [h.eq, dist_val_neutral p (W.neutral_iff.2 (v.const_val r (W.field X))) n]

theorem rk_map (f : Mat ι κ) (X) : rk ((val p X).map f) = rk ((v.val y X).map f) := by
  rw [h.eq, ← val_map p f (W.neutral_iff.2 (v.const_val r (W.field X))), Spec.rk_eq]

theorem unique (h' : HasValues v p x) (r' : v.Rational x) : y = x := eq_of_val_eq (v := v) fun X =>
  dist_eq_zero.1 (by rw [← h.dist_eq W r X (W.neutral_iff.2 (v.const_val r' (W.field X))), ← h'.eq, dist_self])
end HasValues

theorem HasValues.mem_iff {g : G} (h : HasValues v p (g • x)) (r : v.Rational x) : p ∈ placesAt v x K ↔ g • x ∈ (· • x) '' K :=
  exists_congr fun k => and_congr_right fun _ => ⟨fun a => a.unique W (r.smul k) h (r.smul g), fun e => by simp only at e; rwa [e]⟩

theorem isClosed_placesAt (c : IsCompact K) : IsClosed (placesAt v x K) := by
  refine isOpen_compl_iff.1 (isOpen_iff_eventually.2 fun p n => ?_)
  simp only [placesAt, mem_compl_iff, mem_ofPred, not_exists, not_and] at n ⊢
  refine c.eventually_forall_of_forall_eventually fun g m => ?_
  obtain ⟨ι, _, X, e⟩ : ∃ (ι : Type) (_ : Finite ι) (X : Ω.Sub ι), val p X ≠ val p (v.val (g • x) X) := by
    by_contra! h; exact n g m ⟨h _ _⟩
  have := (continuous_dist_val_uncurry X).comp (((v.continuous_val (W.field X) x).comp continuous_snd).prodMk continuous_fst)
  exact ((this.tendsto (p, g)).eventually_ne (dist_ne_zero.2 e)).mono fun q a h => a (dist_eq_zero.2 (h.eq X))

omit [IsRich Ω] in
theorem ae_hasValues (r : v.Rational x) (ψ : Profile G) : ∀ᵐ p, order (W.div (ψ.about x)) p = 0 ∨ ∃ g, 0 < ψ g ∧ HasValues v p (g • x) := by
  filter_upwards [W.ae_point (r.div ψ) countable_empty (by simp)] with p h
  refine (order_nonneg ..).eq_or_lt'.imp_right fun a => ?_
  obtain ⟨y, a, -, b⟩ := h a
  obtain ⟨g, k, rfl⟩ := Divisor.about_pos.1 a
  exact ⟨g, k, ⟨b⟩⟩

theorem ae_proportional {A B : Divisor G P} (a : v.Div A) (b : v.Div B) :
    ∀ᵐ p, ∀ y, v.Rational y → HasValues v p y → ∃ c ≥ 0, order (W.div A) p = c * A y ∧ order (W.div B) p = c * B y := by
  filter_upwards [W.ae_point (a.add b) (s := {A, B}) (by simp) (by simp [a, b]), order_add (W.div_nonneg A) (W.div_nonneg B)] with p h e y r k
  rcases (order_nonneg (W.div (A + B)) p).eq_or_lt' with z | z
  · rw [map_add, e, add_eq_zero_iff_of_nonneg (order_nonneg ..) (order_nonneg ..)] at z
    exact ⟨0, by simpa using z⟩
  obtain ⟨x, q, s, t⟩ := h z
  obtain rfl := k.unique W r ⟨t⟩ (a.add b x q.ne')
  refine ⟨_, (div_pos z q).le, ?_, ?_⟩ <;> rw [div_mul_eq_mul_div, eq_div_iff q.ne', s _ (by simp)]

theorem ae_order_mul (r : v.Rational x) {ψ φ : Profile G} {u : P → ℝ} {U : Ω.Place → ℝ} (e : ∀ g, φ g = ψ g * u (g • x))
    (h : ∀ p (g : G), HasValues v p (g • x) → U p = u (g • x)) : ∀ᵐ p, order (W.div (φ.about x)) p = order (W.div (ψ.about x)) p * U p := by
  have m (y) : φ.about x y = ψ.about x y * u y := by
    simp only [Divisor.about_apply, finsum_mul]
    exact finsum_congr fun g => by by_cases k : g • x = y <;> simp [e, k]
  filter_upwards [ae_hasValues W r ψ, ae_hasValues W r φ, ae_proportional W (r.div ψ) (r.div φ)] with p a b c
  by_cases k : ∃ g : G, HasValues v p (g • x)
  · obtain ⟨g, k⟩ := k
    obtain ⟨c, -, a, b⟩ := c _ (r.smul g) k
    rw [a, b, m, h p g k, mul_assoc]
  · rw [a.resolve_right (by grind), b.resolve_right (by grind), zero_mul]

theorem setIntegral_placesAt (r : v.Rational x) (ψ : Profile G) (c : IsCompact K) :
    ∫ p in placesAt v x K, order (W.div (ψ.about x)) p = ∫ g in (· • x) ⁻¹' ((· • x) '' K), ψ g := by
  let := pointTopology G P; have := PointTopology.metrizableSpace G P
  have o := PointTopology.continuous_orbit G x
  have k := (c.image o).isClosed
  have : ∀ p, ∃ y, ∀ g : G, HasValues v p (g • x) → y = g • x := fun p => by
    by_cases k : ∃ g : G, HasValues v p (g • x)
    exacts [k.elim fun g k => ⟨_, fun g' k' => k.unique W (r.smul g) k' (r.smul g')⟩, ⟨x, by grind⟩]
  choose π hπ using this
  let φ (n) : Profile G := .ofFun (fun g => ψ g * k.apprSeq n (g • x)) (fun g => mul_nonneg (ψ.nonneg g) (by simp)) (by fun_prop) ψ.hasCompactSupport.mul_right
  have e (n) := ae_order_mul W r (ψ := ψ) (φ := φ n) (u := fun y => k.apprSeq n y) (U := fun p => k.apprSeq n (π p)) (fun _ => rfl)
    fun p g h => by rw [hπ p g h]
  have le {a : ℝ} (h : 0 ≤ a) (n y) : ‖a * k.apprSeq n y‖ ≤ a := by
    rw [Real.norm_of_nonneg (by positivity)]; exact mul_le_of_le_one_right h (HasOuterApproxClosed.apprSeq_apply_le_one k n y)
  have lim (a : ℝ) (y) := (NNReal.tendsto_coe.2 (tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq k) y)).const_mul a
  rw [← integral_indicator (isClosed_placesAt W c).measurableSet, ← integral_indicator (k.preimage o).measurableSet]
  refine tendsto_nhds_unique (f := fun n => ∫ p, order (W.div ((φ n).about x)) p) (l := atTop) ?_ ?_
  · refine tendsto_integral_of_dominated_convergence _ (fun _ => (integrable_order _).1) (integrable_order (W.div (ψ.about x)))
      (fun n => (e n).mono fun p e => e ▸ le (order_nonneg ..) ..) ?_
    filter_upwards [ae_all_iff.2 e, ae_hasValues W r ψ] with p e h
    obtain z | ⟨g, -, h⟩ := h
    · classical simp [e, z, indicator_apply]
    simp only [e, hπ p g h]
    convert lim _ _ using 2
    classical simp only [indicator_apply, h.mem_iff W r]
    split_ifs <;> simp
  · simp only [integral_order (W.div_nonneg _), W.divisorDegree_div (r.div _), Divisor.mass_about, Divisor.mass_eq_integral]
    refine tendsto_integral_of_dominated_convergence _ (fun n => (φ n).integrable.1) ψ.integrable
      (fun n => .of_forall fun g => le (ψ.nonneg g) ..) (.of_forall fun g => ?_)
    convert! lim (ψ g) (g • x) using 2
    classical simp only [indicator_apply, mem_preimage]
    split_ifs <;> simp

end Maass.Descent
