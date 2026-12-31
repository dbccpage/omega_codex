import Gln.GaussianModel.RankTwo.Multipliers.Balls.Divisor.Main
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Local.LocalProportions
import Gln.GaussianModel.RankTwo.Multipliers.Balls.PointsWithModule.KernelPerturbation

namespace RankTwoForms.Origin
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf SubsystemClass

variable {K K' L M : Ground} (O : Origin K) (z : Centre K L) (B : Ball) (u : ℕ → ℕ) {X Y : ℕ → SubsystemClass (Fun L.k)} {P Q : ℕ → Sys (Fun K.k)}
  {C C' N N' A A' : ℕ → (Fun L.k).Sub Unit} {σ θ : ℝ}

abbrev _root_.RankTwoForms.Ground.OverSub (L : Ground) (X : ℕ → SubsystemClass (Fun L.k)) : Prop := ∀ᶠ n in hyperfilter ℕ, (X n).Over L.S.V.const L.S.V.field

theorem _root_.RankTwoForms.Balls.exists_tendsto {f : ℕ → ℝ} (h : ∀ᶠ n in hyperfilter ℕ, f n ∈ Set.Icc 0 1) : ∃ σ, Tendsto f (hyperfilter ℕ) (𝓝 σ) :=
  (isCompact_Icc.ultrafilter_le_nhds' ((hyperfilter ℕ).map f) h).imp fun _ h => h.2

theorem tendsto_error (x : L.OverSub X) : Tendsto (fun n => (O.spot z B (u n)).share (X n)) (hyperfilter ℕ) (𝓝 (O.error z B u X)) :=
  tendsto_nhds_limUnder (Balls.exists_tendsto (x.mono fun _ x => ⟨Spot.share_nonneg .., Spot.share_le_one _ x⟩))

theorem error_congr (h : ∀ᶠ n in hyperfilter ℕ, X n = Y n) : O.error z B u X = O.error z B u Y := congrArg lim (map_congr (h.mono fun _ h => congrArg _ h))

theorem error_nonneg (x : L.OverSub X) : 0 ≤ O.error z B u X := ge_of_tendsto' (O.tendsto_error z B u x) fun _ => Spot.share_nonneg ..

theorem error_le (x : L.OverSub X) (h : Tendsto (fun n => (X n).share) (hyperfilter ℕ) (𝓝 σ)) : O.error z B u X ≤ σ :=
  le_of_tendsto_of_tendsto (O.tendsto_error z B u x) h (x.mono fun _ => Spot.share_le _)

theorem error_le_one (x : L.OverSub X) : O.error z B u X ≤ 1 := le_of_tendsto (O.tendsto_error z B u x) (x.mono fun _ => Spot.share_le_one _)

theorem error_mono (x : L.OverSub X) (y : L.OverSub Y) (l : ∀ᶠ n in hyperfilter ℕ, X n ≤ Y n) : O.error z B u X ≤ O.error z B u Y :=
  le_of_tendsto_of_tendsto (O.tendsto_error z B u x) (O.tendsto_error z B u y) (by filter_upwards [x, y, l] with n using Spot.share_mono _)

theorem error_submodular (x : L.OverSub fun n => subsystemClassMk (C n) (N n) (A n)) (y : L.OverSub fun n => subsystemClassMk (C' n) (N n) (A n)) :
    O.error z B u (fun n => subsystemClassMk (C n ⊔ C' n) (N n) (A n)) + O.error z B u (fun n => subsystemClassMk (C n ⊓ C' n) (N n) (A n)) ≤
      O.error z B u (fun n => subsystemClassMk (C n) (N n) (A n)) + O.error z B u fun n => subsystemClassMk (C' n) (N n) (A n) :=
  have t {X} := O.tendsto_error z B u (X := X)
  le_of_tendsto_of_tendsto ((t (y.mp (x.mono fun _ => .sup))).add (t (y.mp (x.mono fun _ => .inf)))) ((t x).add (t y)) (y.mp (x.mono fun _ => Spot.share_submodular _))

theorem error_sup_le (x : L.OverSub fun n => subsystemClassMk (C n) (N n) (A n)) (y : L.OverSub fun n => subsystemClassMk (C' n) (N n) (A n)) :
    O.error z B u (fun n => subsystemClassMk (C n ⊔ C' n) (N n) (A n)) ≤
      O.error z B u (fun n => subsystemClassMk (C n) (N n) (A n)) + O.error z B u fun n => subsystemClassMk (C' n) (N n) (A n) :=
  le_of_add_le_of_nonneg_left (O.error_submodular z B u x y) (O.error_nonneg z B u (y.mp (x.mono fun _ => .inf)))

theorem error_mul_full {P : ℕ → Sys (Fun L.k)} (x : L.OverSub X) (p : L.S.V.family.Over P) : O.error z B u (fun n => X n * full (P n)) = O.error z B u X :=
  congrArg lim (map_congr (Eventually.mp p (x.mono fun _ => Spot.share_mul_full _)))

theorem error_add_le (x : L.OverSub X) (y : L.OverSub Y) : O.error z B u (X + Y) ≤ O.error z B u X + O.error z B u Y :=
  have t {X} := O.tendsto_error z B u (X := X)
  le_of_tendsto_of_tendsto (t (y.mp (x.mono fun _ => .add))) ((t x).add (t y))
    (y.mp (x.mono fun _ x y => le_of_add_le_of_nonneg_left (Spot.share_add_le _ x y) (Spot.share_nonneg ..)))

theorem abs_error_sub_le (x : L.OverSub fun n => subsystemClassMk (C n) (N n) (A n)) (y : L.OverSub fun n => subsystemClassMk (C n) (N n) (A' n))
    (d : ∀ᶠ n in hyperfilter ℕ, dist (N n ⊓ A n) (N n ⊓ A' n) ≤ θ * exc (N n) (A n)) :
    |O.error z B u (fun n => subsystemClassMk (C n) (N n) (A n)) - O.error z B u fun n => subsystemClassMk (C n) (N n) (A' n)| ≤ θ :=
  le_of_tendsto ((O.tendsto_error z B u x).sub (O.tendsto_error z B u y)).abs
    (by filter_upwards [x, y, d] with n x y d using Close.spot ⟨_, _, _, _, rfl, rfl, d⟩ x y _)

theorem error_between (x : L.OverSub fun n => subsystemClassMk (C n) (N' n) (A n)) (y : L.OverSub fun n => subsystemClassMk (N' n) (N n) (A n))
    (h : O.error z B u (fun n => subsystemClassMk (N' n) (N n) (A n)) = 1) :
    O.error z B u (fun n => subsystemClassMk (C n) (N' n) (A n)) = O.error z B u fun n => subsystemClassMk (C n) (N n) (A n) := by
  have t {X} := O.tendsto_error z B u (X := X)
  have w := y.mp (x.mono fun _ x y => y.of_le (over_subsystemClassMk.1 x).1 ((over_subsystemClassMk.1 x).2.1.trans (over_subsystemClassMk.1 y).2.1))
  refine eq_of_abs_sub_nonpos ((le_of_tendsto_of_tendsto ((t x).sub (t w)).abs ((t y).const_sub 1) ?_).trans (by simp [h]))
  filter_upwards [x, y] with n x y
  generalize O.spot z B (u n) = ψ
  obtain ⟨-, l, -, -, p⟩ := over_subsystemClassMk.1 y
  obtain ⟨a, b⟩ := ψ.share_between x y
  have c := (le_div_iff₀ p).1 ((ψ.share_le y).trans_eq (share_subsys ..))
  have d := sub_nonneg.2 (excess_mono₃ l (le_refl (A n)))
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩ <;> refine le_of_mul_le_mul_left ?_ p <;> linarith [mul_nonneg d (ψ.share_nonneg (subsystemClassMk (C n) (N' n) (A n))),
    mul_le_of_le_one_right d (ψ.share_le_one x)]

theorem error_restrict (z : Centre K' L) (f : K.Hom K') (_ : L.OverSub X) : O.error (z.restrict f) B u X = (O.map f).error z B u X := by
  have a : O.rest (z.restrict f) B = (O.map f).rest z B := by
    rw [rest, rest, divisor_restrict, prod_map, Balls.cls_map f (O.fixed_prod _), ← Ground.Hom.cl_comp]; rfl
  exact congrArg (limUnder _) (funext fun n => congrArg₂ (fun ξ H => (L.S.exact ξ (L.S.complete H)).share (X n)) a (O.hamming_restrict B _ z f))

theorem variation_congr (h : ∀ᶠ n in hyperfilter ℕ, P n = Q n) : O.variation B u P = O.variation B u Q := O.error_congr _ B u (h.mono fun _ => congrArg _)

theorem _root_.RankTwoForms.Centre.overSub_vanishing (p : K.S.V.family.Over P) : L.OverSub fun n => z.vanishing (P n) := Eventually.mono p fun _ => z.over_vanishing

theorem variation_nonneg (p : K.S.V.family.Over P) : 0 ≤ O.variation B u P := O.error_nonneg _ B u (K.centre.overSub_vanishing p)

theorem variation_mul_le (p : K.S.V.family.Over P) (q : K.S.V.family.Over Q) : O.variation B u (P * Q) ≤ O.variation B u P + O.variation B u Q :=
  (O.error_congr _ B u (Eventually.mp q (Eventually.mono p fun _ => K.centre.vanishing_mul))).trans_le
    (O.error_add_le _ B u (K.centre.overSub_vanishing p) (K.centre.overSub_vanishing q))

theorem variation_pow_le (p : K.S.V.family.Over P) (m : ℕ) : O.variation B u (P ^ m) ≤ m * O.variation B u P := by
  have q (m : ℕ) : K.S.V.family.Over (P ^ m) := Eventually.mono p fun _ p => p.pow m
  induction m with
  | zero => exact O.error_le _ B u (K.centre.overSub_vanishing (q 0)) (by simp [Sys.one_def, Centre.vanishing_sys])
  | succ m h => rw [pow_succ]; push_cast; linarith [O.variation_mul_le B u (q m) p]

theorem variation_le_add {N A A' : ℕ → (Fun K.k).Sub Unit} (p : K.S.V.family.Over fun n => sys (N n) (A n)) (q : K.S.V.family.Over fun n => sys (N n) (A' n))
    (d : ∀ᶠ n in hyperfilter ℕ, dist (N n ⊓ A n) (N n ⊓ A' n) ≤ θ * exc (N n) (A n)) :
    |O.variation B u (fun n => sys (N n) (A n)) - O.variation B u fun n => sys (N n) (A' n)| ≤ 2 * θ := by
  unfold variation
  generalize K.centre = z
  generalize K.upow _ = L at z
  refine le_of_tendsto ((O.tendsto_error z B u (z.overSub_vanishing p)).sub (O.tendsto_error z B u (z.overSub_vanishing q))).abs ?_
  filter_upwards [p, q, d] with n p q d
  generalize O.spot z B (u n) = ψ
  have x := z.over_vanishing p; have y := z.over_vanishing q
  obtain ⟨c, a, p⟩ := Sys.over_sys.1 p
  obtain ⟨-, a', -⟩ := Sys.over_sys.1 q
  replace c := K.S.V.le c
  simp only [z.vanishing_sys c a, z.vanishing_sys c a'] at x y ⊢
  have w := x.of_le (over_subsystemClassMk.1 y).1 (over_subsystemClassMk.1 y).2.1
  have key {C C' N A} (x : (subsystemClassMk C N A).Over L.S.V.const L.S.V.field) (y : (subsystemClassMk C' N A).Over L.S.V.const L.S.V.field) :
      exc N A * ψ.share (subsystemClassMk C N A) ≤ exc N A * ψ.share (subsystemClassMk C' N A) + dist C C' := by
    revert C C' N A
    refine @Spot.wlog_on_compl_sites _ _ _ _ _ _ ψ _ (fun C C' N A c c' n a x y => ?_) (by simp [-over_subsystemClassMk])
    rw [ψ.mul_share x c n a, ψ.mul_share y c' n a]
    linarith [excess_triangle₄ (ψ C) (ψ C') (ψ (N ⊓ A)), excess_le_dist₂ C C', ψ.excess_value_le_excess (ψ.le (over_subsystemClassMk.1 x).1) (ψ.le (over_subsystemClassMk.1 y).1) c c']
  have k₁ := key x w; have k₂ := key w x
  rw [dist_comm] at k₂
  rw [Emb.dist_eq, Emb.excess_hom_eq, z.value.dist_eq (Class.inf _ c a) (Class.inf _ c a')] at k₁ k₂
  refine (abs_sub_le _ _ _).trans ((add_le_add (abs_sub_le_iff.2 ?_) (Close.spot ⟨_, _, _, _, rfl, rfl, ?_⟩ w y ψ)).trans (two_mul θ).ge)
  · constructor <;> exact le_of_mul_le_mul_left (by linarith) p
  · rwa [← Hom.map_inf, ← Hom.map_inf, Emb.dist_eq, Emb.excess_hom_eq]

variable {O B} in
theorem Proper.isExact (h : O.Proper B) (n) : L.S.IsExact (O.rest z B) (O.ideal z B n) (O.spot z B n) := (O.isIdeal z B n).isExact (h.nef_rest z)

end RankTwoForms.Origin
