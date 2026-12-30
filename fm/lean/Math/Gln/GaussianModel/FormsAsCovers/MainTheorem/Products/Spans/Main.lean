import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.FamilySlopes
import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.HighTwistNarrow

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Products.Spans
open Grand.Limit RamanujanBound Products.Lat Products.Lat.Stage FormsAsCovers.Hall.Angles Real Filter
variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {x : F.Axis} {c : ℚ≥0} {K₀ : ℝ} {a : ℚ}

theorem exists_drops (n : Regular.Narrow d K₀ a) : ∃ β, 0 < sin β ∧ ∀ {k : Type} [GaussianFoundations.Laurent.OpField k] {ε ν b} (S : Sight d k K₀ ε ν), a ≤ b → Regular.Narrow d K₀ b → Drops S.τ K₀ b β := by
  obtain ⟨δ, pos, detect⟩ := Regular.exists_detect (Complex.reCLM.comp (Ordinary.ideal d)) (fun v z (e : (Ordinary.ideal d v).re = 0) => by
    rw [GenericFibreTheory.Rational.points_ideal d v z, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, cos_neg, show 2 * (d + 1) * π = (d + 1 : ℕ) * (2 * π) by push_cast; ring,
      cos_nat_mul_two_pi, one_mul] at e
    exact funext (Fin.cases e fun i => by simpa [Regular.der_apply] using! congrFun z i.castSucc)) n.1
  obtain ⟨β, m, drop⟩ := Regular.exists_drop n pos
  refine ⟨β, sin_pos_of_pos_of_lt_pi m.1 (by linarith [two_le_pi, m.2]), fun S l n => ?_⟩
  obtain ⟨z, good, e⟩ := S.ideal
  exact ⟨⟨z, good⟩, n, m, fun h => good.speed.below (Regular.speed_nonneg ..) ((drop _ _ z good (by simpa [e] using detect) _).1 h) l⟩

theorem sits_power {g} {N A : W.Sub} (m : Mult ι) (h : F.Null (term (F.deg g) N A)) : Sits g (.principal (N.pow m)) (.principal (A.pow m)) := by
  obtain ⟨C, l⟩ := m.le
  refine le_of_tendsto_of_tendsto' (tendsto_excess₂ ..) (by simpa using h.const_mul C) fun n => ?_
  have := m.pos n; have := term_nonneg (F.deg g) N A n
  grw [← (div_le_iff₀ (m.pos n)).2 (l n), term_eq, term_eq, div_mul_div_comm]
  exact congr($((relLength_pi₂ (fun _ : Fin (m.q n) => (N n).1 (F.deg g n)) fun _ => (A n).1 _).trans (Fin.sum_const .. |>.trans (nsmul_eq_mul ..))) / _).le

theorem exists_constants (d K₀) : ∃ (c : ℚ≥0) (p : 0 < c) (C : ℚ≥0 → ℝ) (last : ℝ → Set.Ioc (1 : ℚ≥0) 2), c ≤ 1 ∧ ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H : (convex P).Convex}
    {F : Frame ι X H} {W : Stage F} {x : F.Axis} {K : Rounding x} {s : Shape K W 0} {f} {𝒟 : Family W} (tame : ∀ {g : Point}, (∀ i, x.i.by K.e i < g i) → s.rel.IsTame g) {b : Bounds d},
    b.C = C → b.last = last → s.Seen K₀ c f → 𝒟.Slopes x → (s.plan K₀ p tame).Fits 𝒟 → 𝒟.IsGood x b := by
  obtain ⟨a, narrow, small⟩ := Regular.exists_narrow d K₀ two_pos
  obtain ⟨c, rfl⟩ : ∃ c : ℚ≥0, c * 2 = a := ⟨⟨a / 2, (half_pos narrow.1).le⟩, div_mul_cancel₀ _ two_ne_zero⟩
  have p : 0 < c := by simpa using narrow.1
  have speed := Regular.speed_nonneg d K₀
  have fits {u : ℚ≥0} (pos : 0 < u) (l : u ≤ 2) : Regular.Narrow d K₀ (c * u) := ⟨by positivity, le_trans (by gcongr; exact mod_cast l) narrow.2⟩
  choose! β pos drops using fun u (p : 0 < u) l => exists_drops (fits p l)
  have one := pos 1 one_pos one_le_two
  have this (μ : ℝ) : ∃ u : Set.Ioc (1 : ℚ≥0) 2, 0 < μ → u.1 - 1 ≤ min (sin (β 1) / 2) (sin (β 1) * μ / 24) := by
    by_cases h : 0 < μ; swap; exact ⟨⟨2, by simp⟩, (h · |>.elim)⟩
    obtain ⟨n, l⟩ := exists_nat_one_div_lt (show 0 < min (sin (β 1) / 2) (sin (β 1) * μ / 24) by positivity)
    exact ⟨⟨1 + (n + 1 : ℚ≥0)⁻¹, by simp, by grw [inv_le_one_of_one_le₀ le_add_self, one_add_one_eq_two]⟩, fun _ => le_trans (by simp) l.le⟩
  choose last near using this
  refine ⟨c, p, fun u => 32 / sin (β u), last, by rify; push_cast at small; linarith, fun {P ι _ X H F W x K s f 𝒟} tame b hC hl V slopes fit => ?_⟩
  let S {u : ℚ≥0} {β} (h : ∀ n, Drops (V.S n).τ K₀ (c * u) β) : Scene (s.plan K₀ p tame) u β := ⟨V.Z, V.ε, V.ν, V.null, V.pos, V.S, h, V.view, V.le, fun a => V.near a.near (.of_forall a.high)⟩
  refine ⟨slopes, fun p l => hC ▸ (S fun _ => drops _ p l _ le_rfl (fits p l)).reg fit, fun {μ} h => ?_⟩
  obtain ⟨l, r⟩ := (last μ).2
  refine hl ▸ (S fun _ => drops 1 one_pos one_le_two _ (by gcongr) (fits l.pos r)).small_chain_kernels fit (γ := min (sin (β 1) / 2) (sin (β 1) * μ / 24)) l.le
    (fun _ => drops 1 one_pos one_le_two _ le_rfl (fits one_pos one_le_two)) (le_trans ?_ (near μ h)) ⟨by positivity, min_le_left ..⟩ (by grw [min_le_right]; linarith)
  have := narrow.2; rify at l; push_cast at this ⊢; nlinarith only [this, l]

theorem high {g e : Point} (l : ∀ i, e i < g i) : ∀ᶠ n in F.𝒰, IsConvex (F.deg g n - F.deg e n).1 :=
  .of_forall fun n => by simpa using F.convex_sub (s := 1) (t := 1) (fun i => by simpa using (l i).le) n

variable (K₀) (p : 0 < c) (E : Stage F)

theorem fits_family (K : Rounding x) (ne : x.i ≠ .slow) : ((Shape.self E K).plan K₀ p (tame_images (K.endo E))).Fits (K.family E) :=
  ⟨⟨K.isFine ne E, ne, (zero_add _).le, le_rfl, fun ⟨v, e⟩ n => e ▸ ⟨v.u n, fun _ _ => rfl⟩, fun _ => .rel, fun t h => sits_images (K.endo E) (fun i => (K.by_le i).trans_lt (h i)) t⟩,
    fun _ => False.elim⟩

variable (K : Rounding F.first) (K' : Rounding F.second) {g : Point}

section
variable {E K K'} (h : (K.both K' E).Has g)
include h
theorem has_first (i) : (0 + F.second.i.by K'.ℓ + F.first.i.by K.e) i < g i := lt_of_le_of_lt (by simpa [Rounding.both, add_comm] using K.by_le i) (h i)
theorem has_second (i) : (0 + F.first.i.by K.ℓ + F.second.i.by K'.e) i < g i := lt_of_le_of_lt (by simpa [Rounding.both] using K'.by_le i) (h i)
end

theorem bot_both : (K.both K' E).bot = .principal (K.rel _) ⊔ .principal ((K'.rel E).pow _) := Stage.principal_sup ..

theorem sits_both (t) (h : (K.both K' E).Has g) : Sits (g + t) (K.both K' E).bot (span t (K.both K' E).bot) := by
  rw [bot_both, Stage.span_sup, K'.pow_rel]
  exact (sits_images (K.endo (K'.on E)) (le_add_self.trans_lt <| has_first h ·) t).sup (sits_images (K'.endo E · |>.pow K.toMult) (le_add_self.trans_lt <| has_second h ·) t)

theorem fits_first : ((Shape.self (K'.on E) K).plan K₀ p (tame_images (K.endo (K'.on E)))).Fits (K.both K' E) :=
  ⟨⟨K.isFine_both K' E, nofun, (zero_add _).trans_le le_self_add, le_sup_left, fun ⟨v, e⟩ n => e ▸ ⟨(v.u n).pow _, fun _ _ => rfl⟩, fun h => by
    rw [bot_both, K'.pow_rel]; exact .sup .rel (made_images (K'.endo E · |>.pow K.toMult) (fun l n => ⟨(K'.endo E l).u n, fun _ _ => rfl⟩) (has_second h)), sits_both E K K'⟩,
    fun _ k => .inr ⟨_, (fits_family K₀ p (K'.on E) K nofun).1, rfl, Rounding.def_atom k⟩⟩

theorem tame_second (h : ∀ i, F.second.i.by K'.e i < g i) : ((K'.rel E).pow K.toMult).IsTame g := by rw [K'.pow_rel]; exact tame_images _ h

theorem endo_swap (m : Mult ι) (l n a b) (v : Fin (K.q n) → Fin (m.q n) → (E.M n).obj a) :
    Function.swap (((K.endo (E.pow m) l).u n).app a b v) = fun j => ((K.endo E l).u n).app a b (v · j) := by
  rw [endo_apply, endo_apply]; ext j i
  change relMap K (power (E.M n) (Fin (m.q n))) n l a b v i j = relMap K (E.M n) n l a b (v · j) i
  simp [relMap]

theorem fits_second : ((Shape.swap E K' K.toMult).plan K₀ p (tame_second E K K')).Fits (K.both K' E) := by
  have rel {g} (h : (K.both K' E).Has g) := made_images (p := (Shape.swap E K' K.toMult).plan K₀ p (tame_second E K K')) (K.endo (K'.on E))
    (fun l n => ⟨(K.endo E l).u n, fun _ => endo_swap E K K'.toMult l n _ _⟩) (has_first h)
  refine ⟨⟨K.isFine_both K' E, nofun, (zero_add _).trans_le le_add_self, le_sup_right, fun ⟨v, e⟩ n => e ▸ ⟨(v.u n).pow _, fun _ _ => rfl⟩,
    fun h => by rw [bot_both]; exact (rel h).sup .rel, sits_both E K K'⟩, fun h k => ?_⟩
  obtain ⟨_, _, _, u, l, z⟩ := Rounding.gap_atom k
  exact .inl (.near z (.sup (.iSup fun k => (l k).2 ▸ .image ((u k).inner K'.toMult) (by simpa using (l k).1) fun n => ⟨(u k).u n, fun _ _ => rfl⟩) (rel h)))

variable {K₀ K K'} {w : ℕ} {L : ι → Lens d w K₀ c}

theorem slopes_both (k : ComesFrom K L) (k' : ComesFrom K' L) (x : F.Axis) : x.i.by d ≤ (K.both K' E).low → (K.both K' E).Slopes x := by
  obtain ⟨U⟩ := k'.seen (.self E K'); obtain ⟨V⟩ := k.seen (.quot K U.smooth)
  have e : 0 + F.second.i.by K'.ℓ + F.first.i.by K.ℓ = (K.both K' E).low := by rw [zero_add, add_comm]; rfl
  refine slopes (Z := V.Z) (e ▸ V.smooth) ((sup_le_sup_left (Sub.pow_mono _ U.le) _).trans V.le) fun {g} h => ?_
  have u := U.near (F.near_deg g) (high fun i => lt_of_le_of_lt (by simp [Rounding.both]) (h i))
  have v := tendsto_nhds_unique (tendsto_excess₂ g ..) (V.near (F.near_deg g) (high (e ▸ h)))
  have := (Sits.of_le (le_refl (.principal (K.rel (K'.on E))))).sup (sits_power K.toMult u)
  simp only [← Stage.principal_sup] at this
  exact (tendsto_excess₂ g V.Z (K.both K' E).base).trans_eq (congrArg _ (Sits.trans v.le this).eq)

end FormsAsCovers.Summit.Products.Spans

namespace FormsAsCovers.Summit.Products.Lat
open Grand.Limit RamanujanBound Spans Stage

theorem exists_bounds (d : ℕ) [NeZero d] : ∃ c : Bounds d, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H : (convex P).Convex} (F : Frame ι X H),
    ∃ (K : Rounding F.first) (K' : Rounding F.second), K.IsGood c ∧ K'.IsGood c ∧ ∀ E, (K.both K' E).IsGood F.first c ∧ (K.both K' E).IsGood F.second c := by
  by_cases moment : ∀ s : Scale d, 0 < ∑ n, (s.coef n).im * n.1; swap
  · refine ⟨⟨0, 0, 0, 0, 1, by simp; positivity, fun _ => ⟨2, by simp⟩⟩, fun {_ _ _ X _} _ => (moment fun s => ?_).elim⟩
    have e : elen (ModuleCat.of X.kᵐᵒᵖ (Unit → X.k)) = _ := QuaternionForms.Rk_top_pi
    exact Hall.Angles.Regular.moment_pos s ⟨_, e.trans_lt (by simp)⟩ (e.trans_ne (by simp))
  obtain ⟨K₀, w, w0, lenses⟩ := exists_lenses moment
  obtain ⟨c, p, C, last, small, main⟩ := exists_constants d K₀
  obtain ⟨L, f, null, lim, pos⟩ := lenses c (mod_cast p)
  let b : Bounds d := ⟨2 * w / c, 9 * (d + 1) * w / c, 1, C, f, pos, last⟩
  refine ⟨b, fun F => ?_⟩
  obtain ⟨i, count⟩ := F.count
  have each (x : F.Axis) (ne : x.i ≠ .slow) : ∃ K : Rounding x, K.IsGood b ∧ x.i.by d ≤ x.i.by K.ℓ ∧ ComesFrom K (L ∘ i) := by
    obtain ⟨K, k⟩ := exists_rounding x (L ∘ i) p (null.comp count)
    have big : x.i.by d ≤ x.i.by K.ℓ := Pi.single_le_single.2 (k.ℓ ▸ le_trans (by norm_cast; nlinarith only [w0]) (le_div_self zero_le p small))
    refine ⟨K, ⟨k.e, k.ℓ, fun n => ((one_mul _).trans (k.ν n)).ge, k.ν, ⟨fun n => (L (i n)).f, lim.comp count, fun h => ?_⟩, k.resolved, fun E => ?_⟩, big, k⟩
    · obtain ⟨V⟩ := k.seen (.quot K h)
      exact ⟨V.Z, V.le, V.smooth, V.near, V.dim⟩
    obtain ⟨V⟩ := k.seen (.self E K)
    exact main _ rfl rfl V (slopes (𝒟 := K.family E) (Z := V.Z) ((congrArg V.Z.IsSmooth (zero_add _)).mp V.smooth) V.le
      (fun h => V.near (F.near_deg _) (high (by rwa [zero_add]))) big) (fits_family K₀ p E K ne)
  obtain ⟨K, good, big, k⟩ := each F.first nofun
  obtain ⟨K', good', big', k'⟩ := each F.second nofun
  exact ⟨K, K', good, good', fun E => ⟨main _ rfl rfl (k.seen (.self (K'.on E) K)).some (slopes_both E k k' _ (le_add_right big)) (fits_first K₀ p E K K'),
    main _ rfl rfl (k'.seen (.swap E K' K.toMult)).some (slopes_both E k k' _ (le_add_left big')) (fits_second K₀ p E K K')⟩⟩

end FormsAsCovers.Summit.Products.Lat
