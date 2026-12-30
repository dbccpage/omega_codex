import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.GoodFactorHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.FasterAtlasBound

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Whole.Data
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Polytopes Fine
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Summit.Transport (cost cost_twist_constant_pos AreSmall IsAmple Dom)
open Robustness.Inner (Slight)
open Robustness.InteriorAlongRays (Degs)
open scoped Pointwise

variable {P ι : Type} [Divisors P] {d n : ℕ} {X : Summit.Model P d} {H : (convex P).Convex}

theorem deep_cast {l : Filter ι} {H' : ι → _} {t : ι → Transport.Test H} {t' : ∀ i, Transport.Test (H' i)} {p : ι → Deg H} {p' : ∀ i, Deg (H' i)} {𝒵} {a b w : ℝ}
    (k : Transport.Deep X l t 𝒵 p a) (same : ∀ i, H' i = H) (e : ∀ i, t' i ≍ w • t i) (nef : ∀ᶠ i in l, IsConvex (p i).1 ∧ IsConvex ((p' i).1 - (p i).1)) (a0 : 0 ≤ a) (w0 : 0 < w)
    (le : w * cost d 1 * a ≤ b) : Transport.Deep X l t' 𝒵 p' b := by
  obtain rfl : H' = fun _ => H := funext same
  obtain rfl : t' = w • t := funext (eq_of_heq <| e ·)
  exact deep_more k nef a0 w0 le

theorem small_cast {Y : X.Over} {H'} {𝒵} {Z : Deg H} {v : Deg H'} {ε N k : ℝ} (s : AreSmall X.self 𝒵 ((ε * N) • Z)) (same : H' = H) (nef : IsConvex (N • Z.1))
    (dom : IsConvex (v.1 - N • Z.1)) (pos : 0 ≤ ε) (l : ε ≤ k) : AreSmall Y 𝒵 (k • v) := by
  subst same
  exact fun z m => (s z m).imp_right (.imp fun _ => .imp_right fun e => Dom.more (Y := X.self) (mul_smul ε N Z ▸ e) nef dom (pos.trans l) l)

structure Feeds (𝒰 : Ultrafilter ι) (C : ι → Inner.Cover X) (𝒵 : ι → Set (P → ℝ)) (N K : ℕ) (δ x : ℝ) (t t' : Fine.Tests C) (h u u' : Degs C) : Prop where
  near : ∀ v ∈ [(C · |>.p), u, u'], Fine.IsFixed 𝒰 C v ∧ InteriorAlongRays.Close 𝒰 C x (C · |>.q) v
  own : Suits 𝒰 C 𝒵 N t (C · |>.p)
  ignores : Ignores 𝒰 C 𝒵 t K δ
  moved : Suits 𝒰 C 𝒵 N t' h
  steady : Normed 𝒰 C 𝒵 (t - t') u' δ

variable {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Polytopes.Ready L n} (D : Data X c)

theorem exists_close : ∃ β ∈ D.small, ∀ x > (0 : ℝ), ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ j in atTop, ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Inner.Cover X} {o Z term idx},
    InteriorAlongRays.IsPolar D.χ c.Θ D.π 𝒰 C j o Z term idx → Z ∈ D.bases → ∀ g ∈ β, ∀ A ∈ [fun _ => c.Θ.Q D.χ j, fun i => c.Θ.polar D.χ (resGL n g.toGL) j κ 0 (term i)], ∀ v : Degs C,
    (∀ i, IsConvex (v i).1 ∧ (v i).1 - (C i).q.1 - D.π (A i - c.Θ.Q D.χ j) ∈ Icc (-Z) (y • (majorant + majorant ∘ D.turn g))) → InteriorAlongRays.Close 𝒰 C x (C · |>.q) v := by
  obtain ⟨M, M0, low⟩ := D.low (A := majorant) (IsConvex.isDivisor Divisors.majorant_mem)
  obtain ⟨⟨B, B0, β, near, ray⟩, B', B0', slight⟩ := And.intro (InteriorAlongRays.exists_isRay (Θ := c.Θ) D.shtukas D.toModel) (InteriorAlongRays.exists_slight (Θ := c.Θ) D.shtukas D.toModel)
  refine ⟨_, mem_inf_of_left (preimage_mem_comap (inter_mem near low)), fun x x0 => ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos, Ioc_mem_nhdsGT (div_pos (half_pos x0) B0)] with κ m₁ m₂
  filter_upwards [ray _ (half_pos x0), slight] with j ray slight
  filter_upwards [Ioc_mem_nhdsGT (show 0 < x / 2 / B' / (2 * M) by positivity)] with y my ι 𝒰 C o Z term idx s base g ⟨mg, low'⟩ A mem v k
  generalize hw : x / 2 / B' / (2 * M) = w at my
  have w0 := my.1.trans_le my.2
  have cM : IsConvex (majorant : D.P₀ → ℝ) := Divisors.majorant_mem
  replace slight := slight _ (half_pos x0) (w • majorant + w • majorant ∘ (g⁻¹ • ·)) ((cM.const_mul w0.le).add ((D.convex_smul _ cM).const_mul w0.le))
    (fun _ => (add_pos (mul_pos w0 (majorant_pos _)) (mul_pos w0 (majorant_pos _))).le)
    ((show w * M + w * M = x / 2 / B' by rw [← hw]; field_simp; ring) ▸ low_add (by simpa [Function.comp_def] using low.self_of_nhds 1 (by simp) w w0.le) (low' g rfl w w0.le)) s
  have first : Slight 𝒰 C fun i => D.π |A i - c.Θ.Q D.χ j| - (x / 2) • (C i).e.1 := by
    obtain rfl | rfl := List.mem_pair.1 mem
    · exact slight.le fun _ _ => by simp
    exact ((ray κ m₁ ((le_div_iff₀' B0).1 m₂.2) 0 (convex D.P₀).Convex.zero_mem le_rfl (.mono (div_mul_cancel₀ (κ / B) M0.ne' ▸ low' g rfl (κ / B / M) (by have := m₁.1; positivity))
      fun _ => (le_trans (mul_nonneg (by have := m₁.1; positivity) (majorant_pos _).le))) s).2 _ mg (mem_special g)).2.2
  have rest : Slight 𝒰 C fun _ => (2 * w) • D.footed.size + Z := fun θ pos => by
    obtain ⟨⟨U, -, -, big, grows⟩, a, -, l⟩ := And.intro s.grows base.2
    refine (grows fun _ _ => θ⁻¹ * (2 * w * a + 1)).mono fun i e => .of_nonneg (sub_nonneg.2 (sup_le ?_ (smul_nonneg pos.le (C i).nonneg)))
    beta_reduce
    grw [l, ← (le_add_of_nonneg_left big.nonneg).trans e, smul_smul, smul_smul, mul_inv_cancel_left₀ pos.ne', add_smul, one_smul]
  refine ⟨.of_forall (k · |>.1), ?_, ?_⟩ <;> refine ((first.add slight).add rest).le fun i p => ?_
  all_goals
    have k₁ := D.majorant_le p; have k₂ := D.majorant_le (D.turn g p); have k₃ := (k i).2.2 p; have k₀ := (k i).2.1 p
    have k₄ := congrFun (D.size_mem.1.fixed fun _ => g) p
    have := majorant_pos p; have := majorant_pos (D.turn g p)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.abs_apply, Function.comp_apply, D.pr_action, Pi.smul_apply, smul_eq_mul, LinearMap.funLeft_apply] at k₀ k₁ k₂ k₃ k₄ ⊢
    grw [my.2, k₁, k₂, k₄] at k₃
    linarith only [k₀, k₃, show (0 : ℝ) ≤ Z p from nonneg base p, mul_nonneg w0.le (nonneg D.size_mem p), abs_nonneg (w * majorant (D.pr p) + w * majorant (g⁻¹ • D.pr p)),
      le_abs_self (w * majorant (D.pr p) + w * majorant (g⁻¹ • D.pr p)), le_abs_self (A i (D.pr p) - c.Θ.Q D.χ j (D.pr p)),
      neg_abs_le (A i (D.pr p) - c.Θ.Q D.χ j (D.pr p))]

theorem hull_sub (γ γ' Φ) (t : ℝ) : IsConvex (t • (D.π (hull D.χ γ Φ) - D.π (hull D.χ γ' Φ))) :=
  (D.toModel.isPull.convex (.of_unit (Submodule.smul_mem _ t (D.shtukas.units.unit (γ - γ'))))).congr fun _ => by simp [Polytopes.hull]

theorem zeros_first (g : D.labels) (j) : D.zeros (g, g, 0, j) = D.π (hull D.χ (resGL n g.1.toGL • c.Θ.γ 0) (resGL n g.1.toGL • c.Θ.Φ j)) :=
  sup_of_le_left fun _ => sub_nonneg.2 (csInf_le ((c.Θ.finite j).smul_set.image _).bddBelow (mem_image_of_mem _ (smul_mem_smul_set (c.Θ.mono zero_le c.Θ.origin))))

variable [NeZero d] {m a : ℝ}

theorem good_faster (f : D.slow.Hom X id) {I : Type} {S : Robustness.Scale I H} {h Z : Deg H} {slack β Δ ε} (k : (D.slowFactor slack).IsGood S h Z β a Δ ε)
    (am : IsAmple (X.self.all.rich H) h) (am' : ∀ ρ ∈ β, IsAmple (X.self.all.rich H) (ExactTestTheory.relabel ρ h)) (cZ : IsConvex Z.1) : (D.factor slack).IsGood S h Z β a Δ ε := by
  have key {h : Deg H} (am : IsAmple (X.self.all.rich H) h) : ∀ᶠ i in S.l, IsAmple (D.slow.self.all.rich H) (h + S.N i • Z) ∧ ∀ z ∈ S.𝒵 i, 0 ≤ z :=
    (k.small.and (S.top.eventually_ge_atTop 0)).mono fun _ e => ⟨am.add (cZ.const_mul e.2), (e.1.2 · · |>.1)⟩
  have bounded {h t} (am : IsAmple (X.self.all.rich H) h) (b : (D.slowFactor slack).IsBounded S h Z t a Δ) : (D.factor slack).IsBounded S h Z t a Δ :=
    ⟨Summit.Fibres.Polytope.deep_faster f b.1 (key am), fun W m y z u cu dom => Summit.Fibres.Polytope.deep_faster f (b.2 W m y z u cu dom)
      ((key (am.add cu)).mono fun _ => .imp_right fun e => forall_mem_insert.2 ⟨smul_nonneg z.le (m.choose_spec ▸ le_sup_right), e⟩)⟩
  have one : ExactTestTheory.relabel (H := H) id = id := funext fun g => dite_eq_left g.2
  exact { k with
    full := k.full.imp fun _ b => by simpa only [ExactTestTheory.moved, one] using! D.same.full (fun _ => ⟨((convex P).polar H).2, ExactTestTheory.ample_polar (Y := X.self)⟩) b
    own := bounded am k.own, moved := fun ρ m => bounded (am' ρ m) (k.moved ρ m)
    steady := fun ρ m => Summit.Fibres.Polytope.deep_faster f (k.steady ρ m) (key (am.add (am' ρ m).nef)) }

set_option maxHeartbeats 3200000 in
theorem exists_feeds (slack : ℝ) : ∀ N > (0 : ℕ), ∀ᶠ K : ℕ in atTop, ∀ m > (0 : ℝ), ∀ a > (0 : ℝ), ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ δ > (0 : ℝ), ∀ᶠ ε in 𝓝[>] 0, ∃ β ∈ D.small, ∀ x > (0 : ℝ),
    ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ j in atTop, ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ᶠ Δ in 𝓝[>] 0, ∀ {I : Type} {H} {S : Robustness.Scale I H} {h Z : Deg H} {β'}, (D.factor slack).IsGood S h Z β' a Δ ε →
    X.IsBig H → (∀ x, D.zeros x ∈ Deg H) → IsAmple (X.self.all.rich H) h → h.1 ∈ Icc 0 (m • majorant) → Z.1 ∈ D.bases →
    ∀ g ∈ β, D.turn g ∈ β' → h.1 ∘ D.turn g ∈ Deg H → IsAmple (X.self.all.rich H) (ExactTestTheory.relabel (D.turn g) h) →
    ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Inner.Cover X} {s o term idx} {t t' : Fine.Tests C} {v u : Degs C}, Tendsto s 𝒰 S.l → InteriorAlongRays.IsPolar D.χ c.Θ D.π 𝒰 C j o Z term idx →
    (∀ i, (C i).H = H) → (∀ i, t i ≍ w • S.t (s i)) → (∀ i, t' i ≍ w • ExactTestTheory.moved (D.turn g) (S.t (s i))) →
    (∀ i, 1 ≤ S.N (s i) ∧ (C i).q.1 = D.π (c.Θ.Q D.χ j) + S.N (s i) • Z.1 ∧ (C i).p.1 = (C i).q.1 + y • h.1 ∧ Dom (C i).A 0 (v i - u i) ∧
      (u i).1 = D.π (c.Θ.polar D.χ (resGL n g.toGL) j κ 0 (term i)) + ((1 - κ) * y) • h.1 ∘ D.turn g + (S.N (s i) - 1) • Z.1) →
      ∃ u', Feeds 𝒰 C (S.𝒵 <| s ·) N K δ x t t' v u u' := by
  intro N N0
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop slack, tendsto_natCast_atTop_atTop.eventually_ge_atTop (Hecke.supportFrameCostConst d)] with K K₁ K₂ m m0 a a0
  obtain ⟨B, B0, B', β₁, near₁, has⟩ := D.exists_has D.toModel (D.factor slack) rfl m0 one_half_pos
  obtain ⟨β₂, near₂, close⟩ := D.exists_close
  have c₁ := cost_twist_constant_pos d 1; have c₂ := one_pos.trans_le (Hecke.one_le_supportFrameCostConst d)
  have tiny (f : ℝ → ℝ) (b) (l : f 0 < b) (k : Continuous f := by fun_prop) : ∀ᶠ x in 𝓝[>] 0, 0 < x ∧ f x < b :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ((k.tendsto 0).eventually_lt_const l))
  filter_upwards [tiny (· * cost d 1 * (B * (2 * (cost d 1 * a)))) 1 (by simp)] with w ⟨w0, w₁⟩ δ δ0
  filter_upwards [tiny (fun ε => w * cost d 1 * (B * (2 * (cost d 1 * ε)))) δ (by simpa), Ioc_mem_nhdsGT (half_pos (inv_pos.2 c₂)), Ioc_mem_nhdsGT (show 0 < (N : ℝ)⁻¹ / 2 by positivity)]
    with ε ⟨ε0, ε₁⟩ ⟨_, ε₂⟩ ⟨_, ε₃⟩
  refine ⟨_, inter_mem (inter_mem near₁ near₂) (mem_inf_of_right (mem_principal_self _)), fun x x0 => ?_⟩
  filter_upwards [close x x0, Ioc_mem_nhdsGT one_half_pos] with κ close mκ
  filter_upwards [close, has, InteriorAlongRays.eventually_edge (Θ := c.Θ) D.shtukas D.toModel] with j close has edge
  filter_upwards [Ioc_mem_nhdsGT one_pos, (show Tendsto (m * ·) (𝓝[>] 0) (𝓝[>] 0) by simpa using TendstoNhdsWithinIoi.const_mul m0 (tendsto_id (x := 𝓝[>] 0))).eventually close]
    with y ⟨y0, y1⟩ close
  filter_upwards [tiny (fun Δ => w * cost d 1 * (B * (2 * (cost d 1 * a) + |B' (y / 2)| * (2 * Δ)))) 1 (by simpa using w₁),
    tiny (fun Δ => w * cost d 1 * (B * (2 * Δ + |B' (y / 2)| * (2 * Δ)))) δ (by simpa),
    tiny (fun Δ => w * cost d 1 * (B * (2 * (cost d 1 * ε) + |B' (y / 2)| * (2 * (cost d 1 * Δ + cost d 1 * Δ))))) δ (by simpa using ε₁)] with Δ ⟨Δ0, Δ₁⟩ ⟨_, Δ₂⟩ ⟨_, Δ₃⟩
  intro I H S h Z β' good big deg am mem base g ⟨⟨g₁, g₂⟩, label⟩ moves keeps am' ι 𝒰 C s o term idx t t' v u lim polar same et et' val
  choose N0 eq ep flat eu using val
  have eh : (ExactTestTheory.relabel (D.turn g) h).1 = h.1 ∘ D.turn g := congrArg Subtype.val (dite_eq_left keeps)
  have one : (1 : Special n) ∈ β₁ := let ⟨_, k, l⟩ := mem_inf_principal.1 near₁; l (by simpa using mem_of_mem_nhds k) (one_mem _)
  have first : D.zeros (1, 1, 0, j) = D.π (c.Θ.Q D.χ j) := (D.zeros_first 1 j).trans (by simp [Thetas.Q, Thetas.div])
  have cW (x) : IsConvex (D.zeros x) := Divisors.sup_mem (D.toModel.isPull.convex (isHull_hull D.shtukas.units (c.Θ.finite _).smul_set (c.Θ.nonempty _).smul_set _).convex)
    (convex P).Convex.zero_mem
  have cZ (i) := base.1.convex.const_mul (zero_le_one.trans (N0 i)); have cY (i) := base.1.convex.const_mul (sub_nonneg.2 (N0 i))
  have small : ∀ᶠ i in S.l, (S.𝒵 i).Finite ∧ AreSmall X.self (S.𝒵 i) ((ε * 2 * (S.N i - 1)) • Z) := (good.small.and (S.top.eventually_ge_atTop 2)).mono fun _ e =>
    ⟨e.1.1, fun z m => (e.1.2 z m).imp_right (.imp fun _ => .imp_right fun k => Dom.of_le (A := X.self.all.rich H) base.1.convex k (by nlinarith only [e.2, ε0]))⟩
  rw [le_div_iff₀ two_pos] at ε₂ ε₃
  let S' : Robustness.Scale I H := { S with N := (S.N · - 2), top := tendsto_atTop_add_const_right _ (-2) S.top }
  have less {h t a Δ} (b : (D.factor slack).IsBounded S h Z t a Δ) : (D.factor slack).IsBounded S' (h + (2 : ℝ) • Z) Z t a Δ :=
    ⟨by convert b.1 using 2; dsimp only [S']; module, fun W m y z u c l => by convert b.2 W m y z u c l using 2; dsimp only [S']; module⟩
  have ch : IsConvex h.1 := am.nef; have ch' : IsConvex (h.1 ∘ D.turn g) := eh ▸ am'.nef
  have bound {b b' z : ℝ} (l : b ∈ Icc 0 z) (l' : b' ∈ Icc 0 z) : b • h.1 + b' • h.1 ∘ D.turn g ∈ Icc 0 ((m * z) • (majorant + majorant ∘ D.turn g)) :=
    ⟨add_nonneg (smul_nonneg l.1 mem.1) (smul_nonneg l'.1 fun p => mem.1 (D.turn g p)), fun p => (add_le_add (mul_le_mul l.2 (mem.2 p) (mem.1 p) (l.1.trans l.2))
      (mul_le_mul l'.2 (mem.2 _) (mem.1 _) (l.1.trans l.2))).trans_eq (by dsimp; ring)⟩
  have main {h t a Δ} (b : (D.factor slack).IsBounded S h Z t a Δ) (a0 : 0 < a) (Δ0 : 0 < Δ) (am : IsAmple (X.self.all.rich H) h)
      (mem : h.1 ∈ Icc 0 (m • (majorant + majorant ∘ D.turn g))) (k : D.labels) (i : k.1 ∈ β₁) (W : Deg H) (W0 : 0 ≤ W.1) (cv : IsConvex W.1) :=
    have nef := (((cW (k, k, 0, j)).const_mul one_half_pos.le).add (IsConvex.const_mul am.nef (half_pos y0).le)).add cv
    has k i g g₁ _ (half_pos y0) (u := (1 / 2 : ℝ) • ⟨_, deg (k, k, 0, j)⟩ + (y / 2) • h + W + Z) (less b) a0 Δ0 big deg (am.add (base.1.convex.const_mul zero_le_two)) zero_le_two
      ⟨add_nonneg mem.1 (smul_nonneg zero_le_two (nonneg base)), add_le_add mem.2 le_rfl⟩ base
      ⟨add_nonneg (add_nonneg (add_nonneg (smul_nonneg one_half_pos.le le_sup_right) (smul_nonneg (half_pos y0).le mem.1)) W0) (nonneg base),
        ((((cW (k, k, 0, j)).const_mul one_half_pos.le).add cv).add (base.1.convex.const_mul (sub_nonneg.2 y1))).congr fun _ => by dsimp; ring,
        ((((D.hull_sub (resGL n k.1.toGL • c.Θ.γ 0) (c.Θ.γ 0) (resGL n k.1.toGL • c.Θ.Φ j) (1 / 2)).add (IsConvex.const_mul am.nef (half_pos y0).le)).add cv).add
          base.1.convex).congr fun _ => by rw [← D.zeros_first]; dsimp; ring⟩
      ((small.and (S.top.eventually_ge_atTop 1)).mono fun _ e => ⟨e.1.1, small_cast e.1.2 rfl (base.1.convex.const_mul (sub_nonneg.2 e.2))
        (nef.congr fun _ => by dsimp [S']; ring) (mul_pos ε0 two_pos).le ε₂⟩)
  have pol {x} {h W : Deg H} (p : IsConvex h.1) (q : IsConvex W.1) (i) : IsConvex ((1 / 2 : ℝ) • ⟨_, deg x⟩ + (y / 2) • h + W + Z + (S.N (s i) - 2) • Z : Deg H).1 :=
    (((((cW x).const_mul one_half_pos.le).add (p.const_mul (half_pos y0).le)).add q).add (cY i)).congr fun _ => by dsimp; ring
  have wide {b b' z : ℝ} (l : b ∈ Icc 0 z) (l' : b' ∈ Icc 0 z) := Icc_subset_Icc_left (neg_nonpos.2 (nonneg base)) (bound l l')
  have zero : IsConvex (0 : Deg H).1 := (convex P).Convex.zero_mem
  have above (i) : IsConvex ((C i).p.1 - ((1 / 2 : ℝ) • D.zeros (1, 1, 0, j) + (y / 2) • h.1 + (S.N (s i) - 1) • Z.1)) :=
    ((((cW (1, 1, 0, j)).const_mul one_half_pos.le).add (ch.const_mul (half_pos y0).le)).add base.1.convex).congr    fun _ => by rw [ep, eq, first]; dsimp; ring
  have unit (i) (b : ℝ) : IsConvex (b • ((u i).1 - ((1 - κ) • (D.zeros (⟨g, label⟩, ⟨g, label⟩, 0, j) + y • h.1 ∘ D.turn g) + (S.N (s i) - 1) • Z.1))) :=
    ((D.hull_sub (c.Θ.γ 0) (resGL n g.toGL • c.Θ.γ 0) (resGL n g.toGL • c.Θ.Φ j) (b * (1 - κ))).add (D.toModel.isPull.convex
      (.of_unit (Submodule.smul_mem _ (b * κ) (D.shtukas.units.unit (c.Θ.γ 0 - resGL n g.toGL • c.Θ.γ (term i))))))).congr fun _ => by rw [eu, D.zeros_first, Thetas.polar]; dsimp; ring
  have cU := (cW (⟨g, label⟩, ⟨g, label⟩, 0, j)).add (ch'.const_mul y0.le)
  have above' (i) := (unit i 1).add (cU.const_mul (sub_nonneg.2 mκ.2))
  have fixed {A} (deg : A ∈ Deg H) : ∃ k ≥ (1 : ℝ), ∀ i, IsConvex (k • (C i).p.1 - (A + S.N (s i) • Z.1)) := by
    obtain ⟨k, l, dom⟩ := ((eventually_ge_atTop 1).and ((am.smul y0).eventually ⟨A, deg⟩)).exists
    exact ⟨k, l, fun i => ((IsConvex.add dom.2 ((cZ i).const_mul (sub_nonneg.2 l))).add ((cW (1, 1, 0, j)).const_mul (zero_le_one.trans l))).congr fun _ => by
      rw [ep, eq, first]; dsimp; ring⟩
  have into (i) {A} (m : A ∈ Deg H) : A ∈ Deg (C i).H := by rwa [same]
  have k0 : 0 < 1 - κ := by linarith only [mκ.2]
  refine ⟨fun i => (C i).p + y • ⟨_, into i keeps⟩, ?_, ⟨fun p' more => ?_, ?_⟩, ?_, ⟨fun p' more => ?_, ?_⟩, fun p' more => ?_⟩
  · simp only [List.forall_mem_cons]
    have ample (i) : IsAmple (C i).A (u i) := let ⟨b, p, l⟩ := am'.smul (mul_pos k0 y0)
      ⟨b, p, (((IsConvex.add l (unit i 1)).add (cY i)).add ((cW (⟨g, label⟩, ⟨g, label⟩, 0, j)).const_mul k0.le)).congr fun p => by
        change (1 - κ) * y * (ExactTestTheory.relabel (D.turn g) h).1 p - b * H.1 p + _ + _ + _ = (u i).1 p - b * (C i).H.1 p
        rw [eh, congrArg (·.1 p) (same i)]; dsimp; ring⟩
    have ample' (i) := (C i).ample.add (show y • (⟨_, into i keeps⟩ : Deg (C i).H) ∈ _ from ch'.const_mul y0.le)
    obtain ⟨⟨k, -, l⟩, k', -, l'⟩ := And.intro (fixed ((Deg H).smul_mem (1 - κ) (add_mem (deg (⟨g, label⟩, ⟨g, label⟩, 0, j)) ((Deg H).smul_mem y keeps)))) (fixed ((Deg H).smul_mem y keeps))
    refine ⟨⟨isFixed_p, close polar base g g₂ _ (.head _) _ fun i => ⟨(C i).ample.nef, mem_of_eq_of_mem ?_ (wide ⟨y0.le, le_rfl⟩ ⟨le_rfl, y0.le⟩)⟩⟩,
      ⟨⟨ample, k, .of_forall fun i => .of_nef (ample i).nef ((((l i).add (unit i (-1))).add base.1.convex).congr fun _ => by dsimp; ring)⟩, close polar base g g₂ _ (.tail _ (.head _)) _ fun i =>
        ⟨(ample i).nef, have k := bound ⟨le_rfl, y0.le⟩ ⟨(mul_pos k0 y0).le, mul_le_of_le_one_left y0.le (sub_le_self _ mκ.1.le)⟩
          mem_of_eq_of_mem (y := (0 : ℝ) • h.1 + ((1 - κ) * y) • h.1 ∘ D.turn g - Z.1) (by simp only [eu, eq, map_sub]; module)
            ⟨(zero_sub _).ge.trans (sub_le_sub_right k.1 _), (sub_le_self _ (nonneg base)).trans k.2⟩⟩⟩,
      ⟨⟨ample', k' + 1, .of_forall fun i => .of_nef (ample' i).nef (((l' i).add (cZ i)).congr fun _ => by dsimp; ring)⟩,
        close polar base g g₂ _ (.head _) _ fun i => ⟨(ample' i).nef, mem_of_eq_of_mem ?_ (wide ⟨y0.le, le_rfl⟩ ⟨y0.le, le_rfl⟩)⟩⟩, nofun⟩ <;>
      simp only [Submodule.coe_add, Submodule.coe_smul, ep, eu, eq, map_sub] <;> module
  · exact deep_cast (deep_comp (s := s) (H := fun _ => H) (D' := (S.𝒵 <| s ·)) (main good.own a0 Δ0 am (by simpa using bound (b := 1) (b' := 0) (z := 1) (by simp) (by simp)) 1 one 0 le_rfl zero).1 lim (fun _ => subset_rfl) :) same et
      (.of_forall fun i => ⟨pol ch zero i, ((above i).add (more i)).congr fun _ => by dsimp [S']; ring⟩)
      (by positivity) w0 Δ₁.le
  · exact (lim.eventually small).mono fun i e => small_cast e.2 (same i) (cY i)
      ((((cW (1, 1, 0, j)).add (ch.const_mul y0.le)).add base.1.convex).congr fun _ => by rw [ep, eq, first]; dsimp; ring) (mul_pos ε0 two_pos).le ε₃
  · refine ignores D.shtukas c.Θ D.toModel (V := fun k i => ⟨_, into i (deg (1, 1, k, j))⟩) polar (edge polar) (fun _ _ => by simp [zeros, Thetas.div])
      (fun k => (fixed (deg (1, 1, k, j))).imp fun _ l => .of_forall fun i => .of_nef (cW _) (((l.2 i).add (cZ i)).congr fun _ => by dsimp; ring)) fun k b b0 l => ?_
    have rest := ((cW (1, 1, 0, j)).const_mul one_half_pos.le).add (ch.const_mul (half_pos y0).le)
    refine deep_cast (deep_comp (s := s) (H := fun _ => H) (D' := fun i => insert (b • D.zeros (1, 1, k, j)) (S.𝒵 (s i))) ((main good.own a0 Δ0 am (by simpa using bound (b := 1) (b' := 0) (z := 1) (by simp) (by simp)) 1 one ⟨_, deg (1, 1, k, j)⟩ le_sup_right (cW _)).2
      (1, 1, k, j) b b0 (((rest.add base.1.convex).add ((cW (1, 1, k, j)).const_mul (show 0 ≤ 1 - slack * b by grw [K₁, l, sub_self]))).congr fun _ => by dsimp [factor]; ring)
      ((S.top.eventually_ge_atTop 1).mono fun i z => forall_eq.2 ⟨smul_nonneg b0.le le_sup_right, b • ⟨_, deg (1, 1, k, j)⟩, rfl, ?_⟩)) lim (fun _ => subset_rfl) :) same et
      (.of_forall fun i => ⟨pol ch (cW _) i, (above i).congr fun _ => by dsimp [S']; ring⟩) (by positivity) w0 Δ₂.le
    exact Dom.more (Y := X.self) (h := ⟨_, deg (1, 1, k, j)⟩) (.refl ((cW _).const_mul b0.le)) (cW _) ((rest.add (base.1.convex.const_mul (sub_nonneg.2 z))).congr fun _ => by dsimp [S']; ring) (inv_pos.2 c₂).le
      (by rw [← mul_one (_ : ℝ)⁻¹, le_inv_mul_iff₀ c₂]; grw [K₂, l])
  · exact deep_cast (deep_comp (s := s) (H := fun _ => H) (D' := (S.𝒵 <| s ·)) (main (good.moved _ moves) a0 Δ0 am' (by simpa [eh] using bound (b := 0) (b' := 1) (z := 1) (by simp) (by simp)) ⟨g, label⟩ g₁ 0 le_rfl zero).1 lim
      (fun _ => subset_rfl) :) same et' (.of_forall fun i => ⟨pol am'.nef zero i,
        (((above' i).add (more i)).add (flat i).1).congr fun _ => by dsimp [S']; rw [eh]; dsimp; ring⟩) (by positivity) w0 Δ₁.le
  · exact (lim.eventually small).mono fun i e => small_cast e.2 (same i) (cY i) ((((unit i 1).add (cU.const_mul k0.le)).add (flat i).1).congr fun _ => by dsimp; ring) (mul_pos ε0 two_pos).le ε₃
  have sub {H'} {a b : Transport.Test H'} {a' b' : Transport.Test H} (e : H' = H) (p : a ≍ w • a') (q : b ≍ w • b') : a - b ≍ w • (a' - b') := by subst e; cases p; cases q; rw [smul_sub]
  exact deep_cast (deep_comp (s := s) (H := fun _ => H) (D' := (S.𝒵 <| s ·)) (main (good.difference moves Δ0.le ch am'.nef base.1.convex) ε0 (by positivity) (am.add am'.nef)
    (by simpa [eh] using bound (b := 1) (b' := 1) (z := 1) (by simp) (by simp)) 1 one 0 le_rfl zero).1 lim (fun _ => subset_rfl) :) same (fun i => sub (same i) (et i) (et' i))
    (.of_forall fun i => ⟨pol (h := h + ExactTestTheory.relabel (D.turn g) h) (am.add am'.nef).nef zero i,
      (((above i).add (more i)).add (ch'.const_mul (half_pos y0).le)).congr fun _ => by dsimp [S']; rw [eh]; dsimp; ring⟩) (by positivity) w0 Δ₃.le

end FormsAsCovers.Summit.Robustness.Whole.Data
