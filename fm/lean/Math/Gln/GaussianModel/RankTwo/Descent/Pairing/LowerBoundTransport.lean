import Gln.GaussianModel.RankTwo.Descent.DirectImage.Basic
import Gln.GaussianModel.RankTwo.Descent.Frames.HullBase
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Main

namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Hulls Image

theorem rawHull_add_rankModulo_le {Ω : Lin} [Sited Ω] {k : SubField Ω} {N Z J : Ω.Sub Unit} {Λ : ℝ} (z : Z ≤ N) (j : k J) (l : 0 ≤ Λ) (A) :
    rawHull k Λ N A + exc Z J ≤ rawHull k Λ Z A + exc N J + Λ * exc J A := by
  suffices rawHull k Λ N A + exc Z J - exc N J - Λ * exc J A ≤ rawHull k Λ Z A by linarith
  refine le_rawHull fun K m => ?_
  have := exc_sup_eq_sub_of_le z J
  rw [sup_comm] at this
  linear_combination rawHull_le (N := N) (A := A) l (Class.sup _ m j) + excess_triangle₄ N (Z ⊔ J) (K ⊔ J) + excess_sup_right_le Z K J + this + Λ * excess_sup_le₂ K J A

variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin k} {Y : Presented k S}
  {M : Y.Meaning f} {T T₀ : Set Site} {N A : Ω.Sub Unit} {Z J : k.Sub Unit} {d e ε ε' h m θ Λ Λ' : ℝ}

theorem Presented.Copy.Side.Common.preHull_model_le {X t a} {C : Y.Copy X T₀} {O : C.Side f t a e} (c : O.Common M.Takes N A h ε J) (sub : Y.sites ∪ T ⊆ T₀)
    (dis : Disjoint Y.sites T) (n : On T N) (o : On T A) (z : On T Z) (le : Fun.const k Z ≤ up f N) (p : 0 < exc O.N O.A) (x : 0 < X.rank) (v : 0 < exc N A)
    (sp : M.SpansAt T A Z Λ' (m * exc N A / (1 - rk A))) (l : 0 ≤ Λ) :
    letI W := Maass.sys (up f O.N) (up f O.A) * X
    (W * Maass.sys (up f N) (up f A)).raw (consts k) (Λ * O.κ) ≤ (W * Maass.sys (Fun.const k Z) (up f A)).raw (consts k) (Λ * O.κ) +
      O.κ * exc O.N O.A * X.rank * exc N A * (h + Λ * ε - (m - Λ' * ε) + e * |m - Λ' * ε|) := by
  have κ := O.pos
  have := O.off; have := C.off; have := O.on_N; have := O.on_A; have := O.on_B; have := C.on_G; have := C.on_𝒜; have := Y.on_source
  have mul {P : (Fun k).Sub Unit} (_ : On T P) : Maass.sys (up f O.N) (up f O.A) * X * Maass.sys P (up f A) =
      Maass.sys (Fun.const k (Y.source ⊓ C.G) ⊓ (up f O.N ⊓ P)) (C.𝒜 ⊔ up f (O.A ⊔ A)) := by
    rw [mul_comm _ X, mul_assoc, sys_mul (S := O.T) (by placed) (by placed) (by placed) (by placed), Hom.map_sup]
    exact (congrArg (· * _) C.sys).symm.trans (sys_mul (S := Y.sites ∪ C.T) (by placed) C.on_𝒜 (by placed) (by placed))
  have kN : S.const O.N := by obtain ⟨B, b, e⟩ := O.box; exact (Sys.over_sys.1 (e ▸ Sys.Over.prod fun i _ => b.over i)).1
  have low := sp (C.T ∪ O.T) O.B (C.G ⊓ f (S.const.toLin O.N)) J _ (by placed) O.on_B
    (Class.inf _ (On.inl C.on_G) (On.inr ((Fun.const k).on_iff.1 (up_const f kN ▸ (up f).on O.on_N)))) c.right
  have key := rawHull_add_rankModulo_le (k := consts k) (J := Fun.const k J) (inf_le_inf_left (Fun.const k (Y.source ⊓ C.G)) (inf_le_inf_left (up f O.N) le))
    ⟨J, trivial, rfl⟩ (mul_nonneg l κ.le) (C.𝒜 ⊔ up f (O.A ⊔ A))
  have a0 : 0 < 1 - rk A := v.trans_le (by simpa [excess_of_ge₂] using excess_mono₃ (a := N) le_top (le_refl A))
  have e₁ : exc (Fun.const k (C.G ⊓ f (S.const.toLin O.N))) (Fun.map f (S.toFun O.B)) = O.ρ := by rw [Hom.map_inf, ← O.rank, fn_eq, up_const f kN]
  have e₂ : exc (Fun.const k (Y.source ⊓ C.G) ⊓ (up f O.N ⊓ Fun.const k Z)) (Fun.const k J) = exc (Y.source ⊓ Z ⊓ (C.G ⊓ f (S.const.toLin O.N))) J := by
    rw [up_const f kN, ← Hom.map_inf, ← Hom.map_inf, Emb.excess_hom_eq]; congr 1; ac_rfl
  rw [e₁, div_mul_cancel₀ _ a0.ne'] at low
  rw [e₂] at key
  obtain ⟨q, hq⟩ : ∃ q, Y.unit * O.ρ / (O.κ * exc O.N O.A * X.rank) = q := ⟨_, rfl⟩
  have near : (1 - q) * (m - Λ' * ε) ≤ e * |m - Λ' * ε| := by
    have := hq ▸ O.unit
    grw [le_abs_self ((1 - q) * _), abs_mul, abs_le.2 ⟨show -e ≤ 1 - q by linarith [this.2], by linarith [this.1]⟩]
  rw [div_eq_iff (by positivity)] at hq
  have co := c.corank
  have left := c.left
  simp only [fn_eq] at co left
  rw [Hom.map_inf (X := O.N)] at co
  rw [mul ((up f).on n), mul ((Fun.const k).on z), Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull]
  linear_combination key + low + co + Λ * O.κ * left + O.κ * exc O.N O.A * X.rank * exc N A * near - exc N A * (m - Λ' * ε) * hq

theorem tendsto_family_hull {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω (Fin 2)} {X : ℕ → Sys Ω} {a : ℝ} (x : V.family.Over X) (p : 0 < a) (l : 0 ≤ Λ) :
    Tendsto (fun n => V.hull (X n) (fun _ => a) Λ) (hyperfilter ℕ) (𝓝 (V.family.hullAt X (fun _ => a) Λ)) := by
  simpa [Variety.family] using Varieties.Volume.tendsto_term_hull (a := fun _ => a) x (fun _ => p) l

theorem hull_le_of_covers {Ω : Lin} [Tensor Ω] {V : Variety Ω (Fin 2)} {X Y : Sys Ω} {a : ℝ} (h : Sys.Covers V.const ε X Y) (x : X.Over V.const V.field)
    (y : Y.Over V.const V.field) (p : 0 < a) (l : 0 ≤ Λ) : V.hull Y (fun _ => a) Λ ≤ V.hull X (fun _ => a) Λ + ε * Λ := by
  have := V.pads_neBot p
  refine le_of_tendsto_of_tendsto (V.tendsto_pads a y l) ((V.tendsto_pads a x l).add_const _) ((V.pads_over a).mono fun q ⟨o, κ⟩ => ?_)
  dsimp only
  grw [(h.mul_left o).hull_le (by positivity)]; apply le_of_eq; field_simp

theorem exists_fixed_covers {T : Surf k} {X : Sys (Fun k)} (x : X.Over T.V.const T.V.field) (p : 0 < ε) :
    ∃ Y, T.Fixed Y ∧ Sys.Covers T.V.const ε X Y ∧ Sys.Covers T.V.const ε Y X := by
  obtain ⟨N, A, rfl⟩ : ∃ N A, sys N A = X := ⟨_, _, X.sys_source⟩
  have ⟨n, a, r⟩ := Sys.over_sys.1 x
  obtain ⟨B, (b : T.V.Subsheaf B), d₁, d₂, r'⟩ := ((mem_closure_iff_frequently.1 (T.dense a)).and_eventually
    ((ContinuousAt.eventually_lt (f := fun B => dist (N ⊓ B) (N ⊓ A)) (g := fun _ => ε / 2 * exc N A) (by fun_prop) (by fun_prop) (by simp [p, r])).and
    ((ContinuousAt.eventually_lt (f := fun B => dist (N ⊓ A) (N ⊓ B)) (g := fun B => ε / 2 * exc N B) (by fun_prop) (by fun_prop) (by simp [p, r])).and
    (ContinuousAt.eventually_lt (f := fun _ => 0) (g := fun B => exc N B) (by fun_prop) (by fun_prop) r)))).exists
  have y : T.Fixed (sys N B) := Surf.fixed_sys.2 ⟨n, b.1, r', Class.inf _ (Surf.subsheaf_const n) b⟩
  exact ⟨_, y, ((Sys.incl_sys le_rfl d₁.le (by rw [sub_self]; positivity)).covers T.rich y.isOver x).mono (by linarith),
    ((Sys.incl_sys le_rfl d₂.le (by rw [sub_self]; positivity)).covers T.rich x y.isOver).mono (by linarith)⟩

theorem eventually_computes {X P} {a : ℝ} (x : (family S f).Rational X) (o : Sys.Over P (S.surf.map f).V.const (S.surf.map f).V.field) (a0 : 0 < a) (l : 0 ≤ Λ)
    (p : 0 < ε) : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ᶠ n in hyperfilter ℕ, ∀ᶠ t in atTop, ∀ T₀ (O : Base S T₀ t a e),
    |((S.toMap f).sys (sys O.N O.A) * (X n * P)).hull (S.surf.map f).V.const (Λ * O.κ) / O.κ - (family S f).hullAt (X * fun _ => P) (fun _ => a) Λ| ≤ ε := by
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt p (2 + 2 * Λ)
  obtain ⟨P', r, c, c'⟩ := exists_fixed_covers o δ0
  have w := x.mul (Y := fun _ => P') r
  obtain ⟨D, d⟩ := Finite.exists_le ((family S f).deg (X * fun _ => P'))
  filter_upwards [S.eventually_base f a0 δ0 l (D + 1), eventually_mem_nhdsWithin] with e h (e0 : 0 < e)
  filter_upwards [x.over, eventually_all.2 fun i => w.over.eventually_tilt_le (i := i) (Λ := e⁻¹) (c := D + 1) (by positivity)
    ((w.over.tilt_le_of_nat (w.tilt_le i) (by positivity)).trans_lt (by linarith [d i])),
    Metric.tendsto_nhds.1 (tendsto_family_hull (x.over.mul (.of_forall fun _ => o)) a0 l) _ δ0]
    with n (x : (X n).Over (S.surf.map f).V.const (S.surf.map f).V.field) t (near : |(S.surf.map f).V.hull (X n * P) _ _ - _| < δ)
  filter_upwards [h _ (x.mul r.isOver) fun i => by rw [← mul_one e⁻¹, ← mul_one (D + 1)]; exact t i] with t h T₀ O
  have pad := (S.toMap f).over_sys (X := sys O.N O.A) (let ⟨_, b, e⟩ := O.box; e ▸ Sys.Over.prod fun i _ => b.over i)
  have κ := O.pos
  have le {A B : Sys (Fun k)} (c : Sys.Covers (S.surf.map f).V.const δ A B) :
      B.hull (S.surf.map f).V.const (Λ * O.κ) / O.κ ≤ A.hull (S.surf.map f).V.const (Λ * O.κ) / O.κ + δ * Λ := by
    grw [c.hull_le (by positivity)]; apply le_of_eq; field_simp
  have ⟨_, _⟩ := abs_le.1 (h T₀ O)
  have ⟨_, _⟩ := abs_le.1 near.le
  exact abs_le.2 ⟨by linarith [le ((c.mul_left x).mul_left pad), hull_le_of_covers (c'.mul_left x) (x.mul r.isOver) (x.mul o) a0 l],
    by linarith [le ((c'.mul_left x).mul_left pad), hull_le_of_covers (c.mul_left x) (x.mul o) (x.mul r.isOver) a0 l]⟩

theorem Presented.IsModel.transport {X} (x : M.IsModel d X) (p : 0 < ε) : ∃ η > 0, ∀ ⦃z T N A Z Λ' m P θ ε' Λ L⦄ ⦃a : ℚ⦄, 1 ≤ z → IsBox S z η (sys N A) →
    T.Countable → Disjoint Y.sites T → On T N → On T A → On T Z → Fun.const k Z ≤ up f N → M.SpansAt T A Z Λ' (m * exc N A / (1 - rk A)) →
    letI V := (S.surf.map f).V
    Sys.Over P V.const V.field → (∀ W : Sys (Fun k), W.Over V.const V.field → ∀ κ > 0,
      (W * sys (Fun.const k Z) (up f A)).raw V.const (Λ * κ) ≤ W.rank * exc N A * (θ * (W * P).hull V.const (L * κ) + ε' * κ)) →
    0 ≤ θ → 0 ≤ Λ → 0 ≤ L → 0 < a → a ≤ 1 → (family S f).hullAt (X * fun _ => (S.toMap f).sys (sys N A)) (fun _ => a) Λ + m ≤
      θ * (family S f).hullAt (X * fun _ => P) (fun _ => a) L + ε' + (z + a + d) ^ 2 + ε * (z ^ 2 + Λ + Λ') := by
  obtain ⟨η, η0, shares⟩ := x.shares
  refine ⟨η ε, η0 ε p, fun z T N A Z Λ' m P θ ε' Λ L a z1 ⟨B, b, eB⟩ ct dis oN oA oZ le sp oP dom θ0 l l' a0 a1 => le_of_forall_pos_le_add fun δ' p' => ?_⟩
  obtain ⟨δ, δ0, tiny⟩ := exists_pos_mul_lt p' (2 + θ)
  have v : (sys N A).Over S.const ⊤ := eB ▸ Sys.Over.prod fun i _ => b.over i
  have a0' : (0 : ℝ) < a := by positivity
  obtain ⟨e, ⟨e0, small⟩, b₁, b₂⟩ := ((eventually_mem_nhdsWithin.and (Varieties.Volume.eventually_mul_lt |m - Λ' * ε| δ0)).and
    ((eventually_computes x.rational ((S.toMap f).over_sys v) a0' l δ0).and (eventually_computes x.rational oP a0' l' δ0))).exists
  obtain ⟨n, ⟨b₁, b₂⟩, (o : (X n).Over (S.surf.map f).V.const (S.surf.map f).V.field), h⟩ := ((b₁.and b₂).and (Eventually.and x.rational.over
    (shares a a0 a1 e e0 {(sys N A, (z + a + d) ^ 2 + ε * z ^ 2, ε)} (by
      simp only [Finset.mem_singleton, forall_eq]
      exact ⟨p, z, z1, le_rfl, B, b.mono (le_mul_of_one_le_right (η0 ε p).le z1) le_rfl, eB⟩)))).exists
  obtain ⟨t, b₁, b₂⟩ := (b₁.and b₂).exists
  obtain ⟨C, h⟩ := h (Y.sites ∪ T) (Y.countable.union ct) Set.subset_union_left
  obtain ⟨O, h⟩ := h t
  have pad : (sys O.N O.A).Over S.const ⊤ := let ⟨_, b, e⟩ := O.box; e ▸ Sys.Over.prod fun i _ => b.over i
  have sub : T ⊆ (Y.sites ∪ T) \ Y.sites := fun _ m => ⟨.inr m, dis.notMem_of_mem_right m⟩
  obtain ⟨J, c⟩ := h _ (Finset.mem_singleton_self _) N A (On.mono oN sub) (On.mono oA sub) rfl
  have κ := O.pos; have r₁ := (Sys.over_sys.1 pad).2.2; have r₂ := o.pos; have r₃ := (Sys.over_sys.1 v).2.2
  suffices ((S.toMap f).sys (sys O.N O.A) * (X n * (S.toMap f).sys (sys N A))).hull (S.surf.map f).V.const (Λ * O.κ) / O.κ ≤
      θ * (((S.toMap f).sys (sys O.N O.A) * (X n * P)).hull (S.surf.map f).V.const (L * O.κ) / O.κ) + ε' + (z + a + d) ^ 2 + ε * (z ^ 2 + Λ + Λ') - m + δ by
    linear_combination this + (abs_le.1 (b₁ _ O.toBase)).1 + θ * (abs_le.1 (b₂ _ O.toBase)).2 + tiny.le
  have key := c.preHull_model_le subset_rfl dis oN oA oZ le r₁ r₂ r₃ sp l
  have := dom _ (((S.toMap f).over_sys pad).mul o) _ κ
  simp only [S.toMap_sys, show ∀ A, Fun.map f (S.toFun A) = up f A from fn_eq f, ← mul_assoc, consts, ← (S.surf.map f).const_eq] at this key ⊢
  rw [Sys.hull_eq_div (_ * sys _ _)]
  simp only [Sys.rank_mul, Sys.rank_sys, Emb.excess_hom_eq] at this ⊢
  grw [key, this, mul_comm e, small]
  apply le_of_eq; field_simp; ring

end RankTwoForms.Descent
