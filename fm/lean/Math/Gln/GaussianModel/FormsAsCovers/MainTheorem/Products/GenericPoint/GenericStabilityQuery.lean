import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.GenericSemistability

noncomputable section

namespace FormsAsCovers.Summit.Products.Generic

open GaussianFoundations.Laurent QuaternionForms Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage Finset Steps

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F} {q : ℕ}

theorem Site.IsModel.mono {S : Site W} {M 𝒯 T v w r s x} (h : S.IsModel M 𝒯 T v r) (near : ∀ τ ∈ 𝒯, |v τ - w τ| ≤ s) (p : 0 ≤ s) (l : r + s ≤ x) : S.IsModel M 𝒯 T w x :=
  ⟨fun a t p k => (h.1 a t p k).mono (by linarith), h.2.mono fun _ _ h =>
    ⟨h.1.mono (by linarith), fun τ m => (abs_sub_le ..).trans ((add_le_add (h.2 τ m) (near τ m)).trans l)⟩, by linarith [h.pos], h.family⟩

omit [NeZero d] in
theorem Site.eventually_growth (S : Site W) (M : Margins) (Z : W.Sub) {r} (p : 0 < r) : ∀ᶠ K : ℕ in atTop, 0 < K ∧
    |M.growth (S.g + S.L.up K) S.N Z - (excess S.L (S.g + Dir.one.by 1) (fun _ => Z) S.rel - M.l * excess S.L S.g (fun _ => Z) S.rel) * K| ≤ r * K := by
  have lim := (Grows.const (L := S.L) Z).tendsto (.const S.N)
  filter_upwards [((lim (S.g + Dir.one.by 1)).sub ((lim S.g).const_mul M.l)).eventually (eventually_abs_sub_lt _ p), eventually_gt_atTop 0] with K h K0
  rw [← mul_div_assoc, ← sub_div, div_sub' (by positivity), abs_div, Nat.abs_cast, div_lt_iff₀ (by positivity), add_right_comm, mul_comm (K : ℝ)] at h; exact ⟨K0, h.le⟩

omit [NeZero d] in
theorem _root_.FormsAsCovers.Summit.Products.Lat.Query.plain {𝒟 : Lat.Family W} {p L c} (s : Query 𝒟 p L q c) :
    W.plain.IsSystem (fun n => ⟨s.a n, _, s.u n⟩) (fun i => grid q (s.left i) 0 0) (fun j => grid q (s.right j) 0 0 + Dir.fast.by L.f + L.up s.k) 0 :=
  have h := s.isSystem 0
  ⟨h.left, fun j => ⟨by simp [grid, Leg.up], Frame.Tiny.congr ((h.right j).2.near_add (F.near_deg (L.up s.k))) (by simp [L.deg_up])⟩, h.zero,
    fun j i => (s.endo j i).imp_right fun ⟨e, v, h⟩ => ⟨e, v, trivial, h⟩⟩

omit [NeZero d] in
theorem _root_.FormsAsCovers.Summit.Products.Lat.Query.formula {𝒟 : Lat.Family W} {p L c g N} (s : Query 𝒟 p L q c) (h : W.plain.Formula g N) : W.plain.Formula g (s.solve N ⊔ N) :=
  .sup (sup_bot_eq (s.solve N) ▸ .solve s.plain (fun _ => .top (h.isDef.has.pos.add _)) fun _ => h.add _) h

variable (d) in
def Passes (r₁ q : ℕ) (A C₀ C : ℝ) : Prop := ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ δ > (0 : ℝ),
    ∃ δ₀ > (0 : ℝ), ∀ ζ₀ > (0 : ℝ), ∃ ζ > (0 : ℝ), ∀ η > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Lat.Frame ι X H} {W : Lat.Stage F}
      (S : Site W) {𝒦 : Filter ℕ} [𝒦.NeBot] {𝒯 : Finset _} {𝒟 c q'} {l m : ℝ} {𝓨 : ℕ → Set W.Sub} (s : ∀ a ≤ q, Finset (W.Scalar (Dir.one.by (1 - a / q)))), F.r₁ = r₁ →
      W.plain.Formula S.g S.N → S.g .slow = 1 → 𝒦 ≤ atTop → 0 < m → l ∈ Set.Icc (0 : ℝ) (3 * (d + 1)) → 𝒯.Nonempty →
      (∀ a l, (#(s a l) ≤ C₀ ∧ ∀ z ∈ s a l, z.IsMonomial) ∧ Rate 𝒦 (co S.L S.N (S.g + tick .one q a)) (C₀ * m)) → (∀ᶠ K in 𝒦, Regular q (S.g + S.L.up K) S.N (κ * m * K)) →
      (∀ s : Query 𝒟 S.p S.L q c, ∀ᶠ K in 𝒦, ∃ Y ∈ 𝓨 K, gap (S.g + S.L.up K) ↓(s.solve S.N ⊔ S.N) ↓Y ≤ κ * m * K) →
      (∀ τ ∈ 𝒯, F.Bounds (grid q 1 0 1) τ A ∧ ∀ᶠ K in 𝒦, letI M : Margins := ⟨q, C₀, ε, δ₀, ζ₀, 0, 0, 0, l⟩; letI G := S.g + S.L.up K
        M.IsStable τ (𝓨 K) G S.N (m * K) ∧ HasModels M (𝓨 K) (fun V => ∀ a l, torsion (s a l) (G + tick .one q a) V ≤ ε * (m * K)) G S.N (m * K)) →
      ∃ v, S.IsStable ⟨q, C, ε, δ, ζ, c, q', η, l⟩ 𝒯 𝒟 m v

set_option maxHeartbeats 1600000 in
variable (d) in
theorem eventually_isStable (r₁ : ℕ) (wide : side d (r₁ + 5) 0 + (r₁ + 5) < q) (A : ℝ) {C₀ : ℝ} (one : 1 ≤ C₀) : ∀ᶠ C : ℝ in atTop, Passes d r₁ q A C₀ C := by
  obtain ⟨C₁, one₁, model⟩ := exists_model d r₁ wide A
  have ev (x : ℝ) := eventually_ge_atTop x
  obtain ⟨Λ, Λ₁, Λ₂, Λ₃, Λ₄⟩ := ((ev (C₀ + 5)).and <| (ev (9 * (d + 1) + 5)).and <| (ev (1 + 2 ^ (r₁ + 1) * 4 * C₀)).and (ev (1 + 2 * (C₀ + 1) * C₀))).exists
  have Λ0 : 0 < Λ := by linarith
  filter_upwards [ev (C₁ * Λ + 1), ev (Λ + 1), ev (2 * C₀ + 2)] with C c₁ c₂ c₃ ε ⟨ε0, ε1⟩ δ δ0
  obtain ⟨δ₀, δ₀0, small⟩ := exists_pos_mul_lt (lt_min δ0 (mul_pos ε0 ε0)) 4
  refine ⟨δ₀, δ₀0, fun ζ₀ ζ₀0 => ?_⟩
  obtain ⟨ξ, ξ0, tiny⟩ := exists_pos_mul_lt (lt_min ζ₀0 δ₀0) (Λ * (q + 3))
  obtain ⟨k, many⟩ := exists_nat_gt (C₀ / ξ)
  refine ⟨(q + 3) * ξ / (k + 1), by positivity, fun η η0 => ⟨min (η / C₁) ξ, by positivity, ?_⟩⟩
  rintro P ι _ X H F W S 𝒦 _ 𝒯 𝒟 c q' l m 𝓨 s rfl hN slow top m0 ⟨l0, l1⟩ ⟨τ₀, some⟩ size regular query stable
  set M : Margins := ⟨q, C, ε, δ, (q + 3) * ξ / (k + 1), c, q', η, l⟩
  have pos : S.g.Pos := hN.isDef.has.pos; have q0 := wide.pos; have εm := mul_pos ε0 m0; have δm := mul_pos δ₀0 m0; have ξm := mul_pos ξ0 m0
  replace small := mul_le_mul_of_nonneg_right small.le m0.le; replace tiny := mul_le_mul_of_nonneg_right tiny.le m0.le
  rw [min_mul_of_nonneg _ _ m0.le, le_min_iff] at small tiny
  obtain ⟨e, he, e₁⟩ : ∃ e, (q + 3) * (ξ * m) = e ∧ ξ * m ≤ e := ⟨_, rfl, le_mul_of_one_le_left ξm.le (by norm_cast; omega)⟩
  have e0 := ξm.trans_le e₁
  have e₂ {x} (h : x ≤ Λ) : x * e ≤ ζ₀ * m ∧ x * e ≤ δ₀ * m := by grw [h, ← he]; constructor <;> linarith only [tiny]
  have e₃ : δ₀ * m ≤ ε * m := by linarith only [small, δm, mul_le_mul_of_nonneg_right ε1 εm.le]
  have e₄ := mul_le_mul_of_nonneg_right one εm.le; have e₅ := mul_le_mul_of_nonneg_right c₃ εm.le
  have first : S.g + tick .one q 0 = S.g := by simp
  have last : tick .one q q = Dir.one.by 1 := congrArg _ (div_self (by positivity))
  have rel a : IsFamily S.L (S.g + tick .one q a) S.rel := .const (hN.add _)
  have length a {r} := (S.row M a).length (r := r) (.const (.top (pos.add _))) (rel a) (by simp [slow])
  obtain ⟨γ₀, hγ₀, mean⟩ : ∃ γ, excess S.L (S.g + Dir.one.by 1) (fun _ => ⊤) S.rel - l * excess S.L S.g (fun _ => ⊤) S.rel = γ ∧
      ∀ᶠ K in 𝒦, ∀ τ ∈ 𝒯, |γ + ε * S.quotientTestSlope (grid q 1 0 1) S.N K τ| ≤ 2 * (δ₀ * m) := ⟨_, rfl, (eventually_all_finset _).2 fun τ k => by
    filter_upwards [(stable τ k).2, top (S.eventually_growth M ⊤ δm)] with K h ⟨K0, near⟩
    replace h := h.1.mean
    rw [Site.quotientTestSlope, ← mul_div_assoc, add_div' _ _ _ (by positivity), abs_div, Nat.abs_cast, div_le_iff₀ (by positivity)]
    simp only [Margins.growth, Margins.label, abs_le, M] at h near ⊢; constructor <;> linarith only [h, near]⟩
  obtain ⟨K₁, mean₁, whole⟩ := (mean.and (model S M (Z := S.N) (r := η / C₁ * m) (T := fun _ => S.rel) rfl rfl (stable · · |>.1) pos slow top (by positivity)
    (.of_forall fun _ => isLinear (hN.add _)) (regular.mono fun K h a t p l s k => (h a t p l s k).trans (by grw [min_le_left]))
    fun a _ => ⟨rel a, (Rate.const 0).mono (fun _ => gap_self.le) (by positivity)⟩)).exists
  refine ⟨S.quotientTestSlope (grid q 1 0 1) S.N K₁, fun a k => (S.row M a).le_of_within (.const (.top (pos.add _))) (rel a) (by simp [slow]) (((Grows.const ⊤).le_iff (rel a).2).1
    ((size a k).2.limit_le top ((Grows.const ⊤).tendsto (rel a).2 _))) (mul_lt_mul_of_pos_right (show C₀ < C by linarith) m0),
    whole.mono (by simp) le_rfl (by simp only [M]; field_simp; simp), fun τ k => ?_, fun u => ?_⟩
  · filter_upwards [length q e0, length 0 e0] with n a b
    filter_upwards [a, b] with i a b
    have U := S.unit_pos n i
    refine (le_of_eq_of_le (congrArg _ ?_) ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add a ((abs_mul l _).trans_le
      (mul_le_mul (abs_of_nonneg l0).le b (abs_nonneg _) l0)))) ((abs_mul _ (S.unit n i)).trans_le (mul_le_mul (mean₁ τ k) (abs_of_pos U).le (abs_nonneg _) (by positivity)))))).trans ?_
    · rw [← hγ₀, ← last]; conv_rhs => enter [2, 1, 1, 2]; rw [← first]
      simp only [Site.growth, Site.unit, Site.space, Pi.top_apply, GradedSubmodules.top_apply, M]; ring
    · refine le_of_eq_of_le (by simp only [Site.unit]; ring) (mul_le_mul_of_nonneg_right (show (l + 1) * e + 2 * (δ₀ * m) ≤ δ * m by
        linarith only [small, δm, e₂ (x := l + 1) (by linarith)]) U.le)
  have hY := u.formula hN
  obtain ⟨Z₁, J, lin, low, high, all⟩ := exists_trim (L := S.L) (q := q) (k := k) (.const hY) rel (.const _) (.const _) (fun _ => le_rfl) (fun _ => le_rfl) ξm fun a l =>
    ((size a l).2.limit_le top ((Grows.const ⊤).tendsto (rel a).2 _)).trans_lt (mul_assoc _ ξ m ▸ mul_lt_mul_of_pos_right ((div_lt_iff₀ ξ0).1 many) m0)
  choose! T fam inner outer using fun a l => (all a l).1
  have join {g T U r} (h : Within S.L g T U r) (l : r ≤ e) : Within S.L g (T · ⊔ S.N) (U · ⊔ S.N) e :=
    ((h.mono le_rfl (fun _ => le_sup_left) l).sup (.of_le fun _ => le_sup_right)).mono le_rfl le_rfl
  replace high : Within S.L S.g (fun _ => u.solve S.N ⊔ S.N) (fun _ => Z₁ ⊔ S.N) e :=
    high.mono le_rfl (fun _ => le_sup_left) (add_le_of_nonpos_of_le (((Grows.const _).le_iff (.const _)).2 (Within.of_le le_rfl)) he.le)
  replace low := low.sup (Within.of_le (T := S.rel) fun _ => le_sup_right)
  replace lin : ∀ᶠ K in atTop, IsLinear (S.g + S.L.up K) (Z₁ ⊔ S.N) := (eventually_ge_atTop J).mono fun K l =>
    ((lin.add (S.L.up (K - J))).cast (by rw [add_assoc, ← S.L.up_add, Nat.add_sub_cancel' l])).sup (isLinear (hN.add _))
  have shallow : ∀ᶠ K in 𝒦, Margins.IsShallow ⟨q, C₀, ε, δ₀, ζ₀, 0, 0, 0, l⟩ (𝓨 K) (S.g + S.L.up K) S.N (Z₁ ⊔ S.N) (m * K) := by
    filter_upwards [top lin, query u, top (Rate.add low high (2 * e) (by linarith))] with K (lin : IsLinear _ _) ⟨Y, mem, near⟩ h
    exact ⟨le_sup_right, ⟨Y, mem, ((gap_trans ..).trans (add_le_add h near)).trans (by
      grw [min_le_right, e₁, ← mul_assoc, ← (e₂ (x := 3) (by linarith)).1]; linarith only [])⟩, fun _ _ _ _ => (lin.jump _).trans_le (by positivity), fun a _ t k => by
        rw [grid_flat, ← add_assoc]
        exact ((lin.add _).sits (((div_lt_one (by positivity)).2 (Nat.cast_lt.2 k)).trans_le (le_add_right (le_add_right slow.ge)))).eq.trans_le (by positivity)⟩
  have growth := top (S.eventually_growth ⟨q, C₀, ε, δ₀, ζ₀, 0, 0, 0, l⟩ (Z₁ ⊔ S.N) δm)
  have tuple x := S.eventually_tuple (Z := Z₁ ⊔ S.N) (x := x) (Λ := C₀) (k := k) M (T := (T · · ⊔ S.N)) slow hN hY (fun _ => le_sup_right) l0 e0 (first.symm ▸ high : Within _ (S.g + _) _ _ _)
  simp only [show excess S.L (S.row M M.q).g = excess S.L (S.g + Dir.one.by 1) from congrArg _ (congrArg (S.g + ·) last), show excess S.L (S.row M 0).g = excess S.L S.g from congrArg _ first, M] at tuple
  dsimp only at growth; generalize excess S.L (S.g + Dir.one.by 1) (fun _ => Z₁ ⊔ S.N) S.rel - _ = γ at growth tuple
  obtain ⟨y, hy, y₁⟩ : ∃ y, y = γ + 2 * (C₀ * (ε * m)) + ε * m ∧ ε * m ≤ y := ⟨_, rfl, by
    obtain ⟨K, h, z, K0, near⟩ := ((stable τ₀ some).2.and (shallow.and growth)).exists
    linarith only [e₃, e₄, le_of_mul_le_mul_right (b := 0) (c := γ + δ₀ * m + C₀ * (ε * m)) (by linarith only [h.1.growth z, (abs_le.1 near).2]) (Nat.cast_pos.2 K0)]⟩
  have y0 := εm.trans_le y₁
  have good : ∀ᶠ K in 𝒦, Regular q (S.g + S.L.up K) (Z₁ ⊔ S.N) (Λ * y * K) ∧ ∀ a l, torsion (s a l) (S.g + S.L.up K + tick .one q a) (Z₁ ⊔ S.N) ≤ Λ * y * K := by
    filter_upwards [(stable τ₀ some).2, shallow, growth, top lin] with K h z ⟨_, near⟩ (lin : IsLinear _ _)
    obtain ⟨V, tors, linV, reg, gaps⟩ := h.2 z
    replace gaps a l := (gaps a l).trans (mul_le_mul_of_nonneg_left (show _ ≤ y * K by
      rw [hy]; linarith only [(abs_le.1 near).2, mul_le_mul_of_nonneg_right e₃ K.cast_nonneg, show 0 ≤ C₀ * (ε * m) * K by positivity]) (zero_le_one.trans one))
    refine ⟨fun a t p fit b lb => ((isIrregularityMeasure_koszul ..).le_add (N := V) (r := 2 * (C₀ * (y * K))) fun U => ?_).trans ?_, fun a l =>
      ((isIrregularityMeasure_torsion _).le_add (N := V) (r := C₀ * (y * K)) (Fin.forall_fin_two.2 ⟨by simpa using gaps a l, ?_⟩)).trans ?_⟩
    · rw [show S.g + S.L.up K + grid q a 0 b + #U • F.first.i.by (t / q) = S.g + S.L.up K + tick .one q (a + #U * t) + tick .slow q b by ext1 i; cases i <;> simp [grid]; ring]
      grw [(linV.add _).gap_slow_le (lin.add _) (le_add_right (le_add_right ((tick_le lb).trans slow.ge))), gaps _ (by grw [U.card_le_univ]; simpa)]
    · grw [reg a t p fit b lb, ← Λ₃, ← mul_assoc, y₁]; simp only [Fintype.card_finset, Fintype.card_fin]; push_cast; linarith only []
    · rw [add_assoc]; erw [tick_rest l, ← last]; exact gaps q le_rfl
    · grw [tors a l, (size a l).1.1, ← Λ₄, ← mul_assoc, y₁, Fintype.card_fin]; push_cast; linarith only []
  obtain ⟨K, round, z, ⟨K0, near⟩, mean₂, h⟩ := ((model S M (T := (T · · ⊔ S.N)) rfl rfl (stable · · |>.1) pos slow top (mul_pos Λ0 y0) lin (good.mono fun _ => And.left) fun a l =>
    ⟨(fam a l).sup (rel a), (Rate.add (join (outer a l) e₁) (join (inner a l) e₁)).mono (fun _ => le_rfl) (by
      linarith only [e₂ (x := 4) (by linarith), e₃, y₁, le_mul_of_one_le_left y0.le (show 1 ≤ Λ by linarith)])⟩).and <| shallow.and <| Eventually.and growth <| mean.and
      ((eventually_all_finset _).2 (stable · · |>.2))).exists
  refine ⟨γ, _, fun τ => S.quotientTestSlope (grid q 1 0 1) S.N K₁ τ - (S.quotientTestSlope (grid q 1 0 1) S.N K τ - S.quotientTestSlope (grid q 1 0 1) (Z₁ ⊔ S.N) K τ), show -(C * ε * m) ≤ γ by linarith only [hy, y0, e₅, εm],
    fun τ k => le_of_mul_le_mul_right ?_ (Nat.cast_pos.2 K0), round.mono (fun τ k => ?_) εm.le ?_, ?_⟩
  · have a := (h τ k).1.le z
    simp only [sub_sub_cancel, Site.quotientTestSlope, ← sub_div, Margins.label, M] at a ⊢
    rw [add_mul, mul_assoc ε, div_mul_cancel₀ _ (by positivity)]
    linarith only [a, (abs_le.1 near).2, mul_le_mul_of_nonneg_right small.1 K.cast_nonneg, mul_nonneg δm.le K.cast_nonneg]
  · rw [abs_le]; constructor <;> refine le_of_mul_le_mul_left ?_ ε0 <;> linarith only [abs_le.1 (mean₁ τ k), abs_le.1 (mean₂ τ k), small]
  · exact le_trans (by linarith only [y₁]) (mul_le_mul c₁ (show y ≤ γ + C * ε * m by linarith only [hy, e₅, εm]) y0.le (by linarith))
  refine (tuple (Λ * y) fun a l => ⟨(fam a l).sup (rel a), join (inner a l) e₁, join (outer a l) e₁, (all a l).2.imp fun _ => .imp_right fun h =>
    (h.sup (.of_le fun _ => le_sup_right)).mono le_rfl le_rfl, _, ?_, s a l, (size a l).1, ?_⟩).mono fun n h => h.mono fun i h V near => ?_
  · exact congrArg _ (tsub_eq_of_eq_add (by rw [← add_div, ← Nat.cast_add, Nat.sub_add_cancel l, div_self (by positivity)]))
  · exact ((Grows.const _).le_iff (.const _)).1 ((Rate.of_le (good.mono fun K h => add_right_comm S.g .. ▸ h.2 a l)).limit_le top ((Grows.const _).tendsto (.const _) _))
  have U := S.unit_pos n i; have scale {a b : ℝ} (h : a ≤ b) := mul_le_mul_of_nonneg_right h U.le
  obtain ⟨p, h⟩ := h V (by grw [near, ← he]; simp only [M]; apply le_of_eq; field_simp)
  have a := (e₂ (x := 3 * l + 5) (by linarith)).2
  refine ⟨by simp only [M]; linarith only [p, scale a, scale small.1, scale δm.le], fun b lb => (h b lb).trans (le_trans ?_
    (mul_le_mul c₂ (c := _ + y * S.unit n i) ?_ (add_nonneg p (mul_pos y0 U).le) (by linarith)))⟩
  · linarith only [mul_le_mul_of_nonneg_right (show C₀ ≤ Λ + 1 by linarith) p, scale ((e₂ Λ₁).2.trans (e₃.trans y₁))]
  · simp only [hy, M]; linarith only [scale (a.trans e₃), scale e₅]

end FormsAsCovers.Summit.Products.Generic
