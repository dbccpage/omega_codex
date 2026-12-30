import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.GenericStabilityQuery
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.UniformRowBound

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Products.Generic

open GaussianFoundations.Laurent QuaternionForms Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage Finset Steps

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F} {q : ℕ} {M : Margins}
  {g e : Lat.Point} {N Z : W.Sub} {𝓨 : Set W.Sub} {m : ℝ}

theorem isShallow (lin : IsLinear g Z) (slow : g .slow = 1) (le : N ≤ Z) (near : ∃ Y ∈ 𝓨, gap g ↓Z ↓Y ≤ M.ζ * m) : M.IsShallow 𝓨 g N Z m :=
  have pos := (gap_nonneg ..).trans near.choose_spec.2
  ⟨le, near, fun _ _ _ _ => (lin.jump _).trans_le pos, fun a _ t k => by
    rw [grid_flat, ← add_assoc]
    exact ((lin.add _).sits (((div_lt_one (Nat.cast_pos.2 k.pos)).2 (Nat.cast_lt.2 k)).trans_le (le_add_right slow.ge))).eq.trans_le pos⟩

variable (M) in
def Maps (τ : ι → Transport.Test H) (σ : W.Endo e) (g : Lat.Point) (N : W.Sub) (m : ℝ) : Prop := ∃ 𝓨 𝓩 Good, (M.IsStable τ 𝓨 g N m ∧ HasModels M 𝓨 Good g N m) ∧ M.IsStable τ 𝓩 (g + e) N m ∧
  M.IsShallow 𝓨 g N (σ.pull N) m ∧ M.IsShallow 𝓨 g N N m ∧ M.IsShallow 𝓩 (g + e) N (σ.push ⊤ ⊔ N) m ∧ M.IsShallow 𝓩 (g + e) N N m ∧ ∀ a ≤ M.q, exc (g + tick .one M.q a) ↓⊤ ↓N ≤ M.C * m

variable (d) in
theorem exists_numbers (r q : ℕ) (pos : 0 < q) : ∃ c : ℕ, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Lat.Frame ι X H}, F.r₁ = r →
    letI w := grid q 1 0 1; F.cost w ≤ c ∧ 3 * F.ruleNearThresholdCost w ≤ c ∧ #(F.wideBox w) ≤ c := by
  obtain ⟨⟨_, ρ, ν, costs⟩, c, cost⟩ := And.intro (cost_exists_constants_of_span_eq d (r + 5)) (cost_exists_constant_of_span_eq d (r + 5))
  refine ⟨c + 3 * (ρ * ν) + (2 * centreOf d (r + 5) + (r + 5) + 1) ^ Fintype.card Dir, ?_⟩
  rintro _ _ _ _ _ F rfl
  have span := F.span_flat (q := q) (a := 1) (s := 1)
  refine ⟨by rw [cost span]; omega, by simp only [Frame.ruleNearThresholdCost, costs span]; omega, le_add_left ((Fintype.card_piFinset _).trans_le (prod_le_pow_card _ _ _ fun _ _ => card_image_le.trans ?_))⟩
  rw [card_range, show F.centre _ = centreOf d (F.span (grid q 1 0 1)) from rfl, span]

set_option maxHeartbeats 1000000 in
variable (d) in
theorem exists_balance (r₁ : ℕ) (wide : side d (r₁ + 5) 0 + (r₁ + 5) < q) (A : ℝ) {C₀ : ℝ} (one : 1 ≤ C₀) : ∃ C ≥ (1 : ℝ), ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H}
    {F : Lat.Frame ι X H} {W : Lat.Stage F} {e} {σ : W.Endo e} {τ g N} {ε ζ l m : ℝ}, letI M : Margins := ⟨q, C₀, ε, ε * ε, ζ, 0, 0, 0, l⟩; F.r₁ = r₁ → F.Bounds (grid q 1 0 1) τ A →
    ε ∈ Set.Ioc 0 1 → 0 < m → IsLinear g N → g .slow = 1 → e .slow = 0 → Maps M τ σ g N m → letI γ := M.growth g (σ.pull N) ⊤
    Regular q g (σ.pull N) (C * (ε * m)) ∧ |γ| ≤ C * (ε * m) ∧ |γ + ε * M.label τ g (σ.pull N) ⊤| ≤ ε * (C * (ε * m)) := by
  obtain ⟨c, numbers⟩ := exists_numbers d r₁ q wide.pos
  have C0 := zero_le_one.trans one
  obtain ⟨C₁, p₁, l₁⟩ := exists_ge_ge 0 (1 + c * |A| * (C₀ * C₀ + c * (2 * C₀)) + 2 * C₀)
  obtain ⟨C, c₁, c₂, c₃, c₄⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop (1 + 2 ^ (r₁ + 1) * 4 * C₀ * C₁)).and ((eventually_ge_atTop (C₁ + C₀)).and
    (eventually_ge_atTop (2 + c * |A| * (2 * (C₀ * C₁) + C₀ * C₀)))))).exists
  refine ⟨C, c₁, ?_⟩
  rintro P ι _ X H F W e σ τ g N ε ζ l m rfl b ⟨ε0, ε1⟩ m0 lin slow flat ⟨𝓨, 𝓩, _, ⟨first, models⟩, second, ker, low, im, next, size⟩
  obtain ⟨cost, base, card⟩ := numbers (F := F) rfl
  have pos := lin.pos; have εm := mul_pos ε0 m0; have A0 := b.nonneg; have linZ := (lin.add e).pull pos σ flat; have q0 := wide.pos
  have scale {a b : ℝ} (h : a ≤ b) := mul_le_mul_of_nonneg_right h εm.le
  rw [abs_of_nonneg A0] at l₁ c₄
  have rank {g} (k : IsLinear g N) : exc (g + e) ↓(σ.push ⊤ ⊔ N) ↓N = exc g ↓⊤ ↓(σ.pull N) := by
    rw [principal_sup, excess_sup_left₂, sup_idem, excess_eq_zero_of_le le_rfl, add_zero, ← Endo.map_principal, (IsLinear.top k.pos).part.excess_map_eq_comap_of_isTame (k.add e).part k.pos, Endo.comap_principal]
  have chain g : exc g ↓(σ.pull N) ↓N = exc g ↓⊤ ↓N - exc g ↓⊤ ↓(σ.pull N) := by simp only [excess_eq_size_sub_size_of_le (down_mono le_top), excess_eq_size_sub_size_of_le (down_mono ker.le)]; ring
  set M : Margins := ⟨q, C₀, ε, ε * ε, ζ, 0, 0, 0, l⟩
  have same : M.growth (g + e) N (σ.push ⊤ ⊔ N) = M.growth g (σ.pull N) ⊤ := by rw [Margins.growth, add_right_comm]; exact congrArg₂ (· - l * ·) (rank (lin.add _)) (rank lin)
  have rest : M.growth g N (σ.pull N) = M.growth g N ⊤ - M.growth g (σ.pull N) ⊤ := by linear_combination (norm := (simp only [Margins.growth, M]; ring)) chain (g + Dir.one.by 1) - l * chain g
  have self g : M.growth g N N = 0 := by simp [Margins.growth, excess_eq_zero_of_le]
  have f₀ := (first.fault low).1; have f₁ := (second.fault next).1
  rw [self, zero_add] at f₀ f₁
  have whole : |M.label τ g N ⊤| ≤ c * A * (0 + C₀ * (C₀ * 1 * m) + c * (2 * (C₀ * m))) := (b.near ..).trans <| by
    have : apart (grid q 1 0 1) g ⊤ N ≤ c * (2 * (C₀ * m)) := (sum_le_card_nsmul _ _ (2 * (C₀ * m)) fun o k => by
      obtain ⟨a, la, b, -, u, lu, rfl⟩ := mem_box k
      rw [show F.centre _ = centreOf d (F.span (grid q 1 0 1)) from rfl, F.span_flat] at la lu; rw [side, start] at wide
      rw [mul_zero, grid_flat, ← add_assoc]
      grw [(IsLinear.top (pos.add _)).gap_slow_le (lin.add _) (le_add_right ((tick_le (by omega)).trans slow.ge)), gap, excess_eq_zero_of_le (down_mono le_top), add_zero, size a (show a ≤ q by omega)]).trans
        (by grw [nsmul_eq_mul, card])
    grw [irregularity_top_eq_zero pos, f₀, this]; simp only [M]; gcongr
  have top : M.growth g N ⊤ + 2 * (C₀ * (ε * m)) ≤ C₁ * (ε * m) := by
    linarith only [show _ ≤ ε * ε * m from (abs_le.1 first.mean).2, mul_le_mul_of_nonneg_left (abs_le.1 whole).1 ε0.le, scale l₁, scale ε1, show M.ε * M.label τ g N ⊤ = ε * _ from rfl]
  have x : -(C₀ * ε * m) ≤ _ := first.growth ker; have y : -(C₀ * ε * m) ≤ _ := second.growth im
  have up₁ : M.C * (M.growth g N (σ.pull N) + M.C * M.ε * m) ≤ C₀ * (C₁ * (ε * m)) := mul_le_mul_of_nonneg_left (show _ + C₀ * ε * m ≤ _ by linarith only [top, y, same, rest]) C0
  have up₂ : M.C * (M.growth (g + e) N (σ.push ⊤ ⊔ N) + M.C * M.ε * m) ≤ C₀ * (C₁ * (ε * m)) := mul_le_mul_of_nonneg_left (show _ + C₀ * ε * m ≤ _ by linarith only [top, x, same, rest]) C0
  refine ⟨fun a t p fit u lu => ?_, abs_le.2 ⟨by linarith only [y, same, scale c₃, scale p₁], by linarith only [x, rest, top, scale c₃, scale C0]⟩, ?_⟩
  · obtain ⟨V, -, linV, reg, gaps⟩ := models ker
    refine ((isIrregularityMeasure_koszul ..).le_add (N := V) (r := 2 * (C₀ * (C₁ * (ε * m)))) fun U => ?_).trans ?_
    · rw [show g + grid q a 0 u + #U • F.first.i.by (t / q) = g + tick .one q (a + #U * t) + tick .slow q u by ext1 i; cases i <;> simp [grid]; ring]
      grw [(linV.add _).gap_slow_le (linZ.add _) (le_add_right ((tick_le lu).trans slow.ge)), (gaps (a + #U * t) (by grw [U.card_le_univ]; simpa)).trans up₁]
    grw [reg a t p fit u lu, ← c₂]; simp only [Fintype.card_finset, Fintype.card_fin, M]; push_cast; linarith only []
  have iso : |M.label τ (g + e) N (σ.push ⊤ ⊔ N) - M.label τ g (σ.pull N) ⊤| ≤ c * A * (C₀ * (C₁ * (ε * m)) + 0 + C₀ * (C₀ * ε * m) + C₀ * (C₁ * (ε * m))) := by
    have := b.iso σ g ⊤ N
    rw [top_inf_eq, irregularity_top_eq_zero pos] at this; refine this.trans ?_
    grw [(first.fault ker).1.trans up₁, (second.fault im).1.trans up₂, f₁]; simp only [M]; gcongr; exact mod_cast base
  have a := first.le ker; have z := second.le im; have mean := abs_le.1 first.mean
  replace iso := (abs_le.1 iso).imp (mul_le_mul_of_nonneg_left · ε0.le) (mul_le_mul_of_nonneg_left · ε0.le)
  rw [rest] at a; rw [same] at z; grw [← c₄]
  generalize M.growth g N ⊤ = u, M.growth g (σ.pull N) ⊤ = v at *
  simp only [Margins.label, M] at a z mean iso ⊢; rw [abs_le]; constructor <;> linarith only [a, z, mean, iso, mul_pos ε0 εm]

variable (d) in
def Balances (r₁ q : ℕ) (A C₀ C : ℝ) : Prop := ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Lat.Frame ι X H} {W : Lat.Stage F} (S : Site W) {𝒦 : Filter ℕ} [𝒦.NeBot]
  {𝒯 : Finset _} {e} {σ : W.Endo e} {c q'} {ε δ ζ ζ₀ η l m : ℝ}, F.r₁ = r₁ → W.plain.Formula S.g S.N → S.g .slow = 1 → e .slow = 0 → 𝒦 ≤ atTop → ε ∈ Set.Ioc 0 1 → 0 < m → 0 ≤ l → 𝒯.Nonempty →
  (∀ τ ∈ 𝒯, F.Bounds (grid q 1 0 1) τ A ∧ ∀ᶠ K in 𝒦, Maps ⟨q, C₀, ε, ε * ε, ζ₀, 0, 0, 0, l⟩ τ σ (S.g + S.L.up K) S.N (m * K)) → S.IsNeutral ⟨q, C, ε, δ, ζ, c, q', η, l⟩ 𝒯 (σ.pull S.N) m

variable (d) in
theorem eventually_balances (r₁ : ℕ) (wide : side d (r₁ + 5) 0 + (r₁ + 5) < q) (A : ℝ) {C₀ : ℝ} (one : 1 ≤ C₀) : ∀ᶠ C : ℝ in atTop, Balances d r₁ q A C₀ C := by
  obtain ⟨⟨C₁, one₁, model⟩, C₂, one₂, balance⟩ := And.intro (exists_model d r₁ wide A) (exists_balance d r₁ wide A one)
  filter_upwards [eventually_ge_atTop (C₂ + 1), eventually_ge_atTop (C₁ * C₂ + (C₂ + 1))] with C c₁ c₂
  rintro P ι _ X H F W S 𝒦 _ 𝒯 e σ c q' ε δ ζ ζ₀ η l m rfl hN slow flat top mem m0 l0 ⟨τ₀, some⟩ maps
  have pos : S.g.Pos := hN.isDef.has.pos; have q0 := wide.pos; have ε0 := mem.1; have εm := mul_pos ε0 m0
  have hZ : W.plain.Formula S.g (σ.pull S.N) := .pull flat trivial pos (hN.add e)
  have all τ k := ((maps τ k).2.and (top (eventually_gt_atTop 0))).mono fun K ⟨h, (_ : 0 < K)⟩ =>
    balance rfl (maps τ k).1 mem (by positivity) (isLinear (hN.add _)) (by simpa [Leg.up]) flat h
  have first : S.g + tick .one q 0 = S.g := by simp
  have last : tick .one q q = Dir.one.by 1 := congrArg _ (div_self (by positivity))
  obtain ⟨K, round, each, K0, near⟩ := ((model S ⟨q, C, ε, δ, ζ, c, q', η, l⟩ (Z := σ.pull S.N) (r := C₂ * (ε * m)) (T := fun _ _ => σ.pull S.N) rfl rfl (maps · · |>.1) pos slow top (by positivity)
    (.of_forall fun _ => isLinear (hZ.add _)) ((all τ₀ some).mono fun K h => by simpa only [mul_assoc] using h.1)
    fun a _ => ⟨.const (hZ.add _), (Rate.const 0).mono (fun _ => gap_self.le) (by positivity)⟩).and (((eventually_all_finset _).2 all).and
      (top (Site.eventually_growth ⟨S.p, S.L, σ.pull S.N, S.g⟩ ⟨q, C₀, ε, ε * ε, ζ₀, 0, 0, 0, l⟩ ⊤ (mul_pos ε0 εm))))).exists
  replace K0 : (0 : ℝ) < K := mod_cast K0
  have scale {a b : ℝ} (h : a ≤ b) := mul_le_mul_of_nonneg_right h (mul_pos εm K0).le
  dsimp only at near; generalize eq : excess S.L (S.g + Dir.one.by 1) (fun _ => (⊤ : W.Sub)) _ - _ = γ at near; rw [abs_le] at near
  refine ⟨γ, abs_le.2 ?_, round.mono (s := (C₂ + 1) * (ε * m)) (fun τ k => ?_) (by positivity) (by dsimp only; grw [← c₂]; exact le_of_eq (by ring)), fun r r0 => ?_⟩
  · constructor <;> refine le_of_mul_le_mul_right ?_ K0 <;> dsimp only <;> linarith only [near, abs_le.1 (each τ₀ some).2.1, scale c₁, scale mem.2]
  · have h := abs_le.1 (each τ k).2.2
    dsimp only [Margins.label, Site.quotientTestSlope] at h ⊢
    rw [div_sub_div _ _ K0.ne' ε0.ne', abs_div, abs_of_pos (mul_pos K0 ε0), div_le_iff₀ (mul_pos K0 ε0), abs_le]; constructor <;> linarith only [h, near]
  have length a := (S.row ⟨q, C, ε, δ, ζ, c, q', η, l⟩ a).length (r := r / (1 + l)) (.const (.top (pos.add _))) (.const (hZ.add _)) (by simp [slow]) (by positivity)
  filter_upwards [length q, length 0] with n a b
  filter_upwards [a, b] with i a b
  refine (le_of_eq_of_le (congrArg _ ?_) ((abs_sub _ _).trans (add_le_add a ((abs_mul l _).trans_le (mul_le_mul (abs_of_nonneg l0).le b (abs_nonneg _) l0))))).trans_eq (by simp only [Site.unit]; field_simp)
  rw [← eq, ← last, show excess (W := W) S.L S.g = excess S.L (S.g + tick .one q 0) by rw [first]]
  simp only [Site.unit, Site.space, Pi.top_apply, GradedSubmodules.top_apply]; ring

end FormsAsCovers.Summit.Products.Generic
