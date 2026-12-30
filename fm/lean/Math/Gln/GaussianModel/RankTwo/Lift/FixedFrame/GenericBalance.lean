import Gln.GaussianModel.RankTwo.Lift.FixedFrame.FrameModel
import Gln.GaussianModel.RankTwo.Heights.Frames.BalancedSystems

set_option maxHeartbeats 1000000
noncomputable section
namespace RankTwoForms.Lift.Fixed
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass Filter Topology ValuedField Heights MeasureTheory

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {Λ σ θ e ξ γ δ π : ℝ}

theorem exists_balancing (frames : 𝓛.HasFrames) (l : 1 ≤ Λ) (s : 0 < σ) (t : 0 < θ) (x : 0 < ξ) (g : 0 < γ) : ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ z in 𝓝[>] 0, ∀ y > 0,
    ∃ seed, Plain γ γ 0 seed ∧ Member.total seed ≤ 1 ∧ ∀ a s, (∀ i, a i ∈ Set.Icc σ Λ) → Plain (99 * δ) δ a s →
      𝓛.Balances y z θ ξ (a 0 * a 1) (Heights.prod S j (seed + s)) := by
  obtain ⟨η, ⟨η₀, η₁⟩, ⟨-, η₂⟩, -, η₃⟩ := ((eventually_small (1 / 2)).and ((eventually_small ξ).and (eventually_small (min σ θ / (Λ + 1))))).exists
  rw [le_div_iff₀ (by positivity), le_min_iff] at η₃
  obtain ⟨ζ, ζ₀, ζ₁, h⟩ := frames.coarse.exists η₀ η₁
  obtain ⟨r, r₀, r₁, r₂, r₃⟩ : ∃ r ≥ ζ⁻¹, 1 ≤ r ∧ 1 ≤ r.log ∧ (1 + r.log) / r ≤ ζ / 8 :=
    ⟨_, le_max_left .., skew_small (ζ := (ζ / 8) ^ 2 / 4) (le_max_right ..) (by linarith) (by linarith)⟩
  obtain ⟨c, ⟨c₀, c₁⟩, -, c₂⟩ := ((eventually_small (ζ * (Λ + 1) / r.log)).and (eventually_small (min γ 1 / (18 * r.log)))).exists
  rw [le_div_iff₀ (by positivity)] at c₁ c₂
  rw [le_min_iff] at c₂
  have c₃ := mul_le_mul_of_nonneg_left r₂ c₀.le
  have c₄ := mul_le_mul_of_nonneg_right (ζ₁.trans η₁) c₀.le
  filter_upwards [h (Λ + 1) (by positivity) r r₀ c c₀ c₁, eventually_small (ζ * c / 198)] with δ h ⟨δ₀, δ₁⟩
  filter_upwards [h] with z h y y₀
  obtain ⟨d, h, d₀, d₁⟩ := ((h y y₀).and (eventually_small δ)).exists
  obtain ⟨n, n₁, n₂⟩ : ∃ n : ℕ, c ≤ n * d ∧ n * d ≤ 2 * c :=
    ⟨⌈c / d⌉₊, (div_le_iff₀ d₀).1 (Nat.le_ceil _), by grw [(Nat.ceil_lt_add_one (by positivity)).le]; field_simp; linarith⟩
  have p := plain_square (n := n) (ζ := ζ * c / 2) ⟨d₀, d₁⟩ r₁ r₃ (by grw [n₂]; linarith)
  refine ⟨_, (p.near fun _ => by simp only [Pi.zero_apply]; grind).mono le_rfl (by linarith),
    (p.total_le (L := r.log) (by positivity) fun m i => (skew_blocks d₀ r₁ m i).le).trans (by nlinarith), fun a s m q => ?_⟩
  have ⟨_, _⟩ := And.intro (‹0 < σ›.trans_le (m 0).1) (‹0 < σ›.trans_le (m 1).1)
  refine ((h _ _ n (fun i => by simp only [Pi.add_apply]; grind [m i]) ((p.add q).mono (by linarith)) n₁ (Multiset.le_add_right ..)).raise (τ := 0)
    (μ' := a 0 * a 1) ?_ (q := by simp only [Pi.add_apply]; positivity)).mono η₃.2 (by linarith)
  simp only [Pi.add_apply, sub_zero, one_mul]
  gcongr <;> linarith

theorem exists_multiplies (links : 𝓛.HasMultipliers) (l : 1 ≤ Λ) (t : θ ∈ Set.Ioc 0 1) (x : 0 < e) (q : 0 < π) : ∃ ζ > 0, ∀ᶠ γ in 𝓝[>] 0, ∀ a s s' D D' b,
    (∀ i, a i ∈ Set.Icc 0 Λ) → Plain (100 * γ) γ a s → Plain (100 * γ) γ a s' → Degrees S j (fun _ => 99 * γ) D → Degrees S j (fun _ => 99 * γ) D' →
    Degrees S j (fun _ => γ) b → ∀ᶠ p in bases S j γ, 𝓛.Likely π fun u =>
      (∀ Y, 𝓛.Reduces u (p.1 * b * D * Heights.prod S j s) Y → Y.BalancedAt 𝓛.Q.w 1 ζ (a 0 * a 1 * p.2)) →
        Multiplies 𝓛 u θ e ζ (a 0 * a 1) (p.1 * b, p.2) D D' s s' := by
  have _ := t.1
  obtain ⟨η, ⟨η₀, η₁⟩, ⟨-, η₂⟩, -, η₃⟩ := ((eventually_small (1 / 2)).and ((eventually_small π).and (eventually_small (e * θ / (2 * Λ ^ 3))))).exists
  rw [le_div_iff₀ (by positivity)] at η₃
  obtain ⟨ζ, ζ₀, -, h⟩ := Moderate.exists links η₀ η₁
  obtain ⟨z, h, z₀ : 0 < z⟩ := ((h Λ (by positivity)).and self_mem_nhdsWithin).exists
  refine ⟨ζ, ζ₀, ?_⟩
  filter_upwards [h, eventually_small (z / 2), eventually_small (ζ * Λ / 100)] with γ h ⟨_, _⟩ ⟨_, _⟩ a s s' D D' b m p p' d d' k
  filter_upwards [k.tendsto_bases (z := γ) (z' := z) (by linarith) <| h a (cond · s s') (cond · D D') {1} m (Bool.rec (p'.mono (by linarith)) (p.mono (by linarith)))
    (Bool.rec (d'.mono fun _ => by linarith) (d.mono fun _ => by linarith)), Heights.eventually_isUpperBaseAt ∅] with O h o
  refine (h.of_le η₂).mono fun u h bal M F X T c i f x _ _ bal' => ?_
  obtain ⟨G, A, g, link, h⟩ := h (cond · (F.space u) (X.space u)) (Bool.rec ⟨x.1.space u, x.3 u⟩ ⟨f.1.space u, f.3 u⟩) (by dsimp only [cond]; sites)
    (T \ F.sites ∪ M.sites) ((c.mono Set.sdiff_subset).union i.1.countable) (fun k => by cases k <;> dsimp only [cond] <;> sites)
  obtain ⟨⟨g₁, d₁⟩, ⟨g₂, d₂⟩, ⟨_, -⟩, ⟨_, -⟩, _⟩ := And.intro (g true) (And.intro (g false) (And.intro (m 0) (And.intro (m 1) o.pos)))
  obtain ⟨R, r, share, fills⟩ := h 1 (by simp) 0 (M.space u) .one (fun _ => by simp; positivity) ⟨i.1.space u, (i.reduces u).isLattice⟩ Set.subset_union_right
    (Bool.rec (by simpa using bal'.mono l le_rfl) (by simpa using (bal _ (by simpa using (i.mul f).reduces u)).mono l le_rfl))
  dsimp only [cond] at d₁ d₂ link
  refine ⟨_, _, g₁, g₂, by sites, by sites, fun θ' w => ?_⟩
  simp only [Form.space_mul, mul_assoc (M.space u)]
  exact (Huge.Multiplier.mono (η' := η * Λ ^ 2) ⟨by positivity, ⟨_, link.mul (i.1.space u) (by sites) (by positivity), share⟩, r, fills true, fills false⟩
    (le_mul_of_one_le_right η₀.le (one_le_pow₀ l)) (by dsimp only; linarith)).akin ⟨t.1, t.2.trans l⟩ w (by linarith) (by positivity) o.pos.le

variable (S j) in
structure Kind.Near (γ δ n : ℝ) (a : Bool → ℝ) (k : Kind E) : Prop where
  degrees : Degrees S j (fun _ => n * γ) k.D
  plain : Plain (n * δ) δ (fun i => a (i = 1)) k.s

namespace Kind.Near
variable {n m : ℝ} {a b : Bool → ℝ} {k l : Kind E} (h : k.Near S j γ δ n a)
include h

protected theorem mul (g : l.Near S j γ δ m b) : (k * l).Near S j γ δ (n + m) fun i => a i + b i :=
  ⟨by simpa [add_mul] using h.1.mul g.1, add_mul n m δ ▸ h.2.add g.2⟩

theorem mono (d : δ ∈ Set.Ioc 0 γ) (e : ∀ i, a i = b i) (l : n ≤ m := by norm_num) : k.Near S j γ δ m b :=
  have ⟨_, _⟩ := And.intro d.1 (d.1.trans_le d.2)
  funext e ▸ ⟨h.1.mono fun _ => by gcongr, h.2.mono (by gcongr)⟩

end Kind.Near

variable (𝓛) in
def Sound (θ e ζ π : ℝ) (p : Sys (Fun E) × ℝ) (seed : Multiset Member) (a : Bool → ℝ) (k l : Kind E) : Prop :=
  Heights.Fits S j (e / 2) (a true * a false * p.2) (p.1 * k.D * Heights.prod S j (seed + k.s)) ∧ 𝓛.Likely π fun u =>
    (∀ Y, 𝓛.Reduces u (p.1 * k.D * Heights.prod S j (seed + k.s)) Y → Y.BalancedAt 𝓛.Q.w θ e (a true * a false * p.2)) ∧
      Multiplies 𝓛 u θ e ζ (a true * a false) p k.D l.D (seed + k.s) l.s

variable (𝓛) in
def Sounds (σ Λ θ e ζ π γ δ : ℝ) : Prop := ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∃ seed, Plain γ γ 0 seed ∧ Member.total seed ≤ 1 ∧ ∀ a (k l : Kind E) b,
  ∀ᶠ p in 𝓛.late y z z, (∀ i, a i ∈ Set.Icc σ Λ) → k.Near S j γ δ 99 a → l.Near S j γ δ 99 a → Degrees S j (fun _ => γ) b → Sound 𝓛 θ e ζ π (p.1 * b, p.2) seed a k l

theorem exists_sounds (frames : 𝓛.HasFrames) (links : 𝓛.HasMultipliers) (l : 1 ≤ Λ) (s : 0 < σ) (t : θ ∈ Set.Ioc 0 1) (x : e ∈ Set.Ioc 0 1) (q : 0 < π) :
    ∃ ζ > 0, ∀ᶠ γ in 𝓝[>] 0, ∀ᶠ δ in 𝓝[>] 0, Sounds 𝓛 σ Λ θ e ζ π γ δ := by
  obtain ⟨ζ, ζ₀, h⟩ := exists_multiplies links l t x.1 (half_pos q)
  have ⟨⟨_, _⟩, _, _⟩ := And.intro t x
  obtain ⟨ξ, ⟨ξ₀, ξ₁⟩, ⟨-, ξ₂⟩, -, ξ₃⟩ := ((eventually_small ζ).and ((eventually_small (π / 2)).and (eventually_small ((e / 2 / 6) ^ 2)))).exists
  have : 2 * ξ ≤ e := by nlinarith
  refine ⟨ζ, ζ₀, ?_⟩
  filter_upwards [h, eventually_small ξ, eventually_small (ξ * σ / 999)] with γ h ⟨γ₀, γ₁⟩ ⟨_, γ₂⟩
  filter_upwards [exists_balancing frames l s t.1 ξ₀ γ₀, eventually_small γ] with δ g ⟨_, δ₁⟩
  filter_upwards [g, eventually_small γ] with z g ⟨_, z₁⟩ y y₀
  obtain ⟨seed, p, size, g⟩ := g y y₀
  refine ⟨seed, p, size, fun a k k' b => ?_⟩
  simp only [eventually_imp_distrib_left]
  intro m ⟨d, r⟩ ⟨d', r'⟩ c
  have ⟨_, _⟩ := And.intro (s.trans_le (m true).1) (s.trans_le (m false).1)
  replace g := (g _ _ (fun _ => m _) r).mul (over_prod ..) (c.mul d).over (q := by simp; positivity)
  replace r : Plain (100 * γ) γ _ _ := zero_add (fun i : Fin 2 => a (i = 1)) ▸ (p.add (r.mono le_rfl δ₁)).mono (by linarith)
  filter_upwards [g, 𝓛.eventually_isUpperBaseAt_legs {b * k.D * Heights.prod S j (seed + k.s)}, (𝓛.sizeFilter_le_bases.trans (bases_mono z₁)) <|
    h _ _ k'.s _ _ _ (fun _ => ⟨s.le.trans (m _).1, (m _).2⟩) r (r'.mono (by linarith) δ₁) d d' c] with O g o h
  have _ := o.pos
  simp only [Fin.zero_eq_one_iff, Nat.reduceAdd, OfNat.ofNat_ne_one, decide_false, decide_true, mul_comm (a false), mul_comm (Heights.prod S j _) (b * k.D), ← mul_assoc O.1] at g h
  refine ⟨?_, ((g.and h).of_le (by linarith)).mono fun u ⟨g, h⟩ => ⟨fun Y y => (g Y y).mono le_rfl (by linarith), h fun Y y => (g Y y).mono t.2 ξ₁⟩⟩
  obtain ⟨u, -, g⟩ := g.exists (by linarith)
  have w := (c.mul d).mul r.degrees
  obtain ⟨Y, y⟩ := 𝓛.exists_reduces u (o.over.mul w.over)
  have v (i) : γ + 99 * γ + (a i + 100 * γ) + z ≤ (1 + ξ / 3) * a i := by nlinarith [(m i).1]
  simpa only [mul_assoc O.1] using o.fits (μ := a true * a false) (ξ := e / 2) (Finset.mem_singleton_self _) w
    (by
      change (_ + (a false + _) + _) * (_ + (a true + _) + _) ≤ _
      grw [v, v]
      linarith [mul_le_mul_of_nonneg_right (show (1 + ξ / 3) ^ 2 ≤ 1 + ξ by nlinarith) (by positivity : 0 ≤ a true * a false)])
    y.isLattice Huge.w_mem (g Y (by simpa only [mul_assoc O.1] using y)) (by linarith) ξ₃ (by linarith)

theorem exists_window {η w x c : ℝ} {p : MainLog → Prop} (h : 𝓛.Likely η p) (lo : 𝓛.lo ≤ 0) (hi : x ≤ 𝓛.hi) (n : 0 < w) (l : 2 * w ≤ x) (c₀ : 0 ≤ c)
    (e : η * 𝓛.vol ≤ c * third (x / 2)) : ∃ v ∈ legBox w x, ∀ {η q}, 𝓛.Likely η q → η * 𝓛.vol ≤ c * third w →
      volume.real (legCube v w \ {u | u ∈ legCube v w ∧ p u ∧ q u}) ≤ 2 * c * third w := by
  obtain ⟨U, -, -, u, m⟩ := h.exists_open
  have f (U) : volume (legBox 𝓛.lo 𝓛.hi \ U) ≠ ⊤ := measure_ne_top_of_subset Set.sdiff_subset (by simp)
  obtain ⟨v, i, b⟩ := exists_legCube (f U) n l c₀ (m.trans e)
  refine ⟨v, i, fun h e => ?_⟩
  obtain ⟨V, -, -, k, m⟩ := h.exists_open
  have s := (legCube_subset i).trans (legBox_mono lo hi)
  refine (measureReal_mono (s₂ := legCube v w ∩ (legBox 𝓛.lo 𝓛.hi \ U) ∪ legBox 𝓛.lo 𝓛.hi \ V) (fun y => by grind [u y, k y, @s y])
    (measure_union_ne_top (measure_ne_top_of_subset Set.inter_subset_right (f U)) (f V))).trans ((measureReal_union_le ..).trans (by linarith))

end RankTwoForms.Lift.Fixed
