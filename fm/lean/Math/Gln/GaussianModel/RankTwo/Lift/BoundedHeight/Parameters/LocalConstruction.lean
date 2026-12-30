import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.Parameters.BalancedFrames
import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.Parameters.Statement

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Points Heights Set Real

theorem Made.induct {α : Type*} [Mul α] {H base rod g n X} {p : ℕ → ℕ → α → Prop} (h : Made H base rod g n X) (b : ∀ g < 10, p g 1 (base g))
    (r : ∀ i, ∀ a ∈ Icc 0 H, p 0 1 (rod i a)) (m : ∀ {g g' n n' X Y}, p g n X → p g' n' Y → g' < g → p g (n + n') (X * Y)) : p g n X := by
  induction h with
  | rod a => exact r _ _ a
  | late g a c => exact m (m (b _ (Nat.lt_succ_of_le g.2)) (r _ _ a) g.1) (r _ _ c) g.1
  | mul _ _ l h k => exact m h k l

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝓛 : Legs S j)
  {X Y : Sys (Fun E)} {O : ℕ → Sys (Fun E) × ℝ} {τ r a b L : ℝ} {u v : MainLog} {g g' n k k' : ℕ}

structure Light (L a : ℝ) (X : Sys (Fun E)) : Prop where
  degrees : Degrees S j (fun _ => a) X
  size (i) : 𝓛.HasSize i (L * a) X

structure Choices where
  (H η ζ θ b M ℓ r w ξ L : ℝ)
  (m n : ℕ)
  O : ℕ → Sys (Fun E) × ℝ
  σ : Bool → 𝓛.Section
  exp_le {u : MainLog} : u ∈ legBox 𝓛.lo 𝓛.hi → 99 * exp |u.1| ≤ H
  le_b : H ^ 2 ≤ b
  le_θ : H ≤ θ
  ζ_pos : 0 < ζ
  ζ_le : (9 * b ^ 2) ^ 20 * ζ ≤ η
  η_le : η ≤ 1
  le_M : 1 ≤ ζ * M
  le_M' : 18 * (L * H ^ 2 + L + 1) * (9 * b ^ 2) ≤ M
  sections : ∃ C ≤ M, 𝓛.Sections C
  ξ_pos : 0 < ξ
  ξ_le : 5 * H * ξ ≤ ζ
  ℓ_pos : 0 < ℓ
  ℓ_le : H * ℓ ≤ 1
  w_le : w * H ^ 2 ≤ ℓ
  m_pos : 0 < m
  n_pos : 0 < n
  L_pos : 0 < L
  bases : ∀ g < 10, Light 𝓛 L 1 (O g).1
  blocks : ∀ d > 0, ∀ p q : ℕ, Light 𝓛 L ((p + q) * d) (prod S j (blocks d r p q))
  size (k : Bool) (i) : 𝓛.HasSize i L (σ k).sys

variable {𝓛}

theorem Light.mul (h : Light 𝓛 L a X) (k : Light 𝓛 L b Y) : Light 𝓛 L (a + b) (X * Y) := ⟨h.1.mul k.1, fun i => mul_add L a b ▸ (h.2 i).mul (k.2 i)⟩

theorem Light.mono (h : Light 𝓛 L a X) (l : a ≤ b) (p : 0 < L) : Light 𝓛 L b X := ⟨h.1.mono fun _ => l, fun i => (h.2 i).mono (by gcongr)⟩

variable (𝓛) in
theorem exists_light : ∃ C, ∀ r ≥ 1, ∀ L ≥ C * r, ∀ d > 0, ∀ p q : ℕ, Light 𝓛 L ((p + q) * d) (prod S j (blocks d r p q)) := by
  obtain ⟨C, c, h⟩ := 𝓛.exists_hasSize_prod {1}
  refine ⟨C, fun r o L l d d0 p q => ?_⟩
  have P := plain_blocks d0 o p q
  have s (i) : ((blocks d r p q).map (·.scale i)).sum ≤ (p + q) * d :=
    (Multiset.sum_map_le_sum_map _ _ (P.scale_le · · i)).trans (by simp [blocks, add_mul])
  refine ⟨(Degrees.prod _).mono s, fun i => (h i _ (by simpa using P.main)).mono ?_⟩
  rw [Multiset.map_congr rfl (g := fun m => m.scale i * (1 + log r)) fun m x => by rw [Member.sizeIn, skew_blocks d0 o m x], Multiset.sum_map_mul_right]
  have := log_nonneg o
  calc _ ≤ C * ((p + q) * d * r) := by gcongr _ * (?_ * ?_); exacts [s i, by linarith [log_le_sub_one_of_pos (one_pos.trans_le o)]]
    _ ≤ _ := by linear_combination (p + q) * d * l

theorem Shape.mono (h : Shape S j τ r n O g k a X) (l : k ≤ k') (l' : a ≤ b) : Shape S j τ r n O g k' b X :=
  let ⟨t, p, q, a, c, p0, q0, s, e⟩ := h; ⟨t, p, q, a, c.trans_le l, p0, q0, s.trans l', e⟩

theorem Shape.mul (h : Shape S j τ r n O g k a X) (h' : Shape S j τ r n O g' k' b Y) (l : g' < g) : Shape S j τ r n O g (k + k') (a + b) (X * Y) := by
  obtain ⟨⟨t, p, q, a, c, p0, q0, s, rfl⟩, t', p', q', a', c', -, -, s', rfl⟩ := And.intro h h'
  refine ⟨g' ::ₘ (t + t'), p + p', q + q', by simp; grind, by simp; omega, by omega, by omega, by push_cast; linarith, ?_⟩
  simp only [blocks, prod_add, prod_replicate, add_mul, pow_add, Multiset.map_cons, Multiset.map_add, Multiset.prod_cons, Multiset.prod_add]
  ac_rfl

namespace Choices
variable (c : Choices 𝓛)

def Sharps (u : MainLog) : Prop := ∀ g < 10, ∀ Y, Shape S j (c.ℓ ^ 2 / c.m) c.r c.n c.O g 26 c.b Y → ∀ o : Option Bool,
  Sharp 𝓛 u c.ξ (9 * c.b ^ 2 * (c.O g).2) (Y * o.elim 1 fun i => (c.σ i).sys)

structure Good (v u : MainLog) (U : Set Lattices.Lat) (𝒦 : Kit 𝓛.K 𝓛.Q.P) : Prop extends IsBoundedDegreeFamily 𝓛 c.H c.ζ c.ℓ c.r c.m c.n c.O u U 𝒦.toData where
  mem : u ∈ legBox 𝓛.lo 𝓛.hi
  near : |u.1 - v.1| ≤ c.w
  sharps : c.Sharps u
  separates : (c.σ true).Separates 𝓛.toHuge u U c.θ (c.η / 2) c.ζ ∧ (c.σ false).Separates 𝓛.toHuge u Uᶜ c.θ (c.η / 2) c.ζ

def sys (g : ℕ) (i : Bool) (k : ℕ) : Sys (Fun E) := (c.O g).1 * prod S j (rod (c.ℓ ^ 2 / c.m) c.r c.n i (k * c.m + 1))

theorem large : 99 ≤ c.H := le_trans (by simp) (c.exp_le (corner_mem_legBox 𝓛.lt.le))

theorem ℓ_le_one : c.ℓ ≤ 1 := by nlinarith [c.large, c.ℓ_le]

theorem stretch_mem (m : u ∈ legBox 𝓛.lo 𝓛.hi) (i) : 0 < stretch u i ∧ stretch u i ≤ c.H ∧ 99 ≤ c.H * stretch u i := by
  have := c.large; have l := c.exp_le m
  cases i
  · refine ⟨exp_pos u.1, (exp_le_exp.2 (le_abs_self u.1)).trans (by linarith), le_trans ?_ (mul_le_mul_of_nonneg_right l (exp_pos u.1).le)⟩
    simpa [stretch, mul_assoc, ← exp_add, add_comm] using add_abs_nonneg u.1
  · exact ⟨one_pos, le_trans (by simp [stretch]) this, by simpa [stretch]⟩

theorem number_mem (m : v ∈ legBox 𝓛.lo 𝓛.hi) (i) (p : 0 ≤ a) : stretch v i * (rodIndexOfDegree c.ℓ v i a * c.ℓ ^ 2) ∈ Icc (a + 4 * c.ℓ) (a + 5 * c.ℓ) := by
  obtain ⟨s, l, -⟩ := c.stretch_mem m i
  have := c.ℓ_pos; have q : 0 < stretch v i * c.ℓ ^ 2 := by positivity
  rw [mul_left_comm]
  refine ⟨(div_le_iff₀ q).1 (Nat.le_ceil _), (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le q.le).trans ?_⟩
  rw [add_mul, div_mul_cancel₀ _ q.ne']
  linear_combination c.ℓ ^ 2 * l + c.ℓ * c.ℓ_le

theorem made (m : v ∈ legBox 𝓛.lo 𝓛.hi) (h : Made c.H (c.sys · true 0) (fun i a => c.sys 0 i (rodIndexOfDegree c.ℓ v i a)) g n X) (l : n ≤ 26) :
    g < 10 ∧ Shape S j (c.ℓ ^ 2 / c.m) c.r c.n c.O g n (c.H ^ 2) X ∧ Light 𝓛 c.L (c.H ^ 2) X := by
  let p g (n : ℕ) X := g < 10 ∧ Shape S j (c.ℓ ^ 2 / c.m) c.r c.n c.O g n (n * (c.H ^ 2 / 26)) X ∧ Light 𝓛 c.L (n * (c.H ^ 2 / 26)) X
  have H := c.large; have := c.ℓ_pos; have one := c.ℓ_le_one; have := c.m_pos; have := c.n_pos
  have key {g} (i) {k : ℕ} (l : g < 10) (s : k * c.ℓ ^ 2 ≤ c.H ^ 2 / 52) : p g 1 (c.sys g i k) := by
    have s : 1 + (k * c.m + 2) * (c.ℓ ^ 2 / c.m) ≤ c.H ^ 2 / 26 := by
      have : c.ℓ ^ 2 / c.m ≤ 1 := (div_le_self (by positivity) (mod_cast c.m_pos)).trans (by bound)
      rw [add_mul, mul_assoc, mul_div_cancel₀ _ (by positivity)]; nlinarith
    refine ⟨l, ⟨0, bif i then 1 else k * c.m + 1, bif i then k * c.m + 1 else 1, ?_⟩, ((c.bases g l).mul (c.blocks _ (by positivity) _ _)).mono ?_ c.L_pos⟩
    · cases i <;> simp [sys, rod] <;> linarith
    · convert s using 1 <;> cases i <;> simp <;> field_simp <;> ring
  have l : (n : ℝ) ≤ 26 := mod_cast l
  have le : n * (c.H ^ 2 / 26) ≤ c.H ^ 2 := by linear_combination c.H ^ 2 / 26 * l
  suffices h : p g n X from ⟨h.1, h.2.1.mono le_rfl le, h.2.2.mono le c.L_pos⟩
  refine h.induct (fun g l => key _ l (by simp; positivity)) (fun i a ⟨a0, a1⟩ => key i (by simp) ?_) fun h k l => ⟨h.1, ?_⟩
  · have h : stretch v i * (rodIndexOfDegree c.ℓ v i a * c.ℓ ^ 2) ≤ 3 / 2 * c.H := by linarith [(c.number_mem m i a0).2]
    refine le_trans (b := c.H ^ 2 / 66) ?_ (by linarith [sq_nonneg c.H])
    linear_combination c.H / 99 * h + rodIndexOfDegree c.ℓ v i a * c.ℓ ^ 2 / 99 * (c.stretch_mem m i).2.2
  · rw [Nat.cast_add, add_mul]; exact ⟨h.2.1.mul k.2.1 l, h.2.2.mul k.2.2⟩

theorem exists_rank : ∃ ρ > 0, ∀ u ∈ legBox 𝓛.lo 𝓛.hi, ∀ N, IsBasic 𝓛 c.ℓ c.r c.m c.n c.O u N → N.tot ≤ c.H → ρ ≤ N.rank := by
  have : ∀ᶠ ρ in 𝓝[>] 0, ∀ i, ∀ g ∈ Iic 9, ∀ k ∈ Iic ⌊c.H * (c.H + 9 * c.ℓ) / (99 * c.ℓ ^ 2)⌋₊, 0 < (c.sys g i k).rank → ρ ≤ (c.sys g i k).rank := by
    simp only [eventually_all (ι := Bool), eventually_all_finite (finite_Iic _), eventually_imp_distrib_left]
    exact fun _ _ _ _ _ p => (eventually_le_nhds p).filter_mono nhdsWithin_le_nhds
  obtain ⟨ρ, h, p⟩ := (this.and self_mem_nhdsWithin).exists
  have key {u X} {N : Space 𝓛.K 𝓛.Q.P} (n : N.Valid) (r : 𝓛.Reduces u X N.toSample₂) (h : 0 < X.rank → ρ ≤ X.rank) : ρ ≤ N.rank :=
    (Huge.Holds.rank_eq ⟨n, r.isLattice⟩ ▸ h) n.rank_pos
  refine ⟨ρ, p, fun u m N b l => ?_⟩
  cases b with
  | base n r g => exact key n r (by simpa only [sys, zero_mul, zero_add] using h true _ g.2 0 (Nat.zero_le _))
  | @rod N i k a n r _ s =>
    have := c.ℓ_pos; have := c.large
    have l : a ≤ c.H := by cases i <;> simpa [Amb.tot] using l
    refine key n r (h i 0 (by simp) k (Nat.le_floor ((le_div_iff₀ (by positivity)).2 ?_)))
    linear_combination c.H * s.2 + c.H * l + k * c.ℓ ^ 2 * (c.stretch_mem m i).2.2

def localBoundedHeightData (m : v ∈ legBox 𝓛.lo 𝓛.hi) (some : ∃ u, c.Sharps u) : BoundedHeightData 𝓛 := { c with
  μ := 9 * c.b ^ 2
  Good u 𝒦 := ∃ U, c.Good v u U 𝒦
  large := c.large
  le_μ := by have := c.large; have : c.H ≤ c.b := (by nlinarith [c.le_b]); nlinarith
  parametersEq := fun ⟨_, h⟩ => ⟨h.w, h.γ, h.H_eq, h.η_eq⟩
  rank := c.exists_rank.imp fun _ ⟨p, h⟩ => ⟨p, fun u _ N ⟨_, g⟩ => g.basic ▸ h u g.mem N⟩
  base := (c.sys · true 0)
  κ g := (c.O g).2
  rod i a := c.sys 0 i (rodIndexOfDegree c.ℓ v i a)
  over_base g := have := c.ℓ_pos; have := c.m_pos; have := c.n_pos
    (((c.bases _ (Nat.lt_succ_of_le g.2)).mul (c.blocks _ (by positivity) _ _)).size 0).over
  over_oneDirectional _ _ := have := c.ℓ_pos; have := c.m_pos; have := c.n_pos
    (((c.bases 0 (by simp)).mul (c.blocks _ (by positivity) _ _)).size 0).over
  field i := (Sizes.hasSize_sys.1 (c.size i 0)).2.1
  unit := fun {u 𝒦 g} ⟨_, h⟩ l => by
    rw [← (eq_div_iff (exp_pos u.1).ne').1 (h.unit l.2), mul_comm]
    exact mul_le_mul_of_nonneg_right (c.stretch_mem h.mem false).2.1 (zero_le_one.trans (𝒦.one_le_unit g))
  basic_base := fun ⟨_, h⟩ g n r => h.basic ▸ .base n (by simpa [sys] using r) g
  basic_oneDirectional := fun {u _ i a _} ⟨_, h⟩ ⟨a0, a1⟩ n r => h.basic ▸ .rod n r a0 (by
    obtain ⟨lo, hi⟩ := c.number_mem m i a0
    have H := c.large; have := c.ℓ_pos; have one := c.ℓ_le_one; have w0 := (abs_nonneg _).trans h.near
    have w : 2 * c.w * (2 * c.H) ≤ c.ℓ := by linarith [c.w_le, mul_le_mul_of_nonneg_left H (show 0 ≤ c.w * c.H by positivity), show 0 ≤ c.w * c.H by positivity]
    have e : |stretch (u - v) i - 1| ≤ 2 * c.w := by
      cases i
      exacts [(abs_exp_sub_one_le (h.near.trans (by nlinarith))).trans (by linarith [h.near]), by simpa [stretch]]
    rw [show stretch u i = stretch (u - v) i * stretch v i by cases i <;> simp [stretch, ← exp_add], mul_assoc]
    generalize stretch v i * _ = x at lo hi
    have x0 : 0 ≤ x := by linarith
    have := abs_le.1 (show |(stretch (u - v) i - 1) * x| ≤ c.ℓ by rw [abs_mul, abs_of_nonneg x0]; exact le_trans (by gcongr ?_ * ?_; linarith) w)
    constructor <;> linarith [this.1, this.2])
  separates := by
    rintro u 𝒦 (_ | _) ⟨U, h⟩
    exacts [⟨_, _, c.le_θ, by simp [← h.side], h.separates.2⟩, ⟨_, _, c.le_θ, h.side, h.separates.1⟩]
  relations := fun {g n X F} h _ l f e => by
    obtain ⟨g1, s, light⟩ := c.made m h l
    obtain ⟨o, e⟩ : ∃ o : Option Bool, F.sys = X * o.elim 1 fun i => (c.σ i).sys := by simpa [Option.exists] using e
    have k {u} (h : c.Sharps u) := e ▸ h g g1 X (s.mono l c.le_b) o
    obtain ⟨u, h⟩ := some
    refine Budget.exists_relations _ f (fun i => e ▸ (light.size i).mul ?_) ⟨u, k h⟩ (fun _ _ ⟨_, h⟩ => k h.sharps)
      ((k h).elim fun _ h => pos_of_mul_pos_right (h.1.1.trans_le h.1.2) (by positivity)) c.ξ_pos c.ξ_le c.le_M'
    cases o
    exacts [Sizes.HasSize.one.mono c.L_pos.le, c.size ..] }

theorem isAt (m : v ∈ legBox 𝓛.lo 𝓛.hi) (some) : (c.localBoundedHeightData m some).IsAt c.H c.ζ c.ℓ c.r c.m c.n c.O v := by
  refine ⟨rfl, rfl, fun _ => rfl, fun g => show c.sys g true 0 = _ by simp [sys], fun _ _ => rfl, fun h l => ?_, fun h l => (c.made m h l).2.1⟩
  obtain ⟨-, -, d, s⟩ := c.made m h l
  have := c.L_pos; have : 1 ≤ c.b := by nlinarith [c.large, c.le_b]
  refine ⟨fun i => (s i).mono (le_trans ?_ ((le_mul_of_one_le_right (by positivity) (by nlinarith)).trans c.le_M')), d⟩
  linarith [show 0 ≤ c.L * c.H ^ 2 by positivity]

end Choices
end RankTwoForms.Lift
