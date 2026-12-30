import Gln.GaussianModel.RankTwo.Descent.Sides.Rectangles.NarrowCuts

namespace RankTwoForms.Descent.Rectangles.Fibres
open GaussianFoundations GaussianFoundations.Galois Maass Samp Filter
variable {K : Lin} [Tensor K] {P : Type} (B : Fibres K P) (p : ℝ × ℝ) (l : Filter (Samp K P × ℝ)) (M : Samp K P) (a A L e : ℝ) (v v' : Weight P) (α β α' β' : ℝ)

structure Cell : Prop where
  le : v ≤ B.w
  mem_fst : 0 < α ∧ α ≤ L ∧ 1 ≤ L * α
  mem_snd : 0 < β ∧ β ≤ L ∧ 1 ≤ L * β
  area : ∀ᶠ q in l, v.mass * (α * β) - e ≤ dim B.w v q.2 (M * q.1) (α * β)
  fst : ∀ᶠ q in l, v.mass * (A * α) - A * e ≤ dim B.w v q.2 (M * B.snd p A * q.1) (A * α)
  snd : ∀ᶠ q in l, v.mass * (A * β) - A * e ≤ dim B.w v q.2 (M * B.fst p A * q.1) (A * β)

def Splits : Prop := ∀ {F a b}, B.Deg F a b → a + b ≤ 4 * A → ∀ μ ∈ Set.Ioc 0 (A * A), ∀ μ' ∈ Set.Ioc 0 (A * A), ∀ᶠ q in l, ∀ η,
  v.mass * μ - η ≤ dim B.w v q.2 (F * q.1) μ → v'.mass * μ' - η ≤ dim B.w v' q.2 (F * q.1) μ' →
    dim B.w v q.2 (F * q.1) (4 * μ) ≤ dim B.w v q.2 (F * q.1) μ + 2 * ((a + e) * (b + e) - (v.mass * μ + v'.mass * μ') + 4 * η)

structure Tight : Prop where
  neBot : l.NeBot
  flat : ∀ᶠ q in l, B.Flat p A e q.1 q.2
  splits : B.Splits l A e v v'
  cell : B.Cell p l M A L e v α β
  cell' : B.Cell p l M A L e v' α' β'
  mass : v.mass + v'.mass = 1
  deg : ∃ d d', B.Deg M d d' ∧ d + d' ≤ v.mass * (α + β) + v'.mass * (α' + β') + e

structure Setup : Prop extends B.Tight p l M A L e v v' α β α' β' where
  small : B.Deg (B.fst p a) a e ∧ B.Deg (B.snd p a) e a
  large : B.Deg (B.fst p A) A e ∧ B.Deg (B.snd p A) e A
  bounds : 0 < e ∧ e ≤ 1 ∧ 1 ≤ L ∧ 1 ≤ a ∧ a ≤ A ∧ a + 20 * L ^ 2 ≤ A * e

variable {B p l M a A L e v v' α β α' β'} {T R R' : Samp K P} {γ θ ε : ℝ}

theorem Cell.swap (h : B.Cell p l M A L e v α β) : B.swap.Cell p l M A L e v β α := ⟨h.le, h.mem_snd, h.mem_fst, mul_comm α β ▸ h.area, h.snd, h.fst⟩

namespace Setup
variable (h : B.Setup p l M a A L e v v' α β α' β')
include h

theorem swap : B.swap.Setup p l M a A L e v v' β α β' α' :=
  let ⟨d, d', m, n⟩ := h.deg
  ⟨⟨h.neBot, h.flat.mono fun _ => .swap, fun d _ μ p μ' p' => (h.splits d (by linarith) μ p μ' p').mono fun _ h η a b => by linarith [h η a b],
    h.cell.swap, h.cell'.swap, h.mass, ⟨d', d, m, by linarith⟩⟩, h.small.symm, h.large.symm, h.bounds⟩

theorem le_large : 20 * L ≤ A := by
  obtain ⟨e0, e1, L1, a1, aA, big⟩ := h.bounds
  nlinarith

theorem price {s : ℝ} (s0 : 0 < s) (le : s ≤ 3 * L) : A * s ∈ Set.Ioc 0 (A * A) := by have := h.le_large; constructor <;> nlinarith

theorem mean_le : v.mass * α + v'.mass * α' ≤ L := by
  have := v.mass_nonneg; have := v'.mass_nonneg
  linear_combination v.mass * h.cell.mem_fst.2.1 + v'.mass * h.cell'.mem_fst.2.1 + L * h.mass

theorem fst_le {d d'} (m : B.Deg M d d') (n : d + d' ≤ v.mass * (α + β) + v'.mass * (α' + β') + e) : d ≤ v.mass * α + v'.mass * α' + 8 * e := by
  obtain ⟨e0, e1, L1, a1, aA, big⟩ := h.bounds
  have ⟨_, _⟩ := B.nonneg m
  have := h.neBot; have := h.mean_le; have := h.swap.mean_le
  have A0 : 0 < A := by linarith
  have ⟨⟨β0, _, _⟩, β0', _, _⟩ := And.intro h.cell.mem_snd h.cell'.mem_snd
  obtain ⟨q, k, f, c, c'⟩ := ((h.splits (B.mul m h.large.1) (by linarith [h.le_large]) _ (h.price β0 (by linarith)) _ (h.price β0' (by linarith))).and
    (h.flat.and (h.cell.snd.and h.cell'.snd))).exists
  have k := (dim_mono f.pos (by linarith [mul_pos A0 β0])).trans (k _ c c') (a := dim _ _ _ _ (A * β))
  have : (d + e) * (d' + 2 * e) ≤ 4 * L * (5 * L) := by gcongr <;> linarith
  exact le_of_mul_le_mul_left (by linear_combination A * n + k / 2 + this + big + a1) A0

theorem deg_le : B.Deg M (min (v.mass * α + v'.mass * α' + 8 * e) (3 * L)) (3 * L) := by
  obtain ⟨⟨d, d', m, n⟩, -, e1, L1, -⟩ := And.intro h.deg h.bounds
  have ⟨_, _⟩ := B.nonneg m
  have := h.mean_le; have := h.swap.mean_le
  exact B.mono m (le_min (h.fst_le m n) (by linarith)) (by linarith)

variable [Complete K] [IsRich K]

theorem narrow (t : B.Deg T e e) (r : B.Deg R ((1 + γ) * α + e) 1) (wide : Wide B.w R (B.fst p a) ((1 + γ) * α / a) e) (le : 61 * L ^ 2 * e ≤ ε * v.mass)
    (γ0 : 0 < γ) (γ1 : γ ≤ 1) (ε0 : 0 ≤ ε) : Narrow B.w v (M * T * B.snd p a) (B.fst p a) ((1 + γ) * (α / a)) (24 / γ) ε := by
  obtain ⟨⟨α0, αL, Lα⟩, e0, e1, L1, a1, aA, big⟩ := And.intro h.cell.mem_fst h.bounds
  have := h.neBot; have A1 := a1.trans aA; have := h.cell'.mem_fst.1; have := v.mass_nonneg; have := v'.mass_nonneg
  have LL : L ≤ L ^ 2 := by nlinarith
  have small : e ≤ ε * v.mass := by linear_combination le + 61 * e * (LL + L1) + 60 * e0.le
  have m := B.mono h.deg_le (min_le_left ..) le_rfl
  have x := B.mul (B.mul m t) h.small.2
  have tL : (1 + γ) * α ≤ 2 * L := by gcongr; linarith
  have all : B.Deg (M * T * B.snd p a * R * B.snd p A) (v.mass * α + v'.mass * α' + (1 + γ) * α + 12 * e) (A + A * e - e) :=
    B.mono (B.mul (B.mul x r) h.large.2) (by linarith) (by linarith)
  obtain ⟨⟨T', κ⟩, high, f, c, c'⟩ := ((h.splits all (by linarith [h.le_large, h.mean_le, mul_le_of_le_one_right (by positivity : 0 ≤ A) e1])
    (A * (α + (1 + γ) * α)) (h.price (by positivity) (by linarith))
    (A * (α' + (1 + γ) * α)) (h.price (by positivity) (by linarith [h.cell'.mem_fst.2.1]))).and (h.flat.and (h.cell.fst.and h.cell'.fst))).exists
  dsimp only at high f c c'
  have z := (B.level_snd p A).mul (B.level f.deg)
  have block {u} (i : u ≤ B.w) : u.mass * (a * A) - e ≤ dim B.w u κ (B.snd p A * T' * B.fst p a) (a * A) :=
    (z.mul (B.level_fst p a)).le_dim f.pos i (by rw [mul_rotate]; exact f.low a ⟨by positivity, aA⟩ A ⟨by positivity, le_rfl⟩)
  have low {u} (i : u ≤ B.w) {s} (_ : 0 < s) : dim B.w u κ (M * B.snd p A * T') (A * s) ≤ dim B.w u κ (M * T * B.snd p a * (B.snd p A * T')) (A * s) :=
    (dim_le_mul f.pos i (mul_assoc M _ _ ▸ (B.level m).mul z) ((B.level t).mul (B.level_snd p a)) _).trans_eq (by congr 1; ac_rfl)
  have newton {u s b} (i : B.Cell p l M A L e u s b) (c : u.mass * (A * s) - A * e ≤ dim B.w u κ (M * B.snd p A * T') (A * s)) :
      u.mass * (A * (s + (1 + γ) * α)) - 8 * L * A * e ≤ dim B.w u κ (M * T * B.snd p a * R * B.snd p A * T') (A * (s + (1 + γ) * α)) := by
    have ⟨s0, sL, _⟩ := i.mem_fst
    have n := wide.newton f.pos i.le (B.level r) (B.level_fst p a) ((B.level x).mul z) (A * s) (a * A)
    have b := (block i.le).trans (dim_le_mul f.pos i.le (z.mul (B.level_fst p a)) (B.level x) _)
    have eq : (1 + γ) * α / a * (a * A) = A * ((1 + γ) * α) := by field_simp
    have : (1 + γ) * α / a ≤ 2 * L * A := by grw [← a1, ← A1, tL]; simp
    rw [← mul_assoc _ (_ * T')] at b
    rw [eq, ← mul_add, show R * (M * T * B.snd p a * (B.snd p A * T')) = M * T * B.snd p a * R * B.snd p A * T' by ac_rfl] at n
    linear_combination n + c + low i.le s0 + (1 + γ) * α / a * b + (2 * e - u.mass) * eq + e * this + A * e * (L1 + sL + 2 * tL)
  have high := high _ (newton h.cell c) (newton h.cell' c')
  grw [((B.level all).mul (B.level f.deg)).dim_le f.pos h.cell.le (A * _)] at high
  have eq : α / a * (a * A) = A * α := by field_simp
  refine Wide.narrow (ν := a * A) (by rw [← mul_div_assoc]; exact wide.mono le_rfl small) f.pos h.cell.le (B.level r) (B.level x) (B.level_fst p a) z ?_ ?_ ?_ γ1
  · linear_combination block h.cell.le + a * A * small + e * one_le_mul_of_one_le_of_one_le a1 A1
  · rw [eq]; linear_combination c + low h.cell.le α0 + A * (α * le + 61 * e * (L * Lα + L1) + 60 * e0.le)
  · rw [eq, ← mul_assoc _ _ T']
    refine (dim_mono f.pos (by linear_combination A * α * 2 * γ0.le + A * 6 * α0.le)).trans (high.trans ?_)
    linear_combination A * (2 * e * (h.mean_le + tL + 13 * e1 + 26 * L1) + 2 * α * le + 122 * e * L * Lα + γ * α * v.mass * ε0 - 2 * (1 + γ) * α * h.mass)

theorem multLE (le : 61 * L ^ 2 * e ≤ ε * v.mass) (γ0 : 0 < γ) (γ1 : γ ≤ 1) (big : 2 ≤ γ * e * a) : ∀ᶠ q in l,
    (M * q.1 * B.fst p a * B.snd p a).MultLE v (q.2 * ((1 + γ) * (a * a))) (ε * v.mass * B.w (M * q.1 * B.fst p a * B.snd p a).rank) := by
  obtain ⟨e0, e1, L1, a1, aA, -⟩ := h.bounds
  have m := B.mono h.deg_le (min_le_right ..) le_rfl
  have all : B.Deg (M * B.fst p a * B.snd p a) (a + 5 * L - e) (a + 5 * L - e) := B.mono (B.mul (B.mul m h.small.1) h.small.2) (by linarith) (by linarith)
  have mem : a * a ∈ Set.Ioc 0 (A * A) := ⟨by positivity, by nlinarith⟩
  filter_upwards [h.splits all (by linarith [h.le_large]) _ mem _ mem, h.flat] with q high f
  have z := ((B.level f.deg).mul (B.level_fst p a)).mul (B.level_snd p a)
  have low {u} (i : u ≤ B.w) : u.mass * (a * a) - e ≤ dim B.w u q.2 (M * B.fst p a * B.snd p a * q.1) (a * a) :=
    (z.le_dim f.pos i (f.low a ⟨by positivity, aA⟩ a ⟨by positivity, aA⟩)).trans ((dim_le_mul f.pos i z (B.level m) _).trans_eq (by congr 1; ac_rfl))
  rw [show M * q.1 * B.fst p a * B.snd p a = M * B.fst p a * B.snd p a * q.1 by ac_rfl]
  refine ((B.level all).mul (B.level f.deg)).multLE (Λ := a * a) f.pos
    ((dim_mono f.pos (by gcongr; linarith)).trans ((high e (low h.cell.le) (low h.cell'.le)).trans ?_)) (by linear_combination a * a * γ0)
  linear_combination γ * a * a * le + 61 * L ^ 2 * a * big - 2 * a * a * h.mass + 8 * e1 + (20 * a * L + 8 * L + 8) * L1 + 102 * L ^ 2 * a1 + 44 * sq_nonneg L

theorem hasDoubleCut (r : B.Deg R ((1 + γ) * α + e) 1 ∧ Wide B.w R (B.fst p a) ((1 + γ) * α / a) e)
    (r' : B.Deg R' 1 ((1 + γ) * β + e) ∧ Wide B.w R' (B.snd p a) ((1 + γ) * β / a) e) (fine : B.w (B.fst p a).rank ≤ γ * (α / a))
    (fine' : B.w (B.snd p a).rank ≤ γ * (β / a)) (le : 61 * L ^ 2 * e ≤ γ / (24 / γ) ^ 4 * v.mass) (big : 2 ≤ γ * e * a) (γ0 : 0 < γ) (γ1 : 4 * γ ≤ 1) (θ0 : 0 < θ)
    (θ1 : θ ≤ 1) : ∀ᶠ q in l, (M * q.1).HasDoubleCut v (B.fst p a) (B.snd p a) ((1 - θ) * (α / a / B.w (B.fst p a).rank))
      ((1 - θ) * (β / a / B.w (B.snd p a).rank)) (B.w (M * q.1).rank) (9 * (4 * γ) / θ ^ 2) := by
  obtain ⟨⟨⟨α0, -, Lα⟩, β0, -, Lβ⟩, e0, -, L1, a1, -⟩ := And.intro (And.intro h.cell.mem_fst h.cell.mem_snd) h.bounds
  have g : γ ≤ 1 := by linarith
  have C1 : 1 ≤ 24 / γ := (one_le_div γ0).2 (by linarith)
  have := v.mass_nonneg; have := sub_nonneg.2 θ1; have := (B.level_fst p a).pos; have := (B.level_snd p a).pos
  filter_upwards [h.multLE le γ0 g big, h.flat, h.cell.area] with q mult f area
  refine ((h.narrow f.deg r.1 r.2 le γ0 g (by positivity)).hasDoubleCut (h.swap.narrow f.deg r'.1 r'.2 le γ0 g (by positivity)) f.pos h.cell.le
    (B.level (B.mul h.deg_le f.deg)) (B.level_fst p a) (B.level_snd p a) B.size_fst B.swap.size_fst mult ?_ (fine.trans ?_) (fine'.trans ?_) C1
    (by rw [mul_div_cancel₀ _ (by positivity)]; linarith) γ1 θ1).mono ?_ ?_
  · rw [show (1 + γ) * (α / a) * ((1 + γ) * (β / a)) * ((1 + γ) * (a * a)) = (1 + γ) ^ 3 * (α * β) by field_simp]
    refine le_trans ?_ (area.trans (dim_mono f.pos (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith)))))
    grw [div_le_self γ0.le (one_le_pow₀ C1)] at le
    linear_combination α * β * le + 61 * e * one_le_mul_of_one_le_of_one_le Lα Lβ + 60 * e0.le + (9 * γ + 11 * γ ^ 2 + 4 * γ ^ 3) * α * β * v.mass * γ0.le
  · linear_combination (3 + 4 * γ) * (α / a) * γ0.le
  · linear_combination (3 + 4 * γ) * (β / a) * γ0.le
  all_goals gcongr _ * (?_ / _); exact le_mul_of_one_le_left (by positivity) (by linarith)

end Setup
end RankTwoForms.Descent.Rectangles.Fibres
