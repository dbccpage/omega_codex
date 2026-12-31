import Gln.GaussianModel.RankTwo.Leaf.Columns.GreenMean

noncomputable section
namespace RankTwoForms.Leaf.Column.Setting
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Congruence Rows MeasureTheory
open Lattices hiding move Lat

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {T : Setting K 𝓛} {A A' : G × Pt → K.Sub Unit}
  {L M : K.Mod Unit} {r n η N : ℝ} {t : ℚ} {j : ℕ} {o o' : G → ℝ}

theorem System.avg_rise (h : T.System A r n) (l : t < T.S.critical) (w : L ≋ ball 0) (w' : M ≋ ball 0) (g) :
    avg T.V.p (T.rise t A L M) g = (tubeExp (T.S.point t) A L M g - avg T.V.p (tubeExp (T.S.point T.ρ) A L M) g) / (T.ρ - t) := by
  unfold rise; simp [h.periodic l w w']

theorem Level.outside (l : T.Level t 1) : t < T.S.critical := by simpa using l.cases

variable (h : T.System A r n) (k : T.Ordered A L o η) (k' : T.Ordered A M o' η) (b : r * n + 2 * η ≤ mean T.𝒰 o + N) (b' : r * n + 2 * η ≤ mean T.𝒰 o' + N)
include h k k' b'

theorem System.slope_le (l : T.Level t j) : (mean T.𝒰 fun g => max 0 (avg (T.V.p ^ j) (fun g => o g - o' g + T.rise t A L M g) g)) ≤ N := by
  have := k.tame; have := k'.tame; have := h.tame_rise t L M (k.lattice.trans k'.lattice.symm)
  have := h.green l (fun _ => M) ![L, M] ![o, o'] k'.lattice (fun _ => k'.lattice) (Fin.forall_fin_two.2 ⟨k, k'⟩)
    (φ := fun g => avg (T.V.p ^ j) o' g + max 0 (avg (T.V.p ^ j) (fun g => o g - o' g + T.rise t A L M g) g)) (Tame.bdd (by fun_prop))
    fun g => by simp [Fin.exists_fin_two]; grind
  rw [Weight.map_add, mean_avg o', Fintype.card_fin] at this
  push_cast at this; linarith

include b

theorem System.slope (l : T.Level t j) : (mean T.𝒰 fun g => |avg (T.V.p ^ j) (fun g =>
    tubeExp (T.S.point t) A L M g - tubeExp (T.S.point T.ρ) A L M g + (T.ρ - t) * (o g - o' g)) g|) ≤ (T.ρ - t) * (N + N) := by
  have d := sub_pos.2 l.lt
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (add_le_add (h.slope_le k k' b' l) (h.slope_le k' k b l)) d.le)
  rw [← Weight.map_add, ← Weight.const_mul, rise_swap (L := M)]
  refine Weight.congr _ fun g => ?_
  trans |(T.ρ - t) * avg (T.V.p ^ j) (fun g => o g - o' g + T.rise t A L M g) g|
  · rw [← avg_mul]; congr 2 with g; rw [rise]; field_simp; ring
  · rw [abs_mul, abs_of_pos d]; congr 1; simp; grind

theorem System.carry (p : 0 < N) (l : T.Level t 1) {C : ℝ} (c : ∀ g, |avg T.V.p (fun g => o g - o' g) g| ≤ C) : (mean T.𝒰 fun g =>
    |tubeExp (T.S.point t) A L M g - tubeExp (T.S.point T.ρ) A L M g + T.κ * (o g - o' g)|) ≤ (T.ρ - t) * (8 * N + C) := by
  have := k.tame; have := k'.tame
  have w := k.lattice; have w' := k'.lattice
  have a t := h.tame_exp t L M
  have κ := T.κ_pos
  have e : T.κ = T.ρ - T.S.critical := rfl
  let f g := tubeExp (T.S.point T.ρ) A L M g - T.κ * (o g - o' g)
  have tf : Tame f := by have := a T.ρ; fun_prop
  have near : (mean T.𝒰 fun g => |avg T.V.p f g - f g|) ≤ 6 * (N * T.κ) := by
    set Z := mean T.𝒰 fun g => |o g - o' g|
    have Z₀ : 0 ≤ Z := Weight.nonneg _ fun _ => abs_nonneg _
    obtain ⟨x, x₀, small⟩ := exists_pos_mul_lt (mul_pos p κ) (4 * |r * n| + Z)
    obtain ⟨u, u₁, u₂⟩ := exists_rat_btwn (max_lt (sub_lt_self T.S.critical x₀) (sub_one_lt _))
    obtain ⟨v, v₁, v₂⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right T.S.critical x₀) T.inside)
    rw [max_lt_iff] at u₁; rw [lt_min_iff] at v₂
    have := a u; have := a v; have := a T.ρ
    have h₁ := h.slope k k' b b' (t := v) (j := 0) ⟨v₂.2, by simpa, .inl rfl⟩
    have h₂ := (h.lipschitz u₁.2 (Rat.cast_le.1 (u₂.trans v₁).le) w w').trans (show _ ≤ 2 * |r * n| * (2 * x) by
      gcongr; exacts [by linarith, le_abs_self _, by linarith])
    simp [avg] at h₁
    have h₃ : (mean T.𝒰 fun g => |f g - tubeExp (T.S.point u) A L M g|) ≤ 3 * (N * T.κ) := by
      refine (Weight.mono _ (g := fun g => |tubeExp (T.S.point v) A L M g - tubeExp (T.S.point T.ρ) A L M g + (T.ρ - v) * (o g - o' g)| +
        |tubeExp (T.S.point v) A L M g - tubeExp (T.S.point u) A L M g| + x * |o g - o' g|) fun g => ?_).trans ?_
      · have : |(v - T.S.critical) * (o g - o' g)| ≤ x * |o g - o' g| := by rw [abs_mul, abs_of_pos (sub_pos.2 v₁)]; gcongr; linarith
        grw [← this, abs_sub_comm (_ : ℝ) (tubeExp (T.S.point u) A L M g), ← abs_sub, ← abs_add_le]
        exact le_of_eq (by simp only [f, e]; ring_nf)
      · simp only [Weight.map_add, Weight.const_mul]; nlinarith
    have h₄ := mean_abs_avg_le (𝒰 := T.𝒰) T.V.p fun g => f g - tubeExp (T.S.point u) A L M g
    simp only [avg_sub, h.periodic u₂ w w'] at h₄
    refine (Weight.mono _ fun g => abs_sub_le _ (tubeExp (T.S.point u) A L M g) _).trans ?_
    simp only [Weight.map_add, abs_sub_comm _ (f _)]; linarith
  have h₁ := h.slope k k' b b' l
  have d : T.κ ≤ T.ρ - t := by linarith [l.outside]
  have := a t; have := a T.ρ
  rw [pow_one] at h₁
  refine (Weight.mono _ (g := fun g => |avg T.V.p (fun g => tubeExp (T.S.point t) A L M g - tubeExp (T.S.point T.ρ) A L M g +
    (T.ρ - t) * (o g - o' g)) g| + |avg T.V.p f g - f g| + (T.ρ - t) * C) fun g => ?_).trans ?_
  · have : |(T.ρ - t - T.κ) * avg T.V.p (fun g => o g - o' g) g| ≤ (T.ρ - t) * C := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 d)]; exact mul_le_mul (by linarith) (c g) (abs_nonneg _) (by linarith)
    grw [← this, ← abs_add_le, ← abs_sub]
    exact le_of_eq (by simp only [f, avg_add, avg_sub, avg_mul, h.periodic l.outside w w']; ring_nf)
  · simp only [Weight.map_add, Weight.const, Weight.IsMean.mass_eq]; nlinarith

end RankTwoForms.Leaf.Column.Setting
