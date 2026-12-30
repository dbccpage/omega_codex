import Gln.GaussianModel.RankTwo.Square.Kernels.Profile

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations Lin.Sub Filter Topology Set

theorem convexOn_of_midpoints {f : ℝ → ℝ} {W : ℝ} (c : ContinuousOn f (Iic W))
    (h : ∀ y t, 0 ≤ t → y + t ≤ W → 2 * f y ≤ f (y - t) + f (y + t)) : ConvexOn ℝ (Iic W) f := by
  refine LinearOrder.convexOn_of_lt (convex_Iic W) fun x _ z (hz : z ≤ W) l a b ha hb e => ?_
  obtain ⟨k, hk⟩ : ∃ k, f z - f x = k * (z - x) := ⟨_, (div_mul_cancel₀ _ (sub_pos.2 l).ne').symm⟩
  obtain ⟨y, ⟨p, q⟩, m⟩ := isCompact_Icc.exists_isMaxOn (f := fun y => f y - k * y) (nonempty_Icc.2 l.le)
    ((c.mono fun _ h => h.2.trans hz).sub (by fun_prop))
  replace m (u) (p : x ≤ u) (q : u ≤ z) : f u - k * u ≤ f y - k * y := m ⟨p, q⟩
  have : f y - k * y ≤ f x - k * x := by
    rcases le_total (y - x) (z - y) with r | r
    · have := h y (y - x) (by linarith) (by linarith)
      rw [sub_sub_cancel] at this
      linarith [m (y + (y - x)) (by linarith) (by linarith)]
    · have := h y (z - y) (by linarith) (by linarith)
      rw [add_sub_cancel] at this
      linarith [m (y - (z - y)) (by linarith) (by linarith)]
  obtain rfl := eq_sub_of_add_eq e
  simp only [smul_eq_mul]
  nlinarith [m ((1 - b) * x + b * z) (by nlinarith) (by nlinarith)]

private theorem chords {f : ℝ → ℝ} {W a b c d : ℝ} (h : ConvexOn ℝ (Iic W) f) (p : a ≤ b) (q : b ≤ c) (r : c ≤ d) (l : d ≤ W) :
    (f b - f a) * (d - c) ≤ (f d - f c) * (b - a) := by
  rcases p.eq_or_lt with rfl | p; simp
  rcases r.eq_or_lt with rfl | r; simp
  rw [← div_le_div_iff₀ (sub_pos.2 p) (sub_pos.2 r)]
  have m : a ≤ W := by linarith
  exact (h.secant_mono_aux2 m l p (by linarith)).trans (h.secant_mono_aux3 m l (by linarith) r)

variable {α : Type} {s : Finset α} {φ : α → Posn → ℝ} {χ ψ : Posn → ℝ} {u v w c : ℝ}

theorem exists_avoiding (p : ∀ a ∈ s, Profile (φ a)) (n : 0 ≤ c) : ∃ ψ, Profile ψ ∧ mass ψ = c ∧ ∀ a ∈ s, φ a ⊓ ψ = 0 := by
  have q : Profile (strip 0 1 c) := profile_strip n
  obtain ⟨t, h⟩ := (s.eventually_all.2 fun a m => q.eventually_disjoint (p a m)).exists
  exact ⟨_, q.shift t, by simp [mass_strip], fun a m => inf_comm (φ a) _ ▸ h a m⟩

namespace Factor
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} {Q : Square Θ} (F : Q.Factor) {A : α → L.Sub ι}

variable (s φ A) in
def count (w : ℝ) : ℝ := F.width * rk (F.marked s φ A w)

theorem marked_mono : Monotone (F.marked s φ A) := fun _ _ l => inf_le_inf_right _ (Lin.Sub.pow_mono (F.raw.T_mono l))

theorem marked_inf_T (l : u ≤ w) : F.marked s φ A w ⊓ (F.T u).pow ι = F.marked s φ A u := by
  have : (F.T u).pow ι ≤ (F.T w).pow ι := Lin.Sub.pow_mono (F.raw.T_mono l)
  unfold marked; order

theorem count_nonneg : 0 ≤ F.count s φ A w := mul_nonneg F.raw.width_pos.le (rk_nonneg _)

theorem count_mono : Monotone (F.count s φ A) := fun _ _ l => mul_le_mul_of_nonneg_left (rk_mono (F.marked_mono l)) F.raw.width_pos.le

theorem count_of_nonpos (l : w ≤ 0) : F.count s φ A w = 0 := by simp [count, marked, T, F.raw.T_of_nonpos l]

theorem count_le_add (l : u ≤ w) (k : w ≤ F.width) : F.count s φ A w ≤ F.count s φ A u + Nat.card ι * (w - u) := by
  have e : exc (F.marked s φ A w) (F.marked s φ A u) ≤ exc ((F.raw.T w).pow ι) ((F.raw.T u).pow ι) := excess_inf_right_le ..
  rw [excess_of_ge₂ (F.marked_mono l), excess_pow, excess_of_ge₂ (F.raw.T_mono l)] at e
  have t : F.raw.width * (rk (F.raw.T w) - rk (F.raw.T u)) ≤ w - u := by rw [mul_sub, F.raw.rk_T k, F.raw.rk_T (l.trans k)]; grind
  unfold count width
  linarith [mul_le_mul_of_nonneg_left e F.raw.width_pos.le, mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (Nat.card ι))]

theorem continuousOn_count : ContinuousOn (F.count s φ A) (Iic F.width) := by
  refine (LipschitzOnWith.of_le_add_mul (Nat.card ι) fun w k u _ => ?_).continuousOn
  rcases le_total u w with l | l
  · simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 l)] using F.count_le_add l k
  · exact le_add_of_le_of_nonneg (F.count_mono l) (by positivity)

variable [Q.Division] (h : ∀ a ∈ s, Profile (φ a) ∧ On F.sitesᶜ (A a))
include h

theorem rk_marked_inf_K (p : Profile ψ) (d : ∀ a ∈ s, φ a ⊓ ψ = 0) (l : w ≤ F.width) :
    F.width * rk (F.marked s φ A w ⊓ (F.K ψ).pow ι) = F.count s φ A (w - mass ψ) := by
  rw [Division.out F p l fun a m => ⟨(h a m).1, d a m, (h a m).2⟩, count]

theorem width_mul_excess_marked_kernel (p : Profile ψ) (d : ∀ a ∈ s, φ a ⊓ ψ = 0) (l : w ≤ F.width) :
    F.width * exc (F.marked s φ A w) ((F.K ψ).pow ι) = F.count s φ A w - F.count s φ A (w - mass ψ) := by
  rw [excess_eq_rank_sub_rank_inf₂, mul_sub, F.rk_marked_inf_K h p d l]; rfl

theorem convexOn_count : ConvexOn ℝ (Iic F.width) (F.count s φ A) := convexOn_of_midpoints F.continuousOn_count fun y t n l => by
  obtain ⟨ψ, p, rfl, d⟩ := exists_avoiding (fun a m => (h a m).1) n
  have : F.width * exc (F.marked s φ A y) ((F.K ψ).pow ι) ≤ F.width * exc (F.marked s φ A (y + mass ψ)) ((F.K ψ).pow ι) :=
    mul_le_mul_of_nonneg_left (excess_mono₃ (F.marked_mono (by linarith)) le_rfl) F.raw.width_pos.le
  rw [F.width_mul_excess_marked_kernel h p d l, F.width_mul_excess_marked_kernel h p d (by linarith), add_sub_cancel_right] at this
  linarith

variable (p : Profile χ) (q : Profile ψ) (d : ∀ a ∈ s, φ a ⊓ (χ + ψ) = 0)
include p q d

theorem layer_marked (l : w ≤ F.width) : F.width * exc (F.marked s φ A w ⊓ (F.K χ).pow ι) ((F.K (χ + ψ)).pow ι) =
    F.count s φ A (w - mass χ) - F.count s φ A (w - mass χ - mass ψ) := by
  have le : χ ≤ χ + ψ := le_add_of_nonneg_right q.1
  have k : F.K (χ + ψ) ≤ F.K χ := F.raw.K_anti p.raw (p.add q).raw fun _ => le _
  have d' (a) (m : a ∈ s) : φ a ⊓ χ = 0 := ((inf_le_inf_left _ le).trans (d a m).le).antisymm (le_inf (h a m).1.1 p.1)
  have e := F.rk_marked_inf_K h (p.add q) d l
  rw [mass_add p q, ← sub_sub, ← inf_of_le_right k, Lin.Sub.pow_inf, ← inf_assoc] at e
  rw [excess_eq_rank_sub_rank_inf₂, mul_sub]
  exact congrArg₂ (· - ·) (F.rk_marked_inf_K h p d' l) e

theorem le_layer_marked (l : w ≤ F.width) (k : u ≤ v) (m : v ≤ w - mass χ - mass ψ) : (F.count s φ A v - F.count s φ A u) * mass ψ ≤
    (v - u) * (F.width * exc (F.marked s φ A w ⊓ (F.K χ).pow ι) ((F.K (χ + ψ)).pow ι)) := by
  have := p.mass_nonneg; have := q.mass_nonneg
  rw [F.layer_marked h p q d l]
  linarith [chords (F.convexOn_count h) k m (sub_le_self _ this) (by linarith)]

theorem layer_marked_le (l : w ≤ F.width) (m : w - mass χ ≤ u) (k : u ≤ v) (n : v ≤ F.width) :
    (v - u) * (F.width * exc (F.marked s φ A w ⊓ (F.K χ).pow ι) ((F.K (χ + ψ)).pow ι)) ≤ (F.count s φ A v - F.count s φ A u) * mass ψ := by
  rw [F.layer_marked h p q d l]
  linarith [chords (F.convexOn_count h) (sub_le_self _ q.mass_nonneg) m k n]

end Factor
end RankTwoForms.Square
