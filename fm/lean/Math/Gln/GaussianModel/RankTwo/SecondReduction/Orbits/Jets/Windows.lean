import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Fibre

noncomputable section
namespace RankTwoForms.Integers.Orbits
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {κ α : Type} [Finite κ] {K : Lin} [Tensor K] [ValuedField K]
  {𝒜 : Ordinary Q R K} {a a' b m s σ ω : ℝ} {A B : α → K.Sub Unit} {D D' : α →₀ ℝ}

theorem concaveOn_of_midpoints {f : ℝ → ℝ} (c : ContinuousOn f (.Ici 0)) (h : ∀ y t, 0 ≤ t → t ≤ y → f (y - t) + f (y + t) ≤ 2 * f y) :
    ConcaveOn ℝ (.Ici 0) f := by
  refine LinearOrder.concaveOn_of_lt (convex_Ici 0) fun x (hx : 0 ≤ x) z _ l a b ha hb e => ?_
  obtain ⟨k, hk⟩ : ∃ k, f z - f x = k * (z - x) := ⟨_, (div_mul_cancel₀ _ (sub_pos.2 l).ne').symm⟩
  obtain ⟨y, ⟨p, q⟩, m⟩ := isCompact_Icc.exists_isMinOn (f := fun y => f y - k * y) (Set.nonempty_Icc.2 l.le) ((c.mono fun _ h => hx.trans h.1).sub (by fun_prop))
  replace m (u) (p : x ≤ u) (q : u ≤ z) : f y - k * y ≤ f u - k * u := m ⟨p, q⟩
  have : f x - k * x ≤ f y - k * y := by
    rcases le_total (y - x) (z - y) with r | r
    · linarith [sub_sub_cancel y x ▸ h y (y - x) (by linarith) (by linarith), m (y + (y - x)) (by linarith) (by linarith)]
    · linarith [add_sub_cancel y z ▸ h y (z - y) (by linarith) (by linarith), m (y - (z - y)) (by linarith) (by linarith)]
  obtain rfl := eq_sub_of_add_eq e
  simp only [smul_eq_mul]; nlinarith [m ((1 - b) * x + b * z) (by nlinarith) (by nlinarith)]

variable [PolyClosed R] [Q.Linear]

section
variable {L : Lin} [Ranked L] {ℬ : Acts Q R L} {Γ : L.Sub κ} (h : ℬ.IsIdeal Γ)
include h

theorem _root_.RankTwoForms.Planes.Acts.IsIdeal.concaveOn : ConcaveOn ℝ (.Ici 0) (ℬ.count Γ) := by
  refine concaveOn_of_midpoints (LipschitzOnWith.of_le_add fun a _ b (z : 0 ≤ b) => ?_).continuousOn fun y t z l => ?_
  · have := rk_mono (ℬ.deep_le_window (κ' := Fin ⌈dist a b⌉₊) (Γ := Γ) (m := dist a b) z dist_nonneg)
    rw [ℬ.rk_window Γ z dist_nonneg (le_card_ceil _), ℬ.rk_deep dist_nonneg, min_eq_left (le_card_ceil _)] at this
    linarith [ℬ.count_mono (Γ := Γ) le_rfl (sub_le_iff_le_add'.1 (Real.sub_le_dist a b))]
  · have := h.count_sub_le (sub_nonneg.2 l) (sub_le_self y z) z
    rw [sub_add_cancel] at this; linarith

theorem _root_.RankTwoForms.Planes.Acts.IsIdeal.chord (z : 0 ≤ a) (l : a ≤ b) (l' : b ≤ s) :
    (s - b) * ℬ.count Γ a + (b - a) * ℬ.count Γ s ≤ (s - a) * ℬ.count Γ b := by
  obtain rfl | l := l.eq_or_lt; simp
  obtain rfl | l' := l'.eq_or_lt; simp
  have := h.concaveOn.neg.secant_mono_aux1 z (z.trans (l.trans l').le) l l'
  simp only [Pi.neg_apply] at this; linarith

end

def totalRankDeviation (A : α → K.Sub Unit) (D : α →₀ ℝ) (σ : ℝ) : ℝ := ∑ k ∈ D.support, D k * dist (rk (A k)) (1 - σ)

omit [ValuedField K] in
theorem totalRankDeviation_nonneg (z : 0 ≤ D) : 0 ≤ totalRankDeviation A D σ := sum_nonneg fun k _ => mul_nonneg (z k) dist_nonneg

omit [ValuedField K] in
theorem totalRankDeviation_add : totalRankDeviation A (D + D') σ = totalRankDeviation A D σ + totalRankDeviation A D' σ :=
  Finsupp.sum_add_index' (h := fun k x => x * dist (rk (A k)) (1 - σ)) (by simp) fun _ _ _ => add_mul ..

theorem totalRankDeviation_le_add (z : 0 ≤ D) (h : ∀ k ∈ D.support, dist (A k) (B k) ≤ ω) : totalRankDeviation B D σ ≤ totalRankDeviation A D σ + mass D * ω := by
  rw [mass, sum_mul, totalRankDeviation, totalRankDeviation, ← sum_add_distrib]
  refine sum_le_sum fun k m => (mul_le_mul_of_nonneg_left ?_ (z k)).trans_eq (mul_add ..)
  linarith [dist_triangle_left (rk (B k)) (1 - σ) (rk (A k)), abs_rk_sub_le (A k) (B k), h k m, Real.dist_eq (rk (A k)) (rk (B k))]

namespace Row
variable (x : Row α 𝒜)

def error (A : α → K.Sub Unit) (D : α →₀ ℝ) (σ : ℝ) : ℝ := x.torsion A D σ + totalRankDeviation A D σ

omit [PolyClosed R] [Q.Linear] in
theorem count_le (p : 0 ≤ σ) (z : 0 ≤ a) : x.count A D a ≤ σ * a + x.torsion A D σ :=
  sub_le_iff_le_add'.1 <| le_ciSup (f := fun a : Set.Ici (0 : ℝ) => x.count A D a - σ * a)
    ⟨_, Set.forall_mem_range.2 fun a => (sub_le_self _ (mul_nonneg p a.2)).trans (excess_le_rk₂ ..)⟩ ⟨a, z⟩

omit [PolyClosed R] [Q.Linear] in
theorem torsion_le (h : ∀ a ≥ 0, x.count A D a ≤ σ * a + b) : x.torsion A D σ ≤ b := ciSup_le fun a => sub_le_iff_le_add'.2 (h a a.2)

theorem torsion_nonneg (p : 0 ≤ σ) : 0 ≤ x.torsion A D σ := by simpa [count] using x.count_le (A := A) (D := D) p le_rfl

omit [PolyClosed R] [Q.Linear] in
theorem torsion_le_error (z : 0 ≤ D) : x.torsion A D σ ≤ x.error A D σ := le_add_of_nonneg_right (totalRankDeviation_nonneg z)

theorem error_nonneg (z : 0 ≤ D) (p : 0 ≤ σ) : 0 ≤ x.error A D σ := (x.torsion_nonneg p).trans (x.torsion_le_error z)

variable (o : ∀ k, On 𝒜.sitesᶜ (A k)) (z : 0 ≤ D) (p : 0 ≤ σ)
include o z p

theorem torsion_mono (l : D ≤ D') : x.torsion A D σ ≤ x.torsion A D' σ := x.torsion_le fun _ h => (x.count_mono o z l h).trans (x.count_le p h)

theorem error_mono (l : D ≤ D') : x.error A D σ ≤ x.error A D' σ := add_le_add (x.torsion_mono o z p l) <| by
  rw [← add_sub_cancel D D', totalRankDeviation_add]; exact le_add_of_nonneg_right (totalRankDeviation_nonneg (sub_nonneg.2 l))

theorem torsion_le_add (o' : ∀ k, On 𝒜.sitesᶜ (B k)) (h : ∀ k ∈ D.support, exc (A k) (B k) ≤ ω) : x.torsion B D σ ≤ x.torsion A D σ + mass D * ω :=
  x.torsion_le fun a l => by linarith [x.count_le_add o z o' h a, x.count_le (A := A) (D := D) p l]

theorem error_le_add (o' : ∀ k, On 𝒜.sitesᶜ (B k)) (h : ∀ k ∈ D.support, dist (A k) (B k) ≤ ω) : x.error B D σ ≤ x.error A D σ + 2 * (mass D * ω) := by
  unfold error; linarith [x.torsion_le_add o z p o' fun k m => (excess_le_dist₂ ..).trans (h k m), totalRankDeviation_le_add (σ := σ) z h]

variable (hm : 0 ≤ m) (fit : m ≤ Nat.card κ) (hs : 0 < s)
include hm fit hs

theorem le_rk_window (l : s ≤ a) : Nat.card κ - σ * m - m / s * x.torsion A D σ ≤ rk (x.window κ A D a m) := by
  have i := x.isIdeal_fibre o z
  refine le_trans ?_ (rk_mono (i.window_le hs.le l hm fit))
  have c := i.chord le_rfl hs.le (le_add_of_nonneg_right hm)
  have e := mul_le_mul_of_nonneg_left (x.count_le (A := A) (D := D) p hs.le) hm
  rw [𝒜.res.rk_window _ hs.le hm fit]; rw [count] at e; rw [Acts.count_zero] at c; field_simp; linarith

theorem rk_window_le (ha : 0 ≤ a) (l : a + s ≤ mass D) (l' : m ≤ s) : rk (x.window κ A D a m) ≤ Nat.card κ - σ * m + m / s * x.error A D σ := by
  have c := (x.isIdeal_fibre o z).chord ha (le_add_of_nonneg_right hm) (s := mass D) (by linarith)
  have e := mul_le_mul_of_nonneg_left (x.count_le (A := A) (D := D) p ha) hm
  have t : mass D * σ ≤ x.count A D (mass D) + totalRankDeviation A D σ := by
    rw [x.count_of_mass_le o z le_rfl, mass, sum_mul, totalRankDeviation, ← sum_add_distrib]
    exact sum_le_sum fun k _ => (mul_le_mul_of_nonneg_left (by linarith [Real.sub_le_dist (rk (A k)) (1 - σ)]) (z k)).trans_eq (mul_add ..)
  have q : 0 < mass D - a := by linarith
  trans Nat.card κ - σ * m + m / (mass D - a) * x.error A D σ
  · rw [window, 𝒜.res.rk_window _ ha hm fit, error]; rw [count] at e t; field_simp; linarith [mul_le_mul_of_nonneg_left t hm]
  · gcongr; exacts [x.error_nonneg z p, by linarith]

theorem dist_window_le (l : m ≤ s) (z' : 0 ≤ D') (h : s ≤ a) (k : a + s ≤ mass D) (h' : s ≤ a') (k' : a' + s ≤ mass D') :
    dist (x.window κ A D a m) (x.window κ A D' a' m) ≤ 4 * (m / s * x.error A (D + D') σ) := by
  have key {E a} (z : 0 ≤ E) (e : E ≤ D + D') (h : s ≤ a) (k : a + s ≤ mass E) :
      dist (x.window κ A (D + D') s m) (x.window κ A E a m) ≤ 2 * (m / s * x.error A (D + D') σ) := by
    rw [dist_of_le ((x.window_anti o z e hs.le hm fit).trans ((x.isIdeal_fibre o z).window_le hs.le h hm fit) : _ ≤ x.window κ A E a m)]
    linarith [x.rk_window_le o z p hm fit hs (hs.le.trans h) k l, x.le_rk_window o (z.trans e) p hm fit hs le_rfl,
      mul_le_mul_of_nonneg_left (x.error_mono o z p e) (div_nonneg hm hs.le),
      mul_le_mul_of_nonneg_left (x.torsion_le_error (A := A) (σ := σ) (z.trans e)) (div_nonneg hm hs.le)]
  exact (dist_triangle_left ..).trans ((add_le_add (key z (le_add_of_nonneg_right z') h k) (key z' (le_add_of_nonneg_left z) h' k')).trans_eq (by ring))

theorem dist_window_near (l : m ≤ s) (h : s ≤ a) (k : a + s ≤ mass D) (o' : ∀ k, On 𝒜.sitesᶜ (B k)) (n : ∀ k ∈ D.support, dist (A k) (B k) ≤ ω) :
    dist (x.window κ A D a m) (x.window κ B D a m) ≤ 4 * (m / s * (x.error A D σ + mass D * ω)) := by
  have u k : On 𝒜.sitesᶜ ((A ⊓ B) k) := Class.inf _ (o k) (o' k)
  have w {C} (l : A ⊓ B ≤ C) : x.window κ (A ⊓ B) D a m ≤ x.window κ C D a m := 𝒜.res.window_mono (Lax.mono _ (x.relations_mono l))
  refine (dist_triangle_left _ _ (x.window κ (A ⊓ B) D a m)).trans ?_
  rw [dist_of_le (w inf_le_left), dist_of_le (w inf_le_right)]
  have t := x.torsion_le_add o z p u (ω := ω) fun k m => by simpa [excess_eq_rank_sub_rank_inf₂] using (excess_le_dist₂ ..).trans (n k m)
  have q := div_nonneg hm hs.le
  linarith [x.rk_window_le o z p hm fit hs (hs.le.trans h) k l, x.rk_window_le o' z p hm fit hs (hs.le.trans h) k l, x.le_rk_window u z p hm fit hs h,
    mul_le_mul_of_nonneg_left t q, mul_le_mul_of_nonneg_left (x.error_le_add o z p o' n) q, mul_le_mul_of_nonneg_left (x.torsion_le_error (A := A) (σ := σ) z) q]

end Row
end RankTwoForms.Integers.Orbits
