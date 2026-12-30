import Gln.GaussianModel.RankTwo.Points.Cuts.ShortDirections.DepthContraction

noncomputable section
namespace RankTwoForms.Points.Knives.Short
open GaussianFoundations Maass Lattices Planes Points.Rows Filter Finset Real
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Q : Width τ}

def Onto (p : RayPrime) (v : L.Place) (θ : ℝ) (Φ : Frame W Q) (A : Qbar → L.Sub Unit) (r M e : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] (c : α → Qbar), Spread W p c → ∀ ε > 0, ε * Q.scale ≤ 1 → Fintype.card α * ε ≤ M →
    Fintype.card α * ε - e ≤ r * jointRank (testAt (power W p 1) v) θ fun j => Φ.kernel Unit 1 (c j) ε ⊔ A (c j)

theorem exists_ratio {P : Leg × Leg → Prop} (h : ∀ᶠ l in farLegs, P l) : ∃ R ≥ (1 : ℝ), ∀ s w : Leg, R * w ≤ s → P (s, w) := by
  obtain ⟨R, l, h⟩ := ((atTop_basis' (1 : ℝ)).comap _).eventually_iff.1 h
  exact ⟨R, l, fun s w l => h ((le_div_iff₀ w.pos).2 l)⟩

theorem exists_square {a w : ℝ} (p : 0 < w) (l : w ≤ a) : ∃ n : ℕ, 0 < n ∧ a ≤ n ^ 2 * w ∧ n ^ 2 * w ≤ 4 * a := by
  obtain ⟨m, h, k⟩ := exists_nat_pow_near ((one_le_div p).2 l) (show (1 : ℝ) < 2 ^ 2 by norm_num)
  rw [le_div_iff₀ p, pow_right_comm] at h; rw [div_lt_iff₀ p, pow_right_comm] at k
  exact ⟨2 ^ (m + 1), by positivity, mod_cast k.le, by push_cast; rw [pow_succ 2]; linarith⟩

theorem usually_onto {Y : Coordinate W} (u : Line.UnitDegree Y.toRules) {d : ℝ} (hd : 0 < d) : ∀ᶠ k : ℕ in atTop, ∀ (Λ : Levels W) {g : Fin k → _} (B) {s : Leg} {σ : ℝ},
    Placed Y.toRules g Λ.sites → 0 < σ → d * σ = k * s → ∃ C, ∃ b > (0 : ℝ), ∀ {η} {w : Leg} {t}, 0 < η → η ≤ b → w ≤ b → 1 ≤ η ^ 4 * w * exp t →
    Usually W t (C * η) fun p v => Onto p v w (Λ.frame (p.1 * σ)) (block Y.toRules g B (p.leg * s) (p.leg * w)) (2 ^ k) (d + 1) (1 / 2) := by
  classical
  filter_upwards [rank_block u (3 * (d + 1) / d) (γ := 1 / 16 / d) (by positivity)] with k ⟨h, hh, H⟩ Λ g B s σ G hσ deg
  obtain ⟨N, hN, farey⟩ := exists_farey
  obtain ⟨R, hR, H⟩ := exists_ratio (H B)
  obtain ⟨a, ha, ea⟩ : ∃ a > 0, a * h = (d + 1) * σ := ⟨_, by positivity, div_mul_cancel₀ _ hh.ne'⟩
  obtain ⟨C, K⟩ := contract (s := s) Y Λ G B (A := N ^ 2 * (4 * a)) (M := d + 1) (M' := N ^ 2 * (d + 1)) (e := 1 / 32 / 2 ^ k) hσ (by linarith) (by positivity)
  refine ⟨|C| + |C|, (1 ⊓ h ⊓ (1 / (N ^ 2 * (5 * a)))) ⊓ (a ⊓ (σ / h) ⊓ (s / R)), by positivity, fun {η w t} hη lη lw deep => ?_⟩
  have hw := w.pos
  obtain ⟨⟨one, ηh⟩, ηa⟩ : (η ≤ 1 ∧ η ≤ h) ∧ η ≤ 1 / (N ^ 2 * (5 * a)) := by simpa only [le_inf_iff] using lη.trans inf_le_left
  obtain ⟨⟨wa, wh⟩, ws⟩ : (w ≤ a ∧ h * w ≤ σ) ∧ R * w ≤ s := by
    simpa only [le_inf_iff, le_div_iff₀' hh, le_div_iff₀' (one_pos.trans_le hR)] using lw.trans inf_le_right
  have deep' : 1 ≤ η * (w * exp t) := by grw [deep, pow_le_of_le_one hη.le one four_ne_zero, mul_assoc]
  have large : N ^ 2 * (5 * a) ≤ w * exp t := by grw [ηa] at deep'; rwa [one_div_mul_eq_div, one_le_div (by positivity)] at deep'
  obtain ⟨n, hn, lo, hi⟩ := exists_square hw wa
  obtain ⟨e, he, mass⟩ : ∃ e > 0, n ^ 2 * e = d + 1 := ⟨_, by positivity, mul_div_cancel₀ _ (by positivity)⟩
  have thin : e ≤ h * w / σ := (le_div_iff₀ hσ).2 (le_of_mul_le_mul_left (by grw [← mul_assoc, mass, ← ea, lo]; linarith) (show (0 : ℝ) < n ^ 2 by positivity))
  have unit := (div_le_one hσ).2 wh
  obtain ⟨U, cU, f⟩ := farey n hn
  have room : (N * n : ℕ) ^ 2 * (w : ℝ) ≤ N ^ 2 * (4 * a) := by grw [← hi]; push_cast; linarith
  have gap : 0 < N ^ 2 * a := by positivity
  obtain ⟨T, sub, cT⟩ := exists_subset_card_eq (s := U) (n := n ^ 2) (by omega)
  have full {S} (l : S ⊆ U) (c : #S = n ^ 2) : Usually W t (C * η) fun p v => d + 1 - 3 / 16 ≤ 2 ^ k * jointRank (testAt (power W p 1) v) w fun z : S =>
      (Λ.frame (p.1 * σ)).kernel Unit 1 z e ⊔ block Y.toRules g B (p.leg * s) (p.leg * w) z := by
    have m : ∑ _ ∈ S, e = d + 1 := by simpa [c]
    refine (K (X := N * n) ((le_mul_of_one_le_left hw.le hR).trans ws) hη one deep (by positivity) room (lt_of_mul_lt_mul_left (by linarith) hw.le)
      (fun z m => f z (l m)) (c.trans_le (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left n hN) 2)) he.le (thin.trans unit) (by simpa using m)
      (by rw [← mass]; push_cast; linarith)).mono le_rfl fun p _ v _ r => ?_
    have H := H s w ws (Λ.frame σ) Unit (g := g) (S := S) (c := id) (ε := fun _ => e) (v := 1) (d := d)
    simp only [Λ.scale_width hσ, Λ.sites_frame, m, div_mul_cancel₀ _ hd.ne', add_comm 1 d, min_self, Line.rankOn, polys_one, Lin.Sub.pow_unit, inf_top_eq] at H
    have H := (abs_le.1 (H hσ deg G ⟨Set.injOn_id _, by positivity, fun _ _ => he.le, fun _ _ => thin⟩ (by linarith) (by norm_num) (by linarith) (by simp))).1
    have r := mul_le_mul_of_nonneg_left r (pow_pos two_pos k).le
    rw [mul_add, mul_left_comm, mul_div_cancel₀ _ (by positivity), zeros] at r
    linarith
  refine ((full sub cT).and (full (sdiff_subset (t := T)) (by rw [card_sdiff_of_subset sub]; omega))).mono (by rw [abs_mul, abs_of_pos hη, add_mul])
    fun p m v lies ⟨r, r'⟩ α _ c spread ε hε short fit => ?_
  have hp : (0 : ℝ) < p.1 := prime_pos p
  have sc := Λ.scale_width (mul_pos hp hσ)
  grw [exp_le_prime m] at large deep'
  have big : (N * n) ^ 2 < p.1 := (Nat.cast_lt (α := ℝ)).1 (lt_of_mul_lt_mul_left (by rw [Nat.cast_pow]; linarith) hw.le)
  have thin' : ε ≤ h * w / σ := (le_div_iff₀ hσ).2 (le_of_mul_le_mul_left (by grw [← ηh]; rw [sc] at short; linarith) hp)
  let D : Depth W := ⟨p, v, w, lies, hw⟩
  have card : #(univ.image c) = Fintype.card α := card_image_of_injective _ (Function.injective_iff_pairwise_ne.2 (spread.distinct.mono fun _ _ h => h.1))
  have nS : Nodes (IntegralAtPrime W p) (univ.image c) := ⟨by simpa using spread.integral, by simpa using spread.distinct.range_pairwise⟩
  have nU := nodes_farey (W := W) f big
  have apart (z) (m : z ∈ U) : ∀ y ∈ univ.image c, Distinct (IntegralAtPrime W p) z y := by simpa using fun j => (f z m).irrational big (spread.irrational j)
  have G : Placed Y.toRules g (Λ.frame (p.1 * σ)).sites := Λ.sites_frame _ ▸ G
  have on := G.on B (p.leg * s) (p.leg * w)
  have three := three_ranks _ D on (v := d + 2) nS nU sub apart hε.le he.le (thin'.trans unit) (G.rk _ _ _) (by rw [card]; linarith)
    (by rw [cT]; push_cast; linarith) (Nat.le_ceil _)
  rw [jointRank_eq_zeros _ D on (c := Subtype.val) (nU.mono sub) (by simp) he.le (thin.trans unit)] at r
  rw [jointRank_eq_zeros _ D on (c := Subtype.val) (nU.mono (sdiff_subset (t := T))) (by simp) he.le (thin.trans unit)] at r'
  rw [jointRank_eq_zeros _ D on nS (by simp) hε.le (thin'.trans unit)]
  have H := H (p.leg * s) (p.leg * w) (by grw [Leg.coe_mul, Leg.coe_mul, mul_left_comm, ws]) (Λ.frame (p.1 * σ)) (Fin ⌈d + 2⌉₊) (g := g) (S := (univ.image c).disjSum U)
    (c := Sum.elim id id) (ε := Sum.elim (fun _ => ε) fun _ => e) (v := d + 2) (d := d)
  simp only [sc, Leg.coe_mul, p.coe_leg, div_mul_cancel₀ _ hd.ne', show h * (p.1 * w) / (p.1 * σ) = h * w / σ by field_simp] at H
  have inj : Set.InjOn (Sum.elim id id) ((univ.image c).disjSum U : Set (Qbar ⊕ Qbar)) := by
    rintro (x | x) m (y | y) k (rfl : x = y) <;> simp only [mem_coe, inl_mem_disjSum, inr_mem_disjSum] at m k
    exacts [rfl, ((apart x k x m).1 rfl).elim, ((apart x m x k).1 rfl).elim, rfl]
  have H := (abs_le.1 (H (by positivity) (by linear_combination p.1 * deg) G ⟨inj, by positivity, by simp [hε.le, he.le], by simp [thin, thin']⟩
    (by simp [card, cU]; linarith) (by linarith) (by linarith) (by simpa using Nat.le_ceil (d + 2)))).2
  grw [min_le_right] at H
  simp only [card] at three
  have three := mul_le_mul_of_nonneg_left three (pow_pos two_pos k).le
  rw [mul_add, mul_add, ← div_eq_mul_inv, mul_div_cancel₀ _ (by positivity)] at three
  linarith

end RankTwoForms.Points.Knives.Short
