import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.PolesSmithForm

noncomputable section
namespace SteinbergForms.Cover.Levels
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Matrix
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Filling.Divisor (poles)
open Flags (share ht)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Γ : Type} [Group Γ] {Y : Fibre n K} (T : Y.Toric Γ) {ε s t : ℝ}
  {w : Fin 2 → ℝ} {a : Y.Pt → Bop K}

theorem share_le_of_level {v v' : Y.Vertex} (m : a ∈ Y.forms (poles n w)) (h : ∀ w, level v (poles n w) 0 = level v' (poles n w) 0) (l : s < t) :
    share v s a ≤ share v' t a := by
  have p : (poles n 1).Ample := by simp [Divisor.Ample]
  refine (ge_of_tendsto ((p.tendsto_volume (poles n w)).mul_const (share v' t a)) ((eventually_gt_atTop 0).mono fun x q => ?_)).trans (one_mul _).le
  rw [div_mul_eq_mul_div, le_div_iff₀' (p.smul q).volume_pos, ← map_smul]
  exact share_le v v' (α := 0) (β := 0) m (by rw [neg_zero, h]) (by rw [neg_zero, ← _root_.map_add, h]) (by simpa)

def root (k : Fin 2) (i : Fin n) : ℤ := (if i = pole n k then 1 else 0) - if i = pole n (k + 1) then 1 else 0

@[simp] theorem root_pole (k) : root k (pole n k) = 1 := by
  have : (0 : Fin n) ≠ ⊤ := by have := Nat.AtLeastTwo.prop (n := n); simp [Fin.ext_iff]; omega
  fin_cases k <;> simp [root, pole, this, this.symm]

variable (n) in
def torus (M : ℤ) : SL(n, ℚ_[ℓ]) := ⟨diagonal fun i => (ℓ : ℚ_[ℓ]) ^ (M * root 0 i), by
  have : (ℓ : ℚ_[ℓ]) ≠ 0 := NeZero.ne _
  simp only [det_diagonal, root, mul_sub, zpow_sub₀ this, Finset.prod_div_distrib]; simp [zpow_ne_zero _ this]⟩

theorem torus_inv (M) : (torus n M)⁻¹ = torus n (-M) := inv_eq_of_mul_eq_one_left (Subtype.ext ((diagonal_mul_diagonal ..).trans (by simp [zpow_ne_zero, NeZero.ne])))

theorem form_torus (b : SL(n, ℚ_[ℓ])) (M k) (i : Fin n) : ((b * torus n M) • Wall.coord k i).form = (ℓ : ℚ_[ℓ]) ^ (M * root k i) • (b • Wall.coord k i).form := by
  have : Wall.mat k (torus n M) = diagonal fun i => (ℓ : ℚ_[ℓ]) ^ (M * root k i) := by
    fin_cases k; · rfl
    change ((torus n M)⁻¹).1ᵀ = _
    rw [torus_inv, torus, diagonal_transpose]; congr! 3; simp only [root]; rw [neg_mul_comm, neg_sub]; rfl
  simp only [mul_smul, Wall.form_smul, Wall.side_smul, Wall.coord_side, this, show (Wall.coord k i).form = Pi.single i 1 from rfl, diagonal_mulVec_single, ← mulVec_smul, ← Pi.single_smul', smul_eq_mul]

theorem ord_torus (b : SL(n, ℚ_[ℓ])) (M k i) : ∀ᶠ y in Y.large, Y.ord y ((b * torus n M) • .coord k i) = M * root k i * T.size k + Y.ord y (b • .coord k i) := by
  simpa using T.ord_smul (l := b • .coord k i) (l' := (b * torus n M) • .coord k i) rfl (form_torus b M k i)

theorem ht_torus (v : Y.Vertex) (b : SL(n, ℚ_[ℓ])) (M k i) : ht v ((b * torus n M) • .coord k i) = M * root k i * T.size k + ht v (b • .coord k i) := by
  obtain ⟨y, p, q, r⟩ := (((ord_torus T b M k i).filter_mono v.ae_le).and ((Flags.ae_ord v ((b * torus n M) • .coord k i)).and (Flags.ae_ord v (b • .coord k i)))).exists
  simp only [Wall.side_smul] at q r; linarith

theorem exists_cone : ∃ C > (0 : ℝ), ∀ Θ ≥ (1 : ℝ), ∃ M, ∀ r, (∀ k i, r k i ∈ Set.Icc 0 Θ) → ∃ r', 0 ≤ r' ∧ (∀ k, r' k (pole n k) = 0) ∧ ‖r'‖ ≤ C * Θ ∧
    ∀ b, (∀ k, b • Wall.pole n k = .pole n k) → ∀ w, level (T.vertex (b * torus n M) r) (poles n w) 0 = level (T.vertex b r') (poles n w) 0 := by
  obtain ⟨N, big⟩ := (eventually_all.2 fun k => (tendsto_natCast_atTop_atTop.atTop_mul_const (T.size_pos k)).eventually_ge_atTop 1).exists
  refine ⟨1 + 4 * (N * ‖T.size‖), by positivity, fun Θ p => ⟨⌈Θ⌉ * N, fun r h => ?_⟩⟩
  have bound (k) : (⌈Θ⌉ * N : ℤ) * T.size k ∈ Set.Icc Θ (2 * Θ * (N * ‖T.size‖)) := by
    have := Int.le_ceil Θ; have := T.size_pos k
    push_cast; rw [mul_assoc (⌈Θ⌉ : ℝ)]
    exact ⟨by nlinarith [big k], mul_le_mul (by linarith [Int.ceil_lt_add_one Θ])
      (by gcongr; exact (le_abs_self _).trans (norm_le_pi_norm T.size k)) (by positivity) (by positivity)⟩
  generalize (⌈Θ⌉ * N : ℤ) = M at bound
  obtain ⟨c, hc⟩ : ∃ c : Fin 2 → ℝ, ∀ k, c k = r k (pole n k) - M * T.size k := ⟨_, fun _ => rfl⟩
  obtain ⟨r', e⟩ : ∃ r' : Fin 2 → Fin n → ℝ, ∀ k i, r' k i = r k i - M * root k i * T.size k - c k := ⟨_, fun _ _ => rfl⟩
  have z (k) : r' k (pole n k) = 0 := by simp [e, hc]
  have mem (k i) : r' k i ∈ Set.Icc 0 ((1 + 4 * (N * ‖T.size‖)) * Θ) := by
    obtain rfl | ne := eq_or_ne i (pole n k)
    · simp [z]; positivity
    obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ := And.intro (bound k) (And.intro (h k i) (h k (pole n k)))
    simp only [e, hc, root, ne, ite_false]; split <;> push_cast <;> constructor <;> linarith
  refine ⟨r', (mem · · |>.1), z, (pi_norm_le_iff_of_nonempty _).2 fun k => (pi_norm_le_iff_of_nonempty _).2 fun i => (abs_of_nonneg (mem k i).1).trans_le (mem k i).2,
    fun b fix w => ?_⟩
  have p (k i) : ht (T.vertex (b * torus n M) r) (b • .coord k i) = r' k i + c k := by
    linarith [e k i, ht_torus T (T.vertex (b * torus n M) r) b M k i, Flags.ht_basis T (b * torus n M) r k i]
  have q : (T.vertex (b * torus n M) r).height (poles n w) = ∑ k, w k * c k := by
    rw [Divisor.poles_apply, map_sum]; exact Finset.sum_congr rfl fun k _ => by rw [← fix, Flags.height_single, p, z, zero_add]
  rw [level, level, q, height_poles T fix]
  simp only [z, mul_zero, Finset.sum_const_zero, zero_add, twist_zero]
  refine le_antisymm (twist_le_iff.2 ?_) ?_
  · simpa only [Divisor.deg_poles] using Flags.lattice_le_twist T (b := b * torus n M) (r := r) (b' := b) (r' := r') c
      (fun k i => by rw [ht_torus T, Flags.ht_basis, e]; linarith) (poles n w)
  · simpa only [Divisor.deg_poles, mul_neg, Finset.sum_neg_distrib, neg_neg] using
      Flags.lattice_le_twist T (b := b) (r := r') (b' := b * torus n M) (r' := r) (-c ·) (by simp [p]) (poles n w)

theorem exists_flag (F : T.Flags) (p : 0 ≤ w) (m : a ∈ Y.forms (poles n w)) (e : 0 < ε) : ∃ h : ℝ → SL(n, ℚ_[ℓ]),
    (∀ Θ Ψ, ∃ C, ∀ᶠ y in Y.large, Y.weight y ((poles n Ψ).mapDomain (h Θ • ·)) ≤ C + Y.weight y (poles n Ψ)) ∧
    (∀ᶠ Θ in atTop, ∀ r, (∀ k i, r k i ∈ Set.Icc 0 Θ) → Y.gauss.rank a - ε ≤ share (T.vertex 1 r) (ε * Θ) (a ∘ T.move (1, h Θ))) ∧
    ∀ f ∈ Y.forms (poles n w), ∃ s, ∀ Θ ≥ 1, ∀ r, (∀ k i, r k i ∈ Set.Icc 0 Θ) → share (T.vertex 1 r) s (f ∘ T.move (1, h Θ)) ≤ 0 := by
  obtain ⟨C, pos, cone⟩ := exists_cone T
  choose! M cone using cone
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (C + 1)
  obtain ⟨b, fix, good⟩ := F w a m δ d
  have len {f} (m : f ∈ Y.forms (poles n w)) (g r s t) : (T.vertex 1 r).length s t (f ∘ T.move (1, g⁻¹)) = (T.vertex g r).length s t f := by
    simpa using T.length_move (1, g⁻¹) g r s t m
  refine ⟨fun Θ => (b * torus n (M Θ))⁻¹, fun Θ Ψ => ⟨∑ k, Ψ k * (-M Θ * T.size k), ?_⟩, ?_, fun f m => ?_⟩
  · filter_upwards [eventually_all.2 fun k => ord_torus T 1 (-M Θ) k (pole n k)] with y h
    simp only [one_mul, one_smul] at h
    simp [Divisor.poles_apply, Finsupp.mapDomain_add, Forms.weight, mul_smul, inv_smul_eq_iff.2 (fix _).symm, torus_inv, h]; linarith
  · filter_upwards [(tendsto_id.const_mul_atTop pos).eventually good, eventually_ge_atTop 1, (tendsto_id.const_mul_atTop d).eventually_gt_atTop 2] with Θ good one big r h
    obtain ⟨r', nn, z, l, eq⟩ := cone Θ one r h
    dsimp only [id] at good big
    refine le_trans (by nlinarith) ((good r' nn z l).trans ?_)
    grw [Flags.length_le _ _ (by simp), add_sub_cancel_left, one_mul, share_le_of_level m (eq b fix · |>.symm) (lt_add_one _)]
    exact share_le_of_length _ _ (by nlinarith) (len m ..).symm
  obtain ⟨t, i⟩ := ((T.vertex b 0).eventually_integral m).exists
  refine ⟨-t - 3, fun Θ one r h => ?_⟩
  obtain ⟨r', nn, z, -, eq⟩ := cone Θ one r h
  grw [share_le_of_length _ _ (lt_add_one _) (len m ..), share_le_of_level m (eq b fix) (lt_add_one _)]
  exact (share_eq_zero _ (t := -t) (by simpa [height_poles T fix, z, twist_le_iff] using ((Flags.le_of_le T b nn).integral (by simpa) i).vanishes.ae) (by linarith)).le

end SteinbergForms.Cover.Levels
