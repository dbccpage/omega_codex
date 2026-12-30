import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Ideals.DiagonalWeight
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Taylor

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal MatrixGroups Topology
open Function Set Filter Ideals
open MvPowerSeries (coeff)

variable [Datum] {P : Type} [Leaf P] {𝕜 : Coef} {r s B : ℝ≥0} {t : ℕ}

def ZeroAt (x : P) (t : ℕ) (f : P → Cl) : Prop := ∀ α : Var P →₀ ℕ, α.degree < t → coeff α (taylor x f) = 0

theorem IsFn.zeroAt_one {f : P → Cl} (a : IsFn 𝕜 f) {x} : ZeroAt x 1 f ↔ f x = 0 := by
  simp [ZeroAt, Finsupp.degree_eq_zero_iff, a.constantCoeff_taylor]

theorem ZeroAt.le_disc {f : P → Cl} {x} (v : ZeroAt x t f) (a : IsFn 𝕜 f) (h : r * height x < 1) (b : ∀ y ∈ disc x r, ‖f y‖₊ ≤ B) (l : s ≤ 1) :
    ∀ y ∈ disc x (r * s), ‖f y‖₊ ≤ B * s ^ t := (a.cauchy (by grw [l, mul_one, h])).2 fun α => by
  obtain k | k := lt_or_ge α.degree t
  · simp [v α k]
  · rw [mul_pow, ← mul_assoc]; exact mul_le_mul' ((a.cauchy h).1 b α) (pow_le_pow_right_of_le_one' l k)

theorem IsFn.zeroAt_of_disc {f : P → Cl} {x} (a : IsFn 𝕜 f) (h : ∀ᶠ r in 𝓝 0, ∀ y ∈ disc x r, ‖f y‖₊ ≤ B * r ^ t) : ZeroAt x t f := fun α l => by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
  have T : Tendsto (fun r => B * r ^ (k + 1)) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have S : Tendsto (· * height x) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine nnnorm_eq_zero.1 (nonpos_iff_eq_zero.1 (ge_of_tendsto (T.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_))
  filter_upwards [nhdsWithin_le_nhds (h.and (S.eventually_lt_const one_pos)), self_mem_nhdsWithin] with r ⟨b, c⟩ (p : 0 < r)
  exact le_of_mul_le_mul_right (((a.cauchy c).1 b α).trans_eq (by ring)) (pow_pos p _)

variable {f : Hs → Cl} {x y z : Hs}

theorem Hs.mem_disc_iff_vec : y ∈ disc x r ↔ ‖x.vec - y.vec‖₊ ≤ r := by
  rw [← nnnorm_neg, neg_sub, pi_nnnorm_le_iff, Fin.forall_fin_succ']
  exact (and_iff_left (by simp)).symm

private theorem radius (x : Hs) : (ℓ * height x)⁻¹ * height x < 1 := by
  rw [mul_inv, inv_mul_cancel_right₀ (height_pos x).ne']; exact inv_lt

private theorem in_disc (h : ℓ * height x * (height x * height z) ^ 6 * gap x z ≤ s) : z ∈ disc x ((ℓ * height x)⁻¹ * s) := by
  grw [Hs.mem_disc_iff_vec, le_inv_mul_iff₀ (mul_pos ell_pos (height_pos x)), vec_sub_le_gap, ← mul_assoc, h]

private theorem of_disc (h : y ∈ disc x (ℓ * height x)⁻¹) : spread x y = 1 ∧ gap x y < 1 :=
  have : height x * ‖x.vec - y.vec‖₊ < 1 := by grw [Hs.mem_disc_iff_vec.1 h, mul_comm]; exact radius x
  ⟨spread_eq_one_of_lt this, (gap_le_height x y).trans_lt this⟩

theorem IsFn.zeroAt_iff (a : IsFn 𝕜 f) : ZeroAt x t f ↔ ∃ B C : ℝ≥0, ∀ y, spread x y = 1 → C * gap x y ≤ 1 → ‖f y‖₊ ≤ B * gap x y ^ t := by
  refine ⟨fun v => ?_, fun ⟨B, C, h⟩ => a.zeroAt_of_disc (B := B * height x ^ t) ?_⟩
  · obtain ⟨R, m⟩ := exists_region x
    obtain ⟨B, b⟩ := bounded (a.nef R)
    simp only [mem_region_iff_height] at m b
    let C := ℓ * height x * (height x * height x) ^ 6
    refine ⟨B * C ^ t, C, fun y e l => ?_⟩
    rw [mul_assoc, ← mul_pow]
    exact v.le_disc a (radius x) (fun y d => b y (height_congr (of_disc d).1 ▸ m)) l y (in_disc (by rw [← height_congr e]))
  · have S (c : ℝ≥0) : Tendsto (c * ·) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [(S (height x)).eventually_lt_const one_pos, (S (C * height x)).eventually_le_const one_pos] with r p q y m
    rw [Hs.mem_disc_iff_vec] at m
    grw [h y (spread_eq_one_of_lt (by grw [m, p])) (by grw [gap_le_height, m, ← mul_assoc, q]), gap_le_height, m, mul_pow, mul_assoc]

theorem ZeroAt.comp_smul {γ : GL (Fin 3) ℚ_[ℓ]} (v : ZeroAt (γ • x) t f) (a : IsFn 𝕜 f) : ZeroAt x t fun z => f (γ • z) :=
  have ⟨B, C, h⟩ := a.zeroAt_iff.1 v
  (IsFn.zeroAt_iff (𝕜 := 𝕜) (by is_fn)).2 ⟨B, C, fun y => by simpa using h (γ • y)⟩

theorem schwarz_near : ∃ C ≥ (1 : ℝ≥0), ∀ x z, C * gap x z ≤ 1 → spread x z = 1 ∧ ∀ 𝕜 f t B, IsFn 𝕜 f → ZeroAt x t f →
    (∀ y, spread x y = 1 → gap x y < 1 → ‖f y‖₊ ≤ B) → ‖f z‖₊ ≤ B * (C * gap x z) ^ t := by
  have C : 1 < (ℓ : ℝ≥0) ^ 38 := one_lt_pow₀ one_lt_ell (by simp)
  refine ⟨_, C.le, fun x z l => ?_⟩
  obtain ⟨γ, h⟩ := exists_crest x
  have g : gap x z < 1 := lt_of_not_ge fun k => l.not_gt (one_lt_mul_of_lt_of_le' C k)
  have d : γ • z ∈ disc (γ • x) (_ * (ℓ ^ 38 * gap x z)) := in_disc (by
    grw [height_le_spread (γ • x) (γ • z), height_crest h, spread_smul, gap_smul, spread_le_of_gap g]; exact le_of_eq (by ring))
  refine ⟨by simpa using (of_disc (x := γ • x) (y := γ • z) fun i => (d i).trans (mul_le_of_le_one_right' l)).1, fun 𝕜 f t B a v b => ?_⟩
  simpa using (ZeroAt.comp_smul (γ := γ⁻¹) (x := γ • x) (t := t) (by simpa) a).le_disc (𝕜 := 𝕜) (B := B) (by is_fn) (radius _)
    ((MulAction.surjective γ).forall.2 fun y m => by simpa using b y (by simpa using (of_disc m).1) (by simpa using (of_disc m).2)) l _ d

theorem schwarz_gap : ∃ C ≥ (1 : ℝ≥0), ∀ 𝕜 f x z t B, IsFn 𝕜 f → ZeroAt x t f → (∀ y, spread z y = 1 → ‖f y‖₊ ≤ B) →
    ‖f z‖₊ ≤ B * (C * gap x z) ^ t := by
  refine schwarz_near.imp fun C ⟨c, h⟩ => ⟨c, fun 𝕜 f x z t B a v b => ?_⟩
  obtain l | l := le_total (C * gap x z) 1
  · exact (h x z l).2 𝕜 f t B a v fun y e _ => b y (spread_eq_one.2 fun a => (spread_eq_one.1 (h x z l).1 a).symm.trans (spread_eq_one.1 e a))
  · exact le_mul_of_le_of_one_le (b z (spread_self z)) (one_le_pow₀ l)

theorem schwarz_section : ∃ C ≥ (1 : ℝ≥0), ∀ 𝕜 x (R n t : ℕ) B, ∀ f ∈ Sec 𝕜 (region Hs R) fun z => B * canon z ^ n, ZeroAt x t f →
    f ∈ Sec 𝕜 (region Hs R) fun z => B * canon z ^ n * (C * gap x z) ^ t :=
  schwarz_gap.imp fun C ⟨c, h⟩ => ⟨c, fun 𝕜 x R n t B f a v => ⟨a.1, fun z m => h 𝕜 f x z t _ a.1 v fun y e =>
    canon_congr e ▸ a.2 y (by rwa [mem_region_iff_height, ← height_congr e, ← mem_region_iff_height])⟩⟩

theorem IsFn.exists_slice {Q : Type} [Leaf Q] {F : P × Q → Cl} (h : IsFn 𝕜 F) (p : P) : ∃ 𝕜', IsFn 𝕜' fun z => F (p, z) :=
  have ⟨k, a, b⟩ := ((Coef.eventually_has p).and (eventually_ge_atTop 𝕜)).exists
  ⟨k, (h.mono b).comp ((isFn_point a).prodMk isFn_id)⟩

theorem schwarz_graph : ∃ C ≥ (1 : ℝ≥0), ∀ (P : Type) [Leaf P] (𝕜) (φ : P → Hs) (R n t : ℕ) (B : P → ℝ≥0),
    ∀ F ∈ Sec 𝕜 (region (P × Hs) R) fun z => B z.1 * canon z.2 ^ n, (∀ p ∈ region P R, ZeroAt (φ p) t fun z => F (p, z)) →
    F ∈ Sec 𝕜 (region (P × Hs) R) fun z => B z.1 * canon z.2 ^ n * (C * gap (φ z.1) z.2) ^ t := by
  refine schwarz_section.imp fun C ⟨c, h⟩ => ⟨c, fun P _ 𝕜 φ R n t B F a v => ⟨a.1, fun z m => ?_⟩⟩
  obtain ⟨k, f⟩ := a.1.exists_slice z.1
  rw [mem_region_prod] at m
  exact (h k _ R n t (B z.1) _ ⟨f, fun y i => a.2 (z.1, y) (mem_region_prod.2 ⟨m.1, i⟩)⟩ (v _ m.1)).2 _ m.2

end SteinbergRankThree.Half
