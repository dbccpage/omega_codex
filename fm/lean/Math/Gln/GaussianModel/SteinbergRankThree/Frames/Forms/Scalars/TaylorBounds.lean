import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.TaylorIdentities
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.CanonicalWeight

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Filter Topology Function IsUltrametricDist
open scoped NNReal

variable [Datum] {σ : Scale} {P : Type} [Leaf P] {𝕜 : Coef} {x z : P} {r s B : ℝ≥0}

theorem taylorPoly_le_of_radius {f : P → Cl} (a : IsFn 𝕜 f) (h : r * height x < 1) (b : ∀ y ∈ disc x r, ‖f y‖₊ ≤ B) (p : 1 ≤ s)
    (l : height z ⊔ height x ≤ r * s) (n) : ‖taylorPoly n x f z‖₊ ≤ B * s ^ n := by
  refine nnnorm_sum_le_of_forall_le fun d _ => (nnnorm_monomial_le (r := r * s) (fun v => ?_) _ d.1).trans ?_
  · exact nnnorm_sub_le_of_le ((coord_le_height z v).trans (le_sup_left.trans l)) ((coord_le_height x v).trans (le_sup_right.trans l))
  · rw [mul_pow, ← mul_assoc]; exact mul_le_mul' ((a.cauchy h).1 b _) (pow_le_pow_right₀ p d.2.le)

theorem taylorPoly_le_of_spread {f : Hs → Cl} {x z : Hs} (a : IsFn 𝕜 f) (b : ∀ y, spread x y = 1 → ‖f y‖₊ ≤ B) (h : height x ≤ r)
    (k : height z ≤ r) (n) : ‖taylorPoly n x f z‖₊ ≤ B * (r ^ 2) ^ n := by
  refine ge_of_tendsto (x := 𝓝[>] (r ^ 2)) (((by fun_prop : Continuous fun s : ℝ≥0 => B * s ^ n).tendsto _).mono_left inf_le_left) ?_
  filter_upwards [self_mem_nhdsWithin] with s (l : _ < s)
  have p : 0 < s := zero_le.trans_lt l
  have e : r / s * height x < 1 := by grw [h]; rwa [div_mul_eq_mul_div, div_lt_one p, ← sq]
  refine taylorPoly_le_of_radius a e (fun y m => b y (spread_eq_one_of_lt (lt_of_le_of_lt ?_ e)))
    ((one_le_pow₀ ((one_le_height x).trans h)).trans l.le) (by simp [p.ne', h, k]) n
  rw [mul_comm, ← nnnorm_coord_sub_eq]; gcongr; exact pi_nnnorm_le_iff.2 (disc_symm m)

def core (x : P) : Set P := disc x ((ℓ : ℝ≥0) ^ 2)⁻¹

theorem core_radius (m : x ∈ region P 0) : ((ℓ : ℝ≥0) ^ 2)⁻¹ * height x < 1 :=
  mul_height_lt m (by simpa using inv_lt_one_of_one_lt₀ (one_lt_pow₀ (one_lt_ell : (1 : ℝ≥0) < ℓ) two_ne_zero))

theorem core_subset (m : x ∈ region P 0) : core x ⊆ region P 0 := disc_subset_region m (core_radius m)

theorem taylorPoly_le_of_core {f : P → Cl} (m : x ∈ region P 0) (a : IsFn 𝕜 f) (b : ∀ y ∈ core x, ‖f y‖₊ ≤ B) (n z) :
    ‖taylorPoly n x f z‖₊ ≤ B * (ℓ ^ 2 * height z) ^ n :=
  taylorPoly_le_of_radius a (core_radius m) b (one_le_mul (one_le_pow₀ one_lt_ell.le) (one_le_height z)) (by
    rw [inv_mul_cancel_left₀ (pow_pos ell_pos 2).ne']; exact sup_le le_rfl ((mem_region_iff_height.1 m).trans (by simp))) n

theorem exists_near_inverse {f : σ → P → Cl} (m : x ∈ region P 0) (h : ∀ᶠ i in σ.𝒰, f i ∈ Integral ⊥ (region P 0) ∧ ‖f i x‖₊ = 1) :
    ∃ g : σ → P → Cl, IsMult g ∧ ∀ᶠ i in σ.𝒰, ∀ z ∈ core x, ‖g i z‖₊ ≤ 1 ∧ ‖1 - g i z * f i z‖₊ ≤ size (-1) i := by
  obtain ⟨𝕜, k⟩ := (Coef.eventually_has x).exists
  have d {z} (c : z ∈ core x) {f} (a : f ∈ Integral 𝕜 (region P 0)) (n) : ‖f z - taylorPoly n x f z‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ n := by
    grw [sub_taylorPoly_le (B := 1) a m (core_subset m c), show ‖coord z - coord x‖₊ ≤ _ from pi_nnnorm_le_iff.2 c]
    rw [one_mul, zero_add, pow_one, sq, mul_inv, mul_inv_cancel_left₀ ell_pos.ne']
  let G (i) : P → Cl := (fun _ => (f i x)⁻¹) * ∑ n ∈ Finset.range (σ.N i), (1 - (fun _ => (f i x)⁻¹) * f i) ^ n
  have o : ∀ᶠ i in σ.𝒰, f i ∈ Integral 𝕜 (region P 0) ∧ G i ∈ Integral 𝕜 (region P 0) := h.mono fun i ⟨a, e⟩ =>
    have a : f i ∈ Integral 𝕜 (region P 0) := ⟨a.1.mono bot_le, a.2⟩
    have c : (fun _ => (f i x)⁻¹) ∈ Integral 𝕜 (region P 0) := ⟨isFn_const (inv_mem (a.1.apply_mem k)), by simp [e]⟩
    ⟨a, mul_mem c (sum_mem fun _ _ => pow_mem (sub_mem (one_mem _) (mul_mem c a)) _)⟩
  refine ⟨fun i => taylorPoly (σ.N i) x (G i), ⟨⟨𝕜, o.mono fun _ o => (isLinear_taylorPoly k _).isFn o.2.1⟩, fun R =>
    (IsCount.N.taylorPoly_le m R).imp fun _ b => (b.and o).mono fun _ b => b.1 𝕜 _ b.2.2⟩, ?_⟩
  filter_upwards [h, o] with i ⟨_, e⟩ ⟨a, b⟩ z c
  have n : f i x ≠ 0 := by rw [← nnnorm_ne_zero_iff, e]; simp
  have u := d c b (σ.N i)
  have v := d c a 1
  rw [taylorPoly_one_eq a.1] at v
  have w : 1 - G i z * f i z = (-(f i x)⁻¹ * (f i z - f i x)) ^ σ.N i := by
    rw [show -(f i x)⁻¹ * (f i z - f i x) = 1 - (f i x)⁻¹ * f i z by field_simp; ring]
    simp only [G, Pi.mul_apply, Finset.sum_apply, Pi.pow_apply, Pi.sub_apply, Pi.one_apply]
    linear_combination -mul_neg_geom_sum (1 - (f i x)⁻¹ * f i z) (σ.N i)
  generalize taylorPoly (σ.N i) x (G i) z = y at u
  refine ⟨by simpa using nnnorm_sub_le_of_le (b.2 z (core_subset m c)) (u.trans (pow_le_one₀ zero_le (inv_le_one_of_one_le₀ one_lt_ell.le))), ?_⟩
  rw [show 1 - y * f i z = 1 - G i z * f i z + (G i z - y) * f i z by ring, w, show size (-1) i = (ℓ : ℝ≥0)⁻¹ ^ σ.N i by rw [size_neg]; simp [size]]
  refine nnnorm_add_le_of_le ?_ ((nnnorm_mul _ _).trans_le (mul_le_of_le_of_le_one u (a.2 z (core_subset m c))))
  grw [nnnorm_pow, nnnorm_mul, v]; simp [e]

structure IsReduction (A : σ → (P → Cl) → P → Cl) : Prop where
  isOper : IsOper A
  mul : ∀ᶠ 𝕜 in atTop, ∀ i (f g : P → Cl), IsFn 𝕜 f → IsFn 𝕜 g → A i (f * A i g) = A i (f * g)

structure IsFat (x : P) (A : σ → (P → Cl) → P → Cl) : Prop extends IsReduction A where
  mem : x ∈ region P 0
  le : ∃ n, IsCount n ∧ ∀ᶠ 𝕜 in atTop, ∀ i B, ∀ f ∈ Sec 𝕜 (core x) fun _ => B, ∀ z, ‖A i f z‖₊ ≤ B * (ℓ ^ 2 * height z) ^ n i

theorem isReduction_taylorPoly (t) (x : P) : IsReduction fun i : σ => taylorPoly (expo t i) x :=
  ⟨isOper_taylorPoly (.expo t) x, .of_forall fun _ _ _ _ a b => taylorPoly_mul a b _ _⟩

theorem isFat_taylorPoly (m : x ∈ region P 0) (t) : IsFat x fun i : σ => taylorPoly (expo t i) x :=
  ⟨isReduction_taylorPoly t x, m, _, .expo t, .of_forall fun _ _ _ _ b => taylorPoly_le_of_core m b.1 b.2 _⟩

variable {ι : Type} [Fintype ι] {y : Hs}

theorem height_apply_le (z : ι → Hs) (a) : height (z a) ≤ height z := (height_pi_le.1 le_rfl).2 a

theorem IsGraph.isReduction [DecidableEq ι] {a} {φ : (ι → Hs) → Hs} (h : IsGraph 𝕜 a φ) (t) :
    IsReduction fun i : σ => taylorAlong (expo t i) a φ :=
  ⟨isOper_taylorAlong (.expo t) h.isFn, .of_forall fun _ _ _ _ a b => taylorAlong_mul h.indep a b _⟩

theorem isFat_box (m : y ∈ region Hs 0) (t u) : IsFat (fun _ : Fin 2 => y) fun (i : σ) f =>
    taylorAlong (expo t i) 0 (fun _ : Fin 2 → Hs => y) (taylorAlong (expo u i) 1 (fun _ : Fin 2 → Hs => y) f) where
  isOper := (isOper_point 0 y t).comp (isOper_point 1 y u)
  mul := (Coef.eventually_has y).mono fun 𝕜 k i f g a b => by
    have R := isGraph_const k (0 : Fin 2); have Q := isGraph_const k (1 : Fin 2)
    have h (f g) (c d) : R.tay c (Q.tay d (f * R.tay c (Q.tay d g))) = R.tay c (Q.tay d (f * g)) := by
      rw [eq_comm, ← sub_eq_zero, ← map_sub, ← map_sub, ← mul_sub, ← sub_add_sub_cancel' (Q.tay d g)]
      exact R.tay_tay_eq_zero (by simp) Q (Ideal.mul_mem_left _ _ (Submodule.add_mem_sup (R.sub_tay_mem _ _) (Q.sub_tay_mem _ _)))
    exact congrArg Subtype.val (h ⟨f, mem_Fn.2 a⟩ ⟨g, mem_Fn.2 b⟩ _ _)
  mem := by simpa
  le := ⟨_, (IsCount.expo u).add (.expo t), (Coef.eventually_has y).mono fun 𝕜 k i B f b z => by
    obtain ⟨_, s⟩ := (IsGraph.eventually_slice ((isGraph_const k 1).tay (expo u i) ⟨f, mem_Fn.2 b.1⟩) z 0).exists
    refine (taylorPoly_le_of_core (B := B * (ℓ ^ 2 * height (z 1)) ^ expo u i) m s (fun x c => ?_) _ _).trans ?_
    · obtain ⟨_, s⟩ := (IsGraph.eventually_slice ⟨f, mem_Fn.2 b.1⟩ (update z 0 x) 1).exists
      exact taylorPoly_le_of_core m s (fun x' d => b.2 _ (Sigma.forall.2 (Fin.forall_fin_two.2 ⟨c, d⟩))) _ _
    · grw [height_apply_le z 0, height_apply_le z 1, mul_assoc, ← pow_add]⟩

end SteinbergRankThree.Lam
