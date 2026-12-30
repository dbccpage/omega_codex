import Gln.GaussianModel.SteinbergRankThree.Generation.LeafTests
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Rees
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Ideals.Schwarz
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.TaylorPolynomials

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration.Global
open Half Filter
open scoped NNReal

variable [Datum] {𝕜 : Coef} {R : ℕ} {y z : Hs} {X : Type} {Z Z' : Set X} {ρ σ : X → ℝ≥0}

theorem add_le {x y : Cl} {B} (a : ‖x‖₊ ≤ B) (b : ‖y‖₊ ≤ B) : ‖x + y‖₊ ≤ B := (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le a b)

theorem sub_le {x y : Cl} {B} (a : ‖x‖₊ ≤ B) (b : ‖y‖₊ ≤ B) : ‖x - y‖₊ ≤ B := sub_eq_add_neg x y ▸ add_le a (by simpa)

theorem Bd_mono (s : Z' ⊆ Z) (h : ∀ a ∈ Z', ρ a ≤ σ a) : Bd 𝕜 Z ρ ≤ Bd 𝕜 Z' σ := fun _ b a m => (b a (s m)).trans (h a m)

theorem mul_le_Bd {M N} (a : M ≤ Bd 𝕜 Z ρ) (b : N ≤ Bd 𝕜 Z σ) : M * N ≤ Bd 𝕜 Z fun a => ρ a * σ a :=
  Submodule.mul_le.2 fun f x g y z m => (nnnorm_mul (f z) (g z)).trans_le (mul_le_mul' (a x z m) (b y z m))

def swell (R : ℕ) (y : Hs) : ℝ≥0 := 1 ⊔ ℓ * (height y / ℓ ^ R)

theorem one_le_swell (R y) : 1 ≤ swell R y := le_sup_left

theorem le_swell (R y) : 1 ⊔ height y / ℓ ^ R ≤ swell R y := sup_le_sup_left (le_mul_of_one_le_left' one_lt_ell.le) _

theorem coord_sub_le (m : z ∈ region Hs R) (y : Hs) (i) : ‖coord y i - coord z i‖₊ ≤ ℓ ^ R * swell R y :=
  sub_le ((coord_le_height y i).trans ((div_le_iff₀' (pow_pos ell_pos _)).1 (le_sup_right.trans (le_swell R y))))
    (le_mul_of_le_of_one_le (m.1 i) (one_le_swell ..))

theorem mem_of_inside (h : ℓ * height z ≤ ℓ ^ R) : z ∈ region Hs R := mem_region_iff_height.2 ((le_mul_of_one_le_left' one_lt_ell.le).trans h)

theorem exists_extension (R M t : ℕ) : ∃ k : ℕ, ∀ 𝕜 : Coef, ∀ᶠ n : ℕ in atTop, ∀ z : Hs, ℓ * height z ≤ ℓ ^ R → 𝕜.Has z →
    ∀ φ ∈ Sec 𝕜 (region Hs R) 1, ∃ ψ ∈ Sec 𝕜 .univ (swell R · ^ (k * n)),
      ∀ y ∈ region Hs R, ‖φ y - ψ y‖₊ ≤ swell R y ^ (k * n) * ((ℓ : ℝ≥0)⁻¹ ^ M * gap z y ^ t) ^ n := by
  obtain ⟨C₀, -, S⟩ := schwarz_gap
  obtain ⟨C, c⟩ := pow_unbounded_of_one_lt C₀ one_lt_ell
  obtain ⟨j, J⟩ : ∃ j, j = M + C * t + 2 * R * t := ⟨_, rfl⟩
  have p := ell_pos; have q := inv_le_one_of_one_le₀ one_lt_ell.le
  refine ⟨j + t + 1, fun 𝕜 => ?_⟩
  obtain ⟨n₀, G⟩ := runge (P := Hs) 𝕜 R
  filter_upwards [eventually_ge_atTop n₀] with n l z i h φ f
  obtain ⟨g, a, e⟩ := G (j * n) φ f
  obtain _ | r := R
  · exact absurd (i.trans' (le_mul_of_one_le_right' (one_le_height z))) (by simpa using one_lt_ell)
  have m : z ∈ region Hs r := mem_region_iff_height.2 (le_of_mul_le_mul_left (by rwa [← pow_succ']) p)
  have e' : φ - g ∈ Sec 𝕜 (region Hs r) fun _ => (ℓ : ℝ≥0)⁻¹ ^ (j * n) := Sec_mono (region_mono r.le_succ) (fun y m => by
    gcongr; grw [mem_region_iff_height.1 m, pow_succ]; apply le_of_eq; field_simp) e
  set T := Lam.taylorPoly (t * n) z (φ - g)
  have F : IsFn 𝕜 T := (Lam.isLinear_taylorPoly h _).isFn e.1
  have B (y) : ‖T y‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ ((M + C * t) * n) * swell (r + 1) y ^ ((j + t + 1) * n) := by
    have o := one_le_swell (r + 1) y; have u := one_le_pow₀ one_lt_ell.le (n := r + 1)
    refine (Lam.taylorPoly_le_pow e' m (one_le_mul u (one_le_mul u o))
      (mul_le_mul_right (pi_nnnorm_le_iff.2 (coord_sub_le (mem_of_inside i) y)) _) _).trans ?_
    grw [← pow_le_pow_right₀ o (by gcongr; omega : t * n ≤ (j + t + 1) * n), J]
    apply le_of_eq; simp only [inv_pow]; field_simp; ring
  refine ⟨g + T, add_mem (Sec_mono le_rfl (fun y _ => ?_) a) ⟨F, fun y _ => (B y).trans (mul_le_of_le_one_left' (pow_le_one' q _))⟩, fun y x => ?_⟩
  · grw [le_swell]; exact pow_le_pow_right₀ (one_le_swell ..) (by nlinarith [Nat.zero_le (t * n)])
  rw [Pi.add_apply, ← sub_sub]
  refine (S 𝕜 (φ - g - T) z y (t * n) ((ℓ : ℝ≥0)⁻¹ ^ ((M + C * t) * n) * swell (r + 1) y ^ ((j + t + 1) * n)) (e.1.sub F)
    (fun d l => ?_) fun v s => ?_).trans ?_
  · rw [e.1.taylor_sub F, map_sub, Lam.coeff_taylorPoly]; simp [l]
  · rw [swell, height_congr s, ← swell]
    refine sub_le ((e.2 v (by rwa [mem_region_iff_height, ← height_congr s, ← mem_region_iff_height])).trans ?_) (B v)
    beta_reduce
    grw [(le_inv_mul_iff₀ p).2 (le_sup_right : _ ≤ swell (r + 1) v), mul_pow]
    exact mul_le_mul' (pow_le_pow_of_le_one zero_le q (by gcongr; omega)) (pow_le_pow_right₀ (one_le_swell ..) (by gcongr; omega))
  · grw [c.le]; apply le_of_eq; simp only [mul_pow, inv_pow]; field_simp; ring

theorem exists_outside (M t : ℕ) : ∃ k, ∀ R, ∀ z ∈ region Hs R, ∀ y ∉ region Hs R, 1 ≤ swell R y ^ k * ((ℓ : ℝ≥0)⁻¹ ^ M * gap z y ^ t) := by
  obtain ⟨C₀, -, S⟩ := schwarz_near
  obtain ⟨C, c⟩ := pow_unbounded_of_one_lt C₀ one_lt_ell
  have p := ell_pos
  refine ⟨M + C * t, fun R z a y b => ?_⟩
  rw [mem_region_iff_height] at a b
  have l : ℓ ≤ swell R y := le_sup_of_le_right (le_mul_of_one_le_right' ((one_le_div (by positivity)).2 (le_of_not_ge b)))
  have g : 1 ≤ C₀ * gap z y := le_of_not_ge fun l => b (height_congr (S z y l).1 ▸ a)
  grw [one_le_pow₀ g (n := t), c.le, ← l]; apply le_of_eq; simp only [inv_pow]; field_simp; ring

theorem exists_extend (R M t b : ℕ) : ∃ k ≥ b, ∀ 𝕜 : Coef, ∀ᶠ n : ℕ in atTop, ∀ z : Hs, ℓ * height z ≤ ℓ ^ R → 𝕜.Has z →
    ∀ {X : Type} (x : X → Hs) {Z} {W E : X → ℝ≥0} {Q}, Q ≤ Bd 𝕜 Z W → ∀ f ∈ Bd 𝕜 Z fun a => swell R (x a) ^ (b * n) * W a,
      f ∈ pull x (Sec 𝕜 (region Hs R) 1) * Q ⊔ (Bd 𝕜 {a | x a ∈ region Hs R ∧ a ∈ Z} fun a => W a * E a) →
        f ∈ pull x (Sec 𝕜 .univ (swell R · ^ (k * n))) * Q ⊔
          Bd 𝕜 Z fun a => swell R (x a) ^ (k * n) * W a * (E a ⊔ ((ℓ : ℝ≥0)⁻¹ ^ M * gap z (x a) ^ t) ^ n) := by
  obtain ⟨k, H⟩ := exists_extension R M t
  obtain ⟨j, O⟩ := exists_outside M t
  refine ⟨b + k + j, by omega, fun 𝕜 => (H 𝕜).mono fun n H z i h X x Z W E Q q f B m => ?_⟩
  have L {u v} (l : u ≤ v) (y) : swell R y ^ (u * n) ≤ swell R y ^ (v * n) := pow_le_pow_right₀ (one_le_swell ..) (by gcongr)
  obtain ⟨g, G, e, D, s⟩ := Submodule.mem_sup.1 m
  obtain ⟨g', G', A⟩ : ∃ g' ∈ pull x (Sec 𝕜 .univ (swell R · ^ (k * n))) * Q, g - g' ∈ Bd 𝕜 {a | x a ∈ region Hs R ∧ a ∈ Z} fun a =>
      swell R (x a) ^ (k * n) * ((ℓ : ℝ≥0)⁻¹ ^ M * gap z (x a) ^ t) ^ n * W a := by
    refine Submodule.mul_induction_on G ?_ fun _ _ ⟨u, a, b⟩ ⟨v, c, d⟩ => ⟨u + v, add_mem a c, by rw [add_sub_add_comm]; exact add_mem b d⟩
    rintro _ ⟨φ, m, rfl⟩ v w
    obtain ⟨ψ, m, l⟩ := H z i h φ m
    refine ⟨_, Submodule.mul_mem_mul ⟨ψ, m, rfl⟩ w, fun a m => ?_⟩
    rw [← sub_mul, Pi.mul_apply, nnnorm_mul]; exact mul_le_mul' (l _ m.1) (q w a m.2)
  refine Submodule.mem_sup.2 ⟨g', mul_le_mul_left (pull_mono x (Sec_mono le_rfl fun y _ => L (by omega) y)) Q G', f - g', fun a m => ?_, by simp⟩
  by_cases r : x a ∈ region Hs R
  · rw [← s, add_sub_right_comm]
    refine add_le ((A a ⟨r, m⟩).trans ?_) ((D a ⟨r, m⟩).trans ?_) <;> beta_reduce
    · grw [← le_sup_right, L (by omega : k ≤ b + k + j), mul_right_comm]
    · grw [← le_sup_left, ← one_le_swell]; simp
  refine le_trans (b := swell R (x a) ^ ((b + k) * n) * W a * 1 ^ n) ?_ ?_
  · rw [one_pow, mul_one]
    refine sub_le ((B a m).trans (mul_le_mul_left (L (by omega) _) _)) (mul_le_Bd (ρ := fun a => swell R (x a) ^ _) ?_ q G' a m)
    rintro _ ⟨ψ, m, rfl⟩ a -; exact (m.2 _ trivial).trans (L (by omega) _)
  · beta_reduce; grw [O R z (mem_of_inside i) _ r, ← le_sup_right]; apply le_of_eq; ring

end SteinbergRankThree.CoordinateGeneration.Global
