import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.HeightBound
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.SurfaceDivisionFactor
namespace SteinbergRankThree.Isogeny.Layers
open Filter
open scoped UpperHalfPlane
variable {S M ι : Type} [Ring S] [AddCommGroup M] [Module S M] [Module ℂ M] [Fintype ι] {s t : ι → ℤ} {f f' : Bool} {τ : Bool → ℍ} {u : ℝ}

theorem Compatible.smul (h : Compatible f s f' t) {m n : ℤ} (a : m ≠ 0) (b : n ≠ 0) : Compatible f (m • s) f' (n • t) := by
  unfold Compatible at *; split <;> simp only [*, ite_true, ite_false, LinearIndependent.pair_iff, smul_smul] at h ⊢
  · exact fun p q e => by simpa [a, b] using h _ _ e
  · simp [-zsmul_eq_mul, *]

namespace Sheaf
variable (F : Sheaf S M ι τ)

@[simps] def pull (n : Bool → ℤ) (z : ∀ f, n f ≠ 0) : Sheaf S M ι τ where
  Γ f s := F.Γ f (n f • s)
  flat f _ h := F.flat f (smul_ne_zero (z f) h)
  scale {f s _ _ _ k} h p m := smul_comm k (n f) s ▸ F.scale (smul_ne_zero (z f) h) p m
  exists_plane h := F.exists_plane (h.smul (z _) (z _))
  diagonal {f s t _ _ _} h m := smul_add (n f) s t ▸ F.diagonal (h.smul (z f) (z f)) m

variable [Algebra ℂ S] [IsScalarTower ℂ S M]

omit [Algebra ℂ S] [IsScalarTower ℂ S M] in
theorem plane_eq_bot (h : F.values u = ⊥) (z : s ⬝ᵥ t ≠ 0) {m d : ℤ} (l : m * d < u * (s ⬝ᵥ t : ℤ) ^ 2) (a c : ℂ) :
    plane (F.Γ true s m a) (F.Γ false t d c) = ⊥ := eq_bot_iff.2 fun Φ k => funext₂ fun x y => by
  have A := F.flat true (ne_zero_of_dot z).1; have B := F.flat false (ne_zero_of_dot z).2
  obtain p | p := le_total m 0
  · exact congrFun (A.eq_zero_of_nonpos (k.1 y) p) x
  obtain q | q := le_total d 0
  · exact congrFun (B.eq_zero_of_nonpos (k.2 x) q) y
  lift m to ℕ using p; lift d to ℕ using q
  exact h.le (Submodule.subset_span ⟨s, t, m, d, _, _, l, _, A.plane_shift (flip_mem (B.plane_shift (flip_mem k) y)) x, by simp⟩)

variable [HasDim S] [Nontrivial ι]

theorem le_realDim_plane₂ [FinMod S M] (h : F.values u = ⊤) (z : s ⬝ᵥ t ≠ 0) (m d : ℕ) (a c : ℂ) :
    d * ((m - u * (s ⬝ᵥ t : ℤ) ^ 2) * size S M) ≤ realDim (plane (F.Γ true s m a) (F.Γ false t d c)) := by
  have := (F.flat true (ne_zero_of_dot z).1).finDim m a
  grw [F.le_realDim_plane_one h z m a c, realDim_plane_comm, (F.flat false (ne_zero_of_dot z).2).mul_realDim_plane_le _ d c c, realDim_plane_comm]

theorem le_realDim_plane_cover [FinMod S M] [Strict S M] (h : F.values u = ⊤) (z : s ⬝ᵥ t ≠ 0) (m : ℕ) {d n : ℕ} (p : 0 < n) (l : d ≤ n ^ 2) (a c : ℂ) :
    (m * d - u * (s ⬝ᵥ t : ℤ) ^ 2 * n ^ 2) * size S M ≤ realDim (plane (F.Γ true s m a) (F.Γ false ((n : ℤ) • t) d c)) := by
  obtain ⟨zs, zt⟩ := ne_zero_of_dot z
  obtain ⟨k, e⟩ := Nat.le.dest l
  have A := F.flat true zs; have := A.finDim m a; have := A.strict m a
  have b := (F.flat false (smul_ne_zero (by omega : (n : ℤ) ≠ 0) zt)).realDim_plane_add_le (F.Γ true s m a) d k c
  rw [show (d + k : ℤ) = n ^ 2 * (1 : ℕ) by norm_cast; omega, F.realDim_plane_cover _ zt p false 1 c, A.realDim_eq_mul_size] at b
  simp only [realDim_plane_comm _ (F.Γ true s m a), Nat.cast_one] at b
  grw [← F.le_realDim_plane_one h z m a c] at b
  rify at e; rw [← e] at b ⊢; linarith

variable [DecidableEq ι]

omit [AddCommGroup M] [Module S M] [Module ℂ M] [IsScalarTower ℂ S M] in
theorem frequently_isSharp {h : ℝ} (p : 0 < h) : ∃ᶠ b in atTop, ∃ u > h, ∀ (M : Type) [AddCommGroup M] [Module S M] [Module ℂ M] [IsScalarTower ℂ S M]
    (F : Sheaf S M ι τ), F.IsWindow h u → ∃ F' : Sheaf S M ι τ, F'.IsSharp b := by
  obtain ⟨r, q, rfl⟩ : ∃ r > 0, r ^ 2 = h := ⟨√h, by positivity, Real.sq_sqrt p.le⟩
  refine (tendsto_nat_floor_mul_atTop r q).frequently (Eventually.frequently ?_)
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop (r ^ 3)] with n p big
  have lo := Nat.floor_le (by positivity : 0 ≤ r * n); have hi := Nat.lt_floor_add_one (r * n)
  generalize ⌊r * n⌋₊ = b at lo hi
  refine ⟨((b + 2) / n) ^ 2, by gcongr; rw [lt_div_iff₀ (by positivity)]; linarith, fun M _ _ _ _ F k => ?_⟩
  have := k.finMod; have := k.strict
  refine ⟨F.pull (cond · 1 n) (by simp [p.ne']), k.finMod, k.size_pos, fun {s t m d a c Φ α _ y} z w ap e l => ?_, fun i m d a c l => ?_⟩
  · simp only [pull_Γ, cond, one_smul] at w
    have z' : s ⬝ᵥ (n : ℤ) • t ≠ 0 := by rw [dotProduct_smul]; exact smul_ne_zero (by omega) z
    have B := F.flat false (ne_zero_of_dot z').2; have := B.finDim d c; have := B.strict d c
    refine (F.flat true (ne_zero_of_dot z).1).plane_eq_zero_of_bot w ap e fun _ => F.plane_eq_bot k.values_bot z' ?_ ..
    rw [dotProduct_smul, smul_eq_mul]; rify at l; grw [mul_pow, lo] at l; push_cast; linarith
  · have o : b ^ 3 ≤ (n ^ 2) ^ 2 := by rify; grw [lo, mul_pow, big]; linarith
    simpa [div_pow, p.ne'] using F.le_realDim_plane_cover k.values_top (s := Pi.single i 1) (t := Pi.single i 1) (by simp) m p
      ((Nat.pow_le_pow_iff_left two_ne_zero).1 (l.trans o)) a c

end Sheaf
