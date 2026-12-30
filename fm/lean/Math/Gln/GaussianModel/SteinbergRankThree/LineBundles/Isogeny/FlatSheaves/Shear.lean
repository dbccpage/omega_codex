import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.LineCovers
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers
open Filter
open scoped UpperHalfPlane Nat
variable {ι : Type} [Fintype ι] {s s' t v : ι → ℤ}

theorem ne_zero_of_dot (h : s ⬝ᵥ t ≠ 0) : s ≠ 0 ∧ t ≠ 0 := by constructor <;> rintro rfl <;> simp at h

theorem exists_orthogonal [Nontrivial ι] (t : ι → ℤ) : ∃ v ≠ 0, v ⬝ᵥ t = 0 := by
  classical
  obtain ⟨i, j, h⟩ := exists_pair_ne ι
  by_cases a : t i = 0
  · exact ⟨Pi.single i 1, by simpa⟩
  · exact ⟨Pi.single j (t i) - Pi.single i (t j), fun e => a (by simpa [h] using congrFun e j), by simp [mul_comm]⟩

theorem exists_dot_ne (h : s ⬝ᵥ t ≠ 0) (z : v ≠ 0) : ∃ t, t ⬝ᵥ s ≠ 0 ∧ v ⬝ᵥ t ≠ 0 := by
  by_contra! k
  have a := k t; have b := k v; have c := k (t + v); have := dotProduct_self_eq_zero.not.2 z
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm t] at a c
  omega

variable {S M : Type} [Ring S] [AddCommGroup M] [Module S M] [Module ℂ M] {a c : ℂ} {Φ : ℂ → ℂ → M} {f f' : Bool} {τ : Bool → ℍ} {u : ℝ} {w : M}

namespace Sheaf
variable (F : Sheaf S M ι τ)

def Has (u : ℝ) (f : Bool) (s : ι → ℤ) (f' : Bool) (t : ι → ℤ) (w : M) : Prop :=
  ∃ (m d : ℕ) (a c : ℂ), m * d < u * (s ⬝ᵥ t : ℤ) ^ 2 ∧ ∃ Φ ∈ plane (F.Γ f s m a) (F.Γ f' t d c), Φ 0 0 = w

theorem dot_ne {r : ℝ} (l : r < u * (s ⬝ᵥ t : ℤ) ^ 2) (p : 0 ≤ r := by positivity) : s ⬝ᵥ t ≠ 0 := fun e => p.not_gt (by simpa [e] using l)

variable {F} in
theorem Has.ne (h : F.Has u f s f' t w) : s ⬝ᵥ t ≠ 0 := have ⟨_, _, _, _, l, _⟩ := h; dot_ne l

variable {F} in
theorem Has.symm (h : F.Has u f s f' t w) : F.Has u f' t f s w :=
  have ⟨m, d, a, c, l, _, k, e⟩ := h; ⟨d, m, c, a, by rwa [mul_comm, dotProduct_comm], _, flip_mem k, e⟩

theorem plane_scale {B} {m n : ℤ} (z : s ≠ 0) (p : n ≠ 0) (k : Φ ∈ plane (F.Γ f s m a) B) :
    (fun y => Φ (n * y)) ∈ plane (F.Γ f (n • s) (n ^ 2 * m) (n * a)) B := ⟨fun x => F.scale z p (k.1 x), fun _ => k.2 _⟩

variable [Algebra ℂ S] [IsScalarTower ℂ S M]

theorem shear {m m' d : ℤ} (h : f ≠ f') (k : Φ ∈ plane (F.Γ f s m a) (F.Γ f' t d c)) (z : s ⬝ᵥ t ≠ 0) (e : s' ⬝ᵥ t = s ⬝ᵥ t) (l : m + 3 ≤ m') (a' : ℂ) :
    ∃ Ψ ∈ plane (F.Γ f s' m' a') (F.Γ f' t d c), Ψ 0 = Φ 0 := by
  have p := F.flat f (ne_zero_of_dot (e.trans_ne z)).1
  obtain rfl | n := eq_or_ne s' s
  · exact p.plane_pad k (by omega) a' 0
  rw [← sub_ne_zero] at n
  have o : (s' - s) ⬝ᵥ t = 0 := by simp [e]
  simpa only [(F.flat f n).T_zero] using p.plane_pad (Φ := fun y x => (F.Γ f (s' - s)).T 0 y (Φ y x)) (d := m + 1) (d' := m') (c := a)
    ⟨fun x => by simpa using F.shear_mem (.of_dot n o z) (k.1 x) 0, fun y => F.T_comp_mem (.mixed h n (ne_zero_of_dot z).2 o) (k.2 y) ..⟩ (by omega) a' 0

theorem eventually_shear {m : ℕ} {d : ℤ} {r : ℝ} (h : f ≠ f') (k : Φ ∈ plane (F.Γ f s m a) (F.Γ f' t d c)) (z : s ⬝ᵥ t ≠ 0) (z' : s' ⬝ᵥ t ≠ 0)
    (l : m * r < u * (s ⬝ᵥ t : ℤ) ^ 2) : ∀ᶠ n : ℕ in atTop, ∃ m' : ℕ, m' * r < u * (((n ! : ℤ) • s') ⬝ᵥ t : ℤ) ^ 2 ∧
      ∃ Ψ ∈ plane (F.Γ f ((n ! : ℤ) • s') m' 0) (F.Γ f' t d c), Ψ 0 = Φ 0 := by
  have q : (0 : ℝ) < (s' ⬝ᵥ t : ℤ) ^ 2 * (u * (s ⬝ᵥ t : ℤ) ^ 2 - m * r) := mul_pos (by positivity) (sub_pos.2 l)
  filter_upwards [eventually_ge_atTop (s ⬝ᵥ t).natAbs, ((((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).comp
    factorial_tendsto_atTop).atTop_mul_const q).eventually_gt_atTop (3 * r * (s ⬝ᵥ t : ℤ) ^ 2)] with n b p
  obtain ⟨j, e⟩ := (Int.dvd_natCast.2 (Nat.dvd_factorial (by omega) b)).mul_right (s' ⬝ᵥ t)
  have i : j ≠ 0 := right_ne_zero_of_mul (e ▸ mul_ne_zero (by positivity) z')
  refine ⟨j.natAbs ^ 2 * m + 3, ?_, ?_⟩
  · have e' : (n ! * (s' ⬝ᵥ t : ℤ) : ℝ) = (s ⬝ᵥ t : ℤ) * j := mod_cast e
    simp only [Function.comp, ← mul_assoc, ← mul_pow, e'] at p
    refine lt_of_mul_lt_mul_right ?_ (sq_nonneg ((s ⬝ᵥ t : ℤ) : ℝ))
    rw [smul_dotProduct, smul_eq_mul, e]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, Int.cast_mul]
    push_cast; linarith
  · simpa only [mul_zero] using F.shear (s' := (n ! : ℤ) • s') (m' := (j.natAbs ^ 2 * m + 3 : ℕ)) h (F.plane_scale (ne_zero_of_dot z).1 i k)
      (by simp [-zsmul_eq_mul, i, z]) (by rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, e, mul_comm]; rfl) (by simp) 0

variable {F}

theorem Has.move (k : F.Has u f s f' t w) (h : f ≠ f') (z : s' ⬝ᵥ t ≠ 0) : ∃ n : ℤ, F.Has u f (n • s') f' t w := by
  obtain ⟨m, d, a, c, l, Φ, k, rfl⟩ := k
  obtain ⟨n, m, l, Ψ, k, e⟩ := (F.eventually_shear h k (dot_ne l) z l).exists
  exact ⟨_, m, d, 0, c, l, Ψ, k, congrFun e 0⟩

variable [Nontrivial ι]

theorem Has.orthogonal (k : F.Has u f s f' t w) (h : f ≠ f') (t' : ι → ℤ) : ∃ s t, F.Has u f s f' t w ∧ t' ⬝ᵥ s = 0 := by
  obtain ⟨v, z, o⟩ := exists_orthogonal t'
  obtain ⟨t, a, b⟩ := exists_dot_ne k.ne z
  obtain ⟨n, k⟩ := k.symm.move h.symm a
  obtain ⟨m, k⟩ := k.symm.move h (s' := v) (by simp [-zsmul_eq_mul, b, left_ne_zero_of_smul (ne_zero_of_dot k.ne).1])
  exact ⟨_, _, k, by simp [-zsmul_eq_mul, dotProduct_comm t', o]⟩

theorem Has.transport (k : F.Has u f s f' t w) (h : f ≠ f') (z : v ≠ 0) (c y : ℂ) : ∃ s t, F.Has u f s f' t ((F.Γ f' v).T c y w) := by
  replace ⟨s, t, k, o⟩ := k.orthogonal h v
  have n := k.symm.ne
  obtain ⟨m, d, a, b, l, Φ, k, e⟩ := k
  exact ⟨s, t, m, d, a, b, l, fun p q => (F.Γ f' v).T c y (Φ p q),
    ⟨fun x => F.T_comp_mem (.mixed h.symm z (ne_zero_of_dot n).2 o) (k.1 x) .., fun x => F.T_comp_mem (.of_dot z o n) (k.2 x) ..⟩, congrArg _ e⟩

variable (F)

theorem values_le_comap (u : ℝ) (f : Bool) (z : v ≠ 0) (c y : ℂ) : F.values u ≤ (F.values u).comap ((F.Γ f v).T c y) := by
  refine Submodule.span_le.2 fun w ⟨s, t, (k : F.Has ..)⟩ => Submodule.subset_span ?_
  cases f
  · exact k.transport nofun z c y
  · exact have ⟨t, s, k⟩ := k.symm.transport nofun z c y; ⟨s, t, k.symm⟩

def thin (u : ℝ) (t : ι → ℤ) (c : ℂ) : Submodule S M :=
  .span S {w | ∃ (s : ι → ℤ) (m : ℕ) (a : ℂ), m < u * (s ⬝ᵥ t : ℤ) ^ 2 ∧ ∃ Φ ∈ plane (F.Γ true s m a) (F.Γ false t 1 c), Φ 0 0 = w}

private theorem exists_squares {m d : ℕ} (l : m * d < u) : ∃ n N : ℕ, 0 < n ∧ n ^ 2 * d + 3 ≤ N ^ 2 ∧ m * N ^ 2 < u * n ^ 2 := by
  obtain ⟨b, p, k⟩ := exists_Ico_subset_of_mem_nhds (ContinuousAt.eventually_lt (f := fun x : ℝ => m * x ^ 2) (g := fun _ => u) (x₀ := √d)
    (by fun_prop) (by fun_prop) (by simpa)) (exists_gt _)
  obtain ⟨q, a, b⟩ := exists_rat_btwn p
  have k : m * (q : ℝ) ^ 2 < u := k ⟨a.le, b⟩
  replace a := Real.lt_sq_of_sqrt_lt a
  rw [Rat.cast_def, div_pow] at a k
  rw [lt_div_iff₀ (by positivity)] at a; rw [← mul_div_assoc, div_lt_iff₀ (by positivity)] at k
  have a : (d * q.den ^ 2 : ℤ) < q.num ^ 2 := mod_cast a
  exact ⟨2 * q.den, 2 * q.num.natAbs, by positivity, by zify; simp only [mul_pow, sq_abs]; linarith, by simp [mul_pow]; linarith⟩

theorem values_le_thin (u : ℝ) (z : v ≠ 0) : F.values u ≤ ⨆ c, F.thin u v c := by
  refine Submodule.span_le.2 fun w ⟨s, t, (h : F.Has ..)⟩ => ?_
  obtain ⟨s, t, ⟨m, d, a, c, l, Φ, k, rfl⟩, o⟩ := h.orthogonal nofun v
  have st := dot_ne l
  obtain ⟨n, N, p, b, l⟩ := exists_squares l
  have P : 0 < N := by nlinarith [Nat.zero_le (n ^ 2 * d)]
  obtain ⟨s', e, sv⟩ : ∃ s', s' ⬝ᵥ (N : ℤ) • v = s' ⬝ᵥ (n : ℤ) • t ∧ s' ⬝ᵥ (N : ℤ) • v ≠ 0 := by
    refine ⟨(N * v ⬝ᵥ v - n * v ⬝ᵥ t) • s + (n * s ⬝ᵥ t) • v, ?_⟩
    simp only [dotProduct_smul, add_dotProduct, smul_dotProduct, dotProduct_comm s v, o, smul_eq_mul]
    exact ⟨by ring, by simp [p.ne', P.ne', st, z]⟩
  obtain ⟨j, m, l, Ψ, k, e₁⟩ := (F.eventually_shear (r := N ^ 2) (u := u) (f := true) (f' := false) nofun
    (flip_mem (F.plane_scale (n := n) (ne_zero_of_dot st).2 (by omega) (flip_mem k))) (by simp [-zsmul_eq_mul, -natCast_zsmul, p.ne', st]) (e ▸ sv)
    (by rw [dotProduct_smul, smul_eq_mul]; push_cast; linarith)).exists
  replace e : ((j ! : ℤ) • s') ⬝ᵥ (N : ℤ) • v = ((j ! : ℤ) • s') ⬝ᵥ (n : ℤ) • t := by rw [smul_dotProduct, e, smul_dotProduct]
  generalize (j ! : ℤ) • s' = s' at e k l
  obtain ⟨X, k, e₂⟩ := F.shear (s' := (N : ℤ) • v) (m' := N ^ 2 * (1 : ℕ)) (f := false) (f' := true) nofun (flip_mem k) (dotProduct_comm s' _ ▸ dot_ne l)
    (by rw [dotProduct_comm, e, dotProduct_comm]) (by norm_cast; omega) (N * 0)
  have : Φ 0 0 = ∑ q : Fin N × Fin N, splitPiece (τ false) (1 : ℕ) 0 X q 0 0 := by
    simpa [joinPieces, e₁, e₂] using (congrFun₂ (join_split (τ := τ false) (d := (1 : ℕ)) (c := 0) P X) 0 0).symm
  rw [← e, dotProduct_smul, smul_eq_mul] at l; push_cast at l
  rw [this]
  exact sum_mem fun q _ => Submodule.mem_iSup_of_mem _ (Submodule.subset_span
    ⟨s', m, 0, lt_of_mul_lt_mul_right (by linarith) (sq_nonneg (N : ℝ)), _, flip_mem (F.plane_split z P k q), rfl⟩)

end Sheaf
