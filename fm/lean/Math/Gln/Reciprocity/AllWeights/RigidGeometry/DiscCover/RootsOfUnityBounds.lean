import Gln.PadicHodgeTheory.DeRham.Cyclotomic.Character

noncomputable section

open DeRhamLocal Polynomial

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc.CoverAux

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem continuous_padicComplexGalois (g : PadicAbsoluteGaloisGroup₃ p) : Continuous (galoisPadicComplex g) :=
  (AddMonoidHomClass.isometry_of_norm _ (norm_galoisPadicComplex g)).continuous

theorem ext_C {f g : ℂ_[p] → ℂ_[p]} (hf : Continuous f) (hg : Continuous g)
    (e : ∀ a : PadicAlgCl p, f (algebraMap _ ℂ_[p] a) = g (algebraMap _ ℂ_[p] a)) (c : ℂ_[p]) : f c = g c :=
  congrFun ((UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).equalizer hf hg (funext e)) c

theorem prim (n : ℕ) : IsPrimitiveRoot (toC p ((eps p).1 n)) (p ^ n) :=
  (eps_prim n).map_of_injective toPadicComplex_injective

theorem pow_eq_iff (n a b : ℕ) :
    toC p ((eps p).1 n) ^ a = toC p ((eps p).1 n) ^ b ↔ (a : ZMod (p ^ n)) = (b : ZMod (p ^ n)) := by
  rw [← map_pow, ← map_pow, toPadicComplex_injective.eq_iff, ChiAux.eps_pow_eq_iff]

theorem cast_appr (n : ℕ) (x : ℤ_[p]) : (x.appr n : ZMod (p ^ n)) = PadicInt.toZModPow n x := rfl

def zp (n : ℕ) (κ : ℤ_[p]) : ℂ_[p] := toC p ((eps p).1 n) ^ κ.appr n

theorem rootOfUnityPow_zero (n : ℕ) : zp n (0 : ℤ_[p]) = 1 := by
  rw [zp, ← pow_zero (toC p ((eps p).1 n)), pow_eq_iff, cast_appr, map_zero, Nat.cast_zero]

theorem rootOfUnityPow_add (n : ℕ) (a b : ℤ_[p]) : zp n (a + b) = zp n a * zp n b := by
  rw [zp, zp, zp, ← pow_add, pow_eq_iff, Nat.cast_add, cast_appr, cast_appr, cast_appr, map_add]

theorem padicComplexGalois_rootOfUnityPow (g : PadicAbsoluteGaloisGroup₃ p) (n : ℕ) (a : ℤ_[p]) : galoisPadicComplex g (zp n a) = zp n ((chi p g : ℤ_[p]) * a) := by
  rw [zp, zp, map_pow, galoisPadicComplex_toPadicComplex, smul_eps, map_pow, ← pow_mul, pow_eq_iff, Nat.cast_mul, cast_appr, cast_appr,
    cast_appr, map_mul]

theorem eq_of_rootOfUnityPow_eq {a b : ℤ_[p]} (h : ∀ n, zp n a = zp n b) : a = b :=
  PadicInt.ext_of_toZModPow.1 fun n => (pow_eq_iff n _ _).1 (h n)

theorem rootOfUnityPow_level_zero (a : ℤ_[p]) : zp 0 a = 1 := by
  have h := (prim (p := p) 0).pow_eq_one
  rw [pow_zero, pow_one] at h
  rw [zp, h, one_pow]

theorem zp_succ_pow_p (n : ℕ) (a : ℤ_[p]) : zp (n + 1) a ^ p = zp n a := by
  rw [zp, zp, pow_right_comm, ← map_pow (toC p) _ p, (eps p).2 n, pow_eq_iff, ZMod.natCast_eq_natCast_iff]
  exact ((Nat.modEq_iff_dvd' (PadicInt.appr_mono a n.le_succ)).2
    (PadicInt.dvd_appr_sub_appr a n (n + 1) n.le_succ)).symm

theorem exists_eq_smul {K A : Type*} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {ζ : K} {n : ℕ}
    (pos : 0 < n) (h : IsPrimitiveRoot ζ n) {x y : A} (e : x ^ n = y ^ n) : ∃ i : ℕ, x = ζ ^ i • y := by
  have : NeZero n := ⟨pos.ne'⟩
  have h' : IsPrimitiveRoot (algebraMap K A ζ) n := h.map_of_injective (algebraMap K A).injective
  have h0 := h'.pow_sub_pow_eq_prod_sub_mul x y pos
  rw [e, sub_self, eq_comm, Finset.prod_eq_zero_iff] at h0
  obtain ⟨μ, hμ, h1⟩ := h0
  obtain ⟨i, -, rfl⟩ := h'.eq_pow_of_pow_eq_one ((mem_nthRootsFinset pos 1).1 hμ)
  exact ⟨i, by rw [Algebra.smul_def, map_pow]; exact sub_eq_zero.1 h1⟩

variable {d : ℕ}

def Bd (r : ℝ) (M : Matrix (Fin d) (Fin d) ℚ_[p]) : Prop := ∀ i j, ‖M i j‖ ≤ r

variable {r s : ℝ} {M N : Matrix (Fin d) (Fin d) ℚ_[p]}

theorem Bd.mono (h : Bd r M) (le : r ≤ s) : Bd s M := fun i j => (h i j).trans le

theorem Bd.add (h : Bd r M) (h' : Bd r N) : Bd r (M + N) := fun i j =>
  (IsUltrametricDist.norm_add_le_max (M i j) (N i j)).trans (max_le (h i j) (h' i j))

theorem Bd.neg (h : Bd r M) : Bd r (-M) := fun i j => (norm_neg (M i j)).le.trans (h i j)

theorem Bd.nsmul (h : Bd r M) (m : ℕ) : Bd r (m • M) := fun i j =>
  (IsUltrametricDist.norm_nsmul_le (M i j) m).trans (h i j)

theorem Bd.mul (h : Bd r M) (h' : Bd s N) : Bd (r * s) (M * N) := fun i j => by
  have hr : 0 ≤ r := (norm_nonneg _).trans (h i j)
  have hs : 0 ≤ s := (norm_nonneg _).trans (h' i j)
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (h i k) (h' k j) (norm_nonneg _) hr

theorem bd_one : Bd 1 (1 : Matrix (Fin d) (Fin d) ℚ_[p]) := fun i j => by
  rw [Matrix.one_apply]
  split_ifs <;> simp

theorem bd_zero (h : 0 ≤ r) : Bd r (0 : Matrix (Fin d) (Fin d) ℚ_[p]) := fun i j => by
  simpa using h

theorem Bd.of_sub_one (h : Bd 1 (M - 1)) : Bd 1 M := by
  simpa using h.add bd_one

theorem Bd.p_smul (h : Bd r M) : Bd (𝐪 * r) (p • M) := fun i j => by
  rw [Matrix.smul_apply, nsmul_eq_mul, norm_mul, Padic.norm_p]
  exact mul_le_mul_of_nonneg_left (h i j) (ChiAux.q_pos (p := p)).le

theorem Bd.pow_sub (h : Bd r M) (le : r ≤ 1) (m : ℕ) : Bd (r * r) ((1 + M) ^ m - 1 - m • M) := by
  induction m with
  | zero => simpa using bd_zero (mul_self_nonneg r)
  | succ m ih =>
    have h1 := ih.mul (bd_one.add (h.mono le))
    rw [mul_one] at h1
    have e : (1 + M) ^ (m + 1) - 1 - (m + 1) • M = ((1 + M) ^ m - 1 - m • M) * (1 + M) + m • (M * M) := by
      rw [pow_succ, sub_mul, sub_mul, one_mul, smul_mul_assoc, mul_add M, mul_one, smul_add, succ_nsmul]
      abel
    rw [e]
    exact h1.add ((h.mul h).nsmul m)

theorem Bd.pow_p (h : Bd r (M - 1)) (nonneg : 0 ≤ r) (le : r ≤ 𝐪) : Bd (𝐪 * r) (M ^ p - 1) := by
  have h1 := (h.pow_sub (le.trans (ChiAux.q_lt_one (p := p)).le) p).mono
    (mul_le_mul_of_nonneg_right le nonneg)
  have h2 := h1.add h.p_smul
  rwa [sub_add_cancel, add_sub_cancel] at h2

theorem Bd.pow_pow (h : Bd 𝐪 (M - 1)) (k : ℕ) : Bd (𝐪 ^ (k + 1)) (M ^ p ^ k - 1) := by
  have q0 := (ChiAux.q_pos (p := p)).le
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ' 𝐪 (k + 1), pow_succ p k, pow_mul]
    exact ih.pow_p (pow_nonneg q0 _) (pow_le_of_le_one q0 (ChiAux.q_lt_one (p := p)).le k.succ_ne_zero)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc.CoverAux
