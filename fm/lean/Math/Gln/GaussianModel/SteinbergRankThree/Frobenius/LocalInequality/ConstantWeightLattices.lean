import Gln.GaussianModel.SteinbergRankThree.Frobenius.LocalInequality.Basic

namespace SteinbergRankThree.Frobenius
open Filter Topology Unif
noncomputable section

variable {p : ℕ} [Fact p.Prime] {ϖ : Unif p} {M : Type} [CommMonoid M] [MulDistribMulAction ϖ.group M]
  {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [PartialOrder C] [IsOrderedAddMonoid C] [IsOrderedModule ℝ C] {H : C}
  {J : Subgroup ϖ.group} {T : Multiset ϖ.group} {X Y Z P : M} {v v' : ϖ.group → ℝ} {r r' e e' ε : ℝ}

variable (ϖ M H) in
structure CalculusWithRadius extends Calculus ϖ M H where
  τ : M → ℝ
  radius : toCalculus.IsRadius τ

namespace CalculusWithRadius
variable (𝒦 : CalculusWithRadius ϖ M H)

def Near (X : M) (v : ϖ.group → ℝ) (r e : ℝ) : Prop := ∃ P X' w c, 𝒦.cls P ≤ e • H ∧ 𝒦.Pair (P * X) X' w ∧
  (∀ k ∈ ϖ.K, |w k - v k - c| ≤ e) ∧ ∀ k ∈ ϖ.B, r - e ≤ 𝒦.τ (k • X')

def Attains (X : M) (r : ℝ) : Prop := ∀ ε > 0, ∃ n > 0, 𝒦.Near (X ^ n) 0 ((n : ℕ) * r) (n * ε)

def AttainsLE (X Y : M) : Prop := ∀ N r, 𝒦.Attains (X * N) r → 𝒦.Attains (Y * N) r

variable {𝒦}

theorem Near.self (h : ∀ k ∈ ϖ.B, r ≤ 𝒦.τ (k • X)) : 𝒦.Near X 0 r 0 := ⟨1, X, 0, 0, by simp, by simpa using 𝒦.pair_refl X, by simp, by simpa only [sub_zero]⟩

theorem Near.zero : 𝒦.Near X 0 0 0 := .self fun _ _ => 𝒦.radius.nonneg _

theorem Near.mul (x : 𝒦.Near X v r e) (y : 𝒦.Near Y v' r' e') : 𝒦.Near (X * Y) (v + v') (r + r') (e + e') := by
  obtain ⟨P, X', w, c, l, a, b, t⟩ := x
  obtain ⟨Q, Y', w', c', l', a', b', t'⟩ := y
  refine ⟨P * Q, X' * Y', w + w', c + c', by simpa [add_smul] using add_le_add l l', mul_mul_mul_comm P X Q Y ▸ 𝒦.pair_mul a a', fun k m => ?_, fun k m => ?_⟩
  · grw [← b k m, ← b' k m, ← abs_add_le]; exact (congrArg _ (by simp only [Pi.add_apply]; ring)).le
  · grw [smul_mul', ← 𝒦.radius.concave]; linarith [t k m, t' k m]

theorem Near.drop {a : ℝ} (x : 𝒦.Near (P * X) v r e) (l : 𝒦.cls P ≤ a • H) (p : 0 ≤ a) (s : e + a ≤ e') : 𝒦.Near X v r e' := by
  obtain ⟨Q, X', w, c, l', a, b, t⟩ := x
  refine ⟨Q * P, X', w, c, le_trans ?_ (smul_le_smul_of_nonneg_right s 𝒦.H_nonneg), by rwa [mul_assoc], fun k m => by linarith [b k m], fun k m => by linarith [t k m]⟩
  simpa [add_smul] using add_le_add l' l

theorem Near.mono (x : 𝒦.Near X v r e) (s : e ≤ e') : 𝒦.Near X v r e' := .drop (P := 1) (by rwa [one_mul]) (by simp) le_rfl (by simpa)

theorem Near.of_const (x : 𝒦.Near X v r e) (h : ∀ k ∈ ϖ.K, v k = v 1) : 𝒦.Near X 0 r e := by
  obtain ⟨Q, X', w, c, l, a, b, t⟩ := x
  exact ⟨Q, X', w, v 1 + c, l, a, fun k m => by simpa [sub_sub, h k m] using b k m, t⟩

theorem Near.prod {α : Type} {s : Multiset α} {X : α → M} {v : α → _} (x : ∀ a ∈ s, 𝒦.Near (X a) (v a) r e) :
    𝒦.Near (s.map X).prod (fun k => (s.map (v · k)).sum) (s.card * r) (s.card * e) := by
  induction s using Multiset.induction with
  | empty => simp; exact .zero
  | cons a s ih =>
    rw [Multiset.forall_mem_cons] at x
    convert x.1.mul (ih x.2) using 1 <;> simp [Pi.add_def] <;> ring

theorem Near.pow (x : 𝒦.Near X 0 r e) (n : ℕ) : 𝒦.Near (X ^ n) 0 (n * r) (n * e) := by
  induction n with
  | zero => simpa using .zero
  | succ n ih => simpa [pow_succ, add_mul] using ih.mul x

theorem Attains.self (x : Stable ϖ.B X) (l : r ≤ 𝒦.τ X) : 𝒦.Attains X r := fun ε e =>
  ⟨1, one_pos, by simpa using (Near.self fun k m => by rwa [x k m]).mono e.le⟩

theorem Attains.zero : 𝒦.Attains X 0 := fun ε e => ⟨1, one_pos, by simpa using Near.zero.mono e.le⟩

theorem Attains.mul (x : 𝒦.Attains X r) (y : 𝒦.Attains Y r') : 𝒦.Attains (X * Y) (r + r') := fun ε e => by
  obtain ⟨n, n0, x⟩ := x _ (half_pos e)
  obtain ⟨m, m0, y⟩ := y _ (half_pos e)
  refine ⟨n * m, by positivity, ?_⟩
  convert (x.pow m).mul (y.pow n) using 1
  exacts [by simp [← pow_mul, mul_pow, mul_comm m], by simp, by push_cast; ring, by push_cast; ring]

theorem Attains.mul_right (x : 𝒦.Attains X r) (Y) : 𝒦.Attains (X * Y) r := by simpa using x.mul .zero

theorem Attains.pow (x : 𝒦.Attains X r) (n : ℕ) : 𝒦.Attains (X ^ n) (n * r) := by
  induction n with
  | zero => simpa using .zero
  | succ n ih => simpa [pow_succ, add_mul] using ih.mul x

theorem Attains.of_small (P) (h : ∀ ε > (0 : ℝ), ∃ n > 0, ∃ j : ℕ, j ≤ (n : ℕ) * ε ∧ 𝒦.Attains (P ^ j * X ^ n) (n * r)) : 𝒦.Attains X r := fun ε e => by
  obtain ⟨c, c0, l⟩ := 𝒦.exists_le (𝒦.cls P)
  obtain ⟨n, n0, j, s, x⟩ := h (ε / 2 / c) (by positivity)
  obtain ⟨m, m0, x⟩ := x _ (half_pos e)
  rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, mul_comm (m : ℝ) n, ← Nat.cast_mul] at x
  refine ⟨n * m, by positivity, x.drop (a := (j * m : ℕ) * c) (by rw [𝒦.cls_pow, mul_smul]; gcongr) (by positivity) ?_⟩
  push_cast; grw [s]; field_simp; norm_cast; omega

theorem AttainsLE.refl (X) : 𝒦.AttainsLE X X := fun _ _ h => h

theorem AttainsLE.trans (a : 𝒦.AttainsLE X Y) (b : 𝒦.AttainsLE Y Z) : 𝒦.AttainsLE X Z := fun N r h => b N r (a N r h)

theorem AttainsLE.mul (a : 𝒦.AttainsLE X Y) (b : 𝒦.AttainsLE Z P) : 𝒦.AttainsLE (X * Z) (Y * P) := fun N r h => by
  have := a (Z * N) r (mul_assoc X Z N ▸ h)
  rw [mul_left_comm] at this; rw [mul_assoc, mul_left_comm]; exact b _ r this

theorem AttainsLE.one (X) : 𝒦.AttainsLE 1 X := fun N r h => by simpa [mul_comm] using h.mul_right X

theorem AttainsLE.cancel (a : 𝒦.AttainsLE (X * Z) (Y * Z)) : 𝒦.AttainsLE X Y := fun N r h => .of_small Z fun ε e => by
  have k (n : ℕ) : 𝒦.AttainsLE (X ^ n * Z) (Y ^ n * Z) := by
    induction n with
    | zero => simpa using .refl _
    | succ n ih => exact .trans (Y := X ^ n * Z * Y) (by convert (AttainsLE.refl (X ^ n)).mul a using 1 <;> simp only [pow_succ, mul_assoc, mul_comm Z]) (by convert ih.mul (.refl Y) using 1; rw [pow_succ]; ac_rfl)
  obtain ⟨n, l⟩ := exists_nat_gt (1 / ε)
  refine ⟨n, mod_cast (one_div_pos.2 e).trans l, 1, by simpa using ((div_lt_iff₀ e).1 l).le, ?_⟩
  convert k n (N ^ n) _ (by convert (h.pow n).mul_right Z using 1; rw [mul_pow]; ac_rfl) using 1
  rw [mul_pow, pow_one]; ac_rfl

end CalculusWithRadius
end
end SteinbergRankThree.Frobenius
