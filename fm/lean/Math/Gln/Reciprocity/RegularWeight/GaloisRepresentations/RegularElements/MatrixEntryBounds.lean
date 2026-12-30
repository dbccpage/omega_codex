import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.RamifiedTowerTraces
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RegularElements.GelfandFormula
section

open PadicHodge Finset Matrix

namespace EichlerShimuraIwahori.MatrixEntryBounds
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def EntBd (X : Matrix (Fin n) (Fin n) ℂ_[p]) (r : ℝ) : Prop := ∀ i j, ‖X i j‖ ≤ r

theorem EntBd.mono {X : Matrix (Fin n) (Fin n) ℂ_[p]} {r s : ℝ} (h : EntBd X r) (hs : r ≤ s) : EntBd X s :=
  fun i j => (h i j).trans hs

theorem bd_add {X Y : Matrix (Fin n) (Fin n) ℂ_[p]} {r : ℝ} (h : EntBd X r) (h' : EntBd Y r) : EntBd (X + Y) r :=
  fun i j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (h' i j))

theorem bd_neg {X : Matrix (Fin n) (Fin n) ℂ_[p]} {r : ℝ} (h : EntBd X r) : EntBd (-X) r :=
  fun i j => by rw [neg_apply, norm_neg]; exact h i j

theorem bd_sub {X Y : Matrix (Fin n) (Fin n) ℂ_[p]} {r : ℝ} (h : EntBd X r) (h' : EntBd Y r) : EntBd (X - Y) r := by
  rw [sub_eq_add_neg]; exact bd_add h (bd_neg h')

theorem bd_zero {r : ℝ} (hr : 0 ≤ r) : EntBd (0 : Matrix (Fin n) (Fin n) ℂ_[p]) r :=
  fun i j => by simpa using hr

theorem bd_one : EntBd (1 : Matrix (Fin n) (Fin n) ℂ_[p]) 1 := fun i j => by
  rw [one_apply]; split_ifs <;> simp

theorem bd_mul {X Y : Matrix (Fin n) (Fin n) ℂ_[p]} {r s : ℝ} (h : EntBd X r) (h' : EntBd Y s) (hs : 0 ≤ s) :
    EntBd (X * Y) (r * s) := fun i j => by
  rw [mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ((norm_nonneg _).trans (h i i)) hs)
    fun l _ => ?_
  rw [norm_mul]
  exact mul_le_mul (h i l) (h' l j) (norm_nonneg _) ((norm_nonneg _).trans (h i i))

theorem bd_sum {ι : Type} (s : Finset ι) (X : ι → Matrix (Fin n) (Fin n) ℂ_[p]) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ k ∈ s, EntBd (X k) r) : EntBd (∑ k ∈ s, X k) r := fun i j => by
  rw [Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun k hk => h k hk i j

theorem norm_nat_le (k : ℕ) : ‖(k : ℂ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _

theorem norm_p_C : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [show (p : ℂ_[p]) = ((p : Qp p) : ℂ_[p]) by simp, PadicComplex.norm_extends, PeriodModulesAndTowers.SenRamifiedTowerTraces.norm_p]

theorem bd_nat_mul {X : Matrix (Fin n) (Fin n) ℂ_[p]} {r : ℝ} (h : EntBd X r) (hr : 0 ≤ r) (k : ℕ) :
    EntBd ((k : Matrix (Fin n) (Fin n) ℂ_[p]) * X) r := fun i j => by
  rw [← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_nat_le k)).trans (h i j)

theorem bd_p_mul {X : Matrix (Fin n) (Fin n) ℂ_[p]} {r : ℝ} (h : EntBd X r) :
    EntBd ((p : Matrix (Fin n) (Fin n) ℂ_[p]) * X) ((p : ℝ)⁻¹ * r) := fun i j => by
  rw [← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul, norm_mul, norm_p_C]
  exact mul_le_mul_of_nonneg_left (h i j) (by positivity)

theorem bd_pow {X : Matrix (Fin n) (Fin n) ℂ_[p]} {r : ℝ} (h : EntBd X r) (h0 : 0 ≤ r) (h1 : r ≤ 1) (k : ℕ) :
    EntBd (X ^ (k + 1)) r := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [pow_succ]; exact (bd_mul ih h h0).mono (mul_le_of_le_one_right h0 h1)

end
end EichlerShimuraIwahori.MatrixEntryBounds

open PadicHodge Finset Matrix EichlerShimuraIwahori.MatrixEntryBounds

namespace EichlerShimuraIwahori.MatrixEntryBounds
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem entryBound_pow {X : Matrix (Fin n) (Fin n) ℂ_[p]} {x : ℝ} (h : EntBd X x) (h0 : 0 ≤ x) (k : ℕ) :
    EntBd (X ^ k) (x ^ k) := by
  induction k with
  | zero => simpa using bd_one
  | succ k ih => rw [pow_succ, pow_succ]; exact bd_mul ih h h0

theorem bd_pow_sub {c : Matrix (Fin n) (Fin n) ℂ_[p]} {x : ℝ} (h : EntBd (c - 1) x) (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (k : ℕ) : EntBd (c ^ k - 1) x := by
  have hc : EntBd c 1 := by
    have := bd_add (h.mono h1) bd_one; simpa using this
  induction k with
  | zero => simpa using bd_zero h0
  | succ k ih =>
    rw [show c ^ (k + 1) - 1 = (c ^ k - 1) * c + (c - 1) by rw [pow_succ]; noncomm_ring]
    exact bd_add ((bd_mul ih hc zero_le_one).mono (by simp)) h

theorem term_bd {X : Matrix (Fin n) (Fin n) ℂ_[p]} {x : ℝ} (h : EntBd X x) (h0 : 0 ≤ x) (k j m : ℕ) :
    EntBd (X ^ k * 1 ^ j * (m : Matrix (Fin n) (Fin n) ℂ_[p])) (x ^ k) := by
  rw [one_pow, mul_one, ← Nat.cast_comm]
  exact bd_nat_mul (entryBound_pow h h0 k) (pow_nonneg h0 k) m

theorem prime_inv_pos₂ : (0 : ℝ) < (p : ℝ)⁻¹ := by
  have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  positivity

theorem inv_prime_lt_one₂ : (p : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem split_p (c : Matrix (Fin n) (Fin n) ℂ_[p]) {x : ℝ} (h : EntBd (c - 1) x) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∃ E, c ^ p - 1 = (p : Matrix (Fin n) (Fin n) ℂ_[p]) * (c - 1) + E ∧
      EntBd E (max (x ^ p) ((p : ℝ)⁻¹ * x ^ 2)) := by
  have hp : p.Prime := Fact.out
  set X := c - 1 with hX
  have e := (Commute.one_right X).add_pow_prime_eq hp
  rw [show X + 1 = c by rw [hX]; abel, one_pow, mul_one] at e
  have hI : Ioo 0 p = insert 1 (Ioo 1 p) := by have := hp.one_lt; ext k; simp; omega
  rw [hI, Finset.sum_insert (by simp)] at e
  refine ⟨X ^ p + (p : Matrix (Fin n) (Fin n) ℂ_[p]) * X *
    ∑ k ∈ Ioo 1 p, X ^ (k - 1) * 1 ^ (p - k - 1) * ((p.choose k / p : ℕ) : Matrix (Fin n) (Fin n) ℂ_[p]), ?_, ?_⟩
  · rw [e]
    simp only [Nat.sub_self, pow_zero, one_pow, mul_one, Nat.choose_one_right, Nat.div_self hp.pos, Nat.cast_one]
    noncomm_ring
  · refine bd_add ((entryBound_pow h h0 p).mono (le_max_left _ _)) ?_
    rw [Matrix.mul_assoc, show (p : ℝ)⁻¹ * x ^ 2 = (p : ℝ)⁻¹ * (x * x) by ring]
    refine (bd_p_mul (bd_mul h (bd_sum _ _ h0 fun k hk => ?_) h0)).mono (le_max_right _ _)
    obtain ⟨k1, -⟩ := Finset.mem_Ioo.1 hk
    exact (term_bd h h0 _ _ _).mono (by simpa using pow_le_pow_of_le_one h0 h1 (show 1 ≤ k - 1 by omega))

theorem up_p {c : Matrix (Fin n) (Fin n) ℂ_[p]} {x : ℝ} (h : EntBd (c - 1) x) (h0 : 0 ≤ x)
    (h1 : x ≤ (p : ℝ)⁻¹) : EntBd (c ^ p - 1) ((p : ℝ)⁻¹ * x) := by
  have hp : p.Prime := Fact.out
  have x1 : x ≤ 1 := h1.trans inv_prime_lt_one₂.le
  obtain ⟨E, e, hE⟩ := split_p c h h0 x1
  rw [e]
  refine bd_add (bd_p_mul h) (hE.mono (max_le ?_ ?_))
  · rw [show x ^ p = x ^ (p - 1) * x by rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le]]
    exact mul_le_mul_of_nonneg_right ((pow_le_of_le_one h0 x1 (by have := hp.two_le; omega)).trans h1) h0
  · rw [sq]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h0 x1) prime_inv_pos₂.le

theorem low_p {c : Matrix (Fin n) (Fin n) ℂ_[p]} {x : ℝ} (h : EntBd (c - 1) x) (h0 : 0 < x)
    (h1 : x < (p : ℝ)⁻¹) {i j : Fin n} (hij : ‖(c - 1) i j‖ = x) :
    ‖(c ^ p - 1) i j‖ = (p : ℝ)⁻¹ * x := by
  have hp : p.Prime := Fact.out
  have x1 : x < 1 := h1.trans inv_prime_lt_one₂
  obtain ⟨E, e, hE⟩ := split_p c h h0.le x1.le
  have a : ‖((p : Matrix (Fin n) (Fin n) ℂ_[p]) * (c - 1)) i j‖ = (p : ℝ)⁻¹ * x := by
    rw [← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul, norm_mul, norm_p_C, hij]
  have b : ‖E i j‖ < (p : ℝ)⁻¹ * x := (hE i j).trans_lt (max_lt ?_ ?_)
  · rw [e, Matrix.add_apply, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [a]; exact b.ne'), a,
      max_eq_left b.le]
  · rw [show x ^ p = x ^ (p - 1) * x by rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le]]
    refine mul_lt_mul_of_pos_right ((pow_le_of_le_one h0.le x1.le (by have := hp.two_le; omega)).trans_lt h1) h0
  · rw [sq]; exact mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left h0 x1) prime_inv_pos₂

theorem entryBound_pow_prime_pow_sub_one {c : Matrix (Fin n) (Fin n) ℂ_[p]} {x : ℝ} (h : EntBd (c - 1) x) (h0 : 0 ≤ x)
    (h1 : x < (p : ℝ)⁻¹) (m : ℕ) : EntBd (c ^ p ^ m - 1) ((p : ℝ)⁻¹ ^ m * x) ∧
      ∀ i j, ‖(c - 1) i j‖ = x → ‖(c ^ p ^ m - 1) i j‖ = (p : ℝ)⁻¹ ^ m * x := by
  induction m with
  | zero => exact ⟨by simpa using h, fun i j hij => by simpa using hij⟩
  | succ m ih =>
    have q0 : 0 ≤ (p : ℝ)⁻¹ ^ m * x := mul_nonneg (pow_nonneg prime_inv_pos₂.le _) h0
    have q1 : (p : ℝ)⁻¹ ^ m * x ≤ x := mul_le_of_le_one_left h0 (pow_le_one₀ prime_inv_pos₂.le inv_prime_lt_one₂.le)
    rw [pow_succ, pow_mul, pow_succ, mul_comm _ (p : ℝ)⁻¹, mul_assoc]
    refine ⟨up_p ih.1 q0 (q1.trans h1.le), fun i j hij => ?_⟩
    rcases h0.lt_or_eq with hx | hx
    · exact low_p ih.1 (mul_pos (pow_pos prime_inv_pos₂ _) hx) (q1.trans_lt h1) (ih.2 i j hij)
    · have := up_p ih.1 q0 (q1.trans h1.le) i j
      rw [← hx, mul_zero, mul_zero] at this ⊢
      exact le_antisymm this (norm_nonneg _)

end
end EichlerShimuraIwahori.MatrixEntryBounds
end
section

open PadicHodge Finset Matrix EichlerShimuraIwahori.MatrixEntryBounds EichlerShimuraIwahori.MatrixEntryBounds

namespace EichlerShimuraIwahori.PadicComplexInclusion
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

abbrev toPadicComplex : Qp p →+* ℂ_[p] := algebraMap (Qp p) ℂ_[p]

theorem norm_toPadicComplex (z : Qp p) : ‖toPadicComplex z‖ = ‖z‖ := by
  rw [← PadicComplex.coe_eq, PadicComplex.norm_extends]

theorem matrix_map_galois_mul (g : Γ p) (M N : Matrix (Fin n) (Fin n) (Qp p)) : (M * N).map g = M.map g * N.map g := by
  ext i j; simp [Matrix.mul_apply, map_sum]

theorem matrix_map_galois_add (g : Γ p) (M N : Matrix (Fin n) (Fin n) (Qp p)) : (M + N).map g = M.map g + N.map g := by
  ext i j; simp

theorem matrix_map_galois_one (g : Γ p) : (1 : Matrix (Fin n) (Fin n) (Qp p)).map g = 1 := by
  ext i j; simp [one_apply]

theorem matrix_map_galois_pow (g : Γ p) (M : Matrix (Fin n) (Fin n) (Qp p)) (k : ℕ) : (M ^ k).map g = M.map g ^ k := by
  induction k with
  | zero => simp [matrix_map_galois_one g]
  | succ k ih => rw [pow_succ, matrix_map_galois_mul, ih, pow_succ]

theorem matrix_map_galois_comp (g h : Γ p) (M : Matrix (Fin n) (Fin n) (Qp p)) : M.map (g * h) = (M.map h).map g := by
  ext i j; simp

theorem map_pow_eq_self_of_map_eq_self {σ : Γ p} {c : Matrix (Fin n) (Fin n) (Qp p)} (hc : c.map σ = c) (k : ℕ) : c.map (σ ^ k) = c := by
  induction k with
  | zero => ext i j; simp
  | succ k ih => rw [pow_succ, matrix_map_galois_comp, hc, ih]

theorem iter (σ : Γ p) (B c R : Matrix (Fin n) (Fin n) (Qp p)) (hc : c.map σ = c) (hR : B.map σ = B * c + R)
    (k : ℕ) : B.map (σ ^ k) = B * c ^ k + ∑ j ∈ range k, R.map (σ ^ j) * c ^ (k - 1 - j) := by
  induction k with
  | zero => ext i j; simp
  | succ k ih =>
    rw [pow_succ, matrix_map_galois_comp, hR, matrix_map_galois_add, matrix_map_galois_mul, ih, map_pow_eq_self_of_map_eq_self hc, Finset.sum_range_succ, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero, Matrix.mul_one, add_mul, Finset.sum_mul, Matrix.mul_assoc, ← pow_succ, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Matrix.mul_assoc, ← pow_succ, show k - 1 - j + 1 = k - j by have := Finset.mem_range.1 hj; omega]

theorem matrix_mul_map_toPadicComplex (M N : Matrix (Fin n) (Fin n) (Qp p)) : (M * N).map toPadicComplex = M.map toPadicComplex * N.map toPadicComplex :=
  Matrix.map_mul

theorem key_bd (σ : Γ p) (B c : Matrix (Fin n) (Fin n) (Qp p)) (hc : c.map σ = c) (N : ℕ)
    (hper : B.map (σ ^ N) = B) {t e x : ℝ} (ht : 0 ≤ t) (he : 0 ≤ e) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hR : ∀ a b, ‖(B.map σ - B * c) a b‖ ≤ e)
    (htr : ∀ a b, ‖∑ j ∈ range N, (σ ^ j) ((B.map σ - B * c) a b)‖ ≤ t * ‖(B.map σ - B * c) a b‖)
    (hcx : EntBd (c.map toPadicComplex - 1) x) : EntBd ((B * (c ^ N - 1)).map toPadicComplex) (e * max t x) := by
  set R := B.map σ - B * c with hRdef
  have e1 : B * (c ^ N - 1) = -(∑ j ∈ range N, R.map (σ ^ j) +
      ∑ j ∈ range N, R.map (σ ^ j) * (c ^ (N - 1 - j) - 1)) := by
    have := iter σ B c R hc (by rw [hRdef]; abel) N
    rw [hper] at this
    have hS : ∑ j ∈ range N, R.map (σ ^ j) * c ^ (N - 1 - j) = ∑ j ∈ range N, R.map (σ ^ j) +
        ∑ j ∈ range N, R.map (σ ^ j) * (c ^ (N - 1 - j) - 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_sub, Matrix.mul_one]; abel
    rw [Matrix.mul_sub, Matrix.mul_one, ← hS]
    conv_lhs => arg 2; rw [this]
    abel
  rw [e1]
  intro a b
  rw [Matrix.map_apply, Matrix.neg_apply, map_neg, norm_neg, Matrix.add_apply, map_add]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_toPadicComplex, Matrix.sum_apply]
    simp only [Matrix.map_apply]
    exact (htr a b).trans (by
      rw [mul_comm]; exact mul_le_mul (hR a b) (le_max_left _ _) ht he)
  · have hb : EntBd ((∑ j ∈ range N, R.map (σ ^ j) * (c ^ (N - 1 - j) - 1)).map toPadicComplex) (e * x) := by
      have : (∑ j ∈ range N, R.map (σ ^ j) * (c ^ (N - 1 - j) - 1)).map toPadicComplex =
          ∑ j ∈ range N, (R.map (σ ^ j)).map toPadicComplex * ((c.map toPadicComplex) ^ (N - 1 - j) - 1) := by
        simp only [← RingHom.mapMatrix_apply, map_sum, map_mul, map_sub, map_pow, map_one]
      rw [this]
      refine bd_sum _ _ (mul_nonneg he hx0) fun j _ => bd_mul (fun i k => ?_) (bd_pow_sub hcx hx0 hx1 _) hx0
      rw [Matrix.map_apply, Matrix.map_apply, norm_toPadicComplex, norm_gal]; exact hR i k
    exact (hb a b).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) he)

end
end EichlerShimuraIwahori.PadicComplexInclusion

open PadicHodge Finset PeriodModulesAndTowers.SenRamifiedTowerTraces

namespace EichlerShimuraIwahori.PadicComplexInclusion
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} (χ : H →* ℤ_[p]ˣ) (σ : H)

def levelRadius₂ (m : ℕ) : ℝ := ‖(p : ℤ_[p])‖ ^ m * ‖(χ σ : ℤ_[p]) - 1‖

theorem levelRadius_nonneg (m : ℕ) : 0 ≤ levelRadius₂ χ σ m := by unfold levelRadius₂; positivity

def characterLevelSubgroup (m : ℕ) : Subgroup (Γ p) := CharacterBallSubgroup χ (levelRadius₂ χ σ m) (levelRadius_nonneg χ σ m)

def characterLevelField (m : ℕ) : IntermediateField ℚ_[p] (Qp p) := IntermediateField.fixedField (characterLevelSubgroup χ σ m)

theorem mem_characterLevelField (m : ℕ) (z : Qp p) : z ∈ characterLevelField χ σ m ↔ ∀ g ∈ characterLevelSubgroup χ σ m, g z = z :=
  IntermediateField.mem_fixedField_iff _ _

theorem mem_characterLevelSubgroup (m : ℕ) (g : H) : (g : Γ p) ∈ characterLevelSubgroup χ σ m ↔ ‖(χ g : ℤ_[p]) - 1‖ ≤ levelRadius₂ χ σ m := mem_Hs χ g

variable {χ σ}

theorem norm_char_pow_prime_pow_sub_one (h1 : ‖(χ σ : ℤ_[p]) - 1‖ < ‖(p : ℤ_[p])‖) (m : ℕ) :
    ‖(χ (σ ^ p ^ m) : ℤ_[p]) - 1‖ = levelRadius₂ χ σ m := by
  rw [map_pow, Units.val_pow_eq_pow_val]; exact norm_pow_p_pow h1 m

theorem exists_pow_inv_mul_le_levelRadius_succ (h0 : χ σ ≠ 1) (h1 : ‖(χ σ : ℤ_[p]) - 1‖ < ‖(p : ℤ_[p])‖) (m : ℕ) (g : H)
    (hg : ‖(χ g : ℤ_[p]) - 1‖ ≤ levelRadius₂ χ σ m) :
    ∃ i : ℕ, ‖(χ (((σ ^ p ^ m) ^ i)⁻¹ * g) : ℤ_[p]) - 1‖ ≤ levelRadius₂ χ σ (m + 1) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hq : ‖(p : ℤ_[p])‖ < 1 := by rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ hp1
  have hq0 : 0 < ‖(p : ℤ_[p])‖ := (norm_nonneg _).trans_lt h1
  have hu0 : 0 < ‖(χ σ : ℤ_[p]) - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => h0 (Units.ext h))
  have hn := norm_char_pow_prime_pow_sub_one h1 m
  obtain ⟨i, hi⟩ := gen (v := (χ (σ ^ p ^ m) : ℤ_[p])) (b := (χ g : ℤ_[p]))
    (sub_ne_zero.1 (norm_pos_iff.1 ((mul_pos (pow_pos hq0 m) hu0 : 0 < levelRadius₂ χ σ m).trans_eq hn.symm)))
    (by rw [hn]; exact (mul_le_of_le_one_left hu0.le (pow_le_one₀ hq0.le hq.le)).trans h1.le)
    (by rw [hn]; exact hg)
  refine ⟨i, ?_⟩
  rw [map_mul, map_inv, show ∀ x y : ℤ_[p]ˣ, (x⁻¹ * y : ℤ_[p]ˣ) - (1 : ℤ_[p]) =
    (x⁻¹ : ℤ_[p]ˣ) * (y - x) from fun x y => by push_cast; linear_combination x.inv_mul, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans ?_
  rw [map_pow, Units.val_pow_eq_pow_val]
  refine hi.trans ?_
  rw [hn]; simp only [levelRadius₂, pow_succ', mul_assoc, le_refl]

theorem desc (h0 : χ σ ≠ 1) (h1 : ‖(χ σ : ℤ_[p]) - 1‖ < ‖(p : ℤ_[p])‖) (m : ℕ) (g : H)
    (hg : ‖(χ g : ℤ_[p]) - 1‖ ≤ levelRadius₂ χ σ m) (j : ℕ) :
    ∃ k : ℕ, ‖(χ (((σ ^ p ^ m) ^ k)⁻¹ * g) : ℤ_[p]) - 1‖ ≤ levelRadius₂ χ σ (m + j) := by
  induction j with
  | zero => exact ⟨0, by simpa using hg⟩
  | succ j ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨i, hi⟩ := exists_pow_inv_mul_le_levelRadius_succ h0 h1 (m + j) _ hk
    refine ⟨k + p ^ j * i, ?_⟩
    rw [← add_assoc]
    convert hi using 4
    rw [pow_add, pow_add, pow_mul, _root_.mul_inv_rev, ← mul_assoc, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (p ^ m)]
    group

theorem tower_characterLevelField (hH : IsOpen (H : Set (Γ p))) (hc : Continuous fun g => (χ g : ℤ_[p])) (hσ : Deg σ.1 0 0)
    (h0 : χ σ ≠ 1) (h1 : ‖(χ σ : ℤ_[p]) - 1‖ < ‖(p : ℤ_[p])‖) : Tow σ.1 (characterLevelField χ σ) := by
  have hq0 : 0 < ‖(p : ℤ_[p])‖ := (norm_nonneg _).trans_lt h1
  have hu0 : 0 < ‖(χ σ : ℤ_[p]) - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => h0 (Units.ext h))
  have r1 : 0 < levelRadius₂ χ σ 1 := mul_pos (pow_pos hq0 1) hu0
  refine ⟨fun n z hz => (mem_characterLevelField χ σ n _).2 ?_, fun n z hz => ?_, fun n z hz h => (mem_characterLevelField χ σ n z).2 ?_,
    fin_fixed _ (open_Hs χ hH hc r1), hσ⟩
  · rintro g ⟨hg, h⟩
    have := (mem_characterLevelField χ σ n z).1 hz _ ((mem_Hs χ (σ⁻¹ * ⟨g, hg⟩ * σ)).2 (by
      rwa [map_mul, map_mul, map_inv, inv_mul_cancel_comm]))
    simpa using congrArg σ.1 this
  · exact (mem_characterLevelField χ σ n z).1 hz _ ((mem_Hs χ (σ ^ p ^ n)).2 (norm_char_pow_prime_pow_sub_one h1 n).le)
  · rintro g ⟨hg, h2⟩
    obtain ⟨i, hi⟩ := exists_pow_inv_mul_le_levelRadius_succ h0 h1 n (⟨g, hg⟩ : H) h2
    have m3 := (mem_characterLevelSubgroup χ σ (n + 1) (((σ ^ p ^ n) ^ i)⁻¹ * (⟨g, hg⟩ : H))).2 hi
    have h3 := (mem_characterLevelField χ σ (n + 1) z).1 hz _ m3
    have h4 : ((σ.1 ^ p ^ n) ^ i) z = z := by
      clear h3 hi m3
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ', AlgEquiv.mul_apply, ih, h]
    have h5 := congrArg ((σ.1 ^ p ^ n) ^ i) h3
    rw [h4, ← AlgEquiv.mul_apply] at h5
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, mul_inv_cancel_left] using h5

end
end EichlerShimuraIwahori.PadicComplexInclusion
end
section

open PadicHodge Finset Matrix PeriodModulesAndTowers.SenRamifiedTowerTraces EichlerShimuraIwahori.MatrixEntryBounds EichlerShimuraIwahori.MatrixEntryBounds EichlerShimuraIwahori.PadicComplexInclusion EichlerShimuraIwahori.PadicComplexInclusion

namespace EichlerShimuraIwahori.EntryBoundInduction
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem bd_exists (X : Matrix (Fin n) (Fin n) ℂ_[p]) : ∃ a > 0, EntBd X a := by
  refine ⟨1 + ∑ i, ∑ j, ‖X i j‖, by positivity, fun i j => ?_⟩
  have h1 : ‖X i j‖ ≤ ∑ j, ‖X i j‖ :=
    Finset.single_le_sum (f := fun j => ‖X i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j, ‖X i j‖ ≤ ∑ i, ∑ j, ‖X i j‖ :=
    Finset.single_le_sum (f := fun i => ∑ j, ‖X i j‖) (fun _ _ => by positivity) (Finset.mem_univ i)
  linarith

theorem bd_prod {X Y : Matrix (Fin n) (Fin n) ℂ_[p]} {a b : ℝ} (hX : EntBd (X - 1) a) (hY : EntBd (Y - 1) b)
    (hb : 0 ≤ b) (ha1 : a ≤ 1) : EntBd (X * Y - 1) (max a b) := by
  rw [show X * Y - 1 = (X - 1) * (Y - 1) + (X - 1) + (Y - 1) by noncomm_ring]
  refine bd_add (bd_add ((bd_mul hX hY hb).mono ?_) (hX.mono (le_max_left _ _))) (hY.mono (le_max_right _ _))
  exact (mul_le_of_le_one_left hb ha1).trans (le_max_right _ _)

theorem le_of_max {y a : ℝ} (ha : 0 ≤ a) (h : ∀ δ > 0, δ ≤ 1 → y ≤ max a δ) : y ≤ a := by
  by_contra hy
  push Not at hy
  have := h (min 1 ((a + y) / 2)) (lt_min one_pos (by linarith)) (min_le_left _ _)
  rcases le_max_iff.1 this with h' | h'
  · linarith
  · linarith [min_le_right 1 ((a + y) / 2)]

theorem solve {Y : Matrix (Fin n) (Fin n) ℂ_[p]} {s k : ℝ} (hs : 0 ≤ s) (hk0 : 0 ≤ k) (hk : k < 1)
    (h : ∀ M, 0 ≤ M → EntBd Y M → EntBd Y (max s (k * M))) : EntBd Y s := by
  obtain ⟨M, hM0, hM⟩ := bd_exists Y
  have it : ∀ j : ℕ, EntBd Y (max s (k ^ j * M)) := fun j => by
    induction j with
    | zero => simpa using hM.mono (le_max_right s M)
    | succ j ih =>
      refine (h _ (le_max_of_le_left hs) ih).mono (max_le (le_max_left _ _) ?_)
      rw [mul_max_of_nonneg _ _ hk0]
      refine max_le ((mul_le_of_le_one_left hs hk.le).trans (le_max_left _ _)) ?_
      rw [pow_succ, mul_comm (k ^ j) k, mul_assoc]
      exact le_max_right _ _
  intro i j
  by_contra hc
  push Not at hc
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one (show 0 < (‖Y i j‖ - s) / M by
    exact div_pos (by linarith) hM0) hk
  have := it l i j
  rcases le_max_iff.1 this with h' | h'
  · linarith
  · have : k ^ l * M < ‖Y i j‖ - s := by rwa [lt_div_iff₀ hM0] at hl
    linarith [norm_nonneg (Y i j)]

variable {H : Subgroup (Γ p)} {χ : H →* ℤ_[p]ˣ} {σ : H}

theorem c_pow {c : H → Matrix (Fin n) (Fin n) (Qp p)} (h0 : c 1 = 1) (h2 : ∀ g h : H, c (g * h) = c g * c h)
    (g : H) (k : ℕ) : c (g ^ k) = c g ^ k := by
  induction k with
  | zero => simpa using h0
  | succ k ih => rw [pow_succ, h2, ih, pow_succ]

theorem lipschitz_entryBound_sub_one_of_le_levelRadius (c : H → Matrix (Fin n) (Fin n) (Qp p)) (h0 : c 1 = 1) (h2 : ∀ g h : H, c (g * h) = c g * c h)
    (h5 : ∀ δ > 0, ∃ η > 0, ∀ g : H, ‖(χ g : ℤ_[p]) - 1‖ ≤ η → EntBd ((c g).map toPadicComplex - 1) δ)
    (hne : χ σ ≠ 1) (h1 : ‖(χ σ : ℤ_[p]) - 1‖ < ‖(p : ℤ_[p])‖) {x : ℝ} (hx : EntBd ((c σ).map toPadicComplex - 1) x)
    (hx0 : 0 ≤ x) (hx1 : x < (p : ℝ)⁻¹) (m : ℕ) (g : H) (hg : ‖(χ g : ℤ_[p]) - 1‖ ≤ levelRadius₂ χ σ m) :
    EntBd ((c g).map toPadicComplex - 1) ((p : ℝ)⁻¹ ^ m * x) := by
  have hq : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have q0 : 0 ≤ (p : ℝ)⁻¹ ^ m * x := mul_nonneg (pow_nonneg prime_inv_pos₂.le _) hx0
  have q1 : (p : ℝ)⁻¹ ^ m * x ≤ 1 :=
    (mul_le_one₀ (pow_le_one₀ prime_inv_pos₂.le inv_prime_lt_one₂.le) hx0 (hx1.le.trans inv_prime_lt_one₂.le))
  intro i j
  refine le_of_max q0 fun δ hδ hδ1 => ?_
  obtain ⟨η, hη, hη'⟩ := h5 δ hδ
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one (show 0 < η / (‖(p : ℤ_[p])‖ ^ m * ‖(χ σ : ℤ_[p]) - 1‖ + 1) by
    positivity) hq
  obtain ⟨k, hk⟩ := desc hne h1 m g hg l
  have hr : levelRadius₂ χ σ (m + l) ≤ η := by
    have e : levelRadius₂ χ σ (m + l) = ‖(p : ℤ_[p])‖ ^ l * (‖(p : ℤ_[p])‖ ^ m * ‖(χ σ : ℤ_[p]) - 1‖) := by
      unfold levelRadius₂; ring
    rw [e]
    rw [lt_div_iff₀ (by positivity)] at hl
    nlinarith [pow_nonneg (norm_nonneg (p : ℤ_[p])) l, mul_nonneg (pow_nonneg (norm_nonneg (p : ℤ_[p])) m)
      (norm_nonneg ((χ σ : ℤ_[p]) - 1))]
  have b2 := hη' _ (hk.trans hr)
  have b1 : EntBd ((c ((σ ^ p ^ m) ^ k)).map toPadicComplex - 1) ((p : ℝ)⁻¹ ^ m * x) := by
    rw [c_pow h0 h2, c_pow h0 h2, ← pow_mul, ← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply,
      pow_mul]
    exact bd_pow_sub (entryBound_pow_prime_pow_sub_one hx hx0 hx1 m).1 q0 q1 k
  have e : g = (σ ^ p ^ m) ^ k * (((σ ^ p ^ m) ^ k)⁻¹ * g) := by group
  have b3 := bd_prod b1 b2 hδ.le q1
  rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, ← h2, ← e] at b3
  exact b3 i j

end
end EichlerShimuraIwahori.EntryBoundInduction

open PadicHodge Finset Matrix PeriodModulesAndTowers.SenRamifiedTowerTraces EichlerShimuraIwahori.MatrixEntryBounds EichlerShimuraIwahori.MatrixEntryBounds EichlerShimuraIwahori.PadicComplexInclusion EichlerShimuraIwahori.PadicComplexInclusion EichlerShimuraIwahori.EntryBoundInduction

namespace EichlerShimuraIwahori.EntryBoundInduction
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem matrix_map_galois_map_incC (g : Γ p) (M : Matrix (Fin n) (Fin n) (Qp p)) : (M.map g).map toPadicComplex = (M.map toPadicComplex).map (σC g) := by
  ext i j; simp only [Matrix.map_apply, ← PadicComplex.coe_eq, σC_coe]

variable {H : Subgroup (Γ p)} {χ : H →* ℤ_[p]ˣ} {σ : H}

theorem approx {A : Matrix (Fin n) (Fin n) ℂ_[p]} {a : ℝ} (hA : EntBd A a) (ha : 0 < a)
    (c : H → Matrix (Fin n) (Fin n) (Qp p)) (h1 : ∀ g : H, A.map (σC g) = A * (c g).map toPadicComplex) (m : ℕ) {S : ℝ}
    (hS : 0 < S) (hL : ∀ g : H, ‖(χ g : ℤ_[p]) - 1‖ ≤ levelRadius₂ χ σ m → EntBd ((c g).map toPadicComplex - 1) S) :
    ∃ B : Matrix (Fin n) (Fin n) (Qp p), (∀ i j, B i j ∈ characterLevelField χ σ m) ∧
      EntBd (B.map toPadicComplex - A) ((p : ℝ) ^ p * (a * S)) := by
  have key : ∀ i j, ∃ b : Qp p, (∀ g ∈ characterLevelSubgroup χ σ m, g b = b) ∧ ‖A i j - b‖ ≤ (p : ℝ) ^ p * (a * S) := fun i j =>
    axC _ (A i j) (a * S) (mul_pos ha hS) fun g ⟨hg, h⟩ => by
      have e := congrFun (congrFun (h1 ⟨g, hg⟩) i) j
      rw [Matrix.map_apply] at e
      have b := bd_mul hA (hL ⟨g, hg⟩ h) hS.le i j
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, ← e] at b
      exact b
  choose B hB1 hB2 using key
  refine ⟨Matrix.of B, fun i j => (mem_characterLevelField χ σ m _).2 (hB1 i j), fun i j => ?_⟩
  rw [Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply, ← PadicComplex.coe_eq, norm_sub_rev]
  exact hB2 i j

theorem bd_R {A B : Matrix (Fin n) (Fin n) ℂ_[p]} {c : Matrix (Fin n) (Fin n) ℂ_[p]} {g : Γ p} {e x : ℝ}
    (h1 : A.map (σC g) = A * c) (hB : EntBd (B - A) e) (hc : EntBd (c - 1) x) (hx : x ≤ 1) (he : 0 ≤ e) :
    EntBd (B.map (σC g) - B * c) e := by
  have hc1 : EntBd c 1 := by have := bd_add (hc.mono hx) bd_one; simpa using this
  have e1 : B.map (σC g) - B * c = (B - A).map (σC g) - (B - A) * c := by
    rw [show (B - A).map (σC g) = B.map (σC g) - A.map (σC g) by ext i j; simp, h1]; noncomm_ring
  rw [e1]
  refine bd_sub (fun i j => ?_) ((bd_mul hB hc1 zero_le_one).mono (by simp))
  rw [Matrix.map_apply, norm_σC]; exact hB i j

end
end EichlerShimuraIwahori.EntryBoundInduction

open PadicHodge Finset Matrix PeriodModulesAndTowers.SenRamifiedTowerTraces EichlerShimuraIwahori.MatrixEntryBounds EichlerShimuraIwahori.MatrixEntryBounds EichlerShimuraIwahori.PadicComplexInclusion EichlerShimuraIwahori.PadicComplexInclusion EichlerShimuraIwahori.EntryBoundInduction EichlerShimuraIwahori.EntryBoundInduction

namespace EichlerShimuraIwahori.EntryBoundInduction
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {H : Subgroup (Γ p)} {χ : H →* ℤ_[p]ˣ} {σ : H}

theorem step (hH : IsOpen (H : Set (Γ p))) (hc : Continuous fun g => (χ g : ℤ_[p]))
    {A Ai : Matrix (Fin n) (Fin n) ℂ_[p]} (hAi : Ai * A = 1) {a a' : ℝ} (hA : EntBd A a) (ha : 0 < a)
    (hAi' : EntBd Ai a') (ha' : 0 ≤ a') (c : H → Matrix (Fin n) (Fin n) (Qp p)) (h0 : c 1 = 1)
    (h1 : ∀ g : H, A.map (σC g) = A * (c g).map toPadicComplex) (h2 : ∀ g h : H, c (g * h) = c g * c h)
    (h3 : ∀ g h : H, (c h).map g.1 = c h)
    (h5 : ∀ δ > 0, ∃ η > 0, ∀ g : H, ‖(χ g : ℤ_[p]) - 1‖ ≤ η → EntBd ((c g).map toPadicComplex - 1) δ)
    (hσ : Deg σ.1 0 0) (hne : χ σ ≠ 1) (hσ1 : ‖(χ σ : ℤ_[p]) - 1‖ < ‖(p : ℤ_[p])‖)
    {x : ℝ} (hx : EntBd ((c σ).map toPadicComplex - 1) x) (hx0 : 0 < x) (hx1 : x < (p : ℝ)⁻¹) {i0 j0 : Fin n}
    (hij : ‖((c σ).map toPadicComplex - 1) i0 j0‖ = x) {θ : ℝ} (hθ : 0 ≤ θ)
    (htr : ∀ m, ∀ z ∈ characterLevelField χ σ m, ‖∑ i ∈ range (p ^ m), (σ.1 ^ i) z‖ ≤ θ ^ m * ‖z‖)
    (m : ℕ) (hk : a' * ((p : ℝ) ^ p * (a * x)) < 1) :
    1 ≤ (p : ℝ) ^ p * (a * a') * max (θ ^ m) x := by
  have pm0 : 0 < (p : ℝ)⁻¹ ^ m := pow_pos prime_inv_pos₂ m
  have pm1 : (p : ℝ)⁻¹ ^ m ≤ 1 := pow_le_one₀ prime_inv_pos₂.le inv_prime_lt_one₂.le
  have hS : 0 < (p : ℝ)⁻¹ ^ m * x := mul_pos pm0 hx0
  have x1 : x ≤ 1 := hx1.le.trans inv_prime_lt_one₂.le
  obtain ⟨B, hBL, hB⟩ := approx hA ha c h1 m hS (lipschitz_entryBound_sub_one_of_le_levelRadius c h0 h2 h5 hne hσ1 hx hx0.le hx1 m)
  set e := (p : ℝ) ^ p * (a * ((p : ℝ)⁻¹ ^ m * x)) with he_def
  have he : 0 ≤ e := by positivity
  have T := tower_characterLevelField hH hc hσ hne hσ1
  have hcσ : (c σ).map σ.1 = c σ := h3 σ σ
  have hper : B.map (σ.1 ^ p ^ m) = B := by ext i j; exact T.per m _ (hBL i j)
  have hRC : EntBd ((B.map σ.1 - B * c σ).map toPadicComplex) e := by
    rw [← RingHom.mapMatrix_apply, map_sub, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply, matrix_map_galois_map_incC]
    exact bd_R (h1 σ) hB hx x1 he
  have hR : ∀ a b, ‖(B.map σ.1 - B * c σ) a b‖ ≤ e := fun a b => by
    have := hRC a b; rwa [Matrix.map_apply, norm_toPadicComplex] at this
  have hcL : ∀ k b, c σ k b ∈ characterLevelField χ σ m := fun k b => (mem_characterLevelField χ σ m _).2 fun g ⟨hg, _⟩ => by
    have := congrFun (congrFun (h3 ⟨g, hg⟩ σ) k) b
    rwa [Matrix.map_apply] at this
  have hRL : ∀ a b, (B.map σ.1 - B * c σ) a b ∈ characterLevelField χ σ m := fun a b => by
    rw [Matrix.sub_apply, Matrix.map_apply, Matrix.mul_apply]
    exact sub_mem (T.stab m _ (hBL a b)) (sum_mem fun k _ => mul_mem (hBL a k) (hcL k b))
  have hkb := key_bd σ.1 B (c σ) hcσ (p ^ m) hper (pow_nonneg hθ m) he hx0.le x1 hR
    (fun a b => htr m _ (hRL a b)) hx
  set Y := (c σ).map toPadicComplex ^ p ^ m - 1 with hY
  have eY : (B.map toPadicComplex) * Y = (B * (c σ ^ p ^ m - 1)).map toPadicComplex := by
    rw [hY, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_mul, map_sub,
      map_pow, map_one]
  clear_value Y
  have hke : a' * e < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by
    rw [he_def]; gcongr; exact mul_le_of_le_one_left hx0.le pm1) ha') hk
  have hYb : EntBd Y (a' * (e * max (θ ^ m) x)) := by
    refine solve (by positivity) (mul_nonneg ha' he) hke fun M hM0 hM => ?_
    have id : Y = Ai * ((B.map toPadicComplex) * Y) - (Ai * (B.map toPadicComplex - A)) * Y := by
      have e2 : Ai * (B.map toPadicComplex - A) = Ai * B.map toPadicComplex - 1 := by rw [Matrix.mul_sub, hAi]
      rw [e2, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
    rw [id, eY]
    refine bd_sub ((bd_mul hAi' hkb (by positivity)).mono (le_max_left _ _))
      ((bd_mul (bd_mul hAi' hB he) ?_ hM0).mono (le_max_right _ _))
    exact hM
  have hlow := (entryBound_pow_prime_pow_sub_one hx hx0.le hx1 m).2 i0 j0 hij
  have h6 := hYb i0 j0
  rw [hY, hlow, he_def] at h6
  have h7 : (p : ℝ)⁻¹ ^ m * x * 1 ≤ (p : ℝ)⁻¹ ^ m * x * ((p : ℝ) ^ p * (a * a') * max (θ ^ m) x) := by
    rw [mul_one]; refine h6.trans (le_of_eq ?_); ring
  exact le_of_mul_le_mul_left h7 hS

end
end EichlerShimuraIwahori.EntryBoundInduction
end
section

open PadicHodge Finset Matrix PeriodModulesAndTowers.SenRamifiedTowerTraces EichlerShimuraIwahori.MatrixEntryBounds EichlerShimuraIwahori.MatrixEntryBounds EichlerShimuraIwahori.PadicComplexInclusion EichlerShimuraIwahori.PadicComplexInclusion EichlerShimuraIwahori.EntryBoundInduction EichlerShimuraIwahori.EntryBoundInduction

namespace EichlerShimuraIwahori.CyclotomicUniformEntryBound
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {H : Subgroup (Γ p)} {χ : H →* ℤ_[p]ˣ}

theorem mat_sen (hH : IsOpen (H : Set (Γ p))) (hc : Continuous fun g => (χ g : ℤ_[p]))
    {A Ai : Matrix (Fin n) (Fin n) ℂ_[p]} (hAi : Ai * A = 1) (c : H → Matrix (Fin n) (Fin n) (Qp p))
    (h0 : c 1 = 1) (h1 : ∀ g : H, A.map (σC g) = A * (c g).map toPadicComplex) (h2 : ∀ g h : H, c (g * h) = c g * c h)
    (h3 : ∀ g h : H, (c h).map g.1 = c h)
    (h5 : ∀ δ > 0, ∃ η > 0, ∀ g : H, ‖(χ g : ℤ_[p]) - 1‖ ≤ η → EntBd ((c g).map toPadicComplex - 1) δ)
    (h6 : ∀ η > 0, ∃ σ : H, Deg σ.1 0 0 ∧ χ σ ≠ 1 ∧ ‖(χ σ : ℤ_[p]) - 1‖ ≤ η) :
    ∃ r > 0, ∀ g : H, ‖(χ g : ℤ_[p]) - 1‖ ≤ r → c g = 1 := by
  obtain ⟨a, ha, hA⟩ := bd_exists A
  obtain ⟨a', ha', hAi'⟩ := bd_exists Ai
  set K := (p : ℝ) ^ p * (a * a') with hK
  have p0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have K0 : 0 < K := mul_pos (pow_pos p0 p) (mul_pos ha ha')
  set δ0 := (p : ℝ)⁻¹ / (2 * (1 + K)) with hδ
  have d0 : 0 < δ0 := div_pos prime_inv_pos₂ (by positivity)
  have d1 : δ0 < (p : ℝ)⁻¹ := div_lt_self prime_inv_pos₂ (by linarith)
  have d2 : K * δ0 < 1 := by
    rw [hδ, mul_div_assoc', div_lt_one (by positivity)]
    nlinarith [inv_prime_lt_one₂ (p := p), prime_inv_pos₂ (p := p)]
  obtain ⟨η, hη, hη'⟩ := h5 δ0 d0
  have hq : ‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ := PadicInt.norm_p
  obtain ⟨σ, hσ, hne, hle⟩ := h6 (min η ((p : ℝ)⁻¹ / 2)) (lt_min hη (half_pos prime_inv_pos₂))
  have hσ1 : ‖(χ σ : ℤ_[p]) - 1‖ < ‖(p : ℤ_[p])‖ := by
    rw [hq]; exact hle.trans_lt ((min_le_right _ _).trans_lt (half_lt_self prime_inv_pos₂))
  have hxδ := hη' σ (hle.trans (min_le_left _ _))
  obtain ⟨θ, hθ0, hθ1, htr⟩ := (tower_characterLevelField hH hc hσ hne hσ1).trace
  have hz : EntBd ((c σ).map toPadicComplex - 1) 0 := by
    by_contra hnz
    unfold EntBd at hnz
    push Not at hnz
    obtain ⟨i, j, hij⟩ := hnz
    obtain ⟨q, -, hmax⟩ := Finset.exists_max_image (univ : Finset (Fin n × Fin n))
      (fun q => ‖((c σ).map toPadicComplex - 1) q.1 q.2‖) ⟨(i, j), mem_univ _⟩
    have hx : EntBd ((c σ).map toPadicComplex - 1) ‖((c σ).map toPadicComplex - 1) q.1 q.2‖ := fun i j => hmax (i, j) (mem_univ _)
    have hx0 := hij.trans_le (hmax (i, j) (mem_univ _))
    have hxd := hxδ q.1 q.2
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hx0 hθ1
    have hk : a' * ((p : ℝ) ^ p * (a * ‖((c σ).map toPadicComplex - 1) q.1 q.2‖)) < 1 := by
      have : a' * ((p : ℝ) ^ p * (a * ‖((c σ).map toPadicComplex - 1) q.1 q.2‖)) = K * ‖((c σ).map toPadicComplex - 1) q.1 q.2‖ := by
        rw [hK]; ring
      rw [this]; exact (mul_le_mul_of_nonneg_left hxd K0.le).trans_lt d2
    have := step hH hc hAi hA ha hAi' ha'.le c h0 h1 h2 h3 h5 hσ hne hσ1 hx hx0 (hxd.trans_lt d1) rfl hθ0 htr m hk
    rw [← hK, max_eq_right hm.le] at this
    linarith [mul_le_mul_of_nonneg_left hxd K0.le]
  refine ⟨‖(χ σ : ℤ_[p]) - 1‖, norm_pos_iff.2 (sub_ne_zero.2 fun h => hne (Units.ext h)), fun g hg => ?_⟩
  have hb := lipschitz_entryBound_sub_one_of_le_levelRadius c h0 h2 h5 hne hσ1 hz le_rfl prime_inv_pos₂ 0 g (by simpa [levelRadius₂] using hg)
  have e : (c g).map toPadicComplex = (1 : Matrix (Fin n) (Fin n) (Qp p)).map toPadicComplex := by
    ext i j
    have := hb i j
    rw [mul_zero] at this
    rw [← RingHom.mapMatrix_apply toPadicComplex 1, map_one]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  exact Matrix.map_injective toPadicComplex.injective e

end
end EichlerShimuraIwahori.CyclotomicUniformEntryBound

open PadicHodge Finset Matrix PeriodModulesAndTowers.SenRamifiedTowerTraces EichlerShimuraIwahori.MatrixEntryBounds

namespace EichlerShimuraIwahori.CyclotomicUniformEntryBound
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def cyclotomicUnitCharacter : Γ p →* ℤ_[p]ˣ :=
  MonoidHom.mk' (fun g => cyclotomicCharacter (Qp p) p g.toRingEquiv) fun a b => by rw [← map_mul]; rfl

theorem cyc_val (g : Γ p) : (cyclotomicUnitCharacter g : ℤ_[p]) = chi g := rfl

theorem cyc_cont : Continuous fun g : Γ p => (cyclotomicUnitCharacter g : ℤ_[p]) :=
  Units.continuous_val.comp (cyclotomicCharacter.continuous p ℚ_[p] (Qp p))

theorem epsL_eq_one_of_cyclotomic_eq_one {g : Γ p} (h : cyclotomicUnitCharacter g = 1) : epsL g = 1 := by
  apply Units.ext
  rw [cyclotomicCharacter_val_eq_algebraMap, ← cyc_val, h]; simp

theorem cyclotomic_eq_one_of_epsL_eq_one {g : Γ p} (h : epsL g = 1) : cyclotomicUnitCharacter g = 1 := by
  apply Units.ext
  have := congrArg Units.val h
  rw [cyclotomicCharacter_val_eq_algebraMap, Units.val_one, ← map_one (algebraMap ℤ_[p] (Qp p))] at this
  exact (FaithfulSMul.algebraMap_injective ℤ_[p] (Qp p)) this

def cyclotomicRepDimOne : LRep p 1 := fun g =>
  ⟨(epsL g : Qp p) • 1, ((epsL g)⁻¹ : (Qp p)ˣ).val • 1, by simp [smul_smul], by simp [smul_smul]⟩

theorem inert {W : Subgroup (Γ p)} (hW : IsOpen (W : Set (Γ p))) {η : ℝ} (hη : 0 < η) :
    ∃ σ ∈ W, Deg σ 0 0 ∧ cyclotomicUnitCharacter σ ≠ 1 ∧ ‖(cyclotomicUnitCharacter σ : ℤ_[p]) - 1‖ ≤ η := by
  by_contra hno
  push Not at hno
  let χ : W →* ℤ_[p]ˣ := cyclotomicUnitCharacter.comp W.subtype
  have hχc : Continuous fun g : W => (χ g : ℤ_[p]) := cyc_cont.comp continuous_subtype_val
  have hW' : IsOpen (CharacterBallSubgroup χ η hη.le : Set (Γ p)) := open_Hs χ hW hχc hη
  have hL := local_admissibility_laws p
  have htriv := hL.triv 1 (CharacterBallSubgroup χ η hη.le) hW'
  have e : ∀ g ∈ CharacterBallSubgroup χ η hη.le, (cyclotomicRepDimOne g).val = ((epsL g ^ (1 : ℤ) : (Qp p)ˣ) : Qp p) • ((1 : LRep p 1) g).val :=
    fun g _ => by simp [cyclotomicRepDimOne]
  have hrep : IsRepL (CharacterBallSubgroup χ η hη.le) cyclotomicRepDimOne := PadicHodge.W.rep_twist e htriv.1.1
  have hdeg : ∀ g ∈ CharacterBallSubgroup χ η hη.le, Deg g 0 0 → cyclotomicRepDimOne g = 1 := fun g ⟨hg, hle⟩ hd => by
    have hc : cyclotomicUnitCharacter g = 1 := by
      by_contra hne
      exact (hno g hg hd hne).not_ge hle
    apply Units.ext
    simp [cyclotomicRepDimOne, epsL_eq_one_of_cyclotomic_eq_one hc]
  have hunr := (hL.unr 1 _ cyclotomicRepDimOne hrep hdeg).2 1
  have htw := (hL.twist 1 _ 1 cyclotomicRepDimOne 1 e).2.2.2 1 0
  have h1 := hunr 0
  have h2 := htriv.2 1 1
  rw [htw] at h1
  simp at h1 h2
  omega

end
end EichlerShimuraIwahori.CyclotomicUniformEntryBound

open PadicHodge Finset Matrix EichlerShimuraIwahori.MatrixEntryBounds EichlerShimuraIwahori.CyclotomicUniformEntryBound

namespace EichlerShimuraIwahori.CyclotomicUniformEntryBound
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem entry_le (X : Matrix (Fin n) (Fin n) ℂ_[p]) (i j : Fin n) : ‖X i j‖ ≤ ∑ i, ∑ j, ‖X i j‖ := by
  have h1 : ‖X i j‖ ≤ ∑ j, ‖X i j‖ :=
    Finset.single_le_sum (f := fun j => ‖X i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j, ‖X i j‖ ≤ ∑ i, ∑ j, ‖X i j‖ :=
    Finset.single_le_sum (f := fun i => ∑ j, ‖X i j‖) (fun _ _ => by positivity) (Finset.mem_univ i)
  linarith

theorem exists_entryBound_of_cyclotomic_near_one {W : Subgroup (Γ p)} (hW : IsOpen (W : Set (Γ p))) (f : Γ p → Matrix (Fin n) (Fin n) ℂ_[p])
    (hf : ContinuousOn f W) (h1 : ∀ g ∈ W, cyclotomicUnitCharacter g = 1 → f g = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ g ∈ W, ‖(cyclotomicUnitCharacter g : ℤ_[p]) - 1‖ ≤ η → EntBd (f g - 1) δ := by
  let F : Γ p → ℝ := fun g => ∑ i, ∑ j, ‖(f g - 1) i j‖
  have hF : ContinuousOn F W := continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    (continuousOn_pi.1 (continuousOn_pi.1 (hf.sub continuousOn_const) i) j).norm
  have hWc : IsClosed (W : Set (Γ p)) := W.isClosed_of_isOpen hW
  have hS : IsClosed ((W : Set (Γ p)) ∩ F ⁻¹' Set.Ici δ) := hF.preimage_isClosed_of_isClosed hWc isClosed_Ici
  let G : Γ p → ℝ := fun g => ‖(cyclotomicUnitCharacter g : ℤ_[p]) - 1‖
  have hG : Continuous G := (cyc_cont.sub continuous_const).norm
  rcases ((W : Set (Γ p)) ∩ F ⁻¹' Set.Ici δ).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun g hg _ i j => (entry_le _ i j).trans ?_⟩
    have : g ∉ (W : Set (Γ p)) ∩ F ⁻¹' Set.Ici δ := he ▸ Set.notMem_empty g
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_preimage, Set.mem_Ici, not_and, not_le] at this
    exact (this hg).le
  · obtain ⟨g0, hg0, hmin⟩ := hS.isCompact.exists_isMinOn hne hG.continuousOn
    have hpos : 0 < G g0 := by
      by_contra h0
      have h00 : G g0 = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
      have hc : cyclotomicUnitCharacter g0 = 1 := Units.ext (sub_eq_zero.1 (norm_eq_zero.1 h00))
      have := hg0.2
      simp only [Set.mem_preimage, Set.mem_Ici, F, h1 g0 hg0.1 hc, sub_self, Matrix.zero_apply, norm_zero,
        Finset.sum_const_zero] at this
      linarith
    refine ⟨G g0 / 2, half_pos hpos, fun g hg hle i j => (entry_le _ i j).trans ?_⟩
    by_contra hc
    have hgS : g ∈ (W : Set (Γ p)) ∩ F ⁻¹' Set.Ici δ := ⟨hg, (not_le.1 hc).le⟩
    have h3 : G g0 ≤ G g := hmin hgS
    simp only [G] at h3 hpos
    linarith

end
end EichlerShimuraIwahori.CyclotomicUniformEntryBound
end
section

open PadicHodge PadicHodge.W PadicHodge.G Matrix

namespace EichlerShimuraIwahori.GaloisMatrixCocycle
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} (τ : LRep p n) (δ : Γ p) (a : Fin n → ℤ)

def repMatrixPadicComplex (g : Γ p) : Matrix (Fin n) (Fin n) ℂ_[p] := (τ g).val.map (cI δ)
def repInvMatrix (g : Γ p) : Matrix (Fin n) (Fin n) ℂ_[p] := (τ g)⁻¹.val.map (cI δ)
def cyclotomicDiagonal (g : Γ p) : Matrix (Fin n) (Fin n) ℂ_[p] := diagonal fun l => eC g ^ a l
def cyclotomicDiagonalInv (g : Γ p) : Matrix (Fin n) (Fin n) ℂ_[p] := diagonal fun l => eC g ^ (-a l)

theorem repInvMatrix_mul_matT (g : Γ p) : repInvMatrix τ δ g * repMatrixPadicComplex τ δ g = 1 := by
  rw [repInvMatrix, repMatrixPadicComplex, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, Units.inv_mul, map_one]

theorem matT_mul_repInvMatrix (g : Γ p) : repMatrixPadicComplex τ δ g * repInvMatrix τ δ g = 1 := by
  rw [repInvMatrix, repMatrixPadicComplex, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, Units.mul_inv, map_one]

theorem diagD_mul_cyclotomicDiagonalInv (g : Γ p) : cyclotomicDiagonal a g * cyclotomicDiagonalInv a g = 1 := by
  rw [cyclotomicDiagonal, cyclotomicDiagonalInv, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext l; rw [← zpow_add₀ (cyclotomicCharacter_padicComplex_ne_zero g), add_neg_cancel, zpow_zero]

theorem cyclotomicDiagonalInv_mul_diagD (g : Γ p) : cyclotomicDiagonalInv a g * cyclotomicDiagonal a g = 1 := by
  rw [cyclotomicDiagonal, cyclotomicDiagonalInv, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext l; rw [← zpow_add₀ (cyclotomicCharacter_padicComplex_ne_zero g), neg_add_cancel, zpow_zero]

variable {τ} {H : Subgroup (Γ p)}

theorem rep_one (h : IsRepL H τ) : τ 1 = 1 := by
  have := h.2.1 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)

theorem rep_inv (h : IsRepL H τ) {g : Γ p} (hg : g ∈ H) : τ g⁻¹ = (τ g)⁻¹ := by
  have := h.2.1 g⁻¹ (inv_mem hg) g hg
  rw [inv_mul_cancel, rep_one h] at this
  exact eq_inv_of_mul_eq_one_left this.symm

theorem repInvMatrix_eq_repMatrix_inv (h : IsRepL H τ) {g : Γ p} (hg : g ∈ H) : repInvMatrix τ δ g = repMatrixPadicComplex τ δ g⁻¹ := by
  rw [repInvMatrix, repMatrixPadicComplex, rep_inv h hg]

theorem epsL_inv (g : Γ p) : epsL g⁻¹ = (epsL g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← cyclotomicCharacter_map_mul, inv_mul_cancel, cyclotomicCharacter_map_one])

theorem rep_comm (h : IsRepL H τ) (hk : ∀ g ∈ H, epsL g = 1 → τ g = 1) {g k : Γ p} (hg : g ∈ H) (hk' : k ∈ H) :
    τ g * τ k = τ k * τ g := by
  have hx : g * k * g⁻¹ * k⁻¹ ∈ H := mul_mem (mul_mem (mul_mem hg hk') (inv_mem hg)) (inv_mem hk')
  have e1 : epsL (g * k * g⁻¹ * k⁻¹) = 1 := by
    rw [cyclotomicCharacter_map_mul, cyclotomicCharacter_map_mul, cyclotomicCharacter_map_mul, epsL_inv, epsL_inv, mul_assoc (epsL g * epsL k), mul_mul_mul_comm,
      mul_inv_cancel, mul_inv_cancel, one_mul]
  have e2 : g * k = (g * k * g⁻¹ * k⁻¹) * (k * g) := by group
  rw [← h.2.1 g hg k hk', ← h.2.1 k hk' g hg, e2, h.2.1 _ hx _ (mul_mem hk' hg), hk _ hx e1, one_mul]

theorem repMatrixPadicComplex_comm (h : IsRepL H τ) (hk : ∀ g ∈ H, epsL g = 1 → τ g = 1) {g k : Γ p} (hg : g ∈ H) (hk' : k ∈ H) :
    repMatrixPadicComplex τ δ g * repMatrixPadicComplex τ δ k = repMatrixPadicComplex τ δ k * repMatrixPadicComplex τ δ g := by
  rw [repMatrixPadicComplex, repMatrixPadicComplex, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, ← map_mul, ← Units.val_mul,
    ← Units.val_mul, rep_comm h hk hg hk']

theorem galoisAction_twistedEmbedding (s : Γ p) (x : Qp p) : σC s (cI δ x) = cI δ ((δ * s * δ⁻¹) x) := by
  change σC s (cA (δ⁻¹ x)) = cA (δ⁻¹ ((δ * s * δ⁻¹) x))
  have e1 : ∀ y : Qp p, cA y = ((y : Qp p) : ℂ_[p]) := fun y => (PadicComplex.coe_eq p y).symm
  rw [e1, e1, σC_coe, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply]
  congr 2
  group

theorem fix_T (h : IsRepL H τ) : ∃ V : Subgroup (Γ p), IsOpen (V : Set (Γ p)) ∧
    ∀ s ∈ V, ∀ u ∈ H, (repMatrixPadicComplex τ δ u).map (σC s) = repMatrixPadicComplex τ δ u := by
  obtain ⟨U, hU, hfix⟩ := fix_fld h
  refine ⟨U.comap (MulAut.conj δ).toMonoidHom, ?_, fun s hs u hu => ?_⟩
  · exact hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  · have hs' : δ * s * δ⁻¹ ∈ U := hs
    ext i j
    rw [Matrix.map_apply, repMatrixPadicComplex, Matrix.map_apply, galoisAction_twistedEmbedding]
    congr 1
    exact congrFun (congrFun (hfix _ hs' u hu) i) j

theorem galoisAction_cyclotomic_zpow (s g : Γ p) (k : ℤ) : σC s (eC g ^ k) = eC g ^ k := by
  rw [map_zpow₀]
  congr 1
  change σC s ((epsL g : Qp p) : ℂ_[p]) = ((epsL g : Qp p) : ℂ_[p])
  rw [σC_coe, cyclotomicCharacter_val_eq_algebraMap, galois_apply_algebraMap_padicInt]

theorem cyclotomicDiagonal_map_galois (s g : Γ p) : (cyclotomicDiagonal a g).map (σC s) = cyclotomicDiagonal a g := by
  rw [cyclotomicDiagonal, diagonal_map (map_zero _)]; congr 1; funext l; exact galoisAction_cyclotomic_zpow s g _

theorem cyclotomicDiagonalInv_map_galois (s g : Γ p) : (cyclotomicDiagonalInv a g).map (σC s) = cyclotomicDiagonalInv a g := by
  rw [cyclotomicDiagonalInv, diagonal_map (map_zero _)]; congr 1; funext l; exact galoisAction_cyclotomic_zpow s g _

theorem σC_one (x : ℂ_[p]) : σC 1 x = x := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq UniformSpace.Completion.continuous_map continuous_id
  | ih a => rw [σC_coe]; rfl

end
end EichlerShimuraIwahori.GaloisMatrixCocycle

open PadicHodge PadicHodge.W PadicHodge.G Matrix EichlerShimuraIwahori.GaloisMatrixCocycle

namespace EichlerShimuraIwahori.GaloisMatrixCocycle
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {τ : LRep p n} {δ : Γ p} {a : Fin n → ℤ} {H W : Subgroup (Γ p)}
  (A : GL (Fin n) ℂ_[p])

def coboundaryCocycle (g : Γ p) : Matrix (Fin n) (Fin n) ℂ_[p] := A⁻¹.val * A.val.map (σC g)

def conjRepInvMatrix (τ : LRep p n) (δ : Γ p) (h : Γ p) : Matrix (Fin n) (Fin n) ℂ_[p] := A⁻¹.val * repInvMatrix τ δ h * A.val

theorem matrix_mul_map_galoisAction (g : Γ p) (X Y : Matrix (Fin n) (Fin n) ℂ_[p]) : (X * Y).map (σC g) = X.map (σC g) * Y.map (σC g) :=
  Matrix.map_mul

variable {A}
variable (hHB : ∀ g ∈ W, repMatrixPadicComplex τ δ g * A.val.map (σC g) * cyclotomicDiagonal a g = A.val)
include hHB

theorem eigenbasisMatrix_map_galois {g : Γ p} (hg : g ∈ W) : A.val.map (σC g) = repInvMatrix τ δ g * A.val * cyclotomicDiagonalInv a g := by
  have := hHB g hg
  calc A.val.map (σC g) = repInvMatrix τ δ g * (repMatrixPadicComplex τ δ g * A.val.map (σC g) * GaloisMatrixCocycle.cyclotomicDiagonal a g) * cyclotomicDiagonalInv a g := by
        simp only [← Matrix.mul_assoc, repInvMatrix_mul_matT, Matrix.one_mul]
        rw [Matrix.mul_assoc _ (GaloisMatrixCocycle.cyclotomicDiagonal a g), diagD_mul_cyclotomicDiagonalInv, Matrix.mul_one]
    _ = _ := by rw [this]

theorem eigenbasisMatrix_inv_map_galois {g : Γ p} (hg : g ∈ W) : A⁻¹.val.map (σC g) = GaloisMatrixCocycle.cyclotomicDiagonal a g * A⁻¹.val * repMatrixPadicComplex τ δ g := by
  have h1 : A⁻¹.val.map (σC g) * A.val.map (σC g) = 1 := by
    rw [← matrix_mul_map_galoisAction, Units.inv_mul, ← RingHom.mapMatrix_apply, map_one]
  have h2 : (repInvMatrix τ δ g * A.val * cyclotomicDiagonalInv a g) * (GaloisMatrixCocycle.cyclotomicDiagonal a g * A⁻¹.val * repMatrixPadicComplex τ δ g) = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (cyclotomicDiagonalInv a g), cyclotomicDiagonalInv_mul_diagD, Matrix.one_mul, ← Matrix.mul_assoc A.val, Units.mul_inv,
      Matrix.one_mul, repInvMatrix_mul_matT]
  rw [eigenbasisMatrix_map_galois hHB hg] at h1
  calc A⁻¹.val.map (σC g) = A⁻¹.val.map (σC g) * ((repInvMatrix τ δ g * A.val * cyclotomicDiagonalInv a g) * (GaloisMatrixCocycle.cyclotomicDiagonal a g * A⁻¹.val * repMatrixPadicComplex τ δ g)) := by
        rw [h2, Matrix.mul_one]
    _ = GaloisMatrixCocycle.cyclotomicDiagonal a g * A⁻¹.val * repMatrixPadicComplex τ δ g := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem cc_eq {h : Γ p} (hh : h ∈ W) : coboundaryCocycle A h = conjRepInvMatrix A τ δ h * cyclotomicDiagonalInv a h := by
  rw [coboundaryCocycle, eigenbasisMatrix_map_galois hHB hh, conjRepInvMatrix]; simp only [Matrix.mul_assoc]

variable (hτ : IsRepL H τ) (hk : ∀ g ∈ H, epsL g = 1 → τ g = 1) (hWH : W ≤ H)
  (hfix : ∀ s ∈ W, ∀ u ∈ H, (repMatrixPadicComplex τ δ u).map (σC s) = repMatrixPadicComplex τ δ u)
include hτ hk hWH hfix

theorem conjRepInvMatrix_map_galois {g h : Γ p} (hg : g ∈ W) (hh : h ∈ W) : (conjRepInvMatrix A τ δ h).map (σC g) = GaloisMatrixCocycle.cyclotomicDiagonal a g * conjRepInvMatrix A τ δ h * cyclotomicDiagonalInv a g := by
  have hT : (repInvMatrix τ δ h).map (σC g) = repInvMatrix τ δ h := by
    rw [repInvMatrix_eq_repMatrix_inv δ hτ (hWH hh)]; exact hfix g hg _ (inv_mem (hWH hh))
  have hc : repMatrixPadicComplex τ δ g * repInvMatrix τ δ h * repInvMatrix τ δ g = repInvMatrix τ δ h := by
    rw [repInvMatrix_eq_repMatrix_inv δ hτ (hWH hh), repMatrixPadicComplex_comm δ hτ hk (hWH hg) (inv_mem (hWH hh)), Matrix.mul_assoc, matT_mul_repInvMatrix, Matrix.mul_one]
  have hc' : ∀ X, repMatrixPadicComplex τ δ g * (repInvMatrix τ δ h * (repInvMatrix τ δ g * X)) = repInvMatrix τ δ h * X := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc]
  unfold conjRepInvMatrix
  rw [matrix_mul_map_galoisAction, matrix_mul_map_galoisAction, eigenbasisMatrix_inv_map_galois hHB hg, hT, eigenbasisMatrix_map_galois hHB hg]
  simp only [Matrix.mul_assoc, hc']

theorem N_zero (hW : IsOpen (W : Set (Γ p))) {h : Γ p} (hh : h ∈ W) {i j : Fin n} (hij : a i ≠ a j) :
    conjRepInvMatrix A τ δ h i j = 0 := by
  refine (tate W hW _).2 (a i - a j) (sub_ne_zero.2 hij) fun g hg => ?_
  have := congrFun (congrFun (conjRepInvMatrix_map_galois hHB hτ hk hWH hfix hg hh) i) j
  rw [Matrix.map_apply] at this
  rw [this, coe_epsL_zpow_eq_eC_zpow, GaloisMatrixCocycle.cyclotomicDiagonal, cyclotomicDiagonalInv, mul_diagonal, diagonal_mul, zpow_sub₀ (cyclotomicCharacter_padicComplex_ne_zero g), _root_.zpow_neg, div_eq_mul_inv]
  ring

theorem N_fix (hW : IsOpen (W : Set (Γ p))) {g h : Γ p} (hg : g ∈ W) (hh : h ∈ W) :
    (conjRepInvMatrix A τ δ h).map (σC g) = conjRepInvMatrix A τ δ h := by
  rw [conjRepInvMatrix_map_galois hHB hτ hk hWH hfix hg hh]
  ext i j
  rw [GaloisMatrixCocycle.cyclotomicDiagonal, cyclotomicDiagonalInv, mul_diagonal, diagonal_mul]
  by_cases e : a i = a j
  · rw [e, _root_.zpow_neg]
    have := zpow_ne_zero (a j) (cyclotomicCharacter_padicComplex_ne_zero g)
    field_simp
  · rw [N_zero hHB hτ hk hWH hfix hW hh e]; simp

theorem cc_fix (hW : IsOpen (W : Set (Γ p))) {g h : Γ p} (hg : g ∈ W) (hh : h ∈ W) :
    (coboundaryCocycle A h).map (σC g) = coboundaryCocycle A h := by
  rw [cc_eq hHB hh, matrix_mul_map_galoisAction, N_fix hHB hτ hk hWH hfix hW hg hh, cyclotomicDiagonalInv_map_galois]

theorem cc_mul (hW : IsOpen (W : Set (Γ p))) {g h : Γ p} (hg : g ∈ W) (hh : h ∈ W) :
    coboundaryCocycle A (g * h) = coboundaryCocycle A g * coboundaryCocycle A h := by
  have e : A.val.map (σC (g * h)) = (A.val.map (σC h)).map (σC g) := by ext i j; simp [σC_mul]
  have e2 : A.val.map (σC h) = A.val * coboundaryCocycle A h := by
    rw [coboundaryCocycle, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  rw [coboundaryCocycle, e, e2, matrix_mul_map_galoisAction, cc_fix hHB hτ hk hWH hfix hW hg hh, ← Matrix.mul_assoc]
  rfl

end
end EichlerShimuraIwahori.GaloisMatrixCocycle
end
section

open PadicHodge PadicHodge.W PadicHodge.G Matrix EichlerShimuraIwahori.GaloisMatrixCocycle EichlerShimuraIwahori.GaloisMatrixCocycle EichlerShimuraIwahori.CyclotomicUniformEntryBound

namespace EichlerShimuraIwahori.CocycleContinuityKernel
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {τ : LRep p n} {δ : Γ p} {a : Fin n → ℤ} {H W : Subgroup (Γ p)}
  {A : GL (Fin n) ℂ_[p]}

theorem continuous_twistedEmbedding (δ : Γ p) : Continuous (cI δ) := by
  have e : (cI δ : Qp p → ℂ_[p]) = fun x => ((δ⁻¹ x : Qp p) : ℂ_[p]) :=
    funext fun x => (PadicComplex.coe_eq p _).symm
  rw [e]
  exact (UniformSpace.Completion.continuous_coe _).comp (isometry_gal δ⁻¹).continuous

theorem continuous_cyclotomicDiagonalInv (a : Fin n → ℤ) : Continuous fun g : Γ p => cyclotomicDiagonalInv a g := by
  refine Continuous.matrix_diagonal (continuous_pi fun l => ?_)
  refine ((UniformSpace.Completion.continuous_coe _).comp (cont_eps (-a l))).congr fun g => ?_
  exact coe_epsL_zpow_eq_eC_zpow g (-a l)

theorem continuousOn_repInvMatrix (hτ : IsRepL H τ) : ContinuousOn (fun g => repInvMatrix τ δ g) H := by
  have h1 : ContinuousOn (fun g => (τ g⁻¹).val) H :=
    hτ.2.2.comp continuous_inv.continuousOn fun g hg => inv_mem hg
  have h2 : ContinuousOn (fun g => (τ g)⁻¹.val) H := h1.congr fun g hg => by simp [EichlerShimuraIwahori.GaloisMatrixCocycle.rep_inv hτ hg]
  exact ((continuous_id.matrix_map (continuous_twistedEmbedding δ)).comp_continuousOn h2)

theorem cc_cont (hHB : ∀ g ∈ W, repMatrixPadicComplex τ δ g * A.val.map (σC g) * GaloisMatrixCocycle.cyclotomicDiagonal a g = A.val) (hτ : IsRepL H τ)
    (hWH : W ≤ H) : ContinuousOn (coboundaryCocycle A) W := by
  have h : ContinuousOn (fun g => A⁻¹.val * repInvMatrix τ δ g * A.val * cyclotomicDiagonalInv a g) W :=
    (((continuousOn_const.mul ((continuousOn_repInvMatrix hτ).mono hWH)).mul continuousOn_const).mul (continuous_cyclotomicDiagonalInv a).continuousOn)
  refine h.congr fun g hg => ?_
  rw [cc_eq hHB hg, conjRepInvMatrix]

theorem cc_one : coboundaryCocycle A 1 = 1 := by
  have : A.val.map (σC 1) = A.val := by ext i j; simp [PadicHodge.σC_one]
  rw [GaloisMatrixCocycle.coboundaryCocycle, this, Units.inv_mul]

theorem cc_ker (hHB : ∀ g ∈ W, repMatrixPadicComplex τ δ g * A.val.map (σC g) * GaloisMatrixCocycle.cyclotomicDiagonal a g = A.val)
    (hk : ∀ g ∈ H, epsL g = 1 → τ g = 1) (hWH : W ≤ H) {g : Γ p} (hg : g ∈ W) (h1 : cyclotomicUnitCharacter g = 1) : coboundaryCocycle A g = 1 := by
  have he := epsL_eq_one_of_cyclotomic_eq_one h1
  have hT : repMatrixPadicComplex τ δ g = 1 := by rw [repMatrixPadicComplex, hk g (hWH hg) he, Units.val_one, ← RingHom.mapMatrix_apply, map_one]
  have hD : GaloisMatrixCocycle.cyclotomicDiagonal a g = 1 := by
    have : eC g = 1 := by
      change ((epsL g : Qp p) : ℂ_[p]) = 1
      rw [he]; simp
    rw [GaloisMatrixCocycle.cyclotomicDiagonal, this, ← diagonal_one]; simp
  have := hHB g hg
  rw [hT, hD, Matrix.one_mul, Matrix.mul_one] at this
  rw [GaloisMatrixCocycle.coboundaryCocycle, this, Units.inv_mul]

end
end EichlerShimuraIwahori.CocycleContinuityKernel

open PadicHodge PadicHodge.W PadicHodge.G Matrix PeriodModulesAndTowers.SenRamifiedTowerTraces EichlerShimuraIwahori.MatrixEntryBounds EichlerShimuraIwahori.PadicComplexInclusion EichlerShimuraIwahori.GaloisMatrixCocycle EichlerShimuraIwahori.GaloisMatrixCocycle EichlerShimuraIwahori.CyclotomicUniformEntryBound EichlerShimuraIwahori.CyclotomicUniformEntryBound EichlerShimuraIwahori.CyclotomicUniformEntryBound EichlerShimuraIwahori.CocycleContinuityKernel

namespace EichlerShimuraIwahori.CocycleContinuityKernel
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem core (n : ℕ) (H : Subgroup (Γ p)) (τ : LRep p n) (δ : Γ p) (a : Fin n → ℤ) (hτ : IsRepL H τ)
    (hb : HasWeightEigenbasis₂ τ δ a) (hk : ∀ g ∈ H, epsL g = 1 → τ g = 1) :
    ∃ (U : Subgroup (Γ p)) (B : GL (Fin n) ℂ_[p]), IsOpen (U : Set (Γ p)) ∧
      ∀ g ∈ U ⊓ H, (τ g).val.map (cI δ) * B.val * Matrix.diagonal (fun l => PadicHodge.G.eC g ^ a l) = B.val := by
  obtain ⟨U1, A, hU1, hA⟩ := hb
  obtain ⟨V, hV, hfixV⟩ := fix_T δ hτ
  set W := U1 ⊓ H ⊓ V with hWdef
  have hW : IsOpen (W : Set (Γ p)) := (hU1.inter hτ.1).inter hV
  have hWH : W ≤ H := fun g hg => hg.1.2
  have hHB : ∀ g ∈ W, repMatrixPadicComplex τ δ g * A.val.map (σC g) * GaloisMatrixCocycle.cyclotomicDiagonal a g = A.val := fun g hg => hA g hg.1.1
  have hfix : ∀ s ∈ W, ∀ u ∈ H, (repMatrixPadicComplex τ δ u).map (σC s) = repMatrixPadicComplex τ δ u := fun s hs u hu => hfixV s hs.2 u hu
  have hq : ∀ g : W, ∀ i j, ∃ b : Qp p, (∀ s ∈ W, s b = b) ∧ GaloisMatrixCocycle.coboundaryCocycle A g i j = toPadicComplex b := fun g i j => by
    obtain ⟨b, hb1, hb2⟩ := (tate W hW (GaloisMatrixCocycle.coboundaryCocycle A g i j)).1 fun s hs =>
      congrFun (congrFun (cc_fix hHB hτ hk hWH hfix hW hs g.2) i) j
    exact ⟨b, hb1, hb2.trans (PadicComplex.coe_eq p b)⟩
  choose c0 hc0 hc1 using hq
  let c : W → Matrix (Fin n) (Fin n) (Qp p) := fun g => Matrix.of (c0 g)
  have hcm : ∀ g : W, (c g).map toPadicComplex = GaloisMatrixCocycle.coboundaryCocycle A g := fun g => by
    ext i j; simp [c, hc1 g i j]
  have inj' : ∀ X Y : Matrix (Fin n) (Fin n) (Qp p), X.map toPadicComplex = Y.map toPadicComplex → X = Y := fun X Y e =>
    Matrix.map_injective toPadicComplex.injective e
  have im1 : (1 : Matrix (Fin n) (Fin n) (Qp p)).map toPadicComplex = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  let χ : W →* ℤ_[p]ˣ := cyclotomicUnitCharacter.comp W.subtype
  have hχc : Continuous fun g : W => (χ g : ℤ_[p]) := cyc_cont.comp continuous_subtype_val
  have h0 : c 1 = 1 := inj' _ _ (by rw [hcm, im1, show ((1 : W) : Γ p) = 1 from rfl, cc_one])
  have h1 : ∀ g : W, A.val.map (σC g) = A.val * (c g).map toPadicComplex := fun g => by
    rw [hcm, GaloisMatrixCocycle.coboundaryCocycle, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  have h2 : ∀ g h : W, c (g * h) = c g * c h := fun g h => inj' _ _ (by
    rw [matrix_mul_map_toPadicComplex, hcm, hcm, hcm, show ((g * h : W) : Γ p) = g * h from rfl, cc_mul hHB hτ hk hWH hfix hW g.2 h.2])
  have h3 : ∀ g h : W, (c h).map g.1 = c h := fun g h => by
    ext i j; simp only [Matrix.map_apply, c, Matrix.of_apply]; exact hc0 h i j g g.2
  have h5 : ∀ δ' > 0, ∃ η > 0, ∀ g : W, ‖(χ g : ℤ_[p]) - 1‖ ≤ η → EntBd ((c g).map toPadicComplex - 1) δ' := fun δ' hδ' => by
    obtain ⟨η, hη, hη'⟩ := exists_entryBound_of_cyclotomic_near_one hW (GaloisMatrixCocycle.coboundaryCocycle A) (cc_cont hHB hτ hWH) (fun g hg h1 => cc_ker hHB hk hWH hg h1) hδ'
    exact ⟨η, hη, fun g hg => by rw [hcm]; exact hη' g g.2 hg⟩
  have h6 : ∀ η > 0, ∃ σ : W, Deg σ.1 0 0 ∧ χ σ ≠ 1 ∧ ‖(χ σ : ℤ_[p]) - 1‖ ≤ η := fun η hη => by
    obtain ⟨σ, hσ, h1, h2, h3⟩ := inert hW hη
    exact ⟨⟨σ, hσ⟩, h1, h2, h3⟩
  obtain ⟨r, hr, hc⟩ := mat_sen hW hχc (Units.inv_mul A) c h0 h1 h2 h3 h5 h6
  refine ⟨CharacterBallSubgroup χ r hr.le, A, open_Hs χ hW hχc hr, fun g ⟨⟨hgW, hgr⟩, _⟩ => ?_⟩
  have e1 := hc ⟨g, hgW⟩ hgr
  have e2 : A.val.map (σC g) = A.val := by
    have := h1 ⟨g, hgW⟩
    rw [e1, im1, Matrix.mul_one] at this
    exact this
  have := hHB g hgW
  rw [e2] at this
  exact this

end
end EichlerShimuraIwahori.CocycleContinuityKernel

namespace EichlerShimuraIwahori

theorem cyclotomicHodgeTateSplitting_holds (p : ℕ) [Fact p.Prime] : RegularElementStatements.CyclotomicHodgeTateSplitting p := fun n H τ δ a hτ hb hk =>
  CocycleContinuityKernel.core n H τ δ a hτ hb hk

end EichlerShimuraIwahori

end
