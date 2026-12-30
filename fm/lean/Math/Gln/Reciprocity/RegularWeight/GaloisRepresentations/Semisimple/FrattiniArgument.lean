import Mathlib
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.ThorneLifting
section
open scoped NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity.FrattiniUltrametricMatrixNorm
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {ι : Type*} [Fintype ι] [DecidableEq ι]

def mx (A : Matrix ι ι K) : ℝ≥0 := Finset.univ.sup fun q : ι × ι => ‖A q.1 q.2‖₊

theorem supNorm_le_iff₂ {A : Matrix ι ι K} {r : ℝ≥0} : mx A ≤ r ↔ ∀ i j, ‖A i j‖₊ ≤ r := by
  unfold mx; rw [Finset.sup_le_iff]
  exact ⟨fun h i j => h (i, j) (Finset.mem_univ _), fun h q _ => h q.1 q.2⟩

theorem entry_nnnorm_le_supNorm (A : Matrix ι ι K) (i j : ι) : ‖A i j‖₊ ≤ mx A := supNorm_le_iff₂.1 le_rfl i j

theorem supNorm_add_le_max (A B : Matrix ι ι K) : mx (A + B) ≤ max (mx A) (mx B) :=
  supNorm_le_iff₂.2 fun i j => (IsUltrametricDist.nnnorm_add_le_max _ _).trans
    (max_le_max (entry_nnnorm_le_supNorm A i j) (entry_nnnorm_le_supNorm B i j))

theorem supNorm_neg (A : Matrix ι ι K) : mx (-A) = mx A := by
  unfold mx; simp

theorem entrywiseSupNorm_sub_comm (A B : Matrix ι ι K) : mx (A - B) = mx (B - A) := by
  rw [← neg_sub, supNorm_neg]

theorem supNorm_sub_le_max (A B : Matrix ι ι K) : mx (A - B) ≤ max (mx A) (mx B) := by
  rw [sub_eq_add_neg]; exact (supNorm_add_le_max _ _).trans (by rw [supNorm_neg])

theorem supNorm_mul_le (A B : Matrix ι ι K) : mx (A * B) ≤ mx A * mx B :=
  supNorm_le_iff₂.2 fun i j => by
    rw [Matrix.mul_apply]
    refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun k _ => ?_
    rw [nnnorm_mul]; exact mul_le_mul' (entry_nnnorm_le_supNorm A i k) (entry_nnnorm_le_supNorm B k j)

theorem supNorm_one_le : mx (1 : Matrix ι ι K) ≤ 1 :=
  supNorm_le_iff₂.2 fun i j => by
    rw [Matrix.one_apply]; split_ifs <;> simp

theorem supNorm_smul (c : K) (A : Matrix ι ι K) : mx (c • A) = ‖c‖₊ * mx A := by
  unfold mx; rw [NNReal.mul_finset_sup]; simp [nnnorm_mul]

theorem supNorm_natCast_smul_le (m : ℕ) (A : Matrix ι ι K) : mx ((m : K) • A) ≤ mx A := by
  rw [supNorm_smul]
  have : ‖(m : K)‖₊ ≤ 1 := by
    have := IsUltrametricDist.norm_natCast_le_one K m
    exact_mod_cast this
  simpa using mul_le_mul_of_nonneg_right this (zero_le : (0:ℝ≥0) ≤ mx A)

theorem entrywiseSupNorm_eq_zero_iff (A : Matrix ι ι K) : mx A = 0 ↔ A = 0 := by
  constructor
  · intro h; ext i j
    have := entry_nnnorm_le_supNorm A i j; rw [h] at this
    simpa using le_antisymm this bot_le
  · rintro rfl; unfold mx; simp

theorem entrywiseSupNorm_le_iff_of_sub_le {A B : Matrix ι ι K} {s : ℝ≥0} (h : mx (A - B) ≤ s) : mx A ≤ s ↔ mx B ≤ s := by
  constructor
  · intro hA; have := supNorm_sub_le_max A (A - B); rw [sub_sub_cancel] at this
    exact this.trans (max_le hA h)
  · intro hB; have := supNorm_add_le_max B (A - B); rw [add_sub_cancel] at this
    exact this.trans (max_le hB h)

end RegularReciprocity.FrattiniUltrametricMatrixNorm
end
end
section
open scoped NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity.FrattiniUltrametricMatrixNorm
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem supNorm_zero₂ : mx (0 : Matrix ι ι K) = 0 := (entrywiseSupNorm_eq_zero_iff 0).2 rfl

theorem entrywiseSupNorm_le_one_of_sub_one_le {Y : Matrix ι ι K} {s : ℝ≥0} (h : mx (Y - 1) ≤ s) (hs : s ≤ 1) : mx Y ≤ 1 := by
  have := supNorm_add_le_max (Y - 1) 1; rw [sub_add_cancel] at this
  exact this.trans (max_le (h.trans hs) supNorm_one_le)

theorem supNorm_mul_le_mul {A B : Matrix ι ι K} {a b : ℝ≥0} (hA : mx A ≤ a) (hB : mx B ≤ b) : mx (A * B) ≤ a * b :=
  (supNorm_mul_le A B).trans (mul_le_mul' hA hB)

theorem entrywiseSupNorm_mul_le_right {A B : Matrix ι ι K} {b : ℝ≥0} (hA : mx A ≤ 1) (hB : mx B ≤ b) : mx (A * B) ≤ b := by
  simpa using supNorm_mul_le_mul hA hB

theorem entrywiseSupNorm_mul_le_left {A B : Matrix ι ι K} {a : ℝ≥0} (hA : mx A ≤ a) (hB : mx B ≤ 1) : mx (A * B) ≤ a := by
  simpa using supNorm_mul_le_mul hA hB

theorem entrywiseSupNorm_pow_sub_one_le {Y : Matrix ι ι K} {s : ℝ≥0} (h : mx (Y - 1) ≤ s) (hs : s ≤ 1) (m : ℕ) :
    mx (Y ^ m - 1) ≤ s := by
  induction m with
  | zero => simp [supNorm_zero₂]
  | succ m ih =>
    have e : Y ^ (m + 1) - 1 = (Y ^ m - 1) * Y + (Y - 1) := by noncomm_ring
    rw [e]; exact (supNorm_add_le_max _ _).trans (max_le (entrywiseSupNorm_mul_le_left ih (entrywiseSupNorm_le_one_of_sub_one_le h hs)) h)

theorem entrywiseSupNorm_nsmul_le (m : ℕ) (A : Matrix ι ι K) : mx (m • A) ≤ mx A := by
  rw [← Nat.cast_smul_eq_nsmul K]; exact supNorm_natCast_smul_le m A

theorem pow_exp {Y c : Matrix ι ι K} {s : ℝ≥0} (hY : mx (Y - 1) ≤ s) (hc : mx c ≤ s) (hs : s ≤ 1) (m : ℕ) :
    mx ((Y * (1 + c)) ^ m - Y ^ m - m • c) ≤ s * s := by
  set P := Y * (1 + c)
  have hY1 := entrywiseSupNorm_le_one_of_sub_one_le hY hs
  have hP1 : mx (P - 1) ≤ s := by
    have e : P - 1 = (Y - 1) + Y * c := by simp only [P]; noncomm_ring
    rw [e]; exact (supNorm_add_le_max _ _).trans (max_le hY (entrywiseSupNorm_mul_le_right hY1 hc))
  have hP := entrywiseSupNorm_le_one_of_sub_one_le hP1 hs
  induction m with
  | zero => simp [supNorm_zero₂]
  | succ m ih =>
    have e : P ^ (m + 1) - Y ^ (m + 1) - (m + 1) • c =
        (P ^ m - Y ^ m - m • c) * P + (m • c) * (P - 1) + (Y ^ (m + 1) - 1) * c := by
      have : P = Y * (1 + c) := rfl
      rw [pow_succ, pow_succ, this, succ_nsmul]; noncomm_ring
    rw [e]
    refine (supNorm_add_le_max _ _).trans (max_le ((supNorm_add_le_max _ _).trans (max_le (entrywiseSupNorm_mul_le_left ih hP) ?_)) ?_)
    · exact (supNorm_mul_le_mul ((entrywiseSupNorm_nsmul_le m c).trans hc) hP1)
    · rw [mul_comm]; exact supNorm_mul_le_mul (entrywiseSupNorm_pow_sub_one_le hY hs (m + 1)) hc

end RegularReciprocity.FrattiniUltrametricMatrixNorm
end
end
section
open scoped NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity.FrattiniUltrametricMatrixNorm
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G : Type*} [Group G]

structure HomOn (H : Subgroup G) (f : G → Matrix ι ι K) : Prop where
  mul : ∀ a ∈ H, ∀ b ∈ H, f (a * b) = f a * f b
  one : f 1 = 1

def IsCongruentOneAtLevel (H : Subgroup G) (f : G → Matrix ι ι K) (t : ℝ≥0) (j : ℕ) (g : G) : Prop := g ∈ H ∧ mx (f g - 1) ≤ t ^ j

variable {H : Subgroup G} {f : G → Matrix ι ι K} {t : ℝ≥0}

theorem HomOn.inv_mul (hf : HomOn H f) {g : G} (hg : g ∈ H) : f g⁻¹ * f g = 1 := by
  rw [← hf.mul _ (H.inv_mem hg) _ hg, inv_mul_cancel, hf.one]

theorem HomOn.mul_inv (hf : HomOn H f) {g : G} (hg : g ∈ H) : f g * f g⁻¹ = 1 := by
  rw [← hf.mul _ hg _ (H.inv_mem hg), mul_inv_cancel, hf.one]

theorem HomOn.pow (hf : HomOn H f) {g : G} (hg : g ∈ H) (m : ℕ) : f (g ^ m) = f g ^ m := by
  induction m with
  | zero => simp [hf.one]
  | succ m ih => rw [pow_succ, hf.mul _ (H.pow_mem hg m) _ hg, ih, pow_succ]

theorem pow_lt_one_of_one_le_exp (ht1 : t < 1) {j : ℕ} (hj : 1 ≤ j) : t ^ j < 1 :=
  pow_lt_one₀ bot_le ht1 (by omega)

theorem IsCongruentOneAtLevel.le_one {j : ℕ} {g : G} (h : IsCongruentOneAtLevel H f t j g) (ht1 : t < 1) : mx (f g) ≤ 1 :=
  entrywiseSupNorm_le_one_of_sub_one_le h.2 (pow_le_one₀ bot_le ht1.le)

theorem IsCongruentOneAtLevel.mono {j k : ℕ} {g : G} (h : IsCongruentOneAtLevel H f t j g) (ht1 : t < 1) (hk : k ≤ j) : IsCongruentOneAtLevel H f t k g :=
  ⟨h.1, h.2.trans (pow_le_pow_of_le_one bot_le ht1.le hk)⟩

theorem IsCongruentOneAtLevel.inv (hf : HomOn H f) (ht1 : t < 1) {j : ℕ} (hj : 1 ≤ j) {g : G} (h : IsCongruentOneAtLevel H f t j g) :
    IsCongruentOneAtLevel H f t j g⁻¹ := by
  refine ⟨H.inv_mem h.1, ?_⟩
  set B := f g⁻¹
  have e : B - 1 = -(B * (f g - 1)) := by
    have := hf.inv_mul h.1; simp only [B] at *; rw [mul_sub, this]; noncomm_ring
  have hB : mx B ≤ 1 := by
    by_contra hc; push Not at hc
    have h2 : mx B ≤ max (mx (B - 1)) 1 := by
      have := supNorm_add_le_max (B - 1) 1; rw [sub_add_cancel] at this
      exact this.trans (max_le_max le_rfl supNorm_one_le)
    have h3 : mx (B - 1) ≤ mx B * t ^ j := by
      rw [e, supNorm_neg]; exact supNorm_mul_le_mul le_rfl h.2
    have h4 : mx B * t ^ j < mx B := by
      have := pow_lt_one_of_one_le_exp ht1 hj
      calc mx B * t ^ j < mx B * 1 := mul_lt_mul_of_pos_left this (lt_trans zero_lt_one hc)
        _ = mx B := mul_one _
    rcases le_max_iff.1 h2 with h5 | h5
    · exact absurd (h5.trans h3) (not_le.2 h4)
    · exact absurd h5 (not_le.2 hc)
  rw [e, supNorm_neg]; exact entrywiseSupNorm_mul_le_right hB h.2

theorem IsCongruentOneAtLevel.mul (hf : HomOn H f) (ht1 : t < 1) {j : ℕ} {a b : G} (ha : IsCongruentOneAtLevel H f t j a) (hb : IsCongruentOneAtLevel H f t j b) :
    IsCongruentOneAtLevel H f t j (a * b) := by
  refine ⟨H.mul_mem ha.1 hb.1, ?_⟩
  rw [hf.mul _ ha.1 _ hb.1]
  have e : f a * f b - 1 = (f a - 1) * f b + (f b - 1) := by noncomm_ring
  rw [e]; exact (supNorm_add_le_max _ _).trans (max_le (entrywiseSupNorm_mul_le_left ha.2 (hb.le_one ht1)) hb.2)

theorem IsCongruentOneAtLevel.dist (hf : HomOn H f) (ht1 : t < 1) {x y : G} (hx : IsCongruentOneAtLevel H f t 1 x) (hy : y ∈ H) :
    mx (f (x⁻¹ * y) - 1) = mx (f y - f x) := by
  have hx' := hx.inv hf ht1 le_rfl
  have e1 : f (x⁻¹ * y) - 1 = f x⁻¹ * (f y - f x) := by
    rw [hf.mul _ hx'.1 _ hy, mul_sub, hf.inv_mul hx.1]
  have e2 : f y - f x = f x * (f (x⁻¹ * y) - 1) := by
    rw [e1, ← mul_assoc, hf.mul_inv hx.1, one_mul]
  refine le_antisymm ?_ ?_
  · rw [e1]; exact entrywiseSupNorm_mul_le_right (hx'.le_one ht1) le_rfl
  · rw [e2]; exact entrywiseSupNorm_mul_le_right (hx.le_one ht1) le_rfl

end RegularReciprocity.FrattiniUltrametricMatrixNorm
end
end
section
open scoped NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity.FrattiniUltrametricMatrixNorm
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G : Type*} [Group G] {H : Subgroup G} {f : G → Matrix ι ι K} {t : ℝ≥0} {p : ℕ}

theorem supNorm_pow_sub_pow_expansion (hf : HomOn H f) (ht1 : t < 1) {j : ℕ} (hj : 1 ≤ j) {x y : G} (hx : IsCongruentOneAtLevel H f t j x)
    (hy : IsCongruentOneAtLevel H f t j y) : mx ((f y) ^ p - (f x) ^ p - (p : K) • (f x⁻¹ * (f y - f x))) ≤ t ^ j * t ^ j ∧
      mx (f x⁻¹ * (f y - f x)) = mx (f y - f x) := by
  have hx' := hx.inv hf ht1 hj
  set c := f x⁻¹ * (f y - f x)
  have e : f x * (1 + c) = f y := by
    simp only [c]; rw [mul_add, mul_one, ← mul_assoc, hf.mul_inv hx.1, one_mul, add_sub_cancel]
  have hmc : mx c = mx (f y - f x) := by
    refine le_antisymm (entrywiseSupNorm_mul_le_right (hx'.le_one ht1) le_rfl) ?_
    have : f y - f x = f x * c := by rw [← e]; noncomm_ring
    rw [this]; exact entrywiseSupNorm_mul_le_right (hx.le_one ht1) le_rfl
  have hd : mx (f y - f x) ≤ t ^ j := by
    have : f y - f x = (f y - 1) - (f x - 1) := by abel
    rw [this]; exact (supNorm_sub_le_max _ _).trans (max_le hy.2 hx.2)
  refine ⟨?_, hmc⟩
  have := pow_exp hx.2 (hmc.le.trans hd) (pow_le_one₀ bot_le ht1.le) p
  rwa [e, ← Nat.cast_smul_eq_nsmul K] at this

theorem supNorm_pow_sub_pow_le_iff (hf : HomOn H f) (ht : ‖(p : K)‖₊ = t) (ht0 : 0 < t) (ht1 : t < 1) {j : ℕ} (hj : 2 ≤ j)
    {x y : G} (hx : IsCongruentOneAtLevel H f t j x) (hy : IsCongruentOneAtLevel H f t j y) :
    mx ((f y) ^ p - (f x) ^ p) ≤ t ^ (j + 2) ↔ mx (f y - f x) ≤ t ^ (j + 1) := by
  obtain ⟨h1, h2⟩ := supNorm_pow_sub_pow_expansion (p := p) hf ht1 (by omega) hx hy
  have hs : t ^ j * t ^ j ≤ t ^ (j + 2) := by
    rw [← pow_add]; exact pow_le_pow_of_le_one bot_le ht1.le (by omega)
  rw [entrywiseSupNorm_le_iff_of_sub_le (h1.trans hs), supNorm_smul, ht, h2, pow_succ' t (j + 1)]
  exact mul_le_mul_iff_of_pos_left ht0

theorem lv_succ_pow_prime (hf : HomOn H f) (ht : ‖(p : K)‖₊ = t) (ht1 : t < 1) {j : ℕ} (hj : 1 ≤ j) {y : G}
    (hy : IsCongruentOneAtLevel H f t j y) : IsCongruentOneAtLevel H f t (j + 1) (y ^ p) := by
  have h1 : IsCongruentOneAtLevel H f t j (1 : G) := ⟨H.one_mem, by rw [hf.one, sub_self, supNorm_zero₂]; exact bot_le⟩
  obtain ⟨e1, e2⟩ := supNorm_pow_sub_pow_expansion (p := p) hf ht1 hj h1 hy
  refine ⟨H.pow_mem hy.1 p, ?_⟩
  rw [hf.pow hy.1, show (1 : Matrix ι ι K) = f 1 ^ p by rw [hf.one, one_pow]]
  have hs : t ^ j * t ^ j ≤ t ^ (j + 1) := by
    rw [← pow_add]; exact pow_le_pow_of_le_one bot_le ht1.le (by omega)
  rw [entrywiseSupNorm_le_iff_of_sub_le (e1.trans hs), supNorm_smul, ht, e2, pow_succ' t j, hf.one]
  exact mul_le_mul_of_nonneg_left hy.2 bot_le

end RegularReciprocity.FrattiniUltrametricMatrixNorm
end
end
section
open scoped NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity.FrattiniUltrametricMatrixNorm
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G : Type*} [Group G]

def sd (H : Subgroup G) (f : G → Matrix ι ι K) (t : ℝ≥0) (j : ℕ) : Setoid {g : G // IsCongruentOneAtLevel H f t j g} where
  r a b := mx (f b.1 - f a.1) ≤ t ^ (j + 1)
  iseqv := ⟨fun a => by simp [supNorm_zero₂], fun h => by rwa [entrywiseSupNorm_sub_comm], fun {a b c} h1 h2 => by
    have : f c.1 - f a.1 = (f c.1 - f b.1) + (f b.1 - f a.1) := by abel
    rw [this]; exact (supNorm_add_le_max _ _).trans (max_le h2 h1)⟩

variable {H : Subgroup G} {f : G → Matrix ι ι K} {t : ℝ≥0} {p : ℕ}

def pm (hf : HomOn H f) (ht : ‖(p : K)‖₊ = t) (ht0 : 0 < t) (ht1 : t < 1) (j : ℕ) (hj : 2 ≤ j) :
    Quotient (sd H f t j) → Quotient (sd H f t (j + 1)) :=
  Quotient.map (fun a => ⟨a.1 ^ p, lv_succ_pow_prime hf ht ht1 (by omega) a.2⟩) (fun a b h => by
    show mx (f (b.1 ^ p) - f (a.1 ^ p)) ≤ t ^ (j + 1 + 1)
    rw [hf.pow a.2.1, hf.pow b.2.1]; exact (supNorm_pow_sub_pow_le_iff hf ht ht0 ht1 hj a.2 b.2).2 h)

theorem pm_injective (hf : HomOn H f) (ht : ‖(p : K)‖₊ = t) (ht0 : 0 < t) (ht1 : t < 1) (j : ℕ) (hj : 2 ≤ j) :
    Function.Injective (pm hf ht ht0 ht1 j hj) := by
  intro q1 q2 h
  induction q1 using Quotient.ind
  induction q2 using Quotient.ind
  rename_i a b
  apply Quotient.sound
  have := Quotient.exact h
  change mx (f (b.1 ^ p) - f (a.1 ^ p)) ≤ t ^ (j + 1 + 1) at this
  rw [hf.pow a.2.1, hf.pow b.2.1] at this
  exact (supNorm_pow_sub_pow_le_iff hf ht ht0 ht1 hj a.2 b.2).1 this

def CongruenceClassesBounded (H : Subgroup G) (f : G → Matrix ι ι K) (t : ℝ≥0) (p : ℕ) (C : Finset (Matrix ι ι K)) : Prop :=
  ∀ g ∈ H, ∀ j : ℕ, mx (f g - 1) ≤ t ^ j → ∃ c ∈ C, mx (f g - 1 - (p : K) ^ j • c) < t ^ (j + 1)

theorem code_inj {C : Finset (Matrix ι ι K)} (hC : CongruenceClassesBounded H f t p C) (j : ℕ) :
    ∃ F : Quotient (sd H f t j) → C, Function.Injective F := by
  refine ⟨fun q => ⟨Classical.choose (hC _ q.out.2.1 j q.out.2.2),
    (Classical.choose_spec (hC _ q.out.2.1 j q.out.2.2)).1⟩, fun q1 q2 h => ?_⟩
  have h1 := (Classical.choose_spec (hC _ q1.out.2.1 j q1.out.2.2)).2
  have h2 := (Classical.choose_spec (hC _ q2.out.2.1 j q2.out.2.2)).2
  simp only [Subtype.mk.injEq] at h
  rw [h] at h1
  rw [← Quotient.out_eq q1, ← Quotient.out_eq q2]
  apply Quotient.sound
  show mx (f q2.out.1 - f q1.out.1) ≤ t ^ (j + 1)
  have e : f q2.out.1 - f q1.out.1 = (f q2.out.1 - 1 - (p : K) ^ j • Classical.choose (hC _ q2.out.2.1 j q2.out.2.2))
      - (f q1.out.1 - 1 - (p : K) ^ j • Classical.choose (hC _ q2.out.2.1 j q2.out.2.2)) := by abel
  rw [e]; exact ((supNorm_sub_le_max _ _).trans (max_le h2.le h1.le))

theorem surj_pow (hf : HomOn H f) (ht : ‖(p : K)‖₊ = t) (ht0 : 0 < t) (ht1 : t < 1)
    {C : Finset (Matrix ι ι K)} (hC : CongruenceClassesBounded H f t p C) :
    ∃ k, 2 ≤ k ∧ ∀ j, k ≤ j → ∀ x, IsCongruentOneAtLevel H f t (j + 1) x → ∃ y, IsCongruentOneAtLevel H f t j y ∧ mx (f x - f (y ^ p)) ≤ t ^ (j + 2) := by
  have fin : ∀ j, Finite (Quotient (sd H f t j)) := fun j => by
    obtain ⟨F, hF⟩ := code_inj hC j; exact Finite.of_injective F hF
  let s : ℕ → ℕ := fun j => Nat.card (Quotient (sd H f t (j + 2)))
  have mono : Monotone s := monotone_nat_of_le_succ fun j =>
    Nat.card_le_card_of_injective _ (pm_injective hf ht ht0 ht1 (j + 2) (by omega))
  have bdd : ∀ j, s j ≤ C.card := fun j => by
    obtain ⟨F, hF⟩ := code_inj hC (j + 2)
    have := Nat.card_le_card_of_injective F hF; simpa using this
  have hB : BddAbove (Set.range s) := ⟨C.card, by rintro _ ⟨j, rfl⟩; exact bdd j⟩
  obtain ⟨k0, hk0⟩ : sSup (Set.range s) ∈ Set.range s := Nat.sSup_mem ⟨s 0, 0, rfl⟩ hB
  refine ⟨k0 + 2, by omega, fun j hj x hx => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  have hle : Nat.card (Quotient (sd H f t (i + 2 + 1))) ≤ Nat.card (Quotient (sd H f t (i + 2))) := by
    have a1 : s (i + 1) ≤ sSup (Set.range s) := le_csSup hB ⟨_, rfl⟩
    have a2 : s k0 ≤ s i := mono (by omega)
    have : s (i + 1) ≤ s i := by rw [← hk0] at a1; exact a1.trans a2
    simpa [s] using this
  have bij := (pm_injective hf ht ht0 ht1 (i + 2) (by omega)).bijective_of_nat_card_le hle
  obtain ⟨q, hq⟩ := bij.2 (Quotient.mk _ ⟨x, hx⟩)
  induction q using Quotient.ind
  rename_i y
  refine ⟨y.1, y.2, ?_⟩
  have := Quotient.exact hq
  change mx (f x - f (y.1 ^ p)) ≤ t ^ (i + 2 + 1 + 1) at this
  simpa using this

end RegularReciprocity.FrattiniUltrametricMatrixNorm
end
end
section
open scoped NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity.FrattiniUltrametricMatrixNorm
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G : Type*} [Group G] {H : Subgroup G} {f : G → Matrix ι ι K} {t : ℝ≥0} {p : ℕ}

theorem approx (hf : HomOn H f) (ht : ‖(p : K)‖₊ = t) (ht0 : 0 < t) (ht1 : t < 1)
    {C : Finset (Matrix ι ι K)} (hC : CongruenceClassesBounded H f t p C) : ∃ k, 1 ≤ k ∧ ∀ D : Subgroup G, D ≤ H →
      (∀ g ∈ H, ∃ d ∈ D, IsCongruentOneAtLevel H f t k (d⁻¹ * g)) → ∀ g ∈ H, ∀ m, ∃ e ∈ D, IsCongruentOneAtLevel H f t (k + m) (e⁻¹ * g) := by
  obtain ⟨k, hk, hs⟩ := surj_pow hf ht ht0 ht1 hC
  refine ⟨k + 1, by omega, fun D hDH hD => ?_⟩
  have P : ∀ j, k ≤ j → ∀ x, IsCongruentOneAtLevel H f t j x → ∃ d ∈ D, IsCongruentOneAtLevel H f t j d ∧ IsCongruentOneAtLevel H f t (j + 1) (d⁻¹ * x) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro x hx
      obtain ⟨d, hd, h⟩ := hD x hx.1
      refine ⟨d, hd, ?_, h⟩
      have h' := ((h.mono ht1 (Nat.le_succ k)).inv hf ht1 (by omega))
      have := hx.mul hf ht1 h'
      simpa using this
    | succ j hj ih =>
      intro x hx
      obtain ⟨y, hy, hxy⟩ := hs j hj x hx
      obtain ⟨d, hd, hdj, hdy⟩ := ih y hy
      have hdp := lv_succ_pow_prime hf ht ht1 (by omega) hdj
      refine ⟨d ^ p, D.pow_mem hd p, hdp, hx.1 |> fun hxH => ⟨H.mul_mem (H.inv_mem hdp.1) hxH, ?_⟩⟩
      rw [IsCongruentOneAtLevel.dist hf ht1 (hdp.mono ht1 (by omega)) hxH]
      have e : f x - f (d ^ p) = (f x - f (y ^ p)) + (f y ^ p - f d ^ p) := by
        rw [hf.pow hy.1, hf.pow hdj.1]; abel
      rw [e]; refine (supNorm_add_le_max _ _).trans (max_le hxy ?_)
      refine (supNorm_pow_sub_pow_le_iff hf ht ht0 ht1 (by omega) hdj hy).2 ?_
      rw [← IsCongruentOneAtLevel.dist hf ht1 (hdj.mono ht1 (by omega)) hy.1]; exact hdy.2
  intro g hg m
  induction m with
  | zero =>
    obtain ⟨d, hd, h⟩ := hD g hg; exact ⟨d, hd, h⟩
  | succ m ih =>
    obtain ⟨e, he, h⟩ := ih
    obtain ⟨d, hd, -, h2⟩ := P (k + 1 + m) (by omega) _ h
    refine ⟨e * d, D.mul_mem he hd, ?_⟩
    rw [mul_inv_rev, mul_assoc]; simpa [Nat.add_assoc] using h2

theorem isClosed_supNorm_sub_one_le (r : ℝ≥0) : IsClosed {A : Matrix ι ι K | mx (A - 1) ≤ r} := by
  have : {A : Matrix ι ι K | mx (A - 1) ≤ r} = ⋂ i, ⋂ j, {A | ‖(A - 1) i j‖₊ ≤ r} := by
    ext A; simp [supNorm_le_iff₂]
  rw [this]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le ?_ continuous_const
  exact continuous_nnnorm.comp ((continuous_apply j).comp ((continuous_apply i).comp
    (continuous_id.sub continuous_const)))

theorem limit [TopologicalSpace G] [IsTopologicalGroup G] (hf : HomOn H f) (ht1 : t < 1)
    (hcont : ContinuousOn f H) {D : Subgroup G} (hDH : D ≤ H) (hDc : IsCompact (D : Set G))
    (hDcl : IsClosed (D : Set G)) {g : G} (hg : g ∈ H) {k : ℕ}
    (happ : ∀ m, ∃ e ∈ D, IsCongruentOneAtLevel H f t (k + m) (e⁻¹ * g)) : ∃ e ∈ D, f e = f g := by
  let T : ℕ → Set G := fun m => (D : Set G) ∩ (fun e => f (e⁻¹ * g)) ⁻¹' {A | mx (A - 1) ≤ t ^ (k + m)}
  have hc : ContinuousOn (fun e => f (e⁻¹ * g)) (D : Set G) :=
    hcont.comp (continuous_inv.mul continuous_const).continuousOn
      (fun e he => H.mul_mem (H.inv_mem (hDH he)) hg)
  have hcl : ∀ m, IsClosed (T m) := fun m => hc.preimage_isClosed_of_isClosed hDcl (isClosed_supNorm_sub_one_le _)
  have hdec : ∀ m, T (m + 1) ⊆ T m := fun m e he =>
    ⟨he.1, le_trans he.2 (pow_le_pow_of_le_one bot_le ht1.le (by omega))⟩
  have hne : ∀ m, (T m).Nonempty := fun m => by
    obtain ⟨e, he, h⟩ := happ m; exact ⟨e, he, h.2⟩
  obtain ⟨e, he⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T hdec hne
    (hDc.of_isClosed_subset (hcl 0) Set.inter_subset_left) hcl
  have he' : ∀ m, e ∈ T m := Set.mem_iInter.1 he
  have h0 : mx (f (e⁻¹ * g) - 1) = 0 := by
    by_contra hne0
    have hpos : 0 < mx (f (e⁻¹ * g) - 1) := pos_iff_ne_zero.2 hne0
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos ht1
    have := (he' n).2
    have h2 : t ^ (k + n) ≤ t ^ n := pow_le_pow_of_le_one bot_le ht1.le (by omega)
    exact absurd (lt_of_le_of_lt (this.trans h2) hn) (lt_irrefl _)
  rw [entrywiseSupNorm_eq_zero_iff, sub_eq_zero] at h0
  refine ⟨e, (he' 0).1, ?_⟩
  have := hf.mul e (hDH (he' 0).1) (e⁻¹ * g) (H.mul_mem (H.inv_mem (hDH (he' 0).1)) hg)
  rw [mul_inv_cancel_left, h0, mul_one] at this
  exact this.symm

end RegularReciprocity.FrattiniUltrametricMatrixNorm
end
end
section
open scoped NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity.FrattiniUltrametricMatrixNorm
open DworkFamily.St
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]

theorem tp (p : ℕ) [Fact p.Prime] : ‖(p : Ql p)‖₊ = 1 / (p : ℝ≥0) := by
  have := PadicAlgCl.valuation_p p
  rw [PadicAlgCl.valuation_def] at this; exact this

theorem nnnorm_prime_pos (p : ℕ) [Fact p.Prime] : 0 < ‖(p : Ql p)‖₊ := by
  rw [tp]; have := (Fact.out : p.Prime).pos; positivity

theorem nnnorm_prime_lt_one (p : ℕ) [Fact p.Prime] : ‖(p : Ql p)‖₊ < 1 := by
  rw [tp, one_div]; apply inv_lt_one_of_one_lt₀; exact_mod_cast (Fact.out : p.Prime).one_lt

theorem cpt_ball (p : ℕ) [Fact p.Prime] (E : IntermediateField ℚ_[p] (Ql p)) (hE : FiniteDimensional ℚ_[p] E) :
    IsCompact {x : Ql p | x ∈ E ∧ ‖x‖₊ ≤ 1} := by
  let V : Submodule ℚ_[p] (Ql p) := E.toSubalgebra.toSubmodule
  have : FiniteDimensional ℚ_[p] V := hE
  have : ProperSpace V := FiniteDimensional.proper ℚ_[p] V
  have h := (isCompact_closedBall (0 : V) 1).image (continuous_subtype_val)
  convert h using 1
  ext x; constructor
  · rintro ⟨hx, h1⟩; exact ⟨⟨x, hx⟩, by simpa [Metric.mem_closedBall] using (show ‖x‖ ≤ 1 by exact_mod_cast h1), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.2, ?_⟩
    have : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hy
    exact_mod_cast this

theorem exists_congruenceClassesBounded (p : ℕ) [Fact p.Prime] (E : IntermediateField ℚ_[p] (Ql p)) (hE : FiniteDimensional ℚ_[p] E)
    (H : Subgroup G) (f : G → Matrix ι ι (Ql p)) (hf : ∀ g ∈ H, ∀ a b, f g a b ∈ E) :
    ∃ C, CongruenceClassesBounded H f ‖(p : Ql p)‖₊ p C := by
  set t := ‖(p : Ql p)‖₊ with ht
  have t0 := nnnorm_prime_pos p
  let S := {x : Ql p | x ∈ E ∧ ‖x‖₊ ≤ 1}
  let M : Set (Matrix ι ι (Ql p)) := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => S
  have hM : IsCompact M := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => cpt_ball p E hE
  let U : Matrix ι ι (Ql p) → Set (Matrix ι ι (Ql p)) := fun c => {A | ∀ i j, ‖A i j - c i j‖₊ < t}
  have hU : ∀ c ∈ M, U c ∈ nhds c := fun c _ => by
    refine IsOpen.mem_nhds ?_ (fun i j => by rw [sub_self, nnnorm_zero]; exact t0)
    have : U c = ⋂ i, ⋂ j, {A : Matrix ι ι (Ql p) | ‖A i j - c i j‖₊ < t} := by ext A; simp [U]
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_lt ?_ continuous_const
    exact continuous_nnnorm.comp ((show Continuous fun A : Matrix ι ι (Ql p) => A i j from
      (continuous_apply j).comp (continuous_apply i)).sub continuous_const)
  obtain ⟨C, -, hC⟩ := hM.elim_nhds_subcover U hU
  refine ⟨C, fun g hg j hj => ?_⟩
  have hp0 : (p : Ql p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let A := ((p : Ql p) ^ j)⁻¹ • (f g - 1)
  have hA : A ∈ M := fun a _ b _ => by
    refine ⟨?_, ?_⟩
    · simp only [A, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      refine E.mul_mem (E.inv_mem (pow_mem (E.natCast_mem p) j)) (E.sub_mem (hf g hg a b) ?_)
      rw [Matrix.one_apply]; split_ifs; exacts [E.one_mem, E.zero_mem]
    · simp only [A, Matrix.smul_apply, smul_eq_mul, nnnorm_mul, nnnorm_inv, nnnorm_pow]
      have h1 := (entry_nnnorm_le_supNorm (f g - 1) a b).trans hj
      rw [← ht]
      calc (t ^ j)⁻¹ * ‖(f g - 1) a b‖₊ ≤ (t ^ j)⁻¹ * t ^ j := mul_le_mul_of_nonneg_left h1 bot_le
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero _ t0.ne')
  obtain ⟨c, hcC, hc⟩ := Set.mem_iUnion₂.1 (hC hA)
  refine ⟨c, hcC, ?_⟩
  have e : f g - 1 - (p : Ql p) ^ j • c = (p : Ql p) ^ j • (A - c) := by
    simp only [A, smul_sub, smul_smul, mul_inv_cancel₀ (pow_ne_zero j hp0), one_smul]
  rw [e, supNorm_smul, nnnorm_pow, ← ht, pow_succ]
  refine mul_lt_mul_of_pos_left ?_ (pow_pos t0 j)
  unfold mx
  rw [Finset.sup_lt_iff (show (⊥ : ℝ≥0) < t from t0)]
  intro q _; simpa using hc q.1 q.2

end RegularReciprocity.FrattiniUltrametricMatrixNorm
end
end
section
open scoped NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity.FrattiniUltrametricMatrixNorm
open DworkFamily.St

def RepDefinedOverFiniteExtension : Prop := ∀ (p n : ℕ) [Fact p.Prime] (k : Fld) (ρ : Rep p n), IsFiniteOverRat k → IsRep k ρ →
  ∃ E : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E ∧ ∀ g ∈ Gal k, ∀ a b, (ρ g).val a b ∈ E

variable {p n : ℕ} [Fact p.Prime]

def bm (ρ : Rep p n) (g : AbsGaloisRat) : Matrix (Option (Fin n)) (Option (Fin n)) (Ql p) :=
  Matrix.of fun a b => match a, b with
    | none, none => eps p g
    | some i, some j => (ρ g).val i j
    | _, _ => 0

theorem homOn_gal_bm (ha : FAb) {F : Fld} {ρ : Rep p n} (hρ : IsRep F ρ) : HomOn (Gal F) (bm ρ) := by
  have he := fun a b => ((ha.2 p).2.2.2.1 a b).1
  have h1 : ρ 1 = 1 := by
    have := hρ.1 1 (Gal F).one_mem 1 (Gal F).one_mem
    rw [mul_one] at this; exact (mul_eq_left.1 this.symm)
  have e1 : eps p 1 = 1 := by
    have := he 1 1; rw [mul_one] at this
    exact (mul_eq_left₀ ((ha.2 p).2.2.2.1 1 1).2).1 this.symm
  refine ⟨fun a ha' b hb => ?_, ?_⟩
  · ext x y
    cases x <;> cases y <;> simp [bm, Matrix.mul_apply, Fintype.sum_option, he, hρ.1 a ha' b hb, Units.val_mul]
  · ext x y
    cases x <;> cases y <;> simp [bm, h1, e1, Matrix.one_apply]

theorem bm_continuousOn (ha : FAb) {F : Fld} {ρ : Rep p n} (hρ : IsRep F ρ) : ContinuousOn (bm ρ) (Gal F) := by
  have hc := (ha.2 p).2.2.2.2.1
  refine continuousOn_pi.2 fun x => continuousOn_pi.2 fun y => ?_
  cases x <;> cases y
  · exact hc.continuousOn
  · exact continuousOn_const
  · exact continuousOn_const
  · rename_i i j
    exact (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hρ.2)

theorem bm_entry_mem {E : IntermediateField ℚ_[p] (Ql p)} {ρ : Rep p n} {g : AbsGaloisRat} (h : ∀ a b, (ρ g).val a b ∈ E) :
    ∀ a b, bm ρ g a b ∈ E := by
  intro a b
  cases a <;> cases b
  · exact E.algebraMap_mem _
  · exact E.zero_mem
  · exact E.zero_mem
  · exact h _ _

theorem eq_and_eps_eq_of_bm_eq {ρ : Rep p n} {g h : AbsGaloisRat} (e : bm ρ h = bm ρ g) : ρ h = ρ g ∧ eps p h = eps p g := by
  refine ⟨Units.ext (Matrix.ext fun i j => ?_), ?_⟩
  · have := congrFun (congrFun e (some i)) (some j); simpa [bm] using this
  · have := congrFun (congrFun e none) none; simpa [bm] using this

end RegularReciprocity.FrattiniUltrametricMatrixNorm
end
end
section
open scoped NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity.FrattiniUltrametricMatrixNorm
open DworkFamily.St

theorem isOpen_supNorm_sub_one_le {K : Type*} [NormedField K] [IsUltrametricDist K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℝ≥0} (hr : 0 < r) : IsOpen {A : Matrix ι ι K | mx (A - 1) ≤ r} := by
  have : {A : Matrix ι ι K | mx (A - 1) ≤ r} =
      ⋂ i, ⋂ j, (fun A : Matrix ι ι K => (A - 1) i j) ⁻¹' Metric.closedBall 0 r := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, mem_closedBall_zero_iff, supNorm_le_iff₂]
    exact forall₂_congr fun i j => by rw [← NNReal.coe_le_coe, coe_nnnorm]
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  refine (IsUltrametricDist.isOpen_closedBall (0 : K) (by exact_mod_cast hr.ne')).preimage ?_
  exact (show Continuous fun A : Matrix ι ι K => A i j from
    (continuous_apply j).comp (continuous_apply i)).comp (continuous_id.sub continuous_const)

theorem frattiniAvoidField_of_fGal_fAb (hg : GaloisCorrespondenceLaws) (ha : FAb) (hD : RepDefinedOverFiniteExtension) : FrattiniAvoidField := by
  intro p n _ F hF ρ hρ
  obtain ⟨E, hEf, hE⟩ := hD p n F ρ hF hρ
  have hf := homOn_gal_bm ha hρ
  have hc := bm_continuousOn ha hρ
  obtain ⟨C, hC⟩ := exists_congruenceClassesBounded p E hEf (Gal F) (bm ρ) fun g hg' => bm_entry_mem (hE g hg')
  obtain ⟨k, hk1, hk⟩ := approx hf rfl (nnnorm_prime_pos p) (nnnorm_prime_lt_one p) hC
  set t := ‖(p : Ql p)‖₊
  let U : Subgroup AbsGaloisRat :=
    { carrier := {g | IsCongruentOneAtLevel (Gal F) (bm ρ) t k g}
      mul_mem' := fun h1 h2 => h1.mul hf (nnnorm_prime_lt_one p) h2
      one_mem' := ⟨(Gal F).one_mem, by rw [hf.one, sub_self, supNorm_zero₂]; exact bot_le⟩
      inv_mem' := fun h => h.inv hf (nnnorm_prime_lt_one p) hk1 }
  have hUo : IsOpen (U : Set AbsGaloisRat) :=
    hc.isOpen_inter_preimage (hg.2.1 F hF).1 (isOpen_supNorm_sub_one_le (pow_pos (nnnorm_prime_pos p) k))
  obtain ⟨K0, hK0f, hK0⟩ := hg.2.2.1 U hUo
  have hFK0 : F ≤ K0 := (hg.1 F K0).1.1 (by rw [hK0]; exact fun x hx => hx.1)
  obtain ⟨M, hMf, hK0M, hMst⟩ := ((hg.1 F K0).2.2.2 hK0f hFK0).2.2.2
  refine ⟨M, hMf, hFK0.trans hK0M, hMst, fun L hLf hFL hLM g0 hg0 => ?_⟩
  have key := (hg.2.2.2 F M L hMf hLf (hFK0.trans hK0M) hFL hMst).1 hLM
  have hGL : Gal L ≤ Gal F := (hg.1 F L).1.2 hFL
  have hMU : Gal M ≤ U := hK0 ▸ (hg.1 K0 M).1.2 hK0M
  have hD' : ∀ x ∈ Gal F, ∃ d ∈ Gal L, IsCongruentOneAtLevel (Gal F) (bm ρ) t k (d⁻¹ * x) := fun x hx => by
    obtain ⟨h, hh, hm⟩ := key x hx; exact ⟨h, hh, hMU hm⟩
  have happ := hk (Gal L) hGL hD' g0 hg0
  have hcl : IsClosed (Gal L : Set AbsGaloisRat) := IntermediateField.fixingSubgroup_isClosed L
  obtain ⟨e, he, hfe⟩ := limit hf (nnnorm_prime_lt_one p) hc hGL hcl.isCompact hcl hg0 happ
  exact ⟨e, he, eq_and_eps_eq_of_bm_eq hfe⟩

end RegularReciprocity.FrattiniUltrametricMatrixNorm
end
end
section
noncomputable section
namespace RegularReciprocity
open DworkFamily.St

theorem FrattiniUltrametricMatrixNorm.repDefinedOverFiniteExtension_holds : FrattiniUltrametricMatrixNorm.RepDefinedOverFiniteExtension := fun _ _ _ _ _ _ hρ => AutomorphicRepresentationsGL.LB.def_fld hρ

theorem frattiniAvoidField_of (g : GaloisCorrespondenceLaws) (a : FAb) : FrattiniAvoidField := FrattiniUltrametricMatrixNorm.frattiniAvoidField_of_fGal_fAb g a FrattiniUltrametricMatrixNorm.repDefinedOverFiniteExtension_holds

end RegularReciprocity

end
end
