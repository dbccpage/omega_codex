import Gln.GaussianModel.SteinbergForms.Definite.Defs

noncomputable section
namespace SteinbergForms.Definite.Tests
open Filter Topology Matrix Finset
variable [Datum] {p : ℕ} [Fact p.Prime] {a b : Mat ℚ_[p]} {r s : ℤ} {g h : GL (Fin n) ℚ_[p]}

theorem exists_term (a b : Mat ℚ_[p]) (i j) : ∃ k, ‖(a * b) i j‖ ≤ ‖a i k‖ * ‖b k j‖ := by
  simpa [Matrix.mul_apply] using IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty univ_nonempty fun k => a i k * b k j

theorem iwahori_lead (h : IsIwahori a) {i j} (z : b i j ≠ 0) (le : ∀ k, ‖b k j‖ ≤ ‖b i j‖) (lt : ∀ k, i < k → ‖b k j‖ < ‖b i j‖) : ‖(a * b) i j‖ = ‖b i j‖ := by
  obtain ⟨k, l⟩ := exists_term (a - diagonal a.diag) b i j
  have : ‖(a - diagonal a.diag) i k‖ * ‖b k j‖ < ‖b i j‖ := by
    obtain o | rfl | o := lt_trichotomy i k
    · simpa [o.ne] using (mul_le_of_le_one_left (norm_nonneg _) (h.le i k)).trans_lt (lt k o)
    · simpa
    · grw [le k]; simpa [o.ne', z] using h.lt o
  rw [← one_mul ‖b i j‖, ← h.diag i, ← norm_mul] at this ⊢
  exact Padic.norm_eq_of_norm_sub_lt_right (by simpa [Matrix.sub_mul] using l.trans_lt (by simpa using this))

theorem iwahori_mul (h : IsIwahori a) (k : IsIwahori b) : IsIwahori (a * b) where
  le i j := (exists_term a b i j).elim fun _ l => l.trans (by grw [h.le, k.le, one_mul])
  lt {i j} o := (exists_term a b i j).elim fun t l => l.trans_lt <| (lt_or_ge t i).elim
    (fun o => by grw [k.le, mul_one]; exact h.lt o) fun u => by grw [h.le, one_mul]; exact k.lt (o.trans_le u)
  diag i := (iwahori_lead h (norm_ne_zero_iff.1 (by simp [k.diag])) (fun _ => k.diag i ▸ k.le ..) fun _ o => k.diag i ▸ k.lt o).trans (k.diag i)

theorem iwahori_inv (h : IsIwahori a) (e : a * b = 1) : IsIwahori b := by
  suffices ∀ j, ‖b j j‖ = 1 ∧ (∀ k, ‖b k j‖ ≤ 1) ∧ ∀ k, j < k → ‖b k j‖ < 1 from ⟨fun i j => (this j).2.1 i, (this _).2.2 _, fun j => (this j).1⟩
  intro j
  obtain ⟨i, top⟩ := Finite.exists_max fun k => toLex (‖b k j‖, k)
  have le (k) : ‖b k j‖ ≤ ‖b i j‖ := (Prod.Lex.le_iff'.1 (top k)).1
  have lt (k) (o : i < k) : ‖b k j‖ < ‖b i j‖ := (Prod.Lex.le_iff.1 (top k)).resolve_right fun l => o.not_ge l.2
  have z : b i j ≠ 0 := fun z => by simp only [z, norm_zero, norm_le_zero_iff] at le; simpa [Matrix.mul_apply, le] using congr($e j j)
  have k := e ▸ iwahori_lead h z le lt
  obtain rfl : i = j := by_contra fun o => z (by simpa [o] using k.symm)
  rw [one_apply_eq, norm_one] at k
  rw [k]; exact ⟨rfl, le, lt⟩

theorem iwahori_diagonal {d : Fin n → ℚ_[p]} (h : ∀ i, ‖d i‖ = 1) : IsIwahori (diagonal d) :=
  ⟨fun i j => by by_cases e : i = j <;> simp [e, h], fun o => by simp [o.ne'], by simpa⟩

theorem iwahori_one : IsIwahori (1 : Mat ℚ_[p]) := iwahori_diagonal fun _ => norm_one

theorem eventually_iwahori : ∀ᶠ g : GL (Fin n) ℚ_[p] in 𝓝 1, IsIwahori g.1 := by
  have this (i j) : ∀ᶠ g : GL (Fin n) ℚ_[p] in 𝓝 1, ‖g.1 i j - (1 : Mat ℚ_[p]) i j‖ < 1 :=
    (((Units.continuous_val.matrix_elem i j).sub continuous_const).norm.tendsto 1).eventually_lt_const (by simp)
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (this i)] with g l
  have d (i) : ‖g.1 i i‖ = 1 := (Padic.norm_eq_of_norm_sub_lt_right (by simpa using l i i)).trans norm_one
  have o {i j} (o : i ≠ j) : ‖g.1 i j‖ < 1 := by simpa [o] using l i j
  exact ⟨fun i j => (eq_or_ne i j).elim (· ▸ (d i).le) fun z => (o z).le, fun l => o l.ne', d⟩

variable (p) in
def iwahori : Subgroup (GL (Fin n) ℚ_[p]) := ⟨⟨⟨{g | IsIwahori g.1}, iwahori_mul⟩, iwahori_one⟩, fun {g} h => iwahori_inv h g.mul_inv⟩

variable (p) in
def narrow : Subgroup (GL (Fin n) ℚ_[p]) where
  carrier := {g | ∃ c : ℚ_[p]ˣ, IsIwahori (c.1 • g.1)}
  one_mem' := ⟨1, by simpa using iwahori_one⟩
  mul_mem' := fun ⟨c, h⟩ ⟨d, k⟩ => ⟨c * d, by simpa only [smul_mul_smul, Units.val_mul] using iwahori_mul h k⟩
  inv_mem' := fun ⟨c, h⟩ => ⟨c⁻¹, iwahori_inv h (by simp only [smul_mul_smul, Units.mul_inv, one_smul])⟩

def Moves (r : ℤ) (a : Mat ℚ_[p]) : Prop := ∀ i j, ‖a i j‖ ^ n ≤ p ^ (r + j.1 - i.1)

omit [Datum] in
theorem pow_le (l : r ≤ s) : (p : ℝ) ^ r ≤ p ^ s := zpow_le_zpow_right₀ (mod_cast NeZero.pos p) l

theorem Moves.mul (h : Moves r a) (k : Moves s b) : Moves (r + s) (a * b) := fun i j => (exists_term a b i j).elim fun t l => by
  grw [l, mul_pow, h i t, k t j, ← zpow_add₀ (NeZero.ne _)]; exact pow_le (by omega)

theorem Moves.smul (h : Moves r a) (c : ℚ_[p]ˣ) : Moves (r - c.1.valuation * n) (c.1 • a) := fun i j => by
  grw [Matrix.smul_apply, norm_smul, mul_pow, h i j, Padic.norm_eq_zpow_neg_valuation c.ne_zero, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ (NeZero.ne _)]
  exact pow_le (by linarith)

theorem moves_zero (h : IsIwahori a) : Moves 0 a := fun i j => by
  obtain o | o := lt_or_ge j i
  · grw [(Padic.norm_le_pow_iff_norm_lt_pow_add_one (a i j) (-1)).2 (by simpa using h.lt o), ← zpow_natCast, ← _root_.zpow_mul]; exact pow_le (by omega)
  · grw [h.le, one_pow]; exact pow_le (r := 0) (by omega)

variable (p) in
def broad : Subgroup (GL (Fin n) ℚ_[p]) where
  carrier := {g | ∃ r, Moves r g.1 ∧ Moves (-r) g⁻¹.1}
  one_mem' := ⟨0, moves_zero iwahori_one, moves_zero iwahori_one⟩
  mul_mem' := fun ⟨r, h⟩ ⟨s, k⟩ => ⟨_, h.1.mul k.1, neg_add_rev r s ▸ k.2.mul h.2⟩
  inv_mem' := fun ⟨r, h⟩ => ⟨_, h.2, (neg_neg r).symm ▸ h.1⟩

theorem narrow_le : narrow p ≤ broad p := fun g ⟨c, h⟩ => ⟨c.1.valuation * n, by simpa using (moves_zero h).smul c⁻¹, by
  simpa using (moves_zero (iwahori_inv (b := c⁻¹.1 • g⁻¹.1) h (by simp only [smul_mul_smul, Units.mul_inv, one_smul]))).smul c⟩

theorem broad_bounded : ∃ C : Set (GL (Fin n) ℚ_[p]), IsCompact C ∧ ∀ g ∈ broad p, ∃ c : ℚ_[p]ˣ, c • g ∈ C := by
  have c := (isCompact_closedBall (0 : ℚ_[p]) (p ^ (2 : ℤ))).matrix (m := Fin n) (n := Fin n)
  have k {r} {a : Mat ℚ_[p]} (h : Moves r a) (l : r ≤ n) (i j) : a i j ∈ Metric.closedBall 0 (p ^ (2 : ℤ)) := mem_closedBall_zero_iff.2 <|
    le_of_pow_le_pow_left₀ n_ne_zero (by positivity) ((h i j).trans (by rw [← zpow_natCast, ← _root_.zpow_mul]; exact pow_le (by omega)))
  refine ⟨_, isCompact_units_inv c c, fun g ⟨r, a, b⟩ => ?_⟩
  obtain ⟨c, e⟩ : ∃ c : ℚ_[p]ˣ, c.1.valuation = r / n := ⟨.mk0 (p ^ (r / n)) (zpow_ne_zero _ (NeZero.ne _)), by simp⟩
  have pos : (0 : ℤ) < n := mod_cast Nat.pos_of_ne_zero n_ne_zero
  exact ⟨c, k (a.smul c) (by linarith [e ▸ Int.lt_ediv_add_one_mul_self r pos]), k (b.smul c⁻¹)
    (by rw [Units.val_inv_eq_inv_val, Padic.valuation_inv, e]; linarith [Int.ediv_mul_le r pos.ne'])⟩

theorem exists_rotation : ∃ g ∈ broad p, ‖g.det.1‖ = (p : ℝ)⁻¹ := by
  let d : Fin n → ℚ_[p] := Pi.mulSingle 0 p
  let σ : Equiv.Perm (Fin n) := Equiv.addRight 1
  have e : (diagonal d).submatrix σ id * (diagonal d⁻¹).submatrix id σ = 1 := by
    have this (i) : d i ≠ 0 := by by_cases z : i = 0 <;> simp [d, z, NeZero.ne p]
    simp [← submatrix_mul _ _ _ _ _ Function.bijective_id, this]
  have k (i) : ‖d (σ i)‖ ^ n = p ^ (-1 + (σ i).1 - i.1 : ℤ) := by
    induction i using Fin.lastCases with
    | last => rw [show (-1 + (σ (.last m)).1 - (Fin.last m).1 : ℤ) = -(n : ℕ) by simp [σ]; ring, _root_.zpow_neg, zpow_natCast]; simp [d, σ]
    | cast i => simp [d, σ]
  refine ⟨⟨_, _, e, mul_eq_one_comm.1 e⟩, ⟨-1, fun i j => ?_, fun j i => ?_⟩, ?_⟩
  · obtain rfl | o := eq_or_ne (σ i) j; exacts [by simpa using (k i).le, by simp [o]; positivity]
  · obtain rfl | o := eq_or_ne j (σ i)
    · exact le_of_eq_of_le (by simp only [_root_.zpow_neg, ← k]; simp) (pow_le (p := p) (r := -(-1 + (σ i).1 - i.1)) (by omega))
    · simp [o]; positivity
  · obtain s | s := Int.units_eq_one_or σ.sign <;> simp [det_permute, s, d]

theorem broad_det (t : ℚ_[p]ˣ) : ∃ g ∈ broad p, g.det = t := by
  obtain ⟨g, mem, e⟩ := exists_rotation (p := p)
  have one : ‖(t / g.det ^ t.1.valuation).1‖ = 1 := by
    rw [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, norm_div, norm_zpow, e, _root_.inv_zpow', ← Padic.norm_eq_zpow_neg_valuation t.ne_zero]; simp
  generalize k : t / _ = u at one
  refine ⟨.mkOfDetNeZero (diagonal (Pi.mulSingle 0 u.1)) (by simp) * g ^ t.1.valuation, mul_mem (narrow_le ⟨1, ?_⟩) (zpow_mem mem _), ?_⟩
  · rw [Units.val_one, one_smul]; exact iwahori_diagonal fun i => by by_cases z : i = 0 <;> simp [z, one]
  · rw [map_mul, map_zpow, ← eq_div_iff_mul_eq', k]; ext; simp

end SteinbergForms.Definite.Tests
