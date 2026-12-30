import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.LatticeReduction

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂.Shear
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}
  {q : ℕ} {C ρ σ : ℝ}

theorem small_pairing {I : Type} {g : G k n} {x} {w : Matrix (Fin n) I (Adele k)} {Λ} {j} (hx : x ∈ shortVecs ρ g)
    (gw : g.1 * w = up Λ) (hw : ∀ i, Small σ (w i j)) : Small (n * (ρ * σ)) (principal k ((x ᵥ* Λ) j)) := by
  convert small_sum fun i => small_mul (hx i) (hw i) using 1
  change _ = (vec x g ᵥ* w) j
  rw [GeometricSide₂.vec, vecMul_vecMul, gw]
  exact RingHom.map_vecMul _ _ _ _

omit [NumberField k] in
theorem lastVec_eq {l : Fin n} (hl : l.1 + 1 = n) : lastVec k n = Pi.single l 1 :=
  funext fun i => by rw [lastVec, Pi.single_apply]; exact if_congr (by omega) rfl rfl

theorem exists_gap {μ : Fin n → ℝ} (anti : Antitone μ) {τ : ℕ → ℝ} (mono : Monotone τ) :
    ∃ l ≤ n, ∃ r : ℕ, ∀ i : Fin n, (r ≤ i → μ i ≤ τ l) ∧ (i < r → τ (l + 1) ≤ μ i) := by
  classical
  obtain ⟨l, hl⟩ : ∃ l : Fin (n + 1), ∀ i, τ l < μ i → τ (l + 1) ≤ μ i := by
    by_contra! h
    choose i h1 h2 using h
    have key (a b) (e : i a = i b) : a ≤ b :=
      Fin.le_def.2 (Nat.le_of_lt_succ (mono.reflect_lt ((h1 a).trans (e ▸ h2 b))))
    simpa using Fintype.card_le_of_injective i fun a b e => (key a b e).antisymm (key b a e.symm)
  have ex : ∃ r : ℕ, ∀ i : Fin n, r ≤ i → μ i ≤ τ l := ⟨n, fun i h => by omega⟩
  refine ⟨l, l.is_le, Nat.find ex, fun i => ⟨Nat.find_spec ex i, fun h => hl i ?_⟩⟩
  by_contra! le
  exact Nat.find_min ex h fun j hj => (anti hj).trans le

variable (k n) in
def proj (r : ℕ) : Matrix (Fin n) (Fin n) k := diagonal fun i => if r ≤ i.1 then 1 else 0

theorem proj_radical {u : G k n} (hu : u ∈ radical k n r) : up (1 - proj k n r) * (u.1 - 1) * up (proj k n r) = u.1 - 1 := by
  refine Matrix.ext fun i j => ?_
  have := hu i j
  rw [proj, ← diagonal_one (α := k), diagonal_sub, up, up, diagonal_map (map_zero _), diagonal_map (map_zero _), mul_diagonal, diagonal_mul]
  by_cases h : i.1 < r ∧ r ≤ j
  · simp [h.1.not_ge, h.2]
  · simp [this h]

theorem exists_lastRow {c : Fin n → k} (ne : c ≠ 0) (hc : ∀ i : Fin n, i < r → c i = 0) {l : Fin n} (hl : l.1 + 1 = n) :
    r < n ∧ ∃ β : GL (Fin n) k, Commute β.1 (proj k n r) ∧ β.1 l = c := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 ne
  have ra : r ≤ a := not_lt.1 fun h => ha (hc a h)
  have det : (updateRow (1 : Matrix _ _ k) a c).det = c a := by
    rw [← cramer_transpose_apply, transpose_one, cramer_one]; rfl
  refine ⟨by omega, .mkOfDetNeZero ((updateRow 1 a c).submatrix (Equiv.swap a l) id) ?_, Matrix.ext fun i j => ?_, ?_⟩
  · rw [det_permute, det]; exact mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) ha
  · have e : r ≤ i.1 ↔ r ≤ (Equiv.swap a l i).1 := by rw [Equiv.swap_apply_def]; split_ifs <;> omega
    rw [proj, mul_diagonal, diagonal_mul, mul_comm, if_congr e rfl rfl]
    change _ * updateRow 1 a c (Equiv.swap a l i) j = _ * updateRow 1 a c (Equiv.swap a l i) j
    generalize Equiv.swap a l i = i
    by_cases h : i = a
    · by_cases h' : r ≤ j.1
      · simp [h, ra, h']
      · simp [h, hc j (not_le.1 h')]
    · rw [updateRow_ne h]; by_cases h' : i = j <;> simp [h']
  · change updateRow 1 a c (Equiv.swap a l l) = c
    simp

theorem exists_basis {h : G k r} (top : shortSpan ρ h = ⊤) :
    ∃ A B : Matrix (Fin r) (Fin r) k, B * A = 1 ∧ ∀ i j, Small ρ ((up A * h.1) i j) := by
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin r) k (Fin r → k), ∀ i, b i ∈ shortVecs ρ h :=
    ⟨(Basis.ofSpan top.ge).reindex ((Basis.ofSpan top.ge).indexEquiv (Pi.basisFun k _)), fun i => by
      rw [Basis.reindex_apply]; exact Basis.ofSpan_subset top.ge ⟨_, rfl⟩⟩
  refine ⟨.of b, .of fun i => b.repr (Pi.single i 1), Matrix.ext fun i j => ?_, hb⟩
  have := congrFun (b.sum_repr (Pi.single i 1)) j
  rw [Finset.sum_apply] at this
  rw [one_eq_pi_single]; exact this

theorem IsReduced.dichotomy {g : G k (m + 1)} {A B μ w} (h : IsReduced q C g A B μ w) (hq : q ≠ 0) (C0 : 0 < C) {τ : ℝ}
    (σ0 : 0 < σ) (τ0 : 0 < τ) (bot : shortSpan σ g = ⊥) (mem : lastVec k _ ∈ shortVecs 2 g) :
    lastVec k _ ∈ shortSpan τ g ∨ ∃ (Λ A' : Matrix (Fin (m + 1)) (Fin (m + 1)) k) (w' : _), Λ (.last m) = 0 ∧ g.1 * w' = up Λ ∧
      (∀ i (l : Fin m), (Λ * A') i l.castSucc = if i = l.castSucc then 1 else 0) ∧
      ∀ i j, Small (4 * (m + 1) * C ^ 2 / (σ * τ)) (w' i j) := by
  have big (i) : σ ≤ μ i := by
    by_contra! lt
    have : A i ∈ shortSpan σ g := Submodule.subset_span fun j => small_mono (h.row i j) lt.le
    rw [bot, Submodule.mem_bot] at this
    simpa [mul_apply, this] using congrFun₂ h.inv i i
  have inv (i l) : ∑ j, B i j * A j l = if i = l then 1 else 0 := by
    rw [← mul_apply, mul_eq_one_comm.1 h.inv, one_apply]
  rw [lastVec_eq (l := .last m) rfl] at mem ⊢
  by_cases! H : ∀ i, B (.last m) i ≠ 0 → μ i ≤ τ
  · left
    have : Pi.single (Fin.last m) 1 = ∑ j, B (.last m) j • A j := funext fun l => by simp [inv, Pi.single_apply, eq_comm]
    rw [this]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases e : B (.last m) i = 0
    · simp [e]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span fun j => small_mono (h.row i j) (H i e))
  obtain ⟨a, ne, lt⟩ := H
  have pair (j) : Small ((m + 1) * (2 * (C / μ j))) (principal k (q * B (.last m) j)) := by
    simpa using small_pairing mem h.dual fun i => h.col i j
  refine .inr ⟨.of fun i j => q * B i j * (q * B (.last m) a) - q * B i a * (q * B (.last m) j),
    (q ^ 2 * B (.last m) a)⁻¹ • A, .of fun i j => w i j * principal k (q * B (.last m) a) - w i a * principal k (q * B (.last m) j),
    funext fun j => sub_eq_zero.2 (mul_comm _ _), Matrix.ext fun i j => ?_, fun i l => ?_, fun i j => ?_⟩
  · have gw (j) : ∑ l, g.1 i l * w l j = principal k (q * B i j) := congrFun₂ h.dual i j
    simp only [mul_apply, of_apply, mul_sub, Finset.sum_sub_distrib, ← mul_assoc (g.1 _ _), ← Finset.sum_mul, gw]
    simp
  · calc _ = ∑ j, B i j * A j l.castSucc - B i a / B (.last m) a * ∑ j, B (.last m) j * A j l.castSucc := by
          rw [mul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by simp only [of_apply, Matrix.smul_apply, smul_eq_mul]; field_simp
      _ = _ := by simp [inv, l.castSucc_ne_last.symm]
  · refine small_mono (small_sub (small_mul (h.col i j) (pair a)) (small_mul (h.col i a) (pair j))) ?_
    have := h.pos j
    calc _ = 4 * (m + 1) * C ^ 2 / (μ j * μ a) := by ring
      _ ≤ _ := by gcongr; exact big j

theorem exists_shear_data (e : r + (m + 1) = n) {h : G k r} (top : shortSpan ρ h = ⊤) (x) {g : G k (m + 1)}
    {Λ A : Matrix (Fin (m + 1)) (Fin (m + 1)) k} {w} (last : Λ (.last m) = 0) (gw : g.1 * w = up Λ)
    (inv : ∀ i (l : Fin m), (Λ * A) i l.castSucc = if i = l.castSucc then 1 else 0) (small : ∀ i j, Small σ (w i j)) (y) :
    ∃ (Λ' : Matrix (Fin n) (Fin (m + 1)) k) (X : Matrix (Fin r) (Fin n) k) (w' : Matrix (Fin n) (Fin (m + 1)) (Adele k))
      (α : Matrix (Fin (m + 1)) (Fin r) (Adele k)), X * Λ' = 0 ∧ (∀ i j, i.1 + 1 = n → Λ' i j = 0) ∧
      (block e h x g).1 * w' = up Λ' ∧ (∀ i j i' j', Small (σ * ρ) (w' i j * (up X * (block e h x g).1) i' j')) ∧
      (shear e y).1 = 1 + up Λ' * α * up X := by
  obtain ⟨X, B, BX, hX⟩ := exists_basis top
  have blk (h x g) : (block (k := k) e h x g).1 = (fromBlocks h.1 0 x g.1).submatrix (split e).symm (split e).symm := rfl
  have upΛ : up ((fromRows 0 Λ).submatrix (split e).symm id) = (fromRows 0 (up Λ)).submatrix (split e).symm id := by
    simp [up, ← submatrix_map, fromRows_map]
  have upX : up ((fromCols X 0).submatrix id (split e).symm) = (fromCols (up X) 0).submatrix id (split e).symm := by
    simp [up, ← submatrix_map, fromCols_map]
  obtain ⟨α, hα⟩ : ∃ α : Matrix (Fin (m + 1)) (Fin r) (Adele k), up Λ * α * up X = .of (Fin.snoc y 0) := by
    refine ⟨up A * (.of (Fin.snoc y 0) : Matrix _ (Fin r) (Adele k)) * up B, ?_⟩
    simp only [Matrix.mul_assoc, ← up_mul, BX, up_one, Matrix.mul_one]
    rw [← Matrix.mul_assoc, ← up_mul]
    refine Matrix.ext fun i j => ?_
    rw [mul_apply, Fin.sum_univ_castSucc]
    cases i using Fin.lastCases <;> simp [inv, (Fin.castSucc_ne_last _).symm]
  refine ⟨(fromRows 0 Λ).submatrix (split e).symm id, (fromCols X 0).submatrix id (split e).symm,
    (fromRows 0 w).submatrix (split e).symm id, α, ?_, fun i j hi => ?_, ?_, fun i j i' j' => small_mul ?_ ?_, ?_⟩
  · simp [fromCols_mul_fromRows]
  · simp [show i = split e (.inr (.last m)) from Fin.ext (by simp; omega), last]
  · simp [upΛ, blk, fromBlocks_mul_fromRows, gw]
  · rw [submatrix_apply]
    rcases (split e).symm i with i | i
    exacts [small_zero ((norm_nonneg _).trans (small j j).2), small i j]
  · rw [upX, blk, submatrix_mul_equiv, fromCols_mul_fromBlocks, submatrix_apply]
    rcases (split e).symm j' with j | j
    · simpa using hX i' j
    · simpa using small_zero ((norm_nonneg _).trans (hX i' i').2)
  · rw [upΛ, upX]
    change _ = 1 + (fromRows 0 (up Λ) * α * fromCols (up X) 0).submatrix (split e).symm (split e).symm
    rw [fromRows_mul, fromRows_mul_fromCols, hα, shear, blk, ← submatrix_one_equiv (split e).symm, ← fromBlocks_one]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.add_apply, submatrix_apply]
    rcases (split e).symm i with i | i <;> rcases (split e).symm j with j | j <;> simp [-fromBlocks_one]

end AutomorphicGLn.Family.GeometricSide₂.Shear
