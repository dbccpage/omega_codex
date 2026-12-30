import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.EulerProduct.ProjectivePlaneCount
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.EulerProduct.UnramifiedTestFunction

noncomputable section

namespace SteinbergRankThree.Analysis.Standard.Euler

open NumberField GaussianFoundations.Ideles Matrix Finset MulAction

variable [Datum] {v : Place E}

attribute [-simp] Valued.toNormedField.norm_le_one_iff Valued.toNormedField.norm_lt_one_iff

local notation "K" => v.adicCompletion E

variable (v) in
structure Residue (k : Type) [Field k] where
  red : M3 K → M3 k
  one : red 1 = 1
  mul {a b} : a ∈ whole K → b ∈ whole K → red (a * b) = red a * red b
  zero {a} (i j) : a ∈ whole K → (red a i j = 0 ↔ ‖a i j‖ < 1)
  det {a} : a ∈ whole K → ((red a).det ≠ 0 ↔ ‖a.det‖ = 1)
  onto (A) : ∃ a ∈ whole K, red a = A

variable (v) in
theorem exists_residue : ∃ (k : Type) (_ : Field k) (_ : Fintype k) (_ : Residue v k), Fintype.card k = pnorm v := by
  let I : Ideal (ball K) :=
    { carrier := {a | ‖a.1‖ < 1}
      zero_mem' := by simp
      add_mem' a b := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)
      smul_mem' c _ h := (norm_mul c.1 _).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) c.2).trans_lt h) }
  let φ := (Ideal.Quotient.mk I).comp (((algebraMap E K).comp (algebraMap (𝓞 E) E)).codRestrict (ball K) (norm_int_le v))
  have s : Function.Surjective φ := Ideal.Quotient.mk_surjective.forall.2 fun y =>
    (exists_int_near v y.2 one_pos).imp fun _ h => (Ideal.Quotient.eq.2 h).symm
  let e := (Ideal.quotEquivOfEq (I := v.asIdeal) (J := RingHom.ker φ) (Ideal.ext fun a =>
    (Ideal.Quotient.eq_zero_iff_mem.trans (norm_int_lt_iff v a)).symm)).trans (φ.quotientKerEquivOfSurjective s)
  obtain ⟨k, _, _, ⟨e⟩, c⟩ : ∃ (k : Type) (_ : Field k) (_ : Finite k), Nonempty (ball K ⧸ I ≃+* k) ∧ Nat.card k = pnorm v :=
    ⟨_, Ideal.Quotient.field v.asIdeal, Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot, ⟨e.symm⟩, rfl⟩
  let r := e.toRingHom.comp (Ideal.Quotient.mk I)
  have z (a) : r a = 0 ↔ ‖a.1‖ < 1 := e.map_eq_zero_iff.trans Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨red, h⟩ : ∃ red : M3 K → M3 k, ∀ n, red ((ball K).subtype.mapMatrix n) = r.mapMatrix n :=
    ⟨_, Function.Injective.extend_apply (f := (ball K).subtype.mapMatrix) (map_injective Subtype.val_injective) _ fun _ => 0⟩
  have := Fintype.ofFinite k
  refine ⟨k, ‹_›, this, ⟨red, by simpa only [map_one] using h 1, fun p q => ?_, fun i j p => ?_, fun p => ?_, fun A => ?_⟩, by simpa using c⟩
  · obtain ⟨a, rfl⟩ := exists_lift p; obtain ⟨b, rfl⟩ := exists_lift q
    rw [← map_mul, h, h, h, map_mul]
  · obtain ⟨a, rfl⟩ := exists_lift p
    rw [h]; exact z _
  · obtain ⟨a, rfl⟩ := exists_lift p
    rw [h, ← RingHom.map_det, ← RingHom.map_det, Ne, z, not_lt]; exact LE.le.ge_iff_eq a.det.2
  · choose l p using e.surjective.comp Ideal.Quotient.mk_surjective
    exact ⟨_, fun i j => (l (A i j)).2, (h (A.map l)).trans (Matrix.ext fun _ _ => p _)⟩

variable (v) in
def pi : K := algebraMap E K (uniformiser v)

@[simp] theorem norm_pi : ‖pi v‖ = (pnorm v : ℝ)⁻¹ := norm_uniformiser v
@[simp] theorem pi_ne_zero : pi v ≠ 0 := norm_pos_iff.1 (norm_pi (v := v) ▸ inv_pos.2 (pnorm_pos v))

theorem norm_div_pi {a : K} : ‖a / pi v‖ ≤ 1 ↔ ‖a‖ < 1 := by rw [norm_div, div_le_one (norm_pos_iff.2 pi_ne_zero), norm_pi, norm_lt_one_iff]

variable (v) in
def step (i : Fin 4) : GL (Fin 3) K :=
  ⟨diagonal fun j => if j.1 < i then pi v else 1, diagonal fun j => if j.1 < i then (pi v)⁻¹ else 1,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr! 2; split <;> simp, by rw [diagonal_mul_diagonal, ← diagonal_one]; congr! 2; split <;> simp⟩

theorem val_step (i) : (step v i).1 = diagonal fun j : Fin 3 => if j.1 < i then pi v else 1 := rfl
theorem val_step_inv (i) : (step v i)⁻¹.1 = diagonal fun j : Fin 3 => if j.1 < i then (pi v)⁻¹ else 1 := rfl
@[simp] theorem step_zero : step v 0 = 1 := Units.ext (by simp [val_step])

theorem det_step (i) : (step v i).1.det = pi v ^ i.1 := by
  rw [val_step, det_diagonal, Fin.prod_univ_three]; fin_cases i <;> simp [pow_succ]

theorem commute_step (g) : Commute (step v 3) g := Units.ext (by ext1; simp [val_step, mul_comm])

theorem mul_mem_whole_iff {c} (h : c ∈ compact K) {a : M3 K} : a * c.1 ∈ whole K ↔ a ∈ whole K :=
  ⟨fun m => by simpa only [Units.mul_inv_cancel_right] using (whole K).mul_mem m (y := c⁻¹.1) h.2, fun m => (whole K).mul_mem m h.1⟩

namespace Residue

variable {k : Type} [Field k] (r : Residue v k) {c : GL (Fin 3) (v.adicCompletion E)}

theorem exists_compact {A : M3 k} (h : A.det ≠ 0) : ∃ c ∈ compact K, r.red c.1 = A := by
  obtain ⟨a, m, rfl⟩ := r.onto A
  rw [r.det m] at h
  exact ⟨.mkOfDetNeZero a fun z => by simp [z] at h, mem_compact.2 ⟨m, h⟩, rfl⟩

theorem inv_mul (h : c ∈ compact K) : r.red c⁻¹.1 * r.red c.1 = 1 := by rw [← r.mul (a := c⁻¹.1) (b := c.1) h.2 h.1, Units.inv_mul, r.one]

theorem div_step (h : c ∈ compact K) (g i) : (g * c * (step v i)⁻¹).1 ∈ whole K ↔
    g.1 ∈ whole K ∧ ∀ a b : Fin 3, b.1 < i → (r.red g.1 * r.red c.1) a b = 0 := by
  have : (g * c * (step v i)⁻¹).1 ∈ whole K ↔ g.1 * c.1 ∈ whole K ∧ ∀ a b : Fin 3, b.1 < i → ‖(g.1 * c.1) a b‖ < 1 := by
    simp only [mem_whole, Units.val_mul, val_step_inv, mul_diagonal, ← forall_and]
    refine forall₂_congr fun a b => ?_
    split_ifs with l
    · rw [← div_eq_mul_inv, norm_div_pi]; simpa [l] using le_of_lt
    · simp [l]
  rw [this, mul_mem_whole_iff h]
  exact and_congr_right fun m => by simp only [← r.mul (b := c.1) m h.1, r.zero _ _ ((mul_mem_whole_iff h).2 m)]

theorem smul_step (a b : compact K) (i) : a • (step v i : _ ⧸ compact K) = b • (step v i : _ ⧸ compact K) ↔
    ∀ x y : Fin 3, x.1 < i → i ≤ y.1 → (r.red a.1⁻¹.1 * r.red b.1.1) x y = 0 := by
  rw [← r.mul (a := a.1⁻¹.1) (b := b.1.1) a.2.2 b.2.1, ← Units.val_mul]
  refine (QuotientGroup.eq (a := a.1 * step v i) (b := b.1 * step v i)).trans ?_
  rw [_root_.mul_inv_rev, ← mul_assoc, mul_assoc _ _ b.1]
  obtain ⟨m, d⟩ := mem_compact.1 (mul_mem (inv_mem a.2) b.2)
  generalize a.1⁻¹ * b.1 = c at *
  rw [mem_compact, Units.val_mul, Units.val_mul, det_units_conj', and_iff_left d]
  refine forall₂_congr fun x y => ?_
  show ‖_‖ ≤ 1 ↔ _
  rw [val_step, val_step_inv, mul_diagonal, diagonal_mul, r.zero _ _ m, ← not_lt (a := y.1)]
  have l : ‖c.1 x y‖ ≤ 1 := m x y
  split_ifs with p q q
  · rw [mul_right_comm, inv_mul_cancel₀ pi_ne_zero]; simpa [q]
  · rw [mul_one, inv_mul_eq_div, norm_div_pi]; simp [p, q]
  · simpa [p] using (mul_le_of_le_one_right (norm_nonneg _) (Nat.cast_inv_le_one (pnorm v))).trans l
  · simpa [p]

end Residue

theorem card_orbit {i} (h : i = 1 ∨ i = 2) : (orbit (compact K) (step v i : _ ⧸ compact K)).ncard = 1 + pnorm v + pnorm v ^ 2 := by
  obtain ⟨k, _, _, r, c⟩ := exists_residue v
  have z {A B : M3 k} (e : A * B = 1) (j) : A j ≠ 0 := fun z => by simpa [Matrix.mul_apply, z] using congrFun₂ e j j
  rw [← c]
  obtain rfl | rfl := h
  · refine card_range_eq (fun a : compact K => r.red a.1⁻¹.1 0) (fun a => z (r.inv_mul a.2) _) (fun x n => ?_) fun a b => ?_
    · obtain ⟨A, d, rfl⟩ := exists_row n 0
      obtain ⟨a, m, rfl⟩ := r.exists_compact d
      exact ⟨⟨a⁻¹, inv_mem m⟩, rfl⟩
    · rw [r.smul_step, exists_smul_row (r.inv_mul b.2), ← mul_apply_eq_vecMul]; simp [Fin.forall_fin_succ]
  · have t (a : compact K) : (r.red a.1.1)ᵀ * (r.red a.1⁻¹.1)ᵀ = 1 := by rw [← transpose_mul, r.inv_mul a.2, transpose_one]
    refine card_range_eq (fun a : compact K => (r.red a.1.1)ᵀ 2) (fun a => z (t a) _) (fun x n => ?_) fun a b => ?_
    · obtain ⟨A, d, rfl⟩ := exists_row n 2
      obtain ⟨a, m, e⟩ := r.exists_compact (A := Aᵀ) (by simpa)
      exact ⟨⟨a, m⟩, by simp only [e, transpose_transpose]⟩
    · rw [eq_comm, r.smul_step, exists_smul_row (t b), ← mul_apply_eq_vecMul, ← transpose_mul]
      simp [Fin.forall_fin_succ, -transpose_mul]

open Classical in
theorem tamagawa {V : Submodule ℂ ((GL (Fin 3) K → ℂ) × ℂ)} {μ : Fin 4 → ℂ} {q : ℂ} (e : pnorm v = q)
    (h : ∀ i, ∀ c ∈ compact K, (fun g => if (g * c * (step v i)⁻¹).1 ∈ whole K then 1 else 0, μ i) ∈ V) :
    (fun g => if g ∈ compact K then 1 else 0, μ 0 + (1 + q + q ^ 2) * (q * μ 2 - μ 1) - q ^ 3 * μ 3) ∈ V := by
  obtain ⟨k, _, _, r, c⟩ := exists_residue v
  have col (x : Fin 3 → k) (n : x ∈ ({0}ᶜ : Finset _)) : ∃ c ∈ compact K, ∀ g : GL (Fin 3) K,
      (g * c * (step v 1)⁻¹).1 ∈ whole K ↔ g.1 ∈ whole K ∧ r.red g.1 *ᵥ x = 0 := by
    obtain ⟨A, d, rfl⟩ := exists_row (x := x) (by simpa using n) 0
    obtain ⟨a, m, e⟩ := r.exists_compact (A := Aᵀ) (by simpa)
    exact ⟨a, m, fun g => by rw [r.div_step m, e]; simp [funext_iff, Matrix.mul_apply, mulVec, dotProduct]⟩
  have row (x : Fin 3 → k) (n : x ∈ ({0}ᶜ : Finset _)) : ∃ c ∈ compact K, ∀ g : GL (Fin 3) K,
      (g * c * (step v 2)⁻¹).1 ∈ whole K ↔ g.1 ∈ whole K ∧ ∀ i, ∃ c : k, c • x = r.red g.1 i := by
    obtain ⟨A, d, rfl⟩ := exists_row (x := x) (by simpa using n) 2
    obtain ⟨a, m, rfl⟩ := r.exists_compact d
    refine ⟨a⁻¹, inv_mem m, fun g => (r.div_step (inv_mem m) ..).trans (and_congr_right' (forall_congr' fun i => ?_))⟩
    rw [exists_smul_row (mul_eq_one_comm.1 (r.inv_mul m)), ← mul_apply_eq_vecMul]; simp [Fin.forall_fin_succ]
  choose! a ma ea using col
  choose! b mb eb using row
  refine (V.smul_mem_iff (s := q - 1) (sub_ne_zero.2 (e ▸ mod_cast (one_lt_pnorm v).ne'))).1 ?_
  convert sub_mem (add_mem (sub_mem (V.smul_mem (q - 1) (h 0 1 (one_mem _))) (V.sum_mem fun x n => h 1 _ (ma x n)))
    (V.smul_mem q (V.sum_mem fun x n => h 2 _ (mb x n)))) (V.smul_mem ((q - 1) * q ^ 3) (h 3 1 (one_mem _))) using 1
  refine Prod.ext (funext fun g => ?_) ?_
  · simp +contextual only [Prod.smul_fst, Prod.fst_sub, Prod.fst_add, Prod.fst_sum, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Finset.sum_apply,
      smul_eq_mul, ea, eb, r.div_step (one_mem _), mem_compact]
    by_cases m : g.1 ∈ whole K
    · simpa [m, r.one, ← r.det m, ← Matrix.ext_iff] using moebius (r.red g.1) (c ▸ e)
    · simp [m]
  · simp [Prod.snd_sum, card_compl, c, Nat.cast_sub (Nat.one_le_pow 3 _ (one_lt_pnorm v).le), e]; ring

end SteinbergRankThree.Analysis.Standard.Euler
