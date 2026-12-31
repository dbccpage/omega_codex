import Gln.GaussianModel.SteinbergForms.Leaf.Lists.Defs
import Gln.GaussianModel.SteinbergForms.Leaf.Weight.LinearForms

noncomputable section

namespace SteinbergForms.Leaf.Grids

open Polynomial Finset Matrix
open SteinbergRankThree.Datum (ℓ)
open Roots (log unity)
open scoped NNReal MatrixGroups

section
variable {R S α : Type} [CommRing R] [CommRing S] {m : ℕ} (w : Valuation R ℝ≥0) {x : α → R} {s : Finset α} {B : ℝ≥0} {t : Fin (m + 1) → R}

def sym (s : Finset α) (x : α → R) (i : Fin m) : R := (∏ a ∈ s, (X - C (x a))).coeff (m - i.succ)

theorem map_sym {F : Type} [FunLike F R S] [RingHomClass F R S] (f : F) (i : Fin m) : f (sym s x i) = sym s (fun a => f (x a)) i :=
  (coeff_map (f : R →+* S) _).symm.trans (by simp [sym, Polynomial.map_prod])

theorem sym_mem {A : Subring R} (h : ∀ a, x a ∈ A) (i : Fin m) : sym s x i ∈ A :=
  Set.mem_of_eq_of_mem (map_sym (s := s) A.subtype (x := fun a => (⟨x a, h a⟩ : A)) i).symm (SetLike.coe_mem _)

theorem coeff_near [Nontrivial R] (le : ∀ a, w (x a) ≤ 1) (far : Pairwise fun a b => w (x a - x b) = 1) {P : R[X]} (d : P.natDegree ≤ #s)
    (h : ∀ a ∈ s, w (P.eval (x a)) ≤ B) (j) : w ((P - C (P.coeff #s) * ∏ a ∈ s, (X - C (x a))).coeff j) ≤ B := by
  induction s using Finset.cons_induction generalizing P j with
  | empty => simp [← eq_C_of_natDegree_le_zero d]
  | cons a s n I =>
    rw [card_cons] at d ⊢; rw [forall_mem_cons] at h
    obtain ⟨Q, l, e⟩ : ∃ Q : R[X], Q.natDegree ≤ #s ∧ P = C (P.eval (x a)) + (X - C (x a)) * Q :=
      ⟨P /ₘ (X - C (x a)), by simpa [natDegree_divByMonic _ (monic_X_sub_C _)], by rw [← modByMonic_X_sub_C_eq_C_eval, modByMonic_add_div]⟩
    replace I := I l fun b i => by
      have := w.map_sub_le (h.2 b i) h.1
      nth_rw 1 [e] at this; simpa [far (ne_of_mem_of_not_mem i n)] using this
    have c : P.coeff (#s + 1) = Q.coeff #s := by rw [e]; simp [coeff_X_sub_C_mul, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le l)]
    generalize q : Q - _ = T at I
    rw [show P - _ = C (P.eval (x a)) + (X * T - C (x a) * T) by rw [c, prod_cons, ← q]; linear_combination e, coeff_add, coeff_sub]
    refine w.map_add_le ?_ (w.map_sub_le ?_ (by simpa using mul_le_of_le_one_of_le (le a) (I j))) <;> cases j <;> simp [h.1, I]

theorem sym_near [Nontrivial R] (le : ∀ a, w (x a) ≤ 1) (far : Pairwise fun a b => w (x a - x b) = 1) (c : #s = m)
    (h : ∀ a ∈ s, w (∑ i : Fin (m + 1), x a ^ (m - i) * t i) ≤ B) (i : Fin m) : w (t i.succ - sym s x i * t 0) ≤ B := by
  have e (j : Fin (m + 1)) : (∑ i : Fin (m + 1), monomial (m - i) (t i)).coeff (m - j) = t j := by
    rw [finsetSum_coeff, Fintype.sum_eq_single j fun i n => coeff_monomial_of_ne _ (by omega)]; simp
  have := coeff_near w le far (s := s) (B := B) (P := ∑ i : Fin (m + 1), monomial (m - i) (t i))
    (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (by omega)) (by simpa [eval_finsetSum, mul_comm] using h) (m - i.succ)
  rwa [coeff_sub, coeff_C_mul, e, c, show coeff _ m = _ from e 0, mul_comm] at this

theorem prod_near [Nontrivial R] (c : #s = m) (h : ∀ i : Fin m, w (t i.succ - sym s x i * t 0) ≤ B) {y} (l : w y ≤ 1) :
    w (∑ i : Fin (m + 1), y ^ (m - i) * t i - (∏ a ∈ s, (y - x a)) * t 0) ≤ B := by
  have d : (∏ a ∈ s, (X - C (x a))).natDegree = m := by simp [c]
  have e := eval_eq_sum_range (p := ∏ a ∈ s, (X - C (x a))) y
  have o := (monic_prod_X_sub_C x s).coeff_natDegree
  rw [d] at o
  rw [d, ← sum_flip, sum_range, Fin.sum_univ_succ, eval_prod] at e
  simp only [eval_sub, eval_X, eval_C] at e
  convert w.map_sum_le (s := univ) fun (i : Fin m) _ => (w.map_mul (y ^ (m - i.succ)) _).trans_le (mul_le_of_le_one_of_le (by simp [pow_le_one' l]) (h i)) using 2
  simp [e, Fin.sum_univ_succ, o, add_mul, mul_sub, sum_mul, sym, mul_assoc, mul_left_comm]

end

variable [SteinbergRankThree.Datum] {m : ℕ} {y : Roots ℂ_[ℓ]} {f : Curve} {a b : Tilted} {z : Pt (m + 1)} (v : Vertex m)

theorem leg_teich_sub (o : y ≠ 0) (l : ‖b‖₊ ≤ 1) (h : ‖a - b‖₊ = 1) : y.leg (teich a - teich b) = 1 := by
  rw [← h, ← y.leg_teich]; refine Valuation.map_eq_of_sub_lt _ ?_
  have := (Roots.leg_le_gauss _ o).trans (teich_add (Roots.size_pos o) b (a - b))
  rw [add_sub_cancel, ← sub_sub] at this; exact this.trans_lt (by simp [h, l, Roots.size_pos o])

theorem sharp_near (o : y ≠ 0) (l : y.leg f ≤ 1) (h : y.leg (f - teich b) < 1) : ‖y.sharp f - untilt b‖₊ < 1 := by
  have k := Curve.sharp_sub (y := y) (f := teich b) (b := b) (C := 1) (by simpa using y.leg.map_sub_le l h.le) (by simp)
  simpa using nn_add_lt ((Roots.sharp_sub_le le_sup_left (le_sup_of_le_right (mul_le_of_le_one_right' l))).trans_lt (max_lt h (Roots.blur_lt_one o)))
    (k.trans_lt (by simpa using Roots.blur_lt_one o))

def constants : Subring Curve where
  carrier := {f | ∃ a, ∀ y o, (f, a) ∈ Roots.tilts y o}
  zero_mem' := ⟨0, fun _ _ => zero_mem _⟩
  one_mem' := ⟨1, fun _ _ => one_mem _⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, fun y o => add_mem (h y o) (k y o)⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, fun y o => mul_mem (h y o) (k y o)⟩
  neg_mem' := fun ⟨a, h⟩ => ⟨-a, fun y o => by
    simpa using mul_mem (h y o) (show (-1, -1) ∈ _ from ⟨by simp, by
      rw [Valuation.map_sub_swap]; simpa using (Roots.leg_le_gauss _ o).trans (Curve.teich_neg (Roots.size_pos o) 1)⟩)⟩

theorem teich_mem (l : ‖a‖₊ ≤ 1) : teich a ∈ constants := ⟨a, fun _ _ => ⟨l, by simp⟩⟩

theorem leg_constant (h : f ∈ constants) (o : y ≠ 0) : y.leg f ≤ 1 := h.elim fun _ h => Roots.leg_le_one (h y o)

theorem sharp_constant (h : f ∈ constants) (o : y ≠ 0) : ‖y.sharp f - f.theta‖₊ < 1 := by
  have ⟨a, k⟩ := h
  replace k (y : Roots ℂ_[ℓ]) (o) : y.leg (f - teich a) < 1 := (k y o).2.trans_lt (powNeg_lt_one_iff.2 (Roots.size_pos o))
  simpa using nn_sub_lt (sharp_near o (leg_constant h o) (k y o)) ((Roots.leg_unity_eq _).ge.trans_lt (k _ Roots.unity_ne))

theorem row_dot (k i) (Q : Fin (m + 1) → Curve) :
    ∃ a, untilt a = (toC (scalar (v.height k i)))⁻¹ ∧ v.row k i ⬝ᵥ Q = (algebraMap ℚ_[ℓ] _ ∘ v.basis k i) ⬝ᵥ Q * teich a :=
  ⟨_, Function.surjInv_eq untilt_surjective _, by simp [Vertex.row, dotProduct, Algebra.smul_def, sum_mul, mul_right_comm _ (Q _)]⟩

theorem plane_dot (k x) (Q : Fin (m + 1) → Curve) : v.plane k x ⬝ᵥ Q = ∑ i : Fin (m + 1), teich x ^ (m - i) * v.row k i ⬝ᵥ Q := by
  simp [Vertex.plane, sum_dotProduct]

theorem nnnorm_form (k a) : ‖z.form k a‖₊ = (z.side k).leg (a ⬝ᵥ z.vector k) := Roots.nnnorm_sharp _

theorem isUnit_rows (k) : IsUnit (Matrix.of (v.row k)) := by
  convert (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => (Ne.isUnit (a := Function.surjInv untilt_surjective (toC (scalar (v.height k i)))⁻¹) ?_).map teich)).mul
    ((v.basis k).isUnit.map (algebraMap ℚ_[ℓ] Curve).mapMatrix) using 1
  · ext; simp [Vertex.row, Algebra.smul_def, mul_comm]
  · rw [← nnnorm_ne_zero_iff, ← nnnorm_untilt, Function.surjInv_eq untilt_surjective, nnnorm_inv, nnnorm_toC]; simp

theorem exists_rows (k a) : ∃ c : Fin (m + 1) → Curve, ∀ Q, a ⬝ᵥ Q = ∑ i, c i * v.row k i ⬝ᵥ Q := by
  obtain ⟨c, rfl⟩ := vecMul_surjective_iff_isUnit.2 (isUnit_rows v k) a
  exact ⟨c, fun Q => (dotProduct_mulVec ..).symm⟩

variable (o : log z.base ≠ 0)
include o

theorem metric_eq (k) : v.metric k z = univ.sup fun i => ‖z.form k (v.row k i)‖₊ := congrArg _ <| _root_.funext fun i => by
  obtain ⟨a, h, e⟩ := row_dot v k i (z.vector k)
  rw [Shtuka.wall_eq o, nnnorm_form, nnnorm_form, e, map_mul, Roots.leg_teich, ← nnnorm_untilt, h, nnnorm_inv, nnnorm_toC, nnnorm_scalar]; rfl

theorem row_le (k i) : (z.side k).leg (v.row k i ⬝ᵥ z.vector k) ≤ v.metric k z := metric_eq v o k ▸ le_sup_of_le (mem_univ i) (nnnorm_form ..).ge

theorem metric_pos (k) : 0 < v.metric k z := not_le.1 fun h => by
  obtain ⟨j, e, -⟩ := Shtuka.cross o k
  obtain ⟨c, f⟩ := exists_rows v k (Pi.single j 1)
  rw [← single_one_dotProduct j (z.vector k), f] at e
  exact one_pos.not_ge (e.ge.trans (Valuation.map_sum_le _ fun i _ => by grw [map_mul, row_le v o, h, mul_zero]))

theorem metric_smul (γ : SL(m + 1, ℚ_[ℓ])) (k) : v.metric k (γ • z) = v.metric k z := by simp [Vertex.metric, Shtuka.wall_sl_smul o]

theorem exists_lead (k i) : ∃ b, untilt b = v.form k i z ∧ (z.side k).leg (v.row k i ⬝ᵥ z.vector k - teich b) ≤
    (z.side k).blur * (z.side k).leg (v.row k i ⬝ᵥ z.vector k) := by
  obtain ⟨a, h, e⟩ := row_dot v k i (z.vector k)
  obtain rfl | n := eq_or_ne k 0
  · obtain ⟨b, f⟩ := untilt_surjective (v.form 0 i z)
    refine ⟨b, f, le_of_eq_of_le ?_ zero_le⟩
    rw [e]; simp [Shtuka.side, Roots.leg_unity_eq, f, h, Vertex.form, dotProduct, Shtuka.vector, Function.surjInv_eq, Algebra.smul_def, div_eq_mul_inv]
  refine ⟨(z.side k).lead ((algebraMap ℚ_[ℓ] _ ∘ v.basis k i) ⬝ᵥ z.vector k) * a,
    by simp [h, Vertex.form, n, Roots.sharp, Shtuka.side, Shtuka.vector, dotProduct, Algebra.smul_def, div_eq_mul_inv], ?_⟩
  grw [e, map_mul, ← sub_mul, map_mul, Roots.leg_sub_lead _ (Shtuka.side_ne o k), mul_assoc, ← map_mul, ← e]
  gcongr; simp [Roots.blur]

theorem coord_near {k} {i : Fin m} (c : f ∈ constants) (e : ‖z.form k (v.row k 0)‖₊ = v.metric k z)
    (h : ‖z.form k (v.row k i.succ - f • v.row k 0)‖₊ < v.metric k z) : ‖v.coord (some (k, i)) z - f.theta‖₊ < 1 := by
  have H (i) := (exists_lead v o k i).imp fun _ h => h.imp_right fun h => (h.trans (mul_le_mul' le_rfl (row_le v o k i))).trans_lt
    (mul_lt_of_lt_one_left (metric_pos v o k) (Roots.blur_lt_one (Shtuka.side_ne o k)))
  obtain ⟨⟨a, A, p⟩, b, B, q⟩ := And.intro (H i.succ) (H 0)
  rw [nnnorm_form] at e h
  have n := Shtuka.side_ne o k
  have l := leg_constant c n
  have E := (Valuation.map_eq_of_sub_lt _ ((Valuation.map_sub_swap ..).trans_lt (q.trans_eq e.symm))).trans e
  have : b ≠ 0 := by simpa using E.trans_ne (metric_pos v o k).ne'
  have := sharp_near (b := a / b) n l <| by
    rw [← mul_lt_iff_lt_one_left (metric_pos v o k)]; nth_rw 1 [← E, ← map_mul, sub_mul, ← map_mul, div_mul_cancel₀ _ this]
    convert Valuation.map_sub_lt _ (Valuation.map_sub_lt _ p h) (((map_mul _ f _).trans_le (mul_le_of_le_one_left' l)).trans_lt q) using 2
    simp; ring
  simpa [Vertex.coord, A, B] using nn_sub_lt (sharp_constant c n) this

end SteinbergForms.Leaf.Grids
