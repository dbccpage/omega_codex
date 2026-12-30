import Gln.Results.AllFields.SplitGroups.Statement
import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.Product

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SectionsAndComplements.Close.SplitReductiveGroups.Linear
open ArthurParameters Matrix Chevalley
open scoped Nat
variable {r : ℕ}

def root (i : Fin r) : Fin (r + 1) → ℤ := Pi.single i.castSucc 1 - Pi.single i.succ 1

theorem root_dot (i : Fin r) (w : Fin (r + 1) → ℤ) : root i ⬝ᵥ w = w i.castSucc - w i.succ := by simp [root, sub_dotProduct]

theorem root_apply (i : Fin r) (a : Fin (r + 1)) : root i a = (if a.1 = i.1 then 1 else 0) - if a.1 = i.1 + 1 then 1 else 0 := by
  simp [root, Pi.single_apply, Fin.ext_iff]

theorem posDef : (of fun i j : Fin r => root i ⬝ᵥ root j).PosDef := by
  have inv : (of root : Matrix (Fin r) _ ℤ) * (of fun (a : Fin (r + 1)) (j : Fin r) => if a.1 ≤ j.1 then (1 : ℤ) else 0) = 1 := by
    ext i j
    refine (root_dot i _).trans ?_
    simp only [of_apply, Matrix.one_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  refine PosDef.mul_conjTranspose_self (of root : Matrix (Fin r) _ ℤ) fun x y e => ?_
  have := congrArg (· ᵥ* (of fun (a : Fin (r + 1)) (j : Fin r) => if a.1 ≤ j.1 then (1 : ℤ) else 0)) e
  simpa only [vecMul_vecMul, inv, vecMul_one] using this

variable (r) in
def cartan : Cartan (Fin r) where
  A := of fun i j => root i ⬝ᵥ root j
  finite.diag i := by simp [root_dot, root_apply]
  finite.offDiag_nonpos i j ne := by
    have := Fin.val_ne_of_ne ne
    simp only [of_apply, root_dot, root_apply, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  finite.zero_comm i j := by rw [of_apply, of_apply, dotProduct_comm]
  finite.exists_posDef := ⟨fun _ => 1, fun _ => one_pos, by rw [diagonal_one, Matrix.one_mul]; exact posDef⟩

variable (r) in
def datum : Datum (cartan r) (Fin (r + 1)) := ⟨root, root, fun _ _ => rfl⟩

section
variable {n : Type} [Fintype n] [DecidableEq n] {i j k : n}

omit [Fintype n] in
theorem single_apply {R : Type} [Zero R] (i j : n) (c : R) (a b) : single i j c a b = if i = a ∧ j = b then c else 0 := rfl

theorem pow_single (ne : i ≠ j) (k : ℕ) : single i j (1 : ℤ) ^ (k + 1 + 1) = 0 := by
  rw [pow_succ, pow_succ, mul_assoc, single_mul_single_of_ne _ _ _ _ ne.symm, mul_zero]

theorem divided_single (ne : i ≠ j) : Divided (single i j 1) := ⟨⟨_, pow_single ne 0⟩, by
  rintro (_ | _ | k) a b
  · exact one_dvd _
  · exact one_dvd _
  · rw [pow_single ne]; exact dvd_zero _⟩

theorem exp_single {R : Type} [CommRing R] (ne : i ≠ j) (c : R) : Chevalley.exp (single i j 1) c = 1 + single i j c := by
  ext a b
  rw [(divided_single ne).exp_apply (Nat.le_add_right _ 2), Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_eq_zero fun k _ => by simp [dpow, pow_single ne]]
  simp [single_apply, one_apply, add_comm]

theorem commutator {A : Type} [Ring A] {a b : A} (p : a * a = 0) (q : b * b = 0) (s : b * a = 0) :
    (1 + a) * (1 + b) * (1 + -a) * (1 + -b) = 1 + a * b := by
  rw [show (1 + a) * (1 + b) * (1 + -a) = 1 + b + a * b - (a * a + b * a + a * (b * a)) by noncomm_ring, p, s, mul_zero, add_zero, add_zero,
    sub_zero, show (1 + b + a * b) * (1 + -b) = 1 + a * b - (b * b + a * (b * b)) by noncomm_ring, q, mul_zero, add_zero, sub_zero]

theorem trans_single {R : Type} [CommRing R] {P : Matrix n n R → Prop} (mul : ∀ X Y, P X → P Y → P (X * Y)) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (p : ∀ c, P (1 + single i j c)) (q : ∀ c, P (1 + single j k c)) (c : R) : P (1 + single i k c) := by
  have neg (i j : n) (c : R) : single i j (-c) = -single i j c := by ext a b; simp only [single_apply, Matrix.neg_apply]; split_ifs <;> simp
  have := mul _ _ (mul _ _ (mul _ _ (p c) (q 1)) (p (-c))) (q (-1))
  rwa [neg, neg, commutator (single_mul_single_of_ne _ _ _ _ ij.symm _) (single_mul_single_of_ne _ _ _ _ jk.symm _)
    (single_mul_single_of_ne _ _ _ _ ik.symm _), single_mul_single_same, mul_one] at this

end

theorem ne_succ (i : Fin r) : i.castSucc ≠ i.succ := Fin.ne_of_val_ne (by simp)

variable (r) in
def group : Split (datum r) (Fin (r + 1)) where
  wt a := Pi.single a 1
  span_wt := by rw [← (Pi.basisFun ℤ (Fin (r + 1))).span_eq]; congr 2; ext1 a; rw [Pi.basisFun_apply]
  e i := single i.castSucc i.succ 1
  f i := single i.succ i.castSucc 1
  wt_e i a b ne := by
    obtain ⟨rfl, rfl⟩ : i.castSucc = a ∧ i.succ = b := by_contra fun h => ne (single_apply_of_ne _ _ _ _ _ h)
    simp [datum, root]
  wt_f i a b ne := by
    obtain ⟨rfl, rfl⟩ : i.succ = a ∧ i.castSucc = b := by_contra fun h => ne (single_apply_of_ne _ _ _ _ _ h)
    simp [datum, root]
  lie i j := by
    split_ifs with e
    · subst e
      ext a b
      simp only [single_mul_single_same, mul_one, Matrix.sub_apply, single_apply, diagonal_apply, single_dotProduct, one_mul, datum, root_apply,
        Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    · rw [single_mul_single_of_ne _ _ _ _ (by simpa using e), single_mul_single_of_ne _ _ _ _ (by simpa using Ne.symm e), sub_zero]
  dvd_e i := (divided_single (ne_succ i)).dvd
  dvd_f i := (divided_single (ne_succ i).symm).dvd
  exists_form := ⟨1, .one, fun i => by simp⟩

theorem points_eq (K : Type) [Field K] : (group r).points K = ⊤ := by
  let P (X : Matrix (Fin (r + 1)) (Fin (r + 1)) K) := ∃ g ∈ (group r).points K, g.1 = X
  have mul (X Y) : P X → P Y → P (X * Y) := fun ⟨g, p, e⟩ ⟨h, q, f⟩ => ⟨g * h, mul_mem p q, by rw [Units.val_mul, e, f]⟩
  have unit {a b : Fin (r + 1)} (ne : a ≠ b) (c : K) : ∃ g : GL (Fin (r + 1)) K, g.1 = 1 + single a b c :=
    (isUnit_iff_isUnit_det _).2 ((det_transvection_of_ne a b ne c).symm ▸ isUnit_one : IsUnit (transvection a b c).det)
  have base (a b : Fin (r + 1)) (e : b.1 = a.1 + 1) : (∀ c, P (1 + single a b c)) ∧ ∀ c, P (1 + single b a c) := by
    obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin r, a = i.castSucc ∧ b = i.succ := ⟨⟨a.1, by omega⟩, Fin.ext rfl, Fin.ext e⟩
    refine ⟨fun c => ?_, fun c => ?_⟩
    · obtain ⟨g, h⟩ := unit (ne_succ i) c
      exact ⟨g, Subgroup.subset_closure (.inr ⟨i, c, .inl (h.trans (exp_single (ne_succ i) c).symm)⟩), h⟩
    · obtain ⟨g, h⟩ := unit (ne_succ i).symm c
      exact ⟨g, Subgroup.subset_closure (.inr ⟨i, c, .inr (h.trans (exp_single (ne_succ i).symm c).symm)⟩), h⟩
  have all (d : ℕ) (a b : Fin (r + 1)) (e : b.1 = a.1 + d + 1) : (∀ c, P (1 + single a b c)) ∧ ∀ c, P (1 + single b a c) := by
    induction d generalizing b with
    | zero => exact base a b e
    | succ d ih =>
      obtain ⟨k, h⟩ : ∃ k : Fin (r + 1), k.1 = a.1 + d + 1 := ⟨⟨_, by omega⟩, rfl⟩
      have ak : a ≠ k := Fin.ne_of_val_ne (by omega)
      have kb : k ≠ b := Fin.ne_of_val_ne (by omega)
      have ab : a ≠ b := Fin.ne_of_val_ne (by omega)
      exact ⟨trans_single mul ak kb ab (ih k h).1 (base k b (by omega)).1, trans_single mul kb.symm ak.symm ab.symm (base k b (by omega)).2 (ih k h).2⟩
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨h, m, e⟩ : P g.1 := by
    refine diagonal_transvection_induction_of_det_ne_zero P _ g.det_ne_zero (fun d ne => ?_) (fun ⟨a, b, ne, c⟩ => ?_) fun X Y _ _ => mul X Y
    · rw [det_diagonal, Finset.prod_ne_zero_iff] at ne
      refine ⟨_, Subgroup.subset_closure (.inl ⟨fun a => .mk0 (d a) (ne a (Finset.mem_univ a)), rfl⟩), congrArg diagonal (funext fun a => ?_)⟩
      exact congrArg Units.val (char_single (fun a => Units.mk0 (d a) (ne a (Finset.mem_univ a))) a)
    · obtain lt | lt := lt_or_gt_of_ne (Fin.val_ne_of_ne ne)
      exacts [(all (b.1 - a.1 - 1) a b (by omega)).1 c, (all (a.1 - b.1 - 1) b a (by omega)).2 c]
  exact Units.ext e ▸ m

end Linear

theorem generalLinear : GeneralLinear := fun r =>
  ⟨Linear.cartan r, Linear.datum r, Linear.group r, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl, Linear.points_eq⟩

end SectionsAndComplements.Close.SplitReductiveGroups
